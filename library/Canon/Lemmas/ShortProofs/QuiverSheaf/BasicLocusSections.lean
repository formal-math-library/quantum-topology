/-
The sections of the sheaf of `R` on a basic open set are the reduced algebra there.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.BasicSections
import Canon.Lemmas.ShortProofs.QuiverSheaf.QuantumAlgebra

/-!
# The sections on `D(f)`

Over the basic open set of a semi-invariant `f` of positive degree the sections of the sheaf of
`R` are the degree zero part of `R[f⁻¹]`, fraction by fraction.

## Main results

* `ShortProofs.QuiverSheaf.exists_sectionsEquiv`: the isomorphism.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry QuantumGroup QuantumGroup.QuiverFrobenius
  ShortProofs.QuiverReduction

namespace ShortProofs.QuiverSheaf

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
  {Z : Type} [CommRing Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z} {I : Ideal Z}
  {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d} {hFr : ∀ z b, Fr z * b = b * Fr z}
  (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr) {m : ℕ} (f : σ.semiInvariants I θ m)

/-- The sheaf of rings of `R`. -/
abbrev reductionSheaf : TopCat.Sheaf RingCat (Proj (σ.semiInvariantGrading I θ)) :=
  gradedSheaf (isGradedAlgebra_quantumPart H)

/-- The element of `S` of a semi-invariant `f`. -/
abbrev baseElement : σ.semiInvariantAlgebra I θ :=
  σ.homogeneous I θ m f

/-- The section `r / f ^ k` on `D(f)`. -/
def fractionOf {k : ℕ} (r : semiPart (d := d) hℓ hℓ1 hq ξ θ (m * k)) :
    (reductionSheaf H).presheaf.obj (op (basicLocus f)) :=
  fractionSection (isGradedAlgebra_quantumPart H)
    (σ.homogeneous_mem _ θ m f) (k := k)
    (b := quantumMonomial H (m * k) r) ⟨r, rfl⟩

/-- Monomials of one degree and one coefficient are equal. -/
theorem quantumMonomial_congr {i j : ℕ} (h : i = j) {r : semiPart (d := d) hℓ hℓ1 hq ξ θ i}
    {s : semiPart (d := d) hℓ hℓ1 hq ξ θ j} (e : r.1 = s.1) :
    quantumMonomial H i r = quantumMonomial H j s := by
  subst h
  rw [Subtype.ext e]

/-- The image of `f` is a semi-invariant. -/
theorem frobeniusImage_mem (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr) :
    Fr f ∈ semiPart hℓ hℓ1 hq ξ θ m :=
  H.semi m f.1 f.2

/-- It commutes with everything. -/
theorem mul_frobeniusImage (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr)
    (x : DetLocalizedQuantumQuiverAlgebra q Q d) :
    x * Fr f = Fr f * x :=
  Subalgebra.mem_center_iff.1 (H.central f.1) x

/-- Its powers are semi-invariants. -/
theorem pow_frobeniusImage_mul_mem (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr) (j : ℕ)
    {n : ℕ} {r : DetLocalizedQuantumQuiverAlgebra q Q d} (hr : r ∈ semiPart hℓ hℓ1 hq ξ θ n) :
    Fr f ^ j * r ∈ semiPart hℓ hℓ1 hq ξ θ (m * j + n) := by
  induction j with
  | zero => simpa using hr
  | succ j ih =>
    rw [pow_succ', mul_assoc, show m * (j + 1) + n = m + (m * j + n) by ring]
    exact mul_mem_semiPart (frobeniusImage_mem f H) ih

/-- Powers of `f` act on monomials by powers of its image. -/
theorem baseElement_pow_smul (j : ℕ) {n : ℕ} (r : semiPart hℓ hℓ1 hq ξ θ n) :
    baseElement f ^ j • quantumMonomial H n r = quantumMonomial H (m * j + n)
      ⟨_, pow_frobeniusImage_mul_mem f H j r.2⟩ := by
  induction j with
  | zero =>
    rw [Algebra.smul_def, map_pow, pow_zero, one_mul]
    exact quantumMonomial_congr H (by simp) (by simp)
  | succ j ih =>
    rw [Algebra.smul_def] at ih
    rw [Algebra.smul_def, pow_succ', map_mul, mul_assoc, ih, ← Algebra.smul_def, homogeneous_smul]
    exact quantumMonomial_congr H (by ring) (show Fr f * (_ * r.1) =
      Fr f ^ (j + 1) * r.1 by rw [pow_succ', mul_assoc])

/-- Acting by two powers of `f` is acting by the sum. -/
theorem baseElement_pow_smul_smul (j k : ℕ) (x : QuantumGraded H) :
    baseElement f ^ j • baseElement f ^ k • x = baseElement f ^ (j + k) • x :=
  by rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← map_mul, ← pow_add]

/-- When two fractions give one section of the sheaf. -/
theorem fractionOf_eq_iff (hm : 0 < m) {k k' : ℕ} (r : semiPart hℓ hℓ1 hq ξ θ (m * k))
    (r' : semiPart hℓ hℓ1 hq ξ θ (m * k')) : fractionOf H f r = fractionOf H f r' ↔
      ∃ j, Fr f ^ j * (Fr f ^ k' * r.1 -
        Fr f ^ k * r'.1) ∈ reductionIdeal q ξ := by
  refine (fractionSection_eq_iff _ _ hm _ _).trans (exists_congr fun j => ?_)
  rw [Algebra.smul_def, mul_sub, ← Algebra.smul_def, ← Algebra.smul_def,
    baseElement_pow_smul_smul, baseElement_pow_smul_smul, baseElement_pow_smul,
    baseElement_pow_smul,
    quantumMonomial_congr H (j := m * (j + k') + m * k)
      (show m * (j + k) + m * k' = m * (j + k') + m * k by ring)
      (s := ⟨Fr f ^ (j + k) * r'.1, by
        rw [show m * (j + k') + m * k = m * (j + k) + m * k' by ring]
        exact pow_frobeniusImage_mul_mem f H _ r'.2⟩) rfl,
    ← map_sub, quantumMonomial_eq_zero]
  simp only [AddSubgroupClass.coe_sub, pow_add, mul_assoc, mul_sub]

/-- When two fractions give one element of the reduced algebra. -/
theorem isFraction_eq_iff (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr)
    {s t : CentralSections hℓ hℓ1 hq ξ hFr f} {k k' : ℕ}
    {r r' : DetLocalizedQuantumQuiverAlgebra q Q d} (hs : s.IsFraction r k)
    (ht : t.IsFraction r' k') : s = t ↔
      ∃ j, Fr f ^ j * (Fr f ^ k' * r -
        Fr f ^ k * r') ∈ reductionIdeal q ξ := by
  set α := Fr f
  have hα : ∀ (i : ℕ) x, x * α ^ i = α ^ i * x := fun i x =>
    ((show Commute x α from mul_frobeniusImage f H x).pow_right i).eq
  have key : frac α r k - frac α r' k' = frac α (α ^ k' * r - α ^ k * r') (k + k') := by
    rw [← frac_mul_pow α r k k', ← frac_mul_pow α r' k' k, hα, hα, add_comm k' k]
    simp only [frac, map_sub, sub_mul]
  rw [← frac_mem_localizedIdeal_iff _ (mul_frobeniusImage f H) _ (k + k'), ← key,
    ← Submodule.Quotient.eq]
  exact ⟨fun h => (hs.symm.trans (h ▸ ht)), fun h =>
    sections_ext hℓ hℓ1 hq ξ ((hs.trans h).trans ht.symm)⟩

/-- The sum of two fractions. -/
theorem isFraction_add (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr)
    {s t : CentralSections hℓ hℓ1 hq ξ hFr f} {k k' : ℕ}
    {r r' : DetLocalizedQuantumQuiverAlgebra q Q d} (hs : s.IsFraction r k)
    (ht : t.IsFraction r' k') : (s + t).IsFraction (Fr f ^ k' * r +
      Fr f ^ k * r') (k + k') := by
  refine Eq.trans (congrArg₂ (· + ·) hs ht)
    ((congrArg Submodule.Quotient.mk (frac_add _ r r' k k')).trans ?_)
  rw [((show Commute r (Fr f) from mul_frobeniusImage f H r).pow_right
      k').eq, ((show Commute r' (Fr f) from
      mul_frobeniusImage f H r').pow_right k).eq]
  rfl

/-- Every element of the reduced algebra is one fraction. -/
theorem exists_isFraction_eq (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr)
    (s : CentralSections hℓ hℓ1 hq ξ hFr f) :
    ∃ (k : ℕ) (r : semiPart hℓ hℓ1 hq ξ θ (m * k)), s.IsFraction r.1 k := by
  obtain ⟨ψ, hψ⟩ := s
  induction hψ using Algebra.adjoin_induction with
  | mem ψ h =>
    obtain ⟨k, r, hr, e⟩ := h
    exact ⟨k, ⟨r, hr⟩, e⟩
  | algebraMap c =>
    have hc := H.semi 0 _ (σ.algebraMap_semiInvariant _ θ c)
    rw [AlgHom.commutes] at hc
    refine ⟨0, ⟨algebraMap ℂ _ c, by rw [mul_zero]; exact hc⟩, ?_⟩
    change c • (Submodule.Quotient.mk 1 :
      CentralLocalization (Fr f) ⧸
        localizedIdeal (Fr f) (reductionIdeal q ξ)) =
      fractionClass _ _ _ 0
    rw [fractionClass_eq, frac_zero, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rfl
  | add x y hx hy ihx ihy =>
    obtain ⟨k, r, hr⟩ := ihx
    obtain ⟨k', r', hr'⟩ := ihy
    refine ⟨k + k', ⟨_, add_mem ?_ ?_⟩, isFraction_add f H hr hr'⟩
    · rw [show m * (k + k') = m * k' + m * k by ring]; exact pow_frobeniusImage_mul_mem f H _ r.2
    · rw [Nat.mul_add]; exact pow_frobeniusImage_mul_mem f H _ r'.2
  | mul x y hx hy ihx ihy =>
    obtain ⟨k, r, hr⟩ := ihx
    obtain ⟨k', r', hr'⟩ := ihy
    exact ⟨k + k', ⟨r.1 * r'.1, (Nat.mul_add m k k').symm ▸ mul_mem_semiPart r.2 r'.2⟩,
      isFraction_mul hℓ hℓ1 hq ξ hr hr'⟩

/-- **The sections on `D(f)` are the reduced algebra there.** -/
theorem exists_sectionsEquiv (hm : 0 < m) :
    ∃ e : (reductionSheaf H).presheaf.obj (op (basicLocus f)) ≃+*
        CentralSections hℓ hℓ1 hq ξ hFr f,
      ∀ (k : ℕ) (r : semiPart hℓ hℓ1 hq ξ θ (m * k)), (e (fractionOf H f r)).IsFraction r.1 k := by
  have hex : ∀ x : (reductionSheaf H).presheaf.obj (op (basicLocus f)),
      ∃ (k : ℕ) (r : semiPart hℓ hℓ1 hq ξ θ (m * k)), x = fractionOf H f r := fun x => by
    obtain ⟨k, _, ⟨r, rfl⟩, e⟩ := exists_eq_fractionSection (isGradedAlgebra_quantumPart H)
      (σ.homogeneous_mem _ θ m f) hm x
    exact ⟨k, r, e⟩
  choose k r hr using hex
  choose g hg using fun x => exists_section hℓ hℓ1 hq ξ hFr f (r x).2
  have key : ∀ (j : ℕ) (a : semiPart hℓ hℓ1 hq ξ θ (m * j)),
      (g (fractionOf H f a)).IsFraction a.1 j := fun j a => by
    obtain ⟨t, ht⟩ := exists_section hℓ hℓ1 hq ξ hFr f a.2
    rwa [(isFraction_eq_iff f H (hg _) ht).2
      ((fractionOf_eq_iff H f hm _ _).1 (hr (fractionOf H f a)).symm)]
  have hbij : Function.Bijective g := by
    refine ⟨fun x y e => ?_, fun t => ?_⟩
    · rw [hr x, hr y, fractionOf_eq_iff H f hm]
      exact (isFraction_eq_iff f H (hg x) (hg y)).1 e
    · obtain ⟨j, a, ha⟩ := exists_isFraction_eq f H t
      refine ⟨fractionOf H f a, (isFraction_eq_iff f H (key j a) ha).2 ?_⟩
      exact ⟨0, by rw [sub_self, mul_zero]; exact zero_mem _⟩
  have hmul : ∀ x y, g (x * y) = g x * g y := fun x y => by
    have he : x * y = fractionOf H f (k := k x + k y) ⟨(r x).1 * (r y).1,
        (Nat.mul_add m _ _).symm ▸ mul_mem_semiPart (r x).2 (r y).2⟩ := by
      conv_lhs => rw [hr x, hr y]
      refine Subtype.ext (funext fun p => LocalizedModule.mk_mul_mk.trans ?_)
      change _ = LocalizedModule.mk _ _
      congr 1
      · rw [quantumMonomial_mul]
        exact quantumMonomial_congr H (Nat.mul_add m _ _).symm rfl
      · exact Subtype.ext (pow_add _ _ _).symm
    rw [he]
    refine (isFraction_eq_iff f H (key _ _) (isFraction_mul hℓ hℓ1 hq ξ (hg x) (hg y))).2 ?_
    exact ⟨0, by rw [sub_self, mul_zero]; exact zero_mem _⟩
  have hadd : ∀ x y, g (x + y) = g x + g y := fun x y => by
    have he : x + y = fractionOf H f (k := k x + k y)
        ⟨Fr f ^ k y * (r x).1 +
          Fr f ^ k x * (r y).1, add_mem
            ((show m * k y + m * k x = m * (k x + k y) by ring) ▸
              pow_frobeniusImage_mul_mem f H _ (r x).2)
            ((Nat.mul_add m (k x) (k y)).symm ▸ pow_frobeniusImage_mul_mem f H _ (r y).2)⟩ := by
      conv_lhs => rw [hr x, hr y]
      refine Subtype.ext (funext fun p => LocalizedModule.mk_add_mk.trans ?_)
      change _ = LocalizedModule.mk _ _
      congr 1
      · simp only [Submonoid.smul_def]
        rw [baseElement_pow_smul, baseElement_pow_smul,
          quantumMonomial_congr H (j := m * k x + m * k y)
            (show m * k y + m * k x = m * k x + m * k y by ring)
            (s := ⟨_, add_comm (m * k y) (m * k x) ▸ pow_frobeniusImage_mul_mem f H _ (r x).2⟩) rfl,
          ← map_add]
        exact quantumMonomial_congr H (Nat.mul_add m _ _).symm rfl
      · exact Subtype.ext (pow_add _ _ _).symm
    rw [he]
    refine (isFraction_eq_iff f H (key _ _) (isFraction_add f H (hg x) (hg y))).2 ?_
    exact ⟨0, by rw [sub_self, mul_zero]; exact zero_mem _⟩
  exact ⟨{ Equiv.ofBijective g hbij with map_mul' := hmul, map_add' := hadd }, key⟩

end ShortProofs.QuiverSheaf

end
