/-
The reduced quantum algebra as a graded algebra over the semi-invariants of the fibre.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusVariety
import Canon.Lemmas.ShortProofs.QuiverReduction.SectionFractions
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariantProj
import Canon.Lemmas.ShortProofs.QuiverSheaf.GradedSheaf

/-!
# The reduced quantum algebra as a graded algebra over `S`

The polynomials over `D_q(Mat(Q, d))°` whose coefficient in degree `m` is a semi-invariant of
degree `m`, modulo those with coefficients in the moment ideal, form the algebra `R`; quantum
Frobenius makes it an algebra over `S`, graded by the degree.

## Main results

* `ShortProofs.QuiverSheaf.isGradedAlgebra_quantumPart`: `R` is graded over `S`.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius ShortProofs.QuiverReduction
open scoped Polynomial

namespace ShortProofs.QuiverSheaf

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}
  (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Q.I₀ → ℂˣ) (θ : Q.I₀ → ℤ)
  {Z : Type} [CommRing Z] [Algebra ℂ Z] (σ : GlModuleAlgebra d Z) (I : Ideal Z)
  (Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d)

/-- What is asked of the map `Fr : Z → D_q` for the sheaf of `R`: it is central, takes the ideal `I`
into the moment ideal and semi-invariants to semi-invariants. -/
structure ReductionCompatible : Prop where
  /-- Its values are central. -/
  central : ∀ z, Fr z ∈ Subalgebra.center ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)
  /-- It takes the ideal into the moment ideal. -/
  fibre : ∀ z ∈ I, Fr z ∈ reductionIdeal q ξ
  /-- It takes semi-invariants to semi-invariants. -/
  semi : ∀ M, ∀ z ∈ σ.semiInvariants I θ M, Fr z ∈ quantumSemi hℓ hℓ1 hq ξ θ M

/-- The same for quantum Frobenius on the centre. -/
abbrev FrobeniusCompatible : Prop :=
  ReductionCompatible hℓ hℓ1 hq ξ θ (FramedCoordinateRing.action Q d) (reductionFibre ℓ ξ)
    (frobeniusEmbedding Q d hℓ hℓ1 hq)

/-- The semi-invariants of one degree of the quantum algebra, as a group. -/
def semiPart (m : ℕ) : AddSubgroup (DetLocalizedQuantumQuiverAlgebra q Q d) where
  carrier := quantumSemi hℓ hℓ1 hq ξ θ m
  zero_mem' := ⟨⟨0, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩, fun v =>
    ⟨fun μ => by simp, fun p n _ => by simp⟩⟩
  add_mem' := by
    rintro a a' ⟨⟨b, hb, hab⟩, ha⟩ ⟨⟨b', hb', hab'⟩, ha'⟩
    refine ⟨⟨b + b', add_mem hb hb', ?_⟩, fun v => ⟨fun μ => ?_, fun p n hn => ⟨?_, ?_⟩⟩⟩
    · rw [add_sub_add_comm]; exact add_mem hab hab'
    · rw [map_add, add_sub_add_comm]; exact add_mem ((ha v).1 μ) ((ha' v).1 μ)
    · rw [map_add]; exact add_mem ((ha v).2 p n hn).1 ((ha' v).2 p n hn).1
    · rw [map_add]; exact add_mem ((ha v).2 p n hn).2 ((ha' v).2 p n hn).2
  neg_mem' := by
    rintro a ⟨⟨b, hb, hab⟩, ha⟩
    refine ⟨⟨-b, Submodule.neg_mem _ hb, ?_⟩, fun v => ⟨fun μ => ?_, fun p n hn => ⟨?_, ?_⟩⟩⟩
    · rw [← neg_sub']; exact Submodule.neg_mem _ hab
    · rw [map_neg, ← neg_sub']; exact Submodule.neg_mem _ ((ha v).1 μ)
    · rw [map_neg]; exact Submodule.neg_mem _ ((ha v).2 p n hn).1
    · rw [map_neg]; exact Submodule.neg_mem _ ((ha v).2 p n hn).2

variable {hℓ hℓ1 hq ξ θ σ I Fr} (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr)

include H in
/-- The map commutes with everything. -/
theorem ReductionCompatible.comm (z : Z) (b : DetLocalizedQuantumQuiverAlgebra q Q d) :
    Fr z * b = b * Fr z :=
  (Subalgebra.mem_center_iff.1 (H.central z) b).symm

include H in
/-- The unit is a semi-invariant of degree zero. -/
theorem ReductionCompatible.one_mem :
    (1 : DetLocalizedQuantumQuiverAlgebra q Q d) ∈ semiPart hℓ hℓ1 hq ξ θ 0 := by
  have h := σ.algebraMap_semiInvariant I θ 1
  rw [map_one] at h
  have h' := H.semi 0 1 h
  rwa [map_one] at h'

/-- The products of semi-invariants have the sum of the degrees. -/
theorem mul_mem_semiPart {m n : ℕ} {a b : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : a ∈ semiPart hℓ hℓ1 hq ξ θ m) (hb : b ∈ semiPart hℓ hℓ1 hq ξ θ n) :
    a * b ∈ semiPart hℓ hℓ1 hq ξ θ (m + n) :=
  mul_mem_semiInvariants
    (hℓ := hℓ) (hℓ1 := hℓ1) (hq := hq) ha hb

/-- The polynomials whose coefficient in degree `m` is a semi-invariant of degree `m`. -/
def quantumPolynomials : Subring (DetLocalizedQuantumQuiverAlgebra q Q d)[X] where
  carrier := {p | ∀ m, p.coeff m ∈ semiPart (d := d) hℓ hℓ1 hq ξ θ m}
  zero_mem' m := by rw [Polynomial.coeff_zero]; exact zero_mem _
  one_mem' m := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h; exact H.one_mem
    · exact zero_mem _
  add_mem' {a b} ha hb m := by rw [Polynomial.coeff_add]; exact add_mem (ha m) (hb m)
  neg_mem' {a} ha m := by rw [Polynomial.coeff_neg]; exact neg_mem (ha m)
  mul_mem' {a b} ha hb m := by
    rw [Polynomial.coeff_mul]
    refine sum_mem fun x hx => ?_
    rw [← Finset.mem_antidiagonal.1 hx]
    exact mul_mem_semiPart (ha x.1) (hb x.2)

/-- Those of them with all coefficients in the moment ideal. -/
def quantumRelations : Ideal (quantumPolynomials H) where
  carrier := {p | ∀ m, p.1.coeff m ∈ reductionIdeal q ξ}
  zero_mem' m := by rw [ZeroMemClass.coe_zero, Polynomial.coeff_zero]; exact zero_mem _
  add_mem' {a b} ha hb m := by
    rw [Subring.coe_add, Polynomial.coeff_add]; exact add_mem (ha m) (hb m)
  smul_mem' c p hp m := by
    rw [smul_eq_mul, Subring.coe_mul, Polynomial.coeff_mul]
    exact sum_mem fun x _ => Submodule.smul_mem _ _ (hp x.2)

instance : (quantumRelations H).IsTwoSided :=
  ⟨fun {p} c hp m => by
    rw [Subring.coe_mul, Polynomial.coeff_mul]
    exact sum_mem fun x _ => mul_mem_of_semiInvariant hℓ hℓ1 hq ξ (c.2 x.2) (hp x.1)⟩

/-- The graded algebra `R`. -/
abbrev QuantumGraded : Type := quantumPolynomials H ⧸ quantumRelations H

/-- The semi-invariant of degree `m` as an element of degree `m` of `R`. -/
def quantumMonomial (m : ℕ) : semiPart (d := d) hℓ hℓ1 hq ξ θ m →+ QuantumGraded H :=
  (Ideal.Quotient.mk (quantumRelations H)).toAddMonoidHom.comp
    { toFun := fun r => ⟨Polynomial.monomial m r.1, fun n => by
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact h ▸ r.2
        · exact zero_mem _⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }

/-- It is zero exactly when the semi-invariant is in the moment ideal. -/
theorem quantumMonomial_eq_zero {m : ℕ} (r : semiPart hℓ hℓ1 hq ξ θ m) :
    quantumMonomial H m r = 0 ↔ r.1 ∈ reductionIdeal q ξ := by
  refine Ideal.Quotient.eq_zero_iff_mem.trans ⟨fun h => ?_, fun h n => ?_⟩
  · simpa using h m
  · change (Polynomial.monomial m r.1).coeff n ∈ _
    rw [Polynomial.coeff_monomial]
    split_ifs
    · exact h
    · exact zero_mem _

/-- The product of two monomials. -/
theorem quantumMonomial_mul {m n : ℕ} (r : semiPart hℓ hℓ1 hq ξ θ m)
    (s : semiPart hℓ hℓ1 hq ξ θ n) : quantumMonomial H m r * quantumMonomial H n s =
      quantumMonomial H (m + n) ⟨r.1 * s.1, mul_mem_semiPart r.2 s.2⟩ :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext (Polynomial.monomial_mul_monomial ..))

variable (σ I θ) in
/-- The polynomials over `Z` whose coefficient in degree `m` is a semi-invariant of degree `m`. -/
def classicalPolynomials : Subring Z[X] where
  carrier := {p | ∀ m, p.coeff m ∈ σ.semiInvariants I θ m}
  zero_mem' m := by rw [Polynomial.coeff_zero]; exact GlModuleAlgebra.zero_semiInvariant _ _ _ _
  one_mem' m := by
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h
      rw [← map_one (algebraMap ℂ Z)]
      exact GlModuleAlgebra.algebraMap_semiInvariant _ _ _ _
    · exact GlModuleAlgebra.zero_semiInvariant _ _ _ _
  add_mem' {a b} ha hb m := by
    rw [Polynomial.coeff_add]; exact GlModuleAlgebra.add_semiInvariant _ _ _ (ha m) (hb m)
  neg_mem' {a} ha m := by
    have h := σ.mul_semiInvariant I θ (σ.algebraMap_semiInvariant I θ (-1)) (ha m)
    rw [map_neg, map_one, neg_one_mul, zero_add] at h
    rw [Polynomial.coeff_neg]
    exact h
  mul_mem' {a b} ha hb m := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_induction _ (· ∈ σ.semiInvariants I θ m)
      (fun _ _ => GlModuleAlgebra.add_semiInvariant _ _ _)
      (GlModuleAlgebra.zero_semiInvariant _ _ _ _) fun x hx => ?_
    rw [← Finset.mem_antidiagonal.1 hx]
    exact GlModuleAlgebra.mul_semiInvariant _ _ _ (ha x.1) (hb x.2)

variable (σ I θ) in
/-- The reduction of the coefficients modulo the ideal. -/
def toFibre : classicalPolynomials θ σ I →+* σ.semiInvariantAlgebra I θ :=
  ((Polynomial.mapRingHom (Ideal.Quotient.mk I)).comp
    (classicalPolynomials θ σ I).subtype).codRestrict _ fun p m =>
      ⟨p.1.coeff m, p.2 m, (Polynomial.coeff_map _ _).symm⟩

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- It is surjective. -/
theorem toFibre_surjective : Function.Surjective (toFibre θ σ I) := fun s => by
  choose z hz he using s.2
  refine ⟨⟨∑ m ∈ s.1.support, Polynomial.monomial m (z m), fun n => ?_⟩, Subtype.ext ?_⟩
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_induction _ (· ∈ σ.semiInvariants I θ n)
      (fun _ _ => GlModuleAlgebra.add_semiInvariant _ _ _)
      (GlModuleAlgebra.zero_semiInvariant _ _ _ _) fun m _ => ?_
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · exact h ▸ hz m
    · exact GlModuleAlgebra.zero_semiInvariant _ _ _ _
  · change Polynomial.map (Ideal.Quotient.mk I)
      (∑ m ∈ s.1.support, Polynomial.monomial m (z m)) = s.1
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_monomial, he]
    exact s.1.as_sum_support.symm

/-- The map `Fr` on the coefficients. -/
def frobeniusPolynomial : classicalPolynomials θ σ I →+* QuantumGraded H :=
  (Ideal.Quotient.mk (quantumRelations H)).comp
    (((Polynomial.mapRingHom Fr.toRingHom).comp
      (classicalPolynomials θ σ I).subtype).codRestrict _ fun p m => by
        change (Polynomial.map _ _).coeff m ∈ _
        rw [Polynomial.coeff_map]
        exact H.semi m _ (p.2 m))

/-- **The structure map `S → R`.** -/
def quantumGradedMap : σ.semiInvariantAlgebra I θ →+* QuantumGraded H :=
  RingHom.liftOfSurjective (toFibre θ σ I) toFibre_surjective ⟨frobeniusPolynomial H, fun p hp =>
    Ideal.Quotient.eq_zero_iff_mem.2 fun m => by
      change (Polynomial.map _ _).coeff m ∈ _
      rw [Polynomial.coeff_map]
      refine H.fibre _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
      rw [← Polynomial.coeff_map]
      exact (congrArg (fun s => (Subtype.val s).coeff m) hp).trans (Polynomial.coeff_zero m)⟩

/-- The structure map on the class of a polynomial. -/
theorem quantumGradedMap_toFibre (p : classicalPolynomials θ σ I) :
    quantumGradedMap H (toFibre θ σ I p) = frobeniusPolynomial H p :=
  RingHom.liftOfSurjective_comp_apply _ _ _ p

instance instAlgebraQuantumGraded : Algebra (σ.semiInvariantAlgebra I θ) (QuantumGraded H) :=
  (quantumGradedMap H).toAlgebra' fun s b => by
    obtain ⟨p, rfl⟩ := toFibre_surjective s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [quantumGradedMap_toFibre]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext (Polynomial.ext fun n => ?_))
    change (Polynomial.map _ _ * b.1).coeff n = (b.1 * Polynomial.map _ _).coeff n
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Polynomial.coeff_map, Prod.fst_swap, Prod.snd_swap]
    exact (Subalgebra.mem_center_iff.1 (H.central _) _).symm

/-- A homogeneous element acts on a monomial by its image under `Fr`. -/
theorem homogeneous_smul {i j : ℕ} (z : σ.semiInvariants I θ i) (r : semiPart hℓ hℓ1 hq ξ θ j) :
    σ.homogeneous I θ i z • quantumMonomial H j r =
      quantumMonomial H (i + j) ⟨Fr z.1 * r.1, mul_mem_semiPart (H.semi i z.1 z.2) r.2⟩ := by
  have hz : σ.homogeneous I θ i z =
      toFibre θ σ I ⟨Polynomial.monomial i z.1, fun n => by
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact h ▸ z.2
        · exact GlModuleAlgebra.zero_semiInvariant _ _ _ _⟩ :=
    Subtype.ext (Polynomial.map_monomial _).symm
  refine (congrArg (· * _) ((congrArg (quantumGradedMap H) hz).trans
    (quantumGradedMap_toFibre H _))).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  change Polynomial.map _ (Polynomial.monomial i z.1) * Polynomial.monomial j r.1 = _
  rw [Polynomial.map_monomial, Polynomial.monomial_mul_monomial]
  rfl

/-- The part of degree `m` of `R`. -/
abbrev quantumPart (m : ℕ) : AddSubgroup (QuantumGraded H) := (quantumMonomial H m).range

/-- **`R` is a graded algebra over `S`.** -/
theorem isGradedAlgebra_quantumPart :
    IsGradedAlgebra (σ.semiInvariantGrading I θ) (quantumPart H) where
  one_mem := ⟨⟨1, H.one_mem⟩, congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (Polynomial.monomial_zero_one))⟩
  mul_mem := by
    rintro i j _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨_, (quantumMonomial_mul H r s).symm⟩
  smul_mem := by
    rintro i j s _ hs ⟨r, rfl⟩
    obtain ⟨z, rfl⟩ := exists_eq_homogeneous hs
    exact ⟨_, (homogeneous_smul H z r).symm⟩
  proj_smul_eq_zero := by
    rintro u i _ ⟨r, rfl⟩ h j
    obtain ⟨z, hz⟩ := exists_eq_homogeneous (SetLike.coe_mem
      (DirectSum.decompose (σ.semiInvariantGrading I θ) u j))
    obtain ⟨p, rfl⟩ := toFibre_surjective u
    have hc : ((DirectSum.decompose (σ.semiInvariantGrading I θ) (toFibre θ σ I p) j :
        σ.semiInvariantAlgebra I θ)).1.coeff j = (toFibre θ σ I p).1.coeff j := by
      classical
      conv_rhs => rw [← DirectSum.sum_support_decompose (σ.semiInvariantGrading I θ)
        (toFibre θ σ I p)]
      rw [AddSubmonoidClass.coe_finsetSum, Polynomial.finsetSum_coeff]
      refine (Finset.sum_eq_single j (fun n _ hn => (SetLike.coe_mem
        (DirectSum.decompose (σ.semiInvariantGrading I θ) (toFibre θ σ I p) n)) j (Ne.symm hn))
        fun hj => ?_).symm
      rw [DFinsupp.notMem_support_iff.1 hj]
      rfl
    rw [hz] at hc
    change (Polynomial.monomial j (Ideal.Quotient.mk _ z.1)).coeff j = _ at hc
    rw [Polynomial.coeff_monomial, if_pos rfl] at hc
    have hd : Fr (z.1 - p.1.coeff j) * r.1 ∈ reductionIdeal q ξ :=
      mul_mem_of_semiInvariant hℓ hℓ1 hq ξ r.2 (H.fibre _ (Ideal.Quotient.eq.1
        (hc.trans (Polynomial.coeff_map _ _))))
    rw [hz, homogeneous_smul, quantumMonomial_eq_zero]
    have h' : Fr (p.1.coeff j) * r.1 ∈ reductionIdeal q ξ := by
      have h0 := Ideal.Quotient.eq_zero_iff_mem.1 ((congrArg (· * _)
        (quantumGradedMap_toFibre H p)).symm.trans h) (j + i)
      change (Polynomial.map _ p.1 * Polynomial.monomial i r.1).coeff (j + i) ∈ _ at h0
      rwa [Polynomial.coeff_mul_monomial, Polynomial.coeff_map] at h0
    have := add_mem hd h'
    rwa [← add_mul, ← map_add, sub_add_cancel] at this

end ShortProofs.QuiverSheaf

end
