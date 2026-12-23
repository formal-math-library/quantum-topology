/-
The sheaf of algebras attached to `R`, coherent and Azumaya from data on the basic open sets.
-/
import Canon.Lemmas.ShortProofs.QuiverSheaf.BasicLocusSections
import Canon.Lemmas.ShortProofs.QuiverSheaf.FunctionsOnBasicLocus
import Canon.Lemmas.ShortProofs.QuiverSheaf.ProjInverts
import Canon.Lemmas.ShortProofs.QuiverSheaf.SheafLocal

/-!
# The sheaf `R~` on the multiplicative quiver variety

The sheaf of the graded algebra `R` is the sheaf of algebras attached to `R`.  It is coherent if
its sections on each `D(f)` are finite over `S[f⁻¹]` in degree zero, and Azumaya on the stable
locus if they are Azumaya whenever all points of `D(f)` are stable.

## Main results

* `ShortProofs.QuiverSheaf.isReductionSheaf_gradedSheaf`: the sheaf is the one attached to `R`.
* `ShortProofs.QuiverSheaf.isCoherent_reductionSheaf`,
  `ShortProofs.QuiverSheaf.isAzumayaOn_reductionSheaf`: the reduction to the basic open sets.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace QuantumGroup
  QuantumGroup.QuiverFrobenius ShortProofs.QuiverReduction ShortProofs.AlgebraSheaf

namespace ShortProofs.QuiverSheaf

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}
  {Z : Type} [CommRing Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z} {I : Ideal Z}
  {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d} {m : ℕ}

section General

variable (H : ReductionCompatible hℓ hℓ1 hq ξ θ σ I Fr) (f : σ.semiInvariants I θ m)

/-- The structure map of the sheaf of `R`. -/
abbrev reductionUnit : (Proj (σ.semiInvariantGrading I θ)).ringCatSheaf ⟶ reductionSheaf H :=
  gradedUnit (isGradedAlgebra_quantumPart H)

/-- The structure map takes `r / f ^ k` to `Fr r / f ^ k`. -/
theorem reductionUnit_fractionFunction (k : ℕ) (r : σ.semiInvariants I θ (m * k)) :
    (reductionUnit H).hom.app (op (basicLocus f)) (fractionFunction f k r) =
      fractionOf H f ⟨Fr r.1, H.semi _ r.1 r.2⟩ := by
  refine Subtype.ext (funext fun p => ?_)
  refine (gradedUnit_awayToSection (isGradedAlgebra_quantumPart H) _ k _ p).trans ?_
  change LocalizedModule.mk _ _ = LocalizedModule.mk _ _
  congr 1
  have h1 : (1 : QuantumGraded H) = quantumMonomial H 0 ⟨1, H.one_mem⟩ :=
    congrArg (Ideal.Quotient.mk _) (Subtype.ext Polynomial.monomial_zero_one.symm)
  rw [h1, homogeneous_smul]
  exact quantumMonomial_congr H (add_zero _) (mul_one _)

/-- Restriction to `D(f g)` takes `r / f ^ k` to `r Fr(g) ^ k / (f g) ^ k`. -/
theorem res_fractionOf {n : ℕ} (g : σ.semiInvariants I θ n) (h : σ.semiInvariants I θ (m + n))
    (hh : (h : Z) = f * g) (hle : basicLocus h ≤ basicLocus f) {k : ℕ}
    (r : semiPart hℓ hℓ1 hq ξ θ (m * k))
    (hr : r.1 * Fr g.1 ^ k ∈ semiPart hℓ hℓ1 hq ξ θ ((m + n) * k)) :
    (reductionSheaf H).presheaf.map (homOfLE hle).op (fractionOf H f r) =
      fractionOf H h ⟨_, hr⟩ := by
  refine Subtype.ext (funext fun p => LocalizedModule.mk_eq.2 ⟨1, ?_⟩)
  simp only [Submonoid.smul_def, Submonoid.coe_one]
  refine congrArg ((1 : σ.semiInvariantAlgebra I θ) • ·) ?_
  rw [baseElement_pow_smul, baseElement_pow_smul]
  refine quantumMonomial_congr H (by ring) ?_
  have hb : ∀ x, Commute (Fr g.1) x := fun x =>
    (Subalgebra.mem_center_iff.1 (H.central g.1) x).symm
  change Fr h.1 ^ k * r.1 =
    Fr f.1 ^ k * (r.1 * Fr g.1 ^ k)
  rw [hh, map_mul, (hb _).symm.mul_pow, mul_assoc, ((hb r.1).pow_left k).eq]

/-- **The sheaf of `R` is the sheaf of algebras attached to `R`.** -/
theorem isReductionSheaf_gradedSheaf :
    IsCentralReductionSheaf hℓ hℓ1 hq ξ σ I θ H.comm (reductionSheaf H) (reductionUnit H) := by
  choose e he using fun (m : ℕ) (f : σ.semiInvariants I θ m) (hm : 0 < m) =>
    exists_sectionsEquiv (hFr := H.comm) H f hm
  refine ⟨isCentral_gradedUnit (isGradedAlgebra_quantumPart H), e, fun m hm f k r => ?_,
    fun m n hm f g h hh hle s k r hr hs => ?_⟩
  · rw [reductionUnit_fractionFunction]
    exact he m f hm k _
  · have hs' : s = fractionOf H f ⟨r, hr⟩ := (e m f hm).injective <|
      (isFraction_eq_iff f H hs (he m f hm k ⟨r, hr⟩)).2
        ⟨0, by rw [sub_self, mul_zero]; exact zero_mem _⟩
    have hdeg : r * Fr g.1 ^ k ∈
        semiPart hℓ hℓ1 hq ξ θ ((m + n) * k) := by
      have hg :=
        pow_frobeniusImage_mul_mem g H k (r := (r : DetLocalizedQuantumQuiverAlgebra q Q d))
        (n := m * k) hr
      rw [← ((show Commute r _ from mul_frobeniusImage g H r).pow_right k).eq] at hg
      rwa [show (m + n) * k = n * k + m * k by ring]
    rw [hs', res_fractionOf H f g h hh hle ⟨r, hr⟩ hdeg]
    exact he (m + n) h _ k ⟨_, hdeg⟩

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁] in
/-- Every function on `D(f)` is a fraction `r / f ^ k`. -/
theorem exists_eq_fractionFunction (hm : 0 < m)
    (w : Γ(Proj (σ.semiInvariantGrading I θ), basicLocus f)) :
    ∃ k r, w = fractionFunction f k r := by
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    (Proj.basicOpenIsoAway (σ.semiInvariantGrading I θ) _
      (σ.homogeneous_mem _ θ m f) hm).hom).surjective w
  obtain ⟨k, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (σ.homogeneous_mem _ θ m f) x
  have ha' : a ∈ σ.semiInvariantGrading I θ (m * k) := by rwa [mul_comm]
  obtain ⟨z, rfl⟩ := exists_eq_homogeneous ha'
  refine ⟨k, z, ?_⟩
  rw [Proj.basicOpenIsoAway_hom]
  rfl

/-- The data on `D(f)` pass to the sections of the sheaf over the functions. -/
theorem finite_and_azumaya_basicLocus (hm : 0 < m)
    (φ : σ.sections I θ f →ₐ[ℂ] CentralSections hℓ hℓ1 hq ξ H.comm f)
    (hφ : ∀ (k : ℕ) (r : Z) (z : σ.sections I θ f), r ∈ σ.semiInvariants I θ (m * k) →
      (z : Localization.Away (Ideal.Quotient.mk I f.1)) *
          algebraMap _ _ (Ideal.Quotient.mk I f.1) ^ k = algebraMap _ _ (Ideal.Quotient.mk I r) →
        (φ z).IsFraction (Fr r) k)
    (hc : ∀ s r, φ.toRingHom s * r = r * φ.toRingHom s) :
    letI := φ.toRingHom.toAlgebra' hc
    letI := sectionsAlgebra (reductionSheaf H) (reductionUnit H)
      (isCentral_gradedUnit (isGradedAlgebra_quantumPart H)) (basicLocus f)
    (Module.Finite (σ.sections I θ f) (CentralSections hℓ hℓ1 hq ξ H.comm f) →
      Module.Finite Γ(Proj (σ.semiInvariantGrading I θ), basicLocus f)
        ((reductionSheaf H).presheaf.obj (op (basicLocus f)))) ∧
    (IsAzumaya (σ.sections I θ f) (CentralSections hℓ hℓ1 hq ξ H.comm f) →
      IsAzumaya Γ(Proj (σ.semiInvariantGrading I θ), basicLocus f)
        ((reductionSheaf H).presheaf.obj (op (basicLocus f)))) := by
  obtain ⟨τ, hτ⟩ := exists_functionsEquiv f hm
  obtain ⟨e, he⟩ := exists_sectionsEquiv (hFr := H.comm) H f hm
  let := φ.toRingHom.toAlgebra' hc
  let := sectionsAlgebra (reductionSheaf H) (reductionUnit H)
    (isCentral_gradedUnit (isGradedAlgebra_quantumPart H)) (basicLocus f)
  refine finite_and_isAzumaya_of_ringEquiv τ.symm e.symm fun z => ?_
  change e.symm (φ z) = (reductionUnit H).hom.app (op (basicLocus f)) (τ.symm z)
  obtain ⟨k, r, hr⟩ := exists_eq_fractionFunction f hm (τ.symm z)
  rw [e.symm_apply_eq, hr, reductionUnit_fractionFunction]
  have hz : (φ z).IsFraction (Fr r.1) k := hφ k r.1 z r.2 (by
    rw [← τ.apply_symm_apply z, hr]
    exact hτ k r)
  exact (isFraction_eq_iff f H hz (he k ⟨Fr r.1, H.semi _ r.1 r.2⟩)).2
    ⟨0, by rw [sub_self, mul_zero]; exact zero_mem _⟩

end General

variable (H : FrobeniusCompatible (d := d) hℓ hℓ1 hq ξ θ)
  (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m)

/-- **Coherence reduces to the basic open sets**: it is enough that the sections on every
`D(f)` are finite over `S[f⁻¹]` in degree zero and that this ring is Noetherian. -/
theorem isCoherent_reductionSheaf
    (hN : ∀ m : ℕ, 0 < m →
      ∀ f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m,
        IsNoetherianRing ((FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f))
    (hloc : ∀ m : ℕ, 0 < m →
      ∀ f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m,
        ∃ φ : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f →ₐ[ℂ]
            FrobeniusSections hℓ hℓ1 hq ξ θ f,
          IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ ∧
          ∃ hc : ∀ s r, φ.toRingHom s * r = r * φ.toRingHom s,
            letI := φ.toRingHom.toAlgebra' hc
            Module.Finite ((FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f)
              (FrobeniusSections hℓ hℓ1 hq ξ θ f)) :
    IsCoherent (reductionSheaf H) (reductionUnit H) := by
  let V : (Σ m : {m : ℕ // 0 < m},
      (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m.1) →
      (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).affineOpens := fun p =>
    ⟨basicLocus p.2, Proj.isAffineOpen_basicOpen _ _
      ((FramedCoordinateRing.action Q d).homogeneous_mem _ θ p.1.1 p.2) p.1.2⟩
  refine isCoherent_of_cover (isCentral_gradedUnit (isGradedAlgebra_quantumPart H))
    (invertsOn_gradedUnit (isGradedAlgebra_quantumPart H)) V (top_le_iff.1 fun x hx => ?_)
    (fun p => ?_) fun p => ?_
  · obtain ⟨n, t, hn, ht, hxt, -⟩ :=
      exists_basicOpen_le (𝒜 := frobeniusGrading Q d (fun v => (ξ v : ℂ) ^ ℓ) θ) (U := ⊤) hx
    obtain ⟨z, rfl⟩ := exists_eq_homogeneous ht
    exact Opens.mem_iSup.2 ⟨⟨⟨n, hn⟩, z⟩, hxt⟩
  · obtain ⟨τ, -⟩ := exists_functionsEquiv p.2 p.1.2
    have := hN p.1.1 p.1.2 p.2
    exact isNoetherianRing_of_ringEquiv _ τ.symm
  · obtain ⟨φ, hφ, hc, hfin⟩ := hloc p.1.1 p.1.2 p.2
    exact (finite_and_azumaya_basicLocus H p.2 p.1.2 φ hφ hc).1 hfin

/-- **The Azumaya property reduces to the basic open sets** all of whose points are stable. -/
theorem isAzumayaOn_reductionSheaf [Fintype Q.I₀]
    (hloc : ∀ m : ℕ, 0 < m →
      ∀ f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m,
        (∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ,
            (∀ z ∈ reductionFibre ℓ ξ, x z = 0) → x (f : FramedCoordinateRing ℂ Q d) ≠ 0 →
              FramedCoordinateRing.IsStablePoint θ x) →
        ∃ φ : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f →ₐ[ℂ]
            FrobeniusSections hℓ hℓ1 hq ξ θ f,
          IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ ∧
          ∃ hc : ∀ s r, φ.toRingHom s * r = r * φ.toRingHom s,
            letI := φ.toRingHom.toAlgebra' hc
            IsAzumaya ((FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f)
              (FrobeniusSections hℓ hℓ1 hq ξ θ f)) :
    IsAzumayaOn (reductionSheaf H) (reductionUnit H) (frobeniusStableLocus Q d
        (fun v => (ξ v : ℂ) ^ ℓ) θ) := by
  let V : {p : Σ m : {m : ℕ // 0 < m},
      (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m.1 //
      ∀ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, (∀ z ∈ reductionFibre ℓ ξ, x z = 0) →
        x p.2.1 ≠ 0 → FramedCoordinateRing.IsStablePoint θ x} →
      (frobeniusVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).affineOpens := fun p =>
    ⟨basicLocus p.1.2, Proj.isAffineOpen_basicOpen _ _
      ((FramedCoordinateRing.action Q d).homogeneous_mem _ θ p.1.1.1 p.1.2) p.1.1.2⟩
  refine isAzumayaOn_of_cover (isCentral_gradedUnit (isGradedAlgebra_quantumPart H))
    (invertsOn_gradedUnit (isGradedAlgebra_quantumPart H)) V _ ?_ fun p => ?_
  · exact iSup_le fun m => iSup_le fun f => iSup_le fun hm => iSup_le fun hs =>
      le_iSup (fun p => (V p).1) ⟨⟨⟨m, hm⟩, f⟩, hs⟩
  · obtain ⟨φ, hφ, hc, haz⟩ := hloc p.1.1.1 p.1.1.2 p.1.2 p.2
    exact (finite_and_azumaya_basicLocus H p.1.2 p.1.1.2 φ hφ hc).2 haz

end ShortProofs.QuiverSheaf

end
