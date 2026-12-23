/-
The sheaf of reduced algebras on a multiplicative quiver variety is the sheaf of a graded algebra.
-/
import Canon.Lemmas.Supplements.QuantumQuiver.LocusCompatible
import Canon.Lemmas.Supplements.QuantumQuiver.ReductionSheaf
import Canon.Lemmas.ShortProofs.QuiverSheaf.ReductionSheafUnique

/-!
# The sheaf of reduced algebras as the sheaf of a graded algebra on `Proj S`

The quantum semi-invariants modulo the quantum moment ideal are a graded algebra `R` over the graded
algebra `S` of the fibre.  The sheaf of reduced algebras is the sheaf on `Proj S` that `R` gives.

* `Supplements.isReductionSheaf_iff_exists_iso_gradedSheaf`: the sheaf of `R`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite QuantumGroup ShortProofs.QuiverSheaf

namespace Supplements

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀]
  [Fintype Q.I₁] [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ}
  {hq : IsPrimitiveRoot (q : ℂ) ℓ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}

/-- Being the sheaf of reduced algebras is invariant under isomorphisms over the structure sheaf. -/
theorem isCentralReductionSheaf_of_iso {Z : Type} [CommRing Z] [Algebra ℂ Z]
    {σ : GlModuleAlgebra d Z} {I : Ideal Z} {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hFr : ∀ z b, Fr z * b = b * Fr z}
    {A A' : TopCat.Sheaf RingCat (Proj (σ.semiInvariantGrading I θ))}
    {ι : (Proj (σ.semiInvariantGrading I θ)).ringCatSheaf ⟶ A}
    (hA : IsCentralReductionSheaf hℓ hℓ1 hq ξ σ I θ hFr A ι) (φ : A ≅ A') :
    IsCentralReductionSheaf hℓ hℓ1 hq ξ σ I θ hFr A' (ι ≫ φ.hom) := by
  let e : ∀ V, A.presheaf.obj (op V) ≃+* A'.presheaf.obj (op V) := fun V =>
    (((TopCat.Sheaf.forget RingCat _).mapIso φ).app (op V)).ringCatIsoToRingEquiv
  obtain ⟨hc, g, h₁, h₂⟩ := hA
  refine ⟨fun U c a => ?_, fun m f hm => (e (basicLocus f)).symm.trans (g m f hm),
    fun m hm f k r => ?_, fun m n hm f g' h hh hle s k r hr hs => ?_⟩
  · obtain ⟨b, rfl⟩ := (e U).surjective a
    exact ((map_mul (e U) _ _).symm.trans (congrArg (e U) (hc U c b))).trans (map_mul (e U) _ _)
  · change (g m f hm ((e _).symm (e _ (ι.hom.app (op (basicLocus f)) _)))).IsFraction _ _
    rw [RingEquiv.symm_apply_apply]
    exact h₁ m hm f k r
  · have he : (e (basicLocus h)).symm (A'.presheaf.map (homOfLE hle).op s) =
        A.presheaf.map (homOfLE hle).op ((e (basicLocus f)).symm s) := by
      rw [RingEquiv.symm_apply_eq]
      refine (congrArg _ ((e (basicLocus f)).apply_symm_apply s).symm).trans ?_
      exact (ConcreteCategory.congr_hom (φ.hom.hom.naturality (homOfLE hle).op) _).symm
    change (g (m + n) h _ ((e (basicLocus h)).symm _)).IsFraction _ _
    rw [he]
    exact h₂ m n hm f g' h hh hle _ k r hr hs

/-- **The sheaf of reduced algebras is the sheaf of the graded algebra `R` on `Proj S`**, up to an
isomorphism over the structure sheaf.  Here `R` consists of the quantum semi-invariants of all
degrees modulo the quantum moment ideal, an algebra over the graded algebra `S` of the fibre through
quantum Frobenius.  The sections of its sheaf over an open set are the functions that are locally
fractions `b / t`, with `b` in `R` and `t` in `S` of one degree. -/
theorem isReductionSheaf_iff_exists_iso_gradedSheaf [Fintype Q.I₀]
    {A : TopCat.Sheaf RingCat (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ)}
    {ι : (multiplicativeQuiverVariety Q d (fun v => (ξ v : ℂ) ^ ℓ) θ).ringCatSheaf ⟶ A}
    {Fr : FramedLocusRing ℂ Q d →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d}
    {hFr : ∀ z a, Fr z * a = a * Fr z} {hi : Function.Injective Fr}
    {hμ : IntertwinesMomentMaps hℓ hℓ1 hq hFr hi}
    {hS : ∀ m, ∀ z ∈ (FramedLocusRing.action Q d).semiInvariants
      (FramedLocusRing.fibreIdeal ℂ Q d fun v => (ξ v : ℂ) ^ ℓ) θ m,
      Fr z ∈ QuantumGlModuleAlgebra.semiInvariants
        (DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m} :
    IsReductionSheaf hμ hS A ι ↔ Fr = locusFrobenius Q d hℓ hℓ1 hq ∧
      ∃ φ : gradedSheaf (isGradedAlgebra_quantumPart
          (reductionCompatible_locusFrobenius hℓ hℓ1 hq ξ θ :
            ReductionCompatible hℓ hℓ1 hq ξ θ (FramedLocusRing.action Q d) _ _)) ≅ A,
        gradedUnit _ ≫ φ.hom = ι := by
  refine isReductionSheaf_iff_isCentralReductionSheaf.trans (and_congr_right fun h => ?_)
  subst h
  have H := reductionCompatible_locusFrobenius (d := d) hℓ hℓ1 hq ξ θ
  refine ⟨fun hA => exists_iso_of_isReductionSheaf H (isReductionSheaf_gradedSheaf H) hA, ?_⟩
  rintro ⟨φ, rfl⟩
  exact isCentralReductionSheaf_of_iso (isReductionSheaf_gradedSheaf H) φ

end Supplements

end
