import Canon.Other.Proofs.Lemmas.CharacterVariety.UnknotPeriphery
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Disc
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.TubeChange
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.SmoothTubeExamples
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Group

/-!
# Tubes about unknots are unknotted

Being unknotted passes along homeomorphisms of exteriors that are `x ↦ x ^ ε` on the boundary
tori, so every smooth, orientation-preserving, Seifert-framed tube about an unknot is unknotted.

## Main results

* `Canon.CableSurface.IsUnknottedTube.map`
* `Canon.CableSurface.isUnknottedTube_of_isUnknot`
-/

noncomputable section

open Set Topology
open scoped ComplexConjugate

namespace Canon.CableSurface

/-- Being unknotted passes along a homeomorphism of exteriors that is `x ↦ x ^ ε`, `ε = ±1`, on the
boundary tori. -/
theorem IsUnknottedTube.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {τ : SolidTorus → X} {τ' : SolidTorus → Y} {hτ : IsTube τ} {hτ' : IsTube τ'}
    (hU : IsUnknottedTube hτ) (e : knotExterior τ ≃ₜ knotExterior τ') {ε : ℤ} (hε : ε * ε = 1)
    (he : ∀ x, e (hτ.isTubeFamily.boundaryTorus () x) =
      hτ'.isTubeFamily.boundaryTorus () (x ^ ε)) : IsUnknottedTube hτ' := by
  obtain ⟨Φ, hΦ⟩ := hU
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl
  · refine ⟨Φ.trans e, fun z => ?_⟩
    rw [Homeomorph.trans_apply, hΦ, he, zpow_one]
  · let σ : SolidTorus ≃ₜ SolidTorus :=
      { toFun := fun y => (y.1⁻¹, ⟨conj (y.2 : ℂ), by simp [mem_closedBall_zero_iff.1 y.2.2]⟩)
        invFun := fun y => (y.1⁻¹, ⟨conj (y.2 : ℂ), by simp [mem_closedBall_zero_iff.1 y.2.2]⟩)
        left_inv := fun y => Prod.ext (inv_inv _) (Subtype.ext (Complex.conj_conj _))
        right_inv := fun y => Prod.ext (inv_inv _) (Subtype.ext (Complex.conj_conj _))
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    refine ⟨σ.trans (Φ.trans e), fun z => ?_⟩
    have hσ : σ (SolidTorus.boundaryMap (z.2, z.1)) = SolidTorus.boundaryMap (z.2⁻¹, z.1⁻¹) :=
      Prod.ext rfl (Subtype.ext (Circle.coe_inv_eq_conj _).symm)
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hσ, hΦ (z.1⁻¹, z.2⁻¹), he, zpow_neg_one]
    simp

/-- A smooth, orientation-preserving, Seifert-framed tube about an unknot is unknotted. -/
theorem isUnknottedTube_of_isUnknot {L : Link} (hL : L.IsUnknot) {τ : SolidTorus → SphereThree}
    (hτ : IsTube τ) (ho : IsOrientationPreservingTube τ) (hS : IsSeifertFramed τ)
    (hs : IsSmoothTube τ) (hK : tubeCore τ = L.sphereImage) : IsUnknottedTube hτ := by
  obtain ⟨e, ε, hε, he⟩ := exists_exteriorHomeomorph_of_isIsotopicUnoriented
    (Link.IsIsotopicUnoriented.symm hL)
    isTube_standardTube hτ UnknotPeriphery.isOrientationPreservingTube_standardTube ho
    UnknotPeriphery.isSeifertFramed_standardTube hS isSmoothTube_standardTube hs
    (tubeCore_standardTube.trans Knot.sphereImage_unknot.symm) hK
  exact isUnknottedTube_standardTube.map e hε he

end Canon.CableSurface

end
