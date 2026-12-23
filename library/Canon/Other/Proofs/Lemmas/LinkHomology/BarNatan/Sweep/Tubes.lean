import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.TubeEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Twin

/-!
# Twin tubes

The handle at a point less the tube to a second is a twin of that at the corresponding points.

## Main results

* `LinkHomology.Twin.isTwinMap_handleMinusTube`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable {k : Type*} [CommRing k] {D : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}

namespace Twin

variable {D' : LinkDiagram} {hD' : (ofLinkDiagram D').IsPlanar} (τ : Twin D D')

/-- Twin tubes are twins. -/
theorem isTwinMap_handleMinusTube (p q : MarkedPoint D.toUnorientedDiagram) :
    IsTwinMap τ τ k (handleMinusTube k hD p q) (handleMinusTube k hD' (τ.point p) (τ.point q)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B C h
    exact handleMinusTube_of_ne p q fun e => (congrArg (restHeight τ.arc) e).le.not_gt h
  · intro B C h
    exact handleMinusTube_of_ne (τ.point p) (τ.point q) fun e =>
      (congrArg (restHeight τ.arc') e).le.not_gt h
  · intro B C hB _ hC
    exact handleMinusTube_of_ne p q fun e => hC (Eq.mp (congrArg τ.IsBalanced e) hB)
  refine ⟨1, fun B C _ _ => ?_⟩
  by_cases e : B = C
  swap
  · rw [handleMinusTube_of_ne p q e,
      handleMinusTube_of_ne _ _ fun h => e (τ.state.injective h)]
    simp
  subst e
  have hs : (τ.sign τ k B B : k) = 1 := by
    have h : ∀ x : ZMod 2, (x + x).val = 0 := by decide
    rw [sign, h, pow_zero]
  have hcyl : ∀ a b, τ.cylinder k B ≫ tubeEnd k hD' (τ.state B) (τ.point a) (τ.point b) =
      tubeEnd k hD B a b ≫ τ.cylinder k B := fun a b => by
    rw [cylinder]
    exact (tubeEnd_comp_pointSurface (R := fun x y => y = τ.point x)
      ⟨a, τ.point a, rfl, rfl, rfl⟩ ⟨b, τ.point b, rfl, rfl, rfl⟩).symm
  rw [handleMinusTube_self, handleMinusTube_self, hs, Units.val_one, Int.cast_one, mul_one,
    one_smul, Preadditive.comp_sub, Preadditive.sub_comp, hcyl, hcyl]

end Twin

end Canon.LinkHomology

end
