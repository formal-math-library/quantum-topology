/-
Quotient maps with the same fibres.
-/
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Quotient maps with the same fibres

* `Topology.IsQuotientMap.exists_homeomorph`: two quotient maps of one space that identify the same
  points have homeomorphic images.
-/

namespace Topology.IsQuotientMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Two quotient maps that identify the same points have homeomorphic images. -/
theorem exists_homeomorph {f : Z → X} {g : Z → Y} (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ s t, f s = f t ↔ g s = g t) : ∃ e : X ≃ₜ Y, ∀ s, e (f s) = g s := by
  let F : C(Z, X) := ⟨f, hf.continuous⟩
  let G : C(Z, Y) := ⟨g, hg.continuous⟩
  have hFG : Function.FactorsThrough G F := fun s t => (h s t).1
  have hGF : Function.FactorsThrough F G := fun s t => (h s t).2
  have hF : ∀ s, IsQuotientMap.lift (f := F) hf G hFG (f s) = g s :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := F) hf G hFG)
  have hG : ∀ s, IsQuotientMap.lift (f := G) hg F hGF (g s) = f s :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := G) hg F hGF)
  exact ⟨{ toFun := IsQuotientMap.lift (f := F) hf G hFG
           invFun := IsQuotientMap.lift (f := G) hg F hGF
           left_inv := hf.surjective.forall.2 fun s => by rw [hF, hG]
           right_inv := hg.surjective.forall.2 fun s => by rw [hG, hF]
           continuous_toFun := map_continuous _
           continuous_invFun := map_continuous _ }, hF⟩

end Topology.IsQuotientMap
