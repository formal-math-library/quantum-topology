/-
Classes that lift to the plane over the torus.
-/
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.SurfaceClassPieces
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.TopManifold.SphereProductHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps to the torus that kill the loops

A map from a connected space to the torus that kills the loops lifts to the plane, so it sends the
second homology to zero.  This applies to the classes carried by a connected surface.

## Main results

* `AlgebraicTopology.integralH2Map_torus_eq_zero`: maps that kill the loops.
* `AlgebraicTopology.IsSurfaceClass.map_torus_eq_zero`: the case of surfaces.
-/

open Set Topology CategoryTheory SingularHomology SingularHomology.SphereProduct

noncomputable section

namespace AlgebraicTopology

/-- The plane covers the torus. -/
theorem isCoveringMap_expProd :
    IsCoveringMap (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) :=
  Circle.isCoveringMap_exp.prodMap Circle.isCoveringMap_exp

/-- **A map to the torus that kills the loops kills the second homology.** -/
theorem integralH2Map_torus_eq_zero {E : Type} [TopologicalSpace E] [PathConnectedSpace E]
    [LocallyPathConnectedSpace E] {f : C(E, Circle × Circle)} {e : E}
    (hf : ∀ γ, FundamentalGroup.map f e γ = 1) (z : integralH2 E) : integralH2Map f z = 0 := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_expProd.existsUnique_continuousMap_lifts_of_range_le
    (f := f) (a₀ := e) (e₀ := (Complex.arg (f e).1, Complex.arg (f e).2))
    (Prod.ext (Circle.exp_arg _) (Circle.exp_arg _))
    (by
      rintro _ ⟨γ, rfl⟩
      exact (hf γ).symm ▸ one_mem _)
  have : Subsingleton (integralH2 (ℝ × ℝ)) :=
    subsingleton_singularHomology_of_contractibleSpace _ two_ne_zero (ℝ × ℝ)
  rw [show f = (⟨_, isCoveringMap_expProd.continuous⟩ : C(ℝ × ℝ, Circle × Circle)).comp F from
    ContinuousMap.ext fun x => (congrFun hF x).symm, map_comp_apply,
    Subsingleton.elim (integralH2Map F z) 0, map_zero]

/-- **A class carried by a surface whose loops die in the torus maps to zero there.** -/
theorem IsSurfaceClass.map_torus_eq_zero {X : Type} [TopologicalSpace X] {S : Set X}
    {α : integralH2 X} (hα : IsSurfaceClass S α) {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (p : C(X, Circle × Circle))
    (hp : ∀ (x : S) (q : FundamentalGroup S x), FundamentalGroup.map
      (p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))) x q = 1) :
    integralH2Map p α = 0 := by
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨γ, -, hγ⟩ := hα.exists_sum_of_partition (κ := Unit) (fun _ => univ)
    (fun _ => isOpen_univ) (fun i j h => absurd (Subsingleton.elim i j) h) (iUnion_const _)
  let incl : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hαγ : α = integralH2Map (incl.comp ⟨Subtype.val, continuous_subtype_val⟩) (γ ()) :=
    hγ.trans (Fintype.sum_unique _)
  rw [hαγ, map_comp_apply, ← map_comp_apply, integralH2Map_torus_eq_zero (hp x₀)]

end AlgebraicTopology

end
