import Canon.Other.Proofs.Lemmas.Manifold.ThickTorus
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialTorus

/-!
# Graph tori are incompressible and bound cusps
-/

open Set

namespace Canon

/-- Graph tori are incompressible. -/
theorem isIncompressibleTorus_graphTorus (g : C(Circle, ℝ)) :
    IsIncompressibleTorus (graphTorus g) where
  nonempty_homeomorph := ⟨graphTorusHomeomorph g⟩
  subset_interior := manifoldInterior_thickTorus ▸ subset_univ _
  isTwoSided := isTwoSided_graphTorus g
  isPi1Injective := isPi1Injective_graphTorus g

/-- Graph tori bound a cusp: the product above the graph. -/
theorem isCuspParallel_graphTorus (g : C(Circle, ℝ)) : IsCuspParallel (graphTorus g) := by
  let e : graphTorus g × Ici (0 : ℝ) ≃ₜ {p : Torus × ℝ | g p.1.1 ≤ p.2} :=
    { toFun := fun q => ⟨(q.1.1.1, g q.1.1.1.1 + q.2.1),
        show g q.1.1.1.1 ≤ g q.1.1.1.1 + q.2.1 from le_add_of_nonneg_right q.2.2⟩
      invFun := fun p => (⟨(p.1.1, g p.1.1.1), rfl⟩,
        ⟨p.1.2 - g p.1.1.1, show (0 : ℝ) ≤ p.1.2 - g p.1.1.1 from sub_nonneg.2 p.2⟩)
      left_inv := fun q => Prod.ext (Subtype.ext (Prod.ext rfl q.1.2.symm))
        (Subtype.ext (add_sub_cancel_left _ _))
      right_inv := fun p => Subtype.ext (Prod.ext rfl (add_sub_cancel _ _))
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      continuous_invFun := (Continuous.subtype_mk (by fun_prop) _).prodMk
        (Continuous.subtype_mk (by fun_prop) _) }
  refine ⟨Subtype.val ∘ e, ((isClosed_le (g.continuous.comp (continuous_fst.comp continuous_fst))
    continuous_snd).isClosedEmbedding_subtypeVal).comp e.isClosedEmbedding, fun x => ?_⟩
  exact Prod.ext rfl ((add_zero _).trans x.2.symm)

end Canon
