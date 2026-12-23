import Canon.Lemmas.Supergeometry.DomainPoints
import Canon.Supergeometry.EuclideanLine

/-!
# The points of the super Euclidean line

## Main results

* `SuperCommAlgebra.LinePoint.exists_bijective_map`: the points of the line over the functions on a
  supermanifold are the morphisms from it to the supermanifold `ℝ^{1|1}`.
-/

open TopologicalSpace Supermanifold

noncomputable section

namespace SuperCommAlgebra.LinePoint

/-- **The points of the super Euclidean line** over the functions on a supermanifold `T` are the
morphisms from `T` to the supermanifold `ℝ^{1|1}`: each of them is the pullback, along exactly one
such morphism, of the point that consists of the even and the odd coordinate of `ℝ^{1|1}`. -/
theorem exists_bijective_map :
    ∃ c : LinePoint ((superDomain 1 1 ⊤).functions ⊤),
      c.time = evenCoordinate 0 ∧ c.odd = oddCoordinate 0 ∧ ∀ T : Supermanifold.{0},
        Function.Bijective fun f : Supermanifold.Hom T (superDomain 1 1 ⊤) => c.map f.onGlobal := by
  refine ⟨⟨evenCoordinate 0, oddCoordinate 0, parity_evenCoordinate 0, parity_oddCoordinate 0⟩,
    rfl, rfl, fun T => ?_⟩
  refine (Function.bijective_iff_existsUnique _).2 fun m => ?_
  refine (existsUnique_congr fun f => ?_).1 (Supermanifold.existsUnique_hom (W := ⊤) T
    (fun _ : Fin 1 => m.time) (fun _ : Fin 1 => m.odd) (fun _ => m.parity_time)
    (fun _ => m.parity_odd) fun x => ⟨WithLp.toLp 2 fun _ => T.evalAt x m.time, trivial,
      fun _ => rfl⟩)
  simp only [Fin.forall_fin_one, LinePoint.ext_iff]
  rfl

end SuperCommAlgebra.LinePoint

end
