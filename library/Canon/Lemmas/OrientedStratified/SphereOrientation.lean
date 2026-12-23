/-
The standard orientation of the sphere.
-/
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels
import Canon.Lemmas.OrientedStratified.LocalDegreeSign

/-!
# The standard orientation of the sphere

All stratified manifolds on the sphere that are oriented as the boundary of the ball have the same
orientation.

* `OrientedStratified.Stratification.IsSphereOriented.orientation_eq`
-/

open Set SignedModel

namespace OrientedStratified.Stratification

variable {n : ℕ} {S T : Stratification fullSpace n (UnitSphere n)}

/-- The sphere has one orientation as the boundary of the ball. -/
theorem IsSphereOriented.orientation_eq (hS : S.IsSphereOriented) (hT : T.IsSphereOriented) :
    S.orientation = T.orientation := by
  refine MaximalAtlas.ext_of_isIsoAt fun x => ?_
  obtain ⟨c, hc, hx⟩ := S.orientation.exists_mem_source x
  obtain ⟨c', hc', hx'⟩ := T.orientation.exists_mem_source x
  have h1 := ((hT (x, ⟨0, trivial⟩)).of_comp_left (f := id) (hS _) continuousAt_id).hasLocalDegree
    (MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n (univ : Set ℝ)))
      S.orientation (fun _ => liftPartial_mem_degreeGroupoid univ) hc) ⟨⟨hx, trivial⟩, trivial⟩
    (MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn n (univ : Set ℝ)))
      T.orientation (fun _ => liftPartial_mem_degreeGroupoid univ) hc') ⟨⟨hx', trivial⟩, trivial⟩
  obtain ⟨U, g, hU, hxU, hg, hi, he⟩ := exists_injOn_change hx hx' (by simp [fullSpace])
  obtain ⟨τ, hτ⟩ := exists_hasLocalDegree hU hg hi hxU
  have h2 : HasLocalDegree τ (MaximalAtlas.readIn c c' (c x).1 id) (c x).2 := by
    refine hτ.congr (eventuallyEq_of_chart hx (by simp [fullSpace]) ?_)
    filter_upwards [he, eventually_fst_eq hx] with y hy hy'
    rw [← hy, MaximalAtlas.readIn, id, ← hy'.2]
    exact congrArg (fun z => ((c' z).2 : Fin n → ℝ)) (c.left_inv hy'.1).symm
  refine (MaximalAtlas.isIsoAt_iff_hasLocalDegree (f := id) hc hx hc' hx' isOpen_univ trivial
    continuousOn_id (injOn_id _)).2 ?_
  rwa [id, ← show τ = (c x).1 * (c' x).1 from (h2.prod 0).unique h1]

end OrientedStratified.Stratification
