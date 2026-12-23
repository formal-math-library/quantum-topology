/-
An isolated vertex in the plane as a coloured graph.
-/
import Canon.Lemmas.Links3.StringNet.Dot
import Canon.Lemmas.Links3.StringNet.SpiderGraph

/-!
# An isolated vertex in the plane

Each point of an open part of the plane is a coloured graph, with any endomorphism of the unit as
its colour.
-/

open CategoryTheory MonoidalCategory Set BordismPresentation.StringNet

namespace Published3.Dot

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- An isolated vertex in an open part of the plane. -/
theorem exists_graph {U : Set ℂ} (hU : IsOpen U) {V : BoundaryValue ℂ C} (hV : V.points = ∅)
    (c : 𝟙_ C ⟶ 𝟙_ C) {p : ℂ} (hp : p ∈ U) :
    ∃ G : NetGraph Spider.planeAtlas U V, G.toGraphData = data p c := by
  refine ⟨⟨data p c, fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun e => e.elim0,
    fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun e => e.elim0,
    fun b hb => by simp [hV] at hb, fun e => e.elim0, fun _ => List.nodup_nil,
    fun _ a => a.1.elim0, fun v => ?_⟩, rfl⟩
  obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨r, hr, hm⟩ := exists_mapsTo hU hp
  exact ⟨_, Spider.isNetDisc_affine hr _ (by simpa [hV] using hm),
    isStar_data c (add_sub_cancel _ _).symm⟩

end Published3.Dot
