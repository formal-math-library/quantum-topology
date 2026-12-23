import Canon.Lemmas.DerivedGeometry.AnimatedDG.FlatTranslation
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothDescent.AtlasVanishing

/-!
# Sheaves are detected on a faithfully flat covering of the points

If every point of a prestack `Y` maps along a faithfully flat map of algebras to the image of a
point of `X`, as for the atlas of a quotient stack, a sheaf on `Y` is acyclic at all dg points as
soon as its pullback to `X` is.

## Main results

* `DerivedGeometry.Prestack.forall_homologyVanishes_of_covered`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Detection on a faithfully flat covering of the points.** -/
theorem forall_homologyVanishes_of_covered (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X Y : Prestack k} (q : X ⟶ Y)
    (hq : ∀ z : Y.points _⦋0⦌, ∃ (c : X.points _⦋0⦌)
      (e : SSet.Edge z ((Hom.points q).app _ c)),
      animatedAlgebras.IsFaithfullyFlat (e.map Y.proj).edge)
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) {n : ℤ}
    (h : ∀ x a,
      ((valueTuple X ((underlyingPullback q).app _ F) x).obj a).toDGModule.HomologyVanishes n)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hR.symm
  obtain ⟨c, f, hf⟩ := hq ((dgPoints.point Y).app _ y)
  obtain ⟨x, j, hj⟩ := exists_dgPoint_model hT c
  let j' : SSet.Edge ((Hom.points q).app _ c)
      ((dgPoints.point Y).app _ ((dgPointsMap q).app _ x)) :=
    j.map (Hom.points q)
  have hj' : InfinityCat.IsInvertibleEdge j' := hj.map _
  obtain ⟨e, ⟨s⟩⟩ := (isEquivalence_dgPoints_fst hT Y).exists_edge_lift f j'
  obtain ⟨S, φ, he, he'⟩ := exists_algebraEdge_of_edge e hR.symm
  have hff := animatedAlgebras.IsFaithfullyFlat.comp (s.map Y.proj) hf
    (animatedAlgebras.isFaithfullyFlat_of_isInvertibleEdge _ (hj'.map Y.proj))
  rw [SSet.Edge.map_edge] at hff
  replace hff := Eq.mp (congrArg animatedAlgebras.IsFaithfullyFlat he') hff
  have hz : (M.baseChange φ.hom).toDGModule.HomologyVanishes n := by
    refine (forall_homologyVanishes_valueTuple_iff F φ he (e.src_eq.symm ▸ hM) n).1 ?_
    rw [e.tgt_eq, ← valueTuple_pullback q F x]
    exact h x
  rw [hM]
  exact fun _ => M.homologyVanishes_of_baseChange (fun _ : Unit => φ)
    (fun _ => isFlatMap_of_isFlat φ hff.1)
    (fun p => ⟨(), mem_range_comap_of_isFaithfullyFlat φ hff p⟩) fun _ => hz

end SatakeTheory.RankOne.DerivedGeometry.Prestack
