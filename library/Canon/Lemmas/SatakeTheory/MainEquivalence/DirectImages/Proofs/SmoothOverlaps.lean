import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RefinementCoproduct
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.SmoothValues

/-!
# Common refinements of smooth charts over a point

Two affines that are smooth over a prestack and lie under one point have a third one under it that
is smooth over both.

## Main result

* `SatakeTheory.MainEquivalence.exists_smooth_overlap`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat

namespace SatakeTheory.MainEquivalence

/-- Two smooth charts over a point have a common refinement over it. -/
theorem exists_smooth_overlap {k : Type u} [Field k] [CharZero k] {S : Prestack k}
    {y y' : (smoothPoints S : SSet.{u + 1}) _⦋0⦌} {s : S.points _⦋0⦌} (ε : Edge (smoothPoint y) s)
    (ε' : Edge (smoothPoint y') s) :
    ∃ (z : (smoothPoints S : SSet.{u + 1}) _⦋0⦌) (e : Edge y z) (e' : Edge y' z)
      (δ : Edge (smoothPoint z) s),
      Nonempty (Edge.CompStruct (e.map ((smoothPoints S).ι ≫ dgPoints.point S)) δ ε) ∧
        Nonempty (Edge.CompStruct (e'.map ((smoothPoints S).ι ≫ dgPoints.point S)) δ ε') := by
  have hT := isEquivalence_toAnimated k
  have hq := isEquivalence_dgPoints_fst hT S
  have := animatedAlgebras.quasicategory k
  have := (S.property : leftFibrations S.proj).innerFibration
  have : Quasicategory S.points := quasicategory_of_innerFibration S.proj
  have : Quasicategory (dgPoints S : SSet.{u + 1}) := hq.1
  have := isEquivalence_hoFunctor_map hq
  let P := (hoFunctor.map (dgPoints.point S)).toFunctor
  obtain ⟨w, j, hj⟩ := hq.exists_invertible_edge_to s
  obtain ⟨j', -, hj⟩ := (isInvertibleEdge_iff_isIso_class j).1 hj
  have hp {x : (smoothPoints S : SSet.{u + 1}) _⦋0⦌} (ε : Edge (smoothPoint x) s) :
      ∃ p : hoObj x.1 ⟶ hoObj w, P.map p = edgeClass ε ≫ j' := P.map_surjective _
  choose p hp using @hp
  obtain ⟨z, e, e', hz⟩ := exists_coproduct_smoothPoints hT y y'
  obtain ⟨t, h, h'⟩ := (hz w (p ε) (p ε')).exists
  obtain ⟨δ, hδ⟩ := TwoCells.exists_homMk_eq (E := S.points) (x := smoothPoint z) (y := s)
    (P.map t ≫ edgeClass j)
  have key {x : (smoothPoints S : SSet.{u + 1}) _⦋0⦌} {e : Edge x z} {ε : Edge (smoothPoint x) s}
      (h : edgeClass (e.map (smoothPoints S).ι) ≫ t = p ε) :
      Nonempty (Edge.CompStruct (e.map ((smoothPoints S).ι ≫ dgPoints.point S)) δ ε) := by
    refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ((congrArg (_ ≫ ·) hδ).trans ?_)
    have h₁ : P.map (edgeClass (e.map (smoothPoints S).ι)) ≫ P.map t = edgeClass ε ≫ j' :=
      (P.map_comp _ _).symm.trans ((congrArg P.map h).trans (hp ε))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ edgeClass j) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (edgeClass ε ≫ ·) hj).trans (Category.comp_id _))))
  exact ⟨z, e, e', δ, key h, key h'⟩

end SatakeTheory.MainEquivalence

end
