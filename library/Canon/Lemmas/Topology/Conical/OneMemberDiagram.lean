/-
Diagrams of one-member families as diagrams of singular manifolds.
-/
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.Topology.Conical.MemberEdge

/-!
# Diagrams of one-member families

A diagram of families with one member each, all of whose morphisms send their members somewhere,
is a diagram of singular manifolds.  In the coherent nerve the member of a chain of the diagram is
the chain of the members.

## Main definitions and results

* `Topology.SnglrFam.memberDiagram`
* `Topology.SnglrFam.member_markAt_ofNerve_comp`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory

noncomputable section

namespace Topology.SnglrFam

variable {K : Type*} [Category K] (H : K ⥤ SnglrFam) (hc : ∀ k, (H.obj k).card = 1)
  (hi : ∀ {k k' : K} (g : k ⟶ k') (i : Fin (H.obj k).card),
    ∃ j, HomSimplex.index (H.map g) i = some j)

/-- The diagram with the one member of each family chosen. -/
def markedDiagram : K ⥤ SnglrFamPt where
  obj k := ⟨H.obj k, ⟨0, (hc k).symm ▸ one_pos⟩⟩
  map {k k'} g := ⟨H.map g, (hi g _).choose_spec.trans (congrArg some (Fin.ext (by
    exact Nat.lt_one_iff.1
      (lt_of_lt_of_eq (hi g ⟨0, (hc k).symm ▸ one_pos⟩).choose.isLt (hc k')))))⟩
  map_id k := Subtype.ext (H.map_id k)
  map_comp g g' := Subtype.ext (H.map_comp g g')

/-- The diagram of the members. -/
def memberDiagram : K ⥤ SnglrInfty :=
  markedDiagram H hc hi ⋙ CoherentNerve.underlying SnglrFamPt.member

theorem homEquiv'_familyPt_eq {X Y : SnglrFamPt} (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv _).apply_symm_apply f

theorem markedDiagram_forget :
    markedDiagram H hc hi ⋙ CoherentNerve.underlying SnglrFamPt.forget = H := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun k k' g => heq_of_eq ?_
  refine (CoherentNerve.underlying_map _ _).trans ((homEquiv' _ _).symm_apply_eq.2 ?_)
  rw [homEquiv'_familyPt_eq]
  exact (homEquiv'_eq (X := H.obj k) (Y := H.obj k') (H.map g)).symm

theorem memberDiagram_map {k k' : K} (g : k ⟶ k') :
    (memberDiagram H hc hi).map g =
      HomSimplex.map (H.map g) _ _ ((markedDiagram H hc hi).map g).2 := by
  refine (CoherentNerve.underlying_map _ _).trans ((homEquiv' _ _).symm_apply_eq.2 ?_)
  rw [homEquiv'_familyPt_eq]
  exact (homEquiv'_snglrInfty_eq _).symm

/-- The member of a chain of one-member families is the chain of the members. -/
theorem member_markAt_ofNerve_comp {n : ℕ} (x : ComposableArrows K n)
    (hσ : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app (op ⦋n⦌) (x ⋙ H))) :
    snglrMarkedNerve.member.app (op ⦋n⦌) (markAt hσ 0) =
      (CoherentNerve.ofNerve SnglrInfty).app (op ⦋n⦌) (x ⋙ memberDiagram H hc hi) := by
  let S : snglrMarkedNerve.obj (op ⦋n⦌) :=
    (CoherentNerve.ofNerve SnglrFamPt).app (op ⦋n⦌) (x ⋙ markedDiagram H hc hi)
  have hS : snglrMarkedNerve.forget.app (op ⦋n⦌) S =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋n⦌) (x ⋙ H) := by
    refine (CoherentNerve.ofOrderFunctor_comp_enriched SnglrFamPt.forget _).trans ?_
    exact congrArg CoherentNerve.ofOrderFunctor
      (congrArg (fun t => CoherentNerve.down _ ⋙ x ⋙ t) (markedDiagram_forget H hc hi))
  obtain ⟨i, hS', -⟩ := existsUnique_markAt hσ S hS
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hS']
  exact CoherentNerve.ofOrderFunctor_comp_enriched SnglrFamPt.member _

end Topology.SnglrFam

end
