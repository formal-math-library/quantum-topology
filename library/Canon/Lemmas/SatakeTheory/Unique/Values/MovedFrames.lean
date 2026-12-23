import Canon.Lemmas.LanglandsTheory.CartanPosition.Torsor
import Canon.Lemmas.SatakeTheory.Existence.Framed.StartFrames

/-!
# Frames moved by points of the group

The points of the group on the disc of a chain act simply transitively on the frames of its first
bundle, and the action passes to parts that keep the first bundle.

## Main results

* `SatakeTheory.StartFrame.move`: the action.
* `SatakeTheory.StartFrame.bijective_move`: it is simply transitive.
* `SatakeTheory.StartFrame.push_move`: it is natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement LanglandsTheory
open FactorisationOperation ChainPoint
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}

namespace StartFrame

/-- The frame moved by a point of the group on the disc. -/
def move (s : StartFrame A)
    (g : testScheme (functionsFunctor.obj (A.discOn Set.univ)) ⟶ hopfGroup k H) : StartFrame A where
  isConnected := s.isConnected
  hom := lift s.hom g ≫ (A.torsor ((startNode s.isConnected.isHecke).around Set.univ)).act
  hom_proj := by
    rw [Category.assoc, SchemeTorsor.act, SchemeTorsor.act_proj, lift_fst_assoc, s.hom_proj]

/-- **The group acts simply transitively on the frames.** -/
theorem bijective_move (s : StartFrame A) : Function.Bijective s.move := by
  refine ⟨fun g g' h => ?_, fun t => ?_⟩
  · exact (existsUnique_lift_act _ s.hom (s.move g).hom
      (s.hom_proj.trans (s.move g).hom_proj.symm)).unique rfl (StartFrame.ext_iff.1 h).symm
  · obtain ⟨g, hg, -⟩ := existsUnique_lift_act _ s.hom t.hom (s.hom_proj.trans t.hom_proj.symm)
    exact ⟨g, StartFrame.ext hg⟩

/-- Moved frames of a chain go to moved frames of a part. -/
theorem push_move (s : StartFrame A)
    (g : testScheme (functionsFunctor.obj (A.discOn Set.univ)) ⟶ hopfGroup k H)
    (f : ChainPoint.Hom A B) (hf : KeepsStart f.operation) :
    (s.move g).push f hf =
      (s.push f hf).move (functionsTestHom X (pushDiscHom f (Set.subset_univ _)) ≫ g) := by
  refine (eq_push ?_).symm
  exact (lift_act_restricted _ g ⟨(s.push f hf).hom_proj, push_hom s f hf⟩).2

end StartFrame

end SatakeTheory

end
