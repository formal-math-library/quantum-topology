/-
The tangent classifier sends a singular manifold to its entrance infinity-category.
-/
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictedYoneda
import Canon.Lemmas.InfinityCat.Transport.UliftOverSlice
import Canon.Lemmas.InfinityCat.Transport.UliftPresentable
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace
import Canon.Lemmas.Topology.Conical.LiftBsc
import Canon.Topology.Stratified.Entrance

/-!
# The tangent classifier

The tangent classifier is a Yoneda embedding of the singular manifolds followed by restriction of
presheaves to the basics.  On presheaves as right fibrations it sends `X` to `Entr(X) ⟶ Bsc`.

## Main results

* `Entrance.toBsc`: the projection of the entrance `∞`-category to the basics.
* `Entrance.isClassifiedBySpaces_toBsc`: the tangent classifier of `X` classifies it.
* `Entrance.isClassifiedBySpaces_ulift_toBsc`: the same for presheaves one universe up.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial SSet Topology
  InfinityCat InfinityFoundations

noncomputable section

namespace Entrance

variable (X : SnglrInfty)

/-- The projection `Entr(X) ⟶ Bsc`. -/
def toBsc : (Entrance X : SSet.{1}) ⟶ bscNerve :=
  liftBsc ((Entrance X).ι ≫ altSliceOver.forget _) fun s => by simpa using s.2 (𝟙 _)

/-- `Entr(X)` is the pullback to the basics of the slice over `X`. -/
theorem exists_isPullback_toBsc :
    ∃ s, IsPullback s (toBsc X)
      (altSliceOver.forget (SSet.yonedaEquiv.symm (snglrNerve.vertex X) : Δ[0] ⟶ _))
      bscNerveι := by
  rw [SSet.yonedaEquiv_symm_zero]
  refine ⟨(Entrance X).ι, IsPullback.of_forall_isPullback_app fun n =>
    (Types.isPullback_iff _ _ _ _).2
      ⟨rfl, fun x y h => Subtype.ext h.1, fun s b h => ⟨⟨s, fun v => ?_⟩, rfl, ?_⟩⟩⟩
  · change (snglrNerve.space ((altSliceOver.forget _).app _ _)).IsBasic
    rw [NatTrans.naturality_apply, h, ← NatTrans.naturality_apply]
    exact ((bscNerve.map v.op b).obj ⟨⟨0⟩⟩).2
  · exact bscNerveι_injective n h

/-- **The tangent classifier sends `X` to `Entr(X) ⟶ Bsc`.** -/
theorem isClassifiedBySpaces_toBsc {y : snglrNerve ⟶ presheaves.{0} snglrNerve}
    (hy : IsYonedaEmbedding y) :
    IsClassifiedBySpaces (opFunctor.map (toBsc X)) (homOfVertex
      ((y ≫ (pre (opFunctor.map bscNerveι)).app kanComplexNerve.{0}).app _
        (snglrNerve.vertex X))) :=
  (exists_isPullback_toBsc X).elim fun _ h => hy.isClassifiedBySpaces_restriction h

/-- **The tangent classifier sends `X` to `Entr(X) ⟶ Bsc`**, for presheaves of spaces of the next
universe. -/
theorem isClassifiedBySpaces_ulift_toBsc
    {y : SSet.uliftFunctor.{2}.obj snglrNerve ⟶
      presheaves.{1} (SSet.uliftFunctor.{2}.obj snglrNerve)} (hy : IsYonedaEmbedding y) :
    IsClassifiedBySpaces (opFunctor.map (SSet.uliftFunctor.{2}.map (toBsc X))) (homOfVertex
      ((y ≫ (pre (opFunctor.map (SSet.uliftFunctor.{2}.map bscNerveι))).app
        kanComplexNerve.{1}).app _ (ULift.up (snglrNerve.vertex X)))) := by
  have : Quasicategory (SSet.uliftFunctor.{2}.obj snglrNerve) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have := altSliceOver.isIso_ofUlift.{2} (snglrNerve.vertex X)
  obtain ⟨s, hs⟩ := exists_isPullback_toBsc X
  refine hy.isClassifiedBySpaces_restriction (((hs.map SSet.uliftFunctor.{2}).of_iso (Iso.refl _)
    (asIso (altSliceOver.ofUlift.{2} (snglrNerve.vertex X))) (Iso.refl _) (Iso.refl _)
    (fst' := SSet.uliftFunctor.{2}.map s ≫ altSliceOver.ofUlift.{2} _) ?_ ?_ ?_ ?_))
  · simp
  · simp
  · simp [altSliceOver.ofUlift_forget]
  · simp

end Entrance
