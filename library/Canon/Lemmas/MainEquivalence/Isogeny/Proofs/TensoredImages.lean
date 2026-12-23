import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingInputs
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.CoherentPushforward
import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorSections
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Tensor products with direct images

Direct images along a map of perfect Artin stacks satisfy the projection formula, naturally on
homotopy categories.  So the maps from a pulled back sheaf to the tensor products with a class from
the target depend on direct images alone.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_comp_tensorClass_iso`: the projection formula.
* `SatakeTheory.MainEquivalence.nonempty_comp_tensorClass_comp_coyoneda_iso`: maps from a sheaf.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  Opposite _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} (hZ : IsPerfectArtinStack Z)
  (hY : IsPerfectArtinStack Y) {f : Z ⟶ Y}
  {R : StableHomotopy (isStableCategory_qcoh Z) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
  (adj : hoPull f ⊣ R) (a : SheafClasses Y)

include hZ hY adj

/-- **The projection formula** for tensor products with classes of sheaves on perfect stacks. -/
theorem nonempty_comp_tensorClass_iso :
    Nonempty (R ⋙ Tori.tensorClass a ≅ Tori.tensorClass (pullbackClass f a) ⋙ R) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨V, rfl⟩ := Quotient.exists_rep a
  obtain ⟨G, a', hpf, -⟩ := exists_pushforward_perfect hm f hZ hY
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hm Y) (D := qcohMonoidal hm Z)
    (isSymMonFunctor_pullback hm f) a'
  let F := pullbackColourMap hm f
  let R' := CategoryTheory.Functor.rightAdjoint F
  let adj' : F ⊣ R' := CategoryTheory.Adjunction.ofIsLeftAdjoint F
  obtain ⟨e⟩ := nonempty_pushforward_iso adj' adj
  have h (N V) : IsIso (adj'.projectionMapRight N V) :=
    isIso_projectionMapRight (C := qcohMonoidal hm Y) (D := qcohMonoidal hm Z)
      (isSymMonFunctor_pullback hm f) a' hpf adj' N V
  let i : R' ⋙ tensorRight V ≅ tensorRight (F.obj V) ⋙ R' :=
    NatIso.ofComponents (fun N => asIso (adj'.projectionMapRight N V)) fun g => by
      simpa using tensorHom_comp_projectionMapRight adj' g (𝟙 V)
  obtain ⟨jY⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso V
  obtain ⟨jZ⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso (F.obj V)
  rw [show toSkeleton (F.obj V) = pullbackClass f (toSkeleton V) from
    Tori.toSkeleton_colourPullback f V] at jZ
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  exact ⟨Functor.fullyFaithfulCancelRight (toSheafColours Y) (Functor.isoWhiskerLeft R jY.symm ≪≫
    Functor.isoWhiskerRight e (tensorRight V) ≪≫ Functor.isoWhiskerLeft (toColours hm Z) i ≪≫
    Functor.isoWhiskerRight jZ R' ≪≫
    Functor.isoWhiskerLeft (Tori.tensorClass (pullbackClass f (toSkeleton V))) e.symm)⟩

/-- **Maps to direct images**, tensored with a class. -/
theorem nonempty_comp_tensorClass_comp_coyoneda_iso
    {U : StableHomotopy (isStableCategory_qcoh Y)} {V : StableHomotopy (isStableCategory_qcoh Z)}
    (e : (hoPull f).obj U ≅ V) : Nonempty (R ⋙ Tori.tensorClass a ⋙ coyoneda.obj (op U) ≅
      Tori.tensorClass (pullbackClass f a) ⋙ coyoneda.obj (op V)) := by
  obtain ⟨i⟩ := nonempty_comp_tensorClass_iso hZ hY adj a
  exact ⟨Functor.isoWhiskerRight i (coyoneda.obj (op U)) ≪≫
    Functor.isoWhiskerLeft (Tori.tensorClass (pullbackClass f a))
      ((adj.compCoyonedaIso.app (op U)).symm ≪≫ coyoneda.mapIso e.symm.op)⟩

end SatakeTheory.MainEquivalence
