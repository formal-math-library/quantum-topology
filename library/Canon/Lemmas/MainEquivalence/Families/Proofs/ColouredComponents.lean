import Canon.Lemmas.MainEquivalence.DegreeParts.TrivialActions
import Canon.Lemmas.MainEquivalence.Families.DeckFunctors
import Canon.Lemmas.MainEquivalence.Families.Proofs.LocalReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.MappedActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedReadings

/-!
# Components that are colours

A group acts on an object over an operator of Hecke actions.  If all colours of the operator are
read and nothing else, then the component of the object is the reading of its colours at the local
points.  So elements that act trivially on this reading act trivially on the component.

## Main result

* `SatakeTheory.MainEquivalence.exists_map_component_move_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor AlgebraicGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory
open CategoryTheory.Functor (BaseChange)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Y : Prestack k} {G : Type} [Group G] {S S' : Type (u + 1)} [Category.{0} S] [Category.{0} S']
  {F : S ⥤ HeckeActionOperad.{u + 1}} {h : Deck.Action G F} {s : G → (Y ⟶ Y)}
  {a : nerve (Operation (Deck.functor h ⋙ toFinPtd)) ⊗ (Prestack.dgPoints Y : SSet.{u + 1}) ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hω : a ≫ globalOperations χ hχ =
    fst _ _ ≫ nerveMap (Operation.along (Deck.functor h) toFinPtd))
  (hβ : a ≫ pullback.snd _ _ = snd _ _ ≫ Prestack.dgPoints.algebra Y)
  (ha : ∀ σ, nerveMap (Deck.translateOperation h toFinPtd σ) ▷ _ ≫ a =
    _ ◁ Prestack.dgPointsMap (s σ) ≫ a)
  (hπ : ∀ σ e, toFinPtd.map ((h.act σ).app e) = 𝟙 _) (T : S' ⥤ S) {Φ' : S' ⥤ FinPtd.{u + 1}}
  (ι : PositionEmbedding Φ' ((T ⋙ F) ⋙ toFinPtd) (𝟭 FinPtd.{u + 1}))
  {a' : nerve (Operation ((Deck.functor h ⋙ algebraPart) ⋙ FactorisationOperad.toFinPtd)) ⊗
    (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hω' : a' ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X = fst _ _ ≫
    nerveMap (Operation.along (Deck.functor h ⋙ algebraPart) FactorisationOperad.toFinPtd)}
  (hk : IsKeptPoints (κ := algebraEmbedding.{u + 1}) (α := keptColourDgPoints χ hχ) (a := a) hω')
  (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hα' : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {e : S'} (he : Set.range (ι.toFun e) = Set.range (algebraEmbedding.toFun (F.obj (T.obj e))))
  (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ))
  (A : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ)) fun σ =>
    ((h.along T).act σ).app e) {V : Type*} [Category* V]
  (E : ((SSet.truncation 2).obj (valueTensor Y).total).HomotopyCategory ⥤ V)

include he in
/-- **Elements that act trivially on the colours** at the local points act trivially on the
component. -/
theorem exists_map_component_move_eq {σ : G} (h' : ∃ r, (readLocal hβ hk hα' ⋙ E).map
      ((Deck.ActedOver.lift (h := h.comp algebraPart) (e := T.obj e)
        (A.map (keepsLifts_automorphicColours hα hα'))).move σ).hom = eqToHom r) :
    ∃ r, E.map (((Deck.PointAction.ofPoints hω hβ ha hπ T ι).component
      (j := (globalAutomorphicFamily χ hχ).ι) rfl hα hs A).move σ).hom = eqToHom r := by
  let Q := indexFunctor (globalAutomorphicFamily.proj χ hχ)
  let M := Deck.ActedOver.lift (h := h.along T) A
  let V := Prod.sectL (Deck.{u + 1} G) e
  let b (τ : Deck.{u + 1} G) : BaseChange (V ⋙ Deck.functor (h.along T)) Q := ⟨τ, A.obj, A.obj_eq⟩
  let m : b ⟨1⟩ ⟶ b ((Deck.translate σ).obj ⟨1⟩) :=
    ⟨((Deck.start.{u + 1} (G := G) e).move σ).hom.1, (A.move σ).hom, (M.move σ).hom.isHomLift⟩
  let R := (Deck.PointAction.ofPoints hω hβ ha hπ T ι).read (j := (globalAutomorphicFamily χ hχ).ι)
    rfl hα
  have h₁ : (restrictBase (globalAutomorphicFamily.keepColours_proj χ hχ) _ ⋙
      moveBase (κ := Deck.functor h ⋙ algebraPart) (indexFunctor (automorphicFamily.proj k H X))
        (V ⋙ (𝟭 _).prod T) rfl).map m = ((Deck.ActedOver.lift (h := h.comp algebraPart)
          (e := T.obj e) (A.map (keepsLifts_automorphicColours hα hα'))).move σ).hom :=
    BaseChange.Hom.ext (Prod.ext (Subsingleton.elim _ _) (T.map_id e)) rfl
  have h₂ : ∃ r, ((moveBase (κ' := V ⋙ Deck.functor (h.along T)) Q V rfl ⋙ R) ⋙ E).map m =
      eqToHom r := by
    rw [moveBase_read_eq_restrictBase hω hβ ha hπ T ι hk hα hα' he]
    rw [← h₁] at h'
    exact h'
  exact M.exists_map_move_eq (t := R) (F := R ⋙ E) _ rfl h₂

end SatakeTheory.MainEquivalence

end
