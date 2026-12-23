import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ProductDetection
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.GeneratingProducts

/-!
# The coefficient at a compact sheaf over a perfect stack

Let `Y` be a perfect Artin stack, `W` a prestack and `K` a compact sheaf on `W`.  A right adjoint of
the exterior products of `K` with sheaves on `Y` preserves coproducts and satisfies the projection
formula: couniversal arrows out of exterior products stay couniversal after tensoring with sheaves
on `Y`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.CoarseFunctor.exists_pushforward_prodFst`: pushforward to `W`.
* `SatakeTheory.CoarseFunctor.bijective_tensorArrow_of_isPerfectArtinStack`: the projection formula.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y W : Prestack k}

/-- **Pushforward along the projection** of the product with a perfect Artin stack preserves
coproducts. -/
theorem exists_pushforward_prodFst (hY : IsPerfectArtinStack Y) (W : Prestack k) :
    ∃ S : ColoursQCoh hm (prod W Y) ⥤ ColoursQCoh hm W,
      Nonempty (pullbackColourMap hm (prod.fst W Y) ⊣ S) ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) S := by
  obtain ⟨G, adj, hG⟩ := exists_cocontinuous_pushforward_prodSnd hm hY W
  obtain ⟨R, ⟨adjR⟩, -⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hm W)
    (D := qcohMonoidal hm (prod Y W)) (isSymMonFunctor_pullback hm (prod.snd Y W)) adj
  have hR := fun J : Type u => preservesCoproducts_colourRightAdjoint (C := qcohMonoidal hm W)
    (D := qcohMonoidal hm (prod Y W)) (isSymMonFunctor_pullback hm (prod.snd Y W))
    (isCocomplete_qcoh _) adj hG adjR J
  let e := prodSwap W Y
  let E := pullbackColourMap hm e.hom
  have : E.IsEquivalence := by
    have := animatedAlgebras.quasicategory k
    have := quasicategory_of_leftFibrations (prod W Y).property
    have : IsIso (Hom.points e.hom) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
    exact isEquivalence_pullbackColourMap hm e.hom (isEquivalence_of_isIso _)
  have he : e.hom ≫ prod.snd Y W = prod.fst W Y := prod.lift_snd _ _
  exact ⟨E.inv ⋙ R, ⟨he ▸ (Adjunction.comp adjR E.asEquivalence.toAdjunction).ofNatIsoLeft
    (pullbackColourMapComp hm e.hom (prod.snd Y W))⟩, fun J => comp_preservesColimitsOfShape _ _⟩

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

variable (hm) in
/-- The monoidal homotopy category of sheaves on a perfect Artin stack is locally small. -/
theorem locallySmallColours (hY : IsPerfectArtinStack Y) : LocallySmall.{u} (ColoursQCoh hm Y) := by
  have := quasicategory_underlyingSSet_qcohMonoidal hm Y
  have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y))) :=
    locallySmall_hoFunctor hY.2.1.2.2.1
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  exact locallySmall_of_faithful (hoToColours hm Y).inv

variable (hm) in
/-- A perfect Artin stack has a small family of sheaves with duals whose shifts detect zero. -/
theorem exists_dualisable_generators (hY : IsPerfectArtinStack Y) :
    ∃ (L : Type u) (x : L → ColoursQCoh hm Y),
      (∀ l (n : ℤ), ∃ P, Nonempty (ExactPairing ((x l)⟦n⟧) P)) ∧
        ∀ Z, (∀ l (n : ℤ) (f : (x l)⟦n⟧ ⟶ Z), f = 0) → IsZero Z := by
  obtain ⟨L, x, -, -, hx, hdet⟩ := exists_dualisable_family hY
  let x' : L → ColoursQCoh hm Y := x
  refine ⟨L, x', fun l n => ?_, fun Z hZ => hdet Z fun l => ⟨fun a b => ?_⟩⟩
  · obtain ⟨d, ⟨_⟩⟩ := hx l
    exact exists_exactPairing_shift (C := ColoursQCoh hm Y) (W' := d) n
  · let e : (x' l)⟦(0 : ℤ)⟧ ≅ x' l := (shiftFunctorZero _ ℤ).app _
    exact (cancel_epi e.hom).1 ((hZ l 0 (e.hom ≫ a)).trans (hZ l 0 (e.hom ≫ b)).symm)

variable (hY : IsPerfectArtinStack Y) {K : ColoursQCoh hm W}
  (hK : factorsFiniteSums.{u} (ColoursQCoh hm W) K)

include hY hK

/-- **Exterior products of a compact sheaf with dualisable ones** are compact. -/
theorem factorsFiniteSums_exterior (P P' : ColoursQCoh hm Y) [ExactPairing P P'] :
    factorsFiniteSums.{u} (ColoursQCoh hm (prod W Y)) ((pullbackColourMap hm (prod.snd W Y)).obj P ⊗
      (pullbackColourMap hm (prod.fst W Y)).obj K) := by
  obtain ⟨S, ⟨adj⟩, hS⟩ := exists_pushforward_prodFst (hm := hm) hY W
  have : S.Additive := adj.right_adjoint_additive
  let F := pullbackColourMap hm (prod.snd W Y)
  let _ := Functor.Monoidal.mapExactPairing F P P'
  let _ := BraidedCategory.exactPairing_swap (F.obj P) (F.obj P')
  exact factorsFiniteSums_obj (tensorLeftAdjunction (F.obj P') (F.obj P))
    (factorsFiniteSums_obj adj hK)

/-- **The projection formula**: couniversal arrows out of exterior products with the compact sheaf
stay couniversal after tensoring with sheaves on the perfect stack. -/
theorem bijective_tensorArrow_of_isPerfectArtinStack {V : ColoursQCoh hm Y}
    {A : ColoursQCoh hm (prod W Y)}
    {θ : (pullbackColourMap hm (prod.snd W Y)).obj V ⊗
      (pullbackColourMap hm (prod.fst W Y)).obj K ⟶ A}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ V =>
      (pullbackColourMap hm (prod.snd W Y)).map φ ▷ _ ≫ θ) (N Z : ColoursQCoh hm Y) :
    Function.Bijective fun φ : Z ⟶ N ⊗ V =>
      (pullbackColourMap hm (prod.snd W Y)).map φ ▷ _ ≫ tensorArrow _ N θ := by
  have := locallySmallColours hm hY
  obtain ⟨L, x, hx, hdet⟩ := exists_dualisable_generators hm hY
  have h : ∀ l, ∃ P, Nonempty (ExactPairing (x l) P) := fun l => by
    obtain ⟨P, ⟨_⟩⟩ := hx l 0
    exact ⟨P, ⟨exactPairingCongrLeft ((shiftFunctorZero _ ℤ).app (x l)).symm⟩⟩
  refine bijective_tensorArrow.{u} x hx (fun l => ?_) (fun l => ?_) hdet hθ N Z
  · obtain ⟨P, ⟨_⟩⟩ := h l
    exact factorsFiniteSums_of_exactPairing hY _ P
  · obtain ⟨P, ⟨_⟩⟩ := h l
    exact factorsFiniteSums_exterior hY hK _ P

end SatakeTheory.CoarseFunctor
