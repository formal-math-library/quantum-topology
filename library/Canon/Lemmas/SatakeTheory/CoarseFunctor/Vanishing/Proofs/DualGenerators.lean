import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.Cocontinuous
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CurveDuality

/-!
# Crystals induced from inverse dualising sheaves

Let `q : Y ⟶ T` be a perfect cover and let `Q` be an inverse dualising sheaf on `Y` that has a dual.
The sheaves on `T` that are induced from tensor products of `Q` with sheaves with duals are compact,
and they detect zero.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.IsInverseDualising.isZero_of_tensor`: tensor products.
* `SatakeTheory.CoarseFunctor.Vanishing.IsInverseDualising.exists_generators`: the sheaves on `T`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open Limits (IsZero)
open Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y T : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap hasCoproductsColours preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- A tensor product with an object is zero if the tensor product with its dual is. -/
theorem isZero_tensor_of_exactPairing {C : Type*} [Category* C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] (Q E : C) [ExactPairing Q E]
    {G : C} (h : IsZero (G ⊗ E)) : IsZero (G ⊗ Q) := by
  have h' : IsZero (G ⊗ (Q ⊗ E) ⊗ Q) := ((tensorRight (Q ⊗ Q)).map_isZero h).of_iso
    (whiskerLeftIso G (whiskerRightIso (β_ Q E) Q ≪≫ α_ E Q Q) ≪≫ (α_ G E (Q ⊗ Q)).symm)
  have e : G ◁ (λ_ Q).inv ≫ G ◁ (η_ Q E ▷ Q) ≫ G ◁ ((α_ Q E Q).hom ≫ Q ◁ ε_ Q E ≫ (ρ_ Q).hom) =
      𝟙 (G ⊗ Q) := by
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, ExactPairing.evaluation_coevaluation_assoc]
    simp
  rw [IsZero.iff_id_eq_zero, ← e, whiskerLeft_comp, ← Category.assoc,
    h'.eq_of_tgt (_ ≫ G ◁ (η_ Q E ▷ Q)) 0, Limits.zero_comp]

variable (hm) in
/-- A perfect Artin stack has a small family of sheaves with duals that detects zero. -/
theorem exists_dualisable_detecting (hY : IsPerfectArtinStack Y) :
    ∃ (L : Type u) (x x' : L → ColoursQCoh hm Y), (∀ l, Nonempty (ExactPairing (x l) (x' l))) ∧
      ∀ W, (∀ l, Subsingleton (x l ⟶ W)) → IsZero W := by
  obtain ⟨L, x, -, -, hx, hdet⟩ := exists_dualisable_family hY
  choose x' hx' using hx
  exact ⟨L, x, x', hx', hdet⟩

/-- A sheaf is zero if its tensor product with the dual of an inverse dualising sheaf is. -/
theorem IsInverseDualising.isZero_of_tensor {Q E : ColoursQCoh hm Y} [ExactPairing Q E]
    (hQ : IsInverseDualising Q) (hY : IsPerfectArtinStack Y) {G : ColoursQCoh hm Y}
    (h : IsZero (G ⊗ E)) : IsZero G := by
  obtain ⟨L, x, x', hx, hdet⟩ := exists_dualisable_detecting hm hY
  refine hdet G fun l => ?_
  obtain ⟨_⟩ := hx l
  let s := pullbackColourMap hm (prod.snd (point k) Y)
  let p := pullbackColourMap hm (prod.fst (point k) Y)
  obtain ⟨S, ⟨a⟩, -⟩ := exists_pushforward_prodFst (hm := hm) hY (point k)
  let M := s.obj (G ⊗ x' l)
  obtain ⟨ζ, hζ⟩ := hQ (point k) (θ := a.counit.app M) fun B => (a.homEquiv B M).symm.bijective
  have h₀ : IsZero ((G ⊗ x' l) ⊗ Q) :=
    ((tensorRight (x' l)).map_isZero (isZero_tensor_of_exactPairing Q E h)).of_iso
      (α_ G (x' l) Q ≪≫ whiskerLeftIso G (β_ (x' l) Q) ≪≫ (α_ G Q (x' l)).symm)
  have h₁ : IsZero (M ⊗ s.obj Q) :=
    (s.map_isZero h₀).of_iso (Functor.Monoidal.μIso s (G ⊗ x' l) Q)
  have h₂ : IsZero (S.obj M) := (IsZero.iff_id_eq_zero _).2 ((hζ (S.obj M)).1 (h₁.eq_of_src _ _))
  have h₃ : Subsingleton (s.obj (𝟙_ _) ⟶ M) := by
    have := (a.homEquiv (𝟙_ _) M).subsingleton_congr.2 ⟨fun _ _ => h₂.eq_of_tgt _ _⟩
    exact ((Functor.Monoidal.εIso s).symm ≪≫ Functor.Monoidal.εIso p).homFromEquiv.subsingleton
  have : (pullbackColourMap hm (𝟙 Y)).IsEquivalence := isEquivalence_pullbackColourMap hm (𝟙 Y)
    (isEquivalence_points_of_isPointwiseEquivalence (isPointwiseEquivalence_of_isIso _))
  have : s.Faithful := Functor.Faithful.of_comp_iso
    (pullbackColourMapOfEq hm (prod.lift_snd (toPoint Y) (𝟙 Y))).symm
  have : Subsingleton (𝟙_ _ ⟶ G ⊗ x' l) := s.map_injective.subsingleton
  exact ((λ_ (x l)).symm.homFromEquiv.trans (tensorRightHomEquiv _ _ (x' l) _)).subsingleton

variable {q : Y ⟶ T}

/-- **Compact generators on the target of a perfect cover**: the sheaves induced from tensor
products of an inverse dualising sheaf with sheaves with duals. -/
theorem IsInverseDualising.exists_generators (hq : IsPerfectCover q) {Q E : ColoursQCoh hm Y}
    [ExactPairing Q E] (hQ : IsInverseDualising Q) :
    ∃ (L : Type u) (N : L → (QCoh T : SSet.{u + 1}) _⦋0⦌),
      (∀ l, SSet.IsCardinalCompact.{u} Cardinal.aleph0 (N l)) ∧
      (∀ M : qcohHo.obj (op T), (∀ l, Subsingleton (hoObj (N l) ⟶ M)) → IsZero M) ∧
      ∀ l, ∃ (P P' : ColoursQCoh hm Y)
        (η : P' ⊗ Q ⟶ (pullbackColourMap hm q).obj ((hoToColours hm T).obj (hoObj (N l)))),
          Nonempty (ExactPairing P' P) ∧ (pullbackColourMap hm q).IsUniversalArrowTo η := by
  let F := hoToColours hm T
  have : F.IsEquivalence := isEquivalence_underlyingToColours _
  have := isRightAdjoint_colourPullback hm hq.isUniversallyLeftAdjointable
  let R := pullbackColourMap hm q
  let adj := Adjunction.ofIsRightAdjoint R
  obtain ⟨L, x, x', hx, hdet⟩ := exists_dualisable_detecting hm hq.isPerfectArtinStack
  choose N e using fun l =>
    exists_iso_colourAt (C := qcohMonoidal hm T) (R.leftAdjoint.obj (x l ⊗ Q))
  let i l : R.leftAdjoint.obj (x l ⊗ Q) ≅ F.obj (hoObj (N l)) := (e l).some.symm
  let η l := adj.unit.app (x l ⊗ Q) ≫ R.map (i l).hom
  have hη l : R.IsUniversalArrowTo (η l) := fun W => by
    have h := (adj.isUniversalArrowTo_unit (x l ⊗ Q) W).comp (i l).symm.homFromEquiv.bijective
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp h
    simp [η]
  refine ⟨L, N, fun l => ?_, fun M hM => ?_, fun l => ⟨x' l, x l, η l, hx l, hη l⟩⟩
  · obtain ⟨_⟩ := hx l
    have h := factorsFiniteSums_of_exactPairing hq.isPerfectArtinStack (x l) (x' l)
    have h' : factorsFiniteSums.{u} _ (x l ⊗ Q) :=
      Triangulated.factorsFiniteSums_obj (tensorRightAdjunction Q E) h
    exact isCardinalCompact_of_factorsFiniteSums (hm := hm) ((hη l).factorsFiniteSums h')
  · refine IsZero.of_full_of_faithful_of_isZero F _ (hq.isZero hm
      (hQ.isZero_of_tensor hq.isPerfectArtinStack (E := E) (hdet _ fun l => ?_)))
    have h₁ : Subsingleton (F.obj (hoObj (N l)) ⟶ F.obj M) :=
      (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm.subsingleton
    have h₂ : Subsingleton (x l ⊗ Q ⟶ R.obj (F.obj M)) :=
      (Equiv.ofBijective _ (hη l (F.obj M))).symm.subsingleton
    exact (tensorRightHomEquiv (x l) Q E _).symm.subsingleton

end SatakeTheory.CoarseFunctor.Vanishing

end
