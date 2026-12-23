import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanLiftsDgBijective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredSquares
import Canon.Lemmas.SatakeTheory.Existence.Middle.FibreProductCube
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.CounitBaseChange

/-!
# Tensored arrows on families with product fibres

Let `W ⟶ V` be a product with `G` up to equivalence, and let `b : C ⟶ W` be the base change of a
map `p : S ⟶ V`.  If the exterior product of an arrow universal to pullback along `p` with a sheaf
on `G` is universal, so is the pulled back arrow, tensored with the sheaf from `G`.

## Main result

* `SatakeTheory.isUniversalArrowTo_tensor_of_product`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
  LanglandsSpectral SSet

namespace SatakeTheory

/-- Functors carry arrows that agree up to equalities of their ends to such arrows. -/
theorem map_heq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A B A' B' : C} (hA : A = A')
    (hB : B = B') {f : A ⟶ B} {f' : A' ⟶ B'} (h : HEq f f') : HEq (F.map f) (F.map f') := by
  subst hA hB
  exact heq_of_eq (congrArg F.map (eq_of_heq h))

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Prestack k}

/-- Pullback along a composite, on arrows. -/
theorem colourPullback_map_heq {φ : X ⟶ Y} {ψ : Y ⟶ Z} {χ : X ⟶ Z} (h : φ ≫ ψ = χ)
    {A B : sheafColours Z} (f : A ⟶ B) :
    HEq ((colourPullback φ).map ((colourPullback ψ).map f)) ((colourPullback χ).map f) :=
  (Functor.hcongr_hom (colourPullback_comp h) f).symm

/-- Pullback along a composite, on objects. -/
theorem colourPullback_obj_comp {φ : X ⟶ Y} {ψ : Y ⟶ Z} {χ : X ⟶ Z} (h : φ ≫ ψ = χ)
    (A : sheafColours Z) :
    (colourPullback φ).obj ((colourPullback ψ).obj A) = (colourPullback χ).obj A :=
  (Functor.congr_obj (colourPullback_comp h) A).symm

variable {S V W C G : Prestack k} {p : S ⟶ V} {b : C ⟶ W} {κ : C ⟶ S} {ρ : W ⟶ V}

/-- **Tensored arrows on families with product fibres.** -/
theorem isUniversalArrowTo_tensor_of_product (hp : SSet.leftFibrations (Hom.points p))
    (sq : IsPullback (Hom.points κ) (Hom.points b) (Hom.points p) (Hom.points ρ))
    (w : κ ≫ p = b ≫ ρ) {Φ : W ⟶ G} (hΦ : IsPointwiseEquivalence (prod.lift ρ Φ))
    {A : sheafColours S} {E : sheafColours V} {u : A ⟶ (colourPullback p).obj E}
    {K : sheafColours G}
    (hu : (colourPullback (prod.map p (𝟙 G))).IsUniversalArrowTo
      (((colourPullback (prod.fst S G)).map u ≫
          eqToHom (colourPullback_obj_eq (prod.map_fst p (𝟙 G)).symm E)) ▷
        (colourPullback (prod.map p (𝟙 G))).obj ((colourPullback (prod.snd V G)).obj K) ≫
          μ (colourPullback (prod.map p (𝟙 G))) ((colourPullback (prod.fst V G)).obj E)
            ((colourPullback (prod.snd V G)).obj K))) :
    (colourPullback b).IsUniversalArrowTo
      (((colourPullback κ).map u ≫ eqToHom (colourPullback_obj_eq w E)) ▷
        (colourPullback b).obj ((colourPullback Φ).obj K) ≫
          μ (colourPullback b) ((colourPullback ρ).obj E) ((colourPullback Φ).obj K)) := by
  let ψ := prod.lift ρ Φ
  let ψ' := prod.lift κ (b ≫ Φ)
  have w' : ψ' ≫ prod.map p (𝟙 G) = b ≫ ψ := prod.hom_ext
    (by rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, Category.assoc,
      prod.lift_fst, w])
    (by rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, Category.comp_id,
      Category.assoc, prod.lift_snd])
  have hq := isPullback_prodMap p G
  have sq' : IsPullback (Hom.points ψ') (Hom.points b) (Hom.points (prod.map p (𝟙 G)))
      (Hom.points ψ) := by
    refine IsPullback.of_right ?_ (congrArg Hom.points w') hq
    rw [show Hom.points ψ' ≫ Hom.points (prod.fst S G) = Hom.points κ from
      congrArg Hom.points (prod.lift_fst κ (b ≫ Φ)),
      show Hom.points ψ ≫ Hom.points (prod.fst V G) = Hom.points ρ from
      congrArg Hom.points (prod.lift_fst ρ Φ)]
    exact sq
  have hψ' : IsPointwiseEquivalence ψ' := isPointwiseEquivalence_baseChange hΦ
    (b := prod.map p (𝟙 G)) (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hq hp)
      sq'.flip
  have := Tori.isEquivalence_colourPullback hΦ
  have := Tori.isEquivalence_colourPullback hψ'
  obtain ⟨e, he, happ⟩ := exists_colourPullback_square w'
  refine isUniversalArrowTo_tensor_of_iso (colourPullback_obj_comp (prod.lift_fst κ (b ≫ Φ)) A)
    (colourPullback_obj_comp (prod.lift_fst ρ Φ) E) ?_
    (eqToIso (colourPullback_obj_comp (prod.lift_snd ρ Φ) K))
    ((isUniversalArrowTo_map_tensor_iff e _ _).1
      ((Functor.IsUniversalArrowTo.map_equivalence_iff e _).2 hu))
  rw [happ]
  refine (CategoryTheory.comp_eqToHom_heq _ _).trans
    (HEq.trans ?_ (CategoryTheory.comp_eqToHom_heq _ _).symm)
  exact (map_heq _ rfl (colourPullback_obj_eq (prod.map_fst p (𝟙 G)).symm E).symm
    (CategoryTheory.comp_eqToHom_heq _ _)).trans
      (colourPullback_map_heq (prod.lift_fst κ (b ≫ Φ)) u)

end SatakeTheory
