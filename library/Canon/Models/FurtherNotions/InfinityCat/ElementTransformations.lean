import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.FurtherNotions.InfinityCat.TransformationClasses
import Canon.Models.FurtherTheory.InfinityCat.ArrowCategory

/-!
# Simplices of elements are natural transformations from the initial segments

Let `p` be a diagram of infinity-categories on `K` and `I` an ordered set.  Up to equivalence, a map
from the nerve of `I` to the elements of `p` is a map `v` from this nerve to `K` together with a
natural transformation to the restriction of `p` along `v` from the functor `j ↦ {i ≤ j}`.  For
`I = [n]` this describes the simplices of the infinity-category of elements.

## Main results

* `FurtherNotions.exists_sectionTransformations`: the case where `v` is the identity.
* `FurtherNotions.exists_elementTransformations`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open InfinityFoundations InfinityCat InfinityCat.CatTransfer
open FurtherTheory FurtherTheory.ArrowCategory

namespace FurtherNotions

/-- The sections of a base change along `f` are the maps over `f`, up to equivalence. -/
theorem exists_sections_of_isPullback {X S Z T : SSet.{u}} {p : X ⟶ S} {iZ : Z ⟶ X}
    {r : Z ⟶ T} {f : T ⟶ S} (sq : IsPullback iZ r p f) (hp : IsCoCartesianFibration p) :
    ∃ L : {a : T ⟶ X // a ≫ p = f} → {b : T ⟶ Z // b ≫ r = 𝟙 T}, Function.Surjective L ∧
      ∀ a b, AreNaturallyEquivalentOver r (L a).1 (L b).1 ↔
        AreNaturallyEquivalentOver p a.1 b.1 := by
  have := hp.1
  let L (a : {a : T ⟶ X // a ≫ p = f}) : {b : T ⟶ Z // b ≫ r = 𝟙 T} :=
    ⟨sq.lift a.1 (𝟙 _) (by rw [a.2, Category.id_comp]), sq.lift_snd _ _ _⟩
  have hL : ∀ a, (L a).1 ≫ iZ = a.1 := fun a => sq.lift_fst _ _ _
  refine ⟨L, fun b => ⟨⟨b.1 ≫ iZ, by rw [Category.assoc, sq.w, reassoc_of% b.2]⟩,
    Subtype.ext (sq.hom_ext (hL _) ((L _).2.trans b.2.symm))⟩, fun a b => ⟨fun h => ?_, fun h =>
      areNaturallyEquivalentOver_of_isPullback sq hp ((L a).2.trans (L b).2.symm)
        (by rwa [hL, hL])⟩⟩
  obtain ⟨k, h₀, h₁, hk, hi⟩ := h.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (k ≫ iZ) (by rw [reassoc_of% h₀, hL])
    (by rw [reassoc_of% h₁, hL]) (by rw [Category.assoc, sq.w, reassoc_of% hk, reassoc_of% (L a).2,
      a.2]) fun c => ?_
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map iZ) (SSet.yonedaEquiv_comp _ _).symm
    ((hi c).map iZ)

variable {I : Type} [PartialOrder I]

/-- The sections of the elements of a diagram on an ordered set are the natural transformations to
it from the functor of initial segments. -/
theorem exists_sectionTransformations
    (F : SSet.uliftFunctor.{1, 0}.obj (nerve I) ⟶ CatInfty.{0}) :
    ∃ Φ : {a : nerve I ⟶ catElements F // a ≫ catElements.proj F = 𝟙 (nerve I)} →
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
              (sHom (SSet.uliftFunctor.{1, 0}.obj (nerve I)) CatInfty.{0}))
            (MapEdge.mapVertex (strictDiagram (overDiagram I))) ⟶
          Truncated.HomotopyCategory.mk (MapEdge.mapVertex F)),
      Function.Surjective Φ ∧
        ∀ a b, Φ a = Φ b ↔ AreNaturallyEquivalentOver (catElements.proj F) a.1 b.1 := by
  obtain ⟨Φ, hs, hΦ, -⟩ := exists_transformationClasses (nerve I)
  obtain ⟨f, hf⟩ := exists_isEquivalenceOver_pairs I
  have hF := isCoCartesianFibration_catElementsProj F
  have := hF.1
  have hI := OrderedPair.isCoCartesianFibration_second (I := I)
  obtain ⟨hf, hfc, f', hf', hfc', h₁, h₂⟩ := exists_inverse_preserving
    (isCoCartesianFibration_catElementsProj (strictDiagram (overDiagram I))) hI hf
  choose G hG hGd using fun a : {a : nerve I ⟶ catElements F // a ≫ catElements.proj F = 𝟙 _} =>
    OrderedPair.exists_isTransformation hF a.1
  have hG' : ∀ a, OrderedPair.IsTransformation (catElements.proj F) (𝟙 (nerve I)) (G a) :=
    fun a => by
      have h := hG a
      rwa [a.2] at h
  have hGp : ∀ a, G a ≫ catElements.proj F = nerveMap (OrderedPair.second I) := fun a => by
    rw [(hG' a).1, Category.comp_id]
  refine ⟨fun a => Φ _ F ⟨Over.homMk (f ≫ G a) (by
      change (f ≫ G a) ≫ catElements.proj F = _
      rw [Category.assoc, hGp, hf]
      rfl), fun e he => (hG' a).2 _ (hfc e he)⟩, fun m => ?_, fun a b => ?_⟩
  · obtain ⟨φ, rfl⟩ := hs _ F m
    have hg : OrderedPair.IsTransformation (catElements.proj F) (𝟙 (nerve I)) (f' ≫ φ.1.left) :=
      ⟨by
        rw [Category.assoc, Category.comp_id]
        exact (congrArg (f' ≫ ·) (Over.w φ.1)).trans hf', fun e he => φ.2 _ (hfc' e he)⟩
    let a : {a : nerve I ⟶ catElements F // a ≫ catElements.proj F = 𝟙 (nerve I)} :=
      ⟨nerveMap (OrderedPair.diagonal I) ≫ f' ≫ φ.1.left, by
        rw [Category.assoc, hg.1]
        rfl⟩
    have h₃ := areNaturallyEquivalentOver_comp_left f
      (((hG' a).areNaturallyEquivalentOver_iff hF hg).2 (by
        rw [hGd]
        exact areNaturallyEquivalentOver_rfl _))
    have h₄ := areNaturallyEquivalentOver_comp_right (r := catElements.proj F) φ.1.left
      (Over.w φ.1) h₁
    rw [Category.id_comp, Category.assoc] at h₄
    exact ⟨a, (hΦ _ F _ _).2 (areNaturallyEquivalentOver_trans hF h₃
      (areNaturallyEquivalentOver_symm hF h₄))⟩
  · refine (hΦ _ F _ _).trans (Iff.trans ?_ (((hG' a).areNaturallyEquivalentOver_iff hF
      (hG' b)).trans (by rw [hGd, hGd])))
    have h := areNaturallyEquivalentOver_conj_iff hF (b := 𝟙 _) (b' := 𝟙 _)
      (Category.id_comp _) (Category.id_comp _) (areNaturallyEquivalentOver_symm hI h₂)
      (by rw [Category.comp_id]; exact areNaturallyEquivalentOver_rfl _) (hGp a) (hGp b)
    rwa [Category.comp_id, Category.comp_id] at h

/-- **The simplices of elements are the natural transformations from the initial segments**: up to
equivalence, a map from the nerve of an ordered set `I` to the elements of a diagram `p` is a map
`v` to the base with a natural transformation from `j ↦ {i ≤ j}` to the restriction of `p`
along `v`. -/
theorem exists_elementTransformations {K : SSet.{0}}
    (p : SSet.uliftFunctor.{1, 0}.obj K ⟶ CatInfty.{0}) (v : nerve I ⟶ K) :
    ∃ Φ : {a : nerve I ⟶ catElements p // a ≫ catElements.proj p = v} →
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
              (sHom (SSet.uliftFunctor.{1, 0}.obj (nerve I)) CatInfty.{0}))
            (MapEdge.mapVertex (strictDiagram (overDiagram I))) ⟶
          Truncated.HomotopyCategory.mk
            (MapEdge.mapVertex (SSet.uliftFunctor.{1, 0}.map v ≫ p))),
      Function.Surjective Φ ∧
        ∀ a b, Φ a = Φ b ↔ AreNaturallyEquivalentOver (catElements.proj p) a.1 b.1 := by
  obtain ⟨Φ, hs, hΦ⟩ := exists_sectionTransformations (SSet.uliftFunctor.{1, 0}.map v ≫ p)
  obtain ⟨L, hL, hL'⟩ := exists_sections_of_isPullback (isPullback_elementsPull CatObj.forget v p)
    (isCoCartesianFibration_catElementsProj p)
  exact ⟨fun a => Φ (L a), hs.comp hL, fun a b => (hΦ _ _).trans (hL' a b)⟩

end FurtherNotions
