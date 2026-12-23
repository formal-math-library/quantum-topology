import Canon.Lemmas.FurtherNotions.InfinityCat.TransformationSpace
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Canon.Models.FurtherNotions.InfinityCat.ElementTransformations

/-!
# The space of simplices of elements

Let `p` be a diagram of infinity-categories on `K` and `v` a map to `K` from the nerve of an ordered
set `I`.  The maps over `v` from this nerve to the elements of `p` form a space, and this is the
space of natural transformations from the functor `j ↦ {i ≤ j}` to the restriction of `p` along `v`.
For `I = [n]` it is the space of simplices over `v` in the complete Segal space of the elements.

## Main results

* `FurtherNotions.isWeakEquivalence_precomp_diagonal`: the transformations from `j ↦ {i ≤ j}` to the
  functor of a coCartesian fibration are the maps to it, as spaces.
* `FurtherNotions.exists_elementSpace`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open Opposite HigherCat InfinityFoundations InfinityCat InfinityCat.CatTransfer
open InfinityCat.Straightening FurtherTheory FurtherTheory.ArrowCategory

namespace FurtherNotions

section Diagonal

variable {I : Type u} [PartialOrder I] {X S Z : SSet.{u}} {p : X ⟶ S} {v : nerve I ⟶ S}

variable (I) in
/-- The coCartesian edges of the pairs `i ≤ j`, projected to `j`. -/
abbrev pairEdges : Set ((nerve (OrderedPair I)) _⦋1⦌) :=
  coCartesianEdges (nerveMap (OrderedPair.second I))

/-- The smaller element stays along a coCartesian edge of pairs. -/
theorem exists_first_eq {e : (nerve (OrderedPair I)) _⦋1⦌}
    (he : e ∈ pairEdges I ∨ ∃ x, e = (nerve (OrderedPair I)).σ 0 x) :
    ∃ x, (nerveMap (OrderedPair.first I)).app _ e = (nerve I).σ 0 x := by
  obtain he | ⟨x, rfl⟩ := he
  · refine ⟨ComposableArrows.mk₀ (e.obj 0).1.1, ?_⟩
    refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
    fin_cases k
    exacts [rfl, ((OrderedPair.isCoCartesianEdge_second_iff e).1 he).symm]
  · exact ⟨_, σ_naturality_apply _ 0 x⟩

/-- A family of maps over `v` is the diagonal of a family of transformations. -/
theorem exists_pairFamily [Quasicategory S] (hp : IsCoCartesianFibration p) (a : nerve I ⊗ Z ⟶ X)
    (ha : a ≫ p = fst _ _ ≫ v) (haM : PreservesMarked ∅ p a) :
    ∃ g : nerve (OrderedPair I) ⊗ Z ⟶ X,
      g ≫ p = fst _ _ ≫ nerveMap (OrderedPair.second I) ≫ v ∧
        PreservesMarked (pairEdges I) p g ∧ nerveMap (OrderedPair.diagonal I) ▷ Z ≫ g = a := by
  have : Mono (nerveMap (OrderedPair.diagonal I) ▷ Z) :=
    mono_of_mono_fac (show nerveMap (OrderedPair.diagonal I) ▷ Z ≫
      nerveMap (OrderedPair.first I) ▷ Z = 𝟙 (nerve I ⊗ Z) from rfl)
  obtain ⟨G, hG, hGi, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy_of_mono
    (nerveMap (OrderedPair.diagonal I) ▷ Z) (nerveMap (OrderedPair.first I) ▷ Z ≫ a)
    (fst _ _ ▷ Δ[1] ≫ nerveHomotopy (OrderedPair.firstToSecond I) ≫ v) (fst _ _ ≫ a)
    (by rw [Category.assoc, ha, ι₀_comp_assoc, ι₀_nerveHomotopy_assoc, whiskerRight_fst_assoc])
    (by
      rw [Category.assoc, ha, ← comp_whiskerRight_assoc, whiskerRight_fst, comp_whiskerRight_assoc,
        reassoc_of% OrderedPair.whiskerRight_firstToSecond, whiskerRight_fst_assoc])
    (by rw [ι₀_fst_assoc]; rfl)
    (fun k => by
      rw [component_fst_comp]
      exact isCoCartesianEdge_σ hp.1 _)
  refine ⟨ι₁ ≫ G, by rw [Category.assoc, hG, ι₁_comp_assoc, ι₁_nerveHomotopy_assoc],
    fun e he => isCoCartesianEdge_app_end hp.1 G e ?_ hGc,
    by rw [← ι₁_comp_assoc, hGi, ι₁_fst_assoc]⟩
  rw [hG₀]
  exact haM ((nerveMap (OrderedPair.first I)).app _ e.1, e.2) (Or.inr (exists_first_eq he))

/-- Families of transformations with the same diagonal are equivalent over the base. -/
theorem areNaturallyEquivalentOver_of_diagonal [Quasicategory S] (hp : IsCoCartesianFibration p)
    {g g' : nerve (OrderedPair I) ⊗ Z ⟶ X}
    (hg : g ≫ p = fst _ _ ≫ nerveMap (OrderedPair.second I) ≫ v)
    (hg' : g' ≫ p = fst _ _ ≫ nerveMap (OrderedPair.second I) ≫ v)
    (hM : PreservesMarked (pairEdges I) p g) (hM' : PreservesMarked (pairEdges I) p g')
    (h : nerveMap (OrderedPair.diagonal I) ▷ Z ≫ g = nerveMap (OrderedPair.diagonal I) ▷ Z ≫ g') :
    AreNaturallyEquivalentOver p g g' := by
  have := hp.1
  let W : (nerve (OrderedPair I) ⊗ Z) ⊗ Δ[1] ⟶ nerve (OrderedPair I) ⊗ Z :=
    lift (fst _ _ ▷ Δ[1] ≫ nerveHomotopy (OrderedPair.diagonalToPair I)) (fst _ _ ≫ snd _ _)
  have hW₀ : ι₀ ≫ W = nerveMap (OrderedPair.first I) ▷ Z ≫
      nerveMap (OrderedPair.diagonal I) ▷ Z := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₀_comp_assoc, ι₀_nerveHomotopy]
      rfl
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc]
      rfl
  have hW₁ : ι₁ ≫ W = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₁_comp_assoc, ι₁_nerveHomotopy]
      rfl
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.id_comp]
  have hc : ∀ {f : nerve (OrderedPair I) ⊗ Z ⟶ X} (_ : PreservesMarked (pairEdges I) p f)
      (k : (nerve (OrderedPair I) ⊗ Z) _⦋0⦌), IsCoCartesianEdge p (SSet.yonedaEquiv
        (lift (SSet.const k) (𝟙 Δ[1]) ≫ W ≫ f)) := fun hf k =>
    hf (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ W))
      (Or.inl ((OrderedPair.isCoCartesianEdge_second_iff _).2 rfl))
  have key := hp.areNaturallyEquivalentOver_ends (W ≫ g) (W ≫ g')
    (by rw [Category.assoc, hg, Category.assoc, hg']) (hc hM) (hc hM') (by
      rw [reassoc_of% hW₀, reassoc_of% hW₀, h]
      exact areNaturallyEquivalentOver_rfl _)
  rwa [reassoc_of% hW₁, reassoc_of% hW₁] at key

/-- **The transformations from the initial segments are the maps over `v`**: restriction of maps of
pairs `i ≤ j` to the pairs `i ≤ i` is a weak equivalence of mapping complexes. -/
theorem isWeakEquivalence_precomp_diagonal [Quasicategory S] (hp : IsCoCartesianFibration p)
    (v : nerve I ⟶ S) : HigherCat.IsWeakEquivalence (mapMarked.precomp p
      (nerveMap (OrderedPair.diagonal I)) (b := nerveMap (OrderedPair.second I) ≫ v) (b' := v) rfl
      (M := pairEdges I) (M' := ∅) fun _ h => h.elim) := by
  let D := mapMarked.precomp p (nerveMap (OrderedPair.diagonal I))
    (b := nerveMap (OrderedPair.second I) ≫ v) (b' := v) rfl (M := pairEdges I) (M' := ∅)
    fun _ h => h.elim
  have hD : nerve I ◁ D ≫ mapMarked.ev v p ∅ = nerveMap (OrderedPair.diagonal I) ▷ _ ≫
      mapMarked.ev (nerveMap (OrderedPair.second I) ≫ v) p (pairEdges I) :=
    mapMarked.whiskerLeft_curry_ev _ _ _ _
  obtain ⟨g, hg, hgM, hga⟩ := exists_pairFamily hp (mapMarked.ev v p ∅) (mapMarked.ev_comp ∅)
    (mapMarked.ev_preserves ∅)
  let s := mapMarked.curry _ p (pairEdges I) g hg hgM
  have hs : nerve (OrderedPair I) ◁ s ≫ mapMarked.ev _ p (pairEdges I) = g :=
    mapMarked.whiskerLeft_curry_ev _ _ _ _
  have hsD : s ≫ D = 𝟙 _ := mapMarked.hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hD, whisker_exchange_assoc, hs, hga,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])
  refine isWeakEquivalence_of_homotopyInverse D s
    (homotopyClass_mk_eq_of_areNaturallyEquivalentOver hp ?_) (by rw [hsD])
  rw [MonoidalCategory.whiskerLeft_comp_assoc, hs, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  exact areNaturallyEquivalentOver_of_diagonal hp (v := v)
    (by rw [Category.assoc, hg, whiskerLeft_fst_assoc]) (mapMarked.ev_comp _)
    (hgM.whiskerLeft D) (mapMarked.ev_preserves _) (by rw [← whisker_exchange_assoc, hga, hD])

end Diagonal

variable {I : Type} [PartialOrder I]

/-- The space of sections of the elements of a diagram on an ordered set is that of natural
transformations to it from the functor of initial segments. -/
theorem exists_sectionSpace (F : SSet.uliftFunctor.{1, 0}.obj (nerve I) ⟶ CatInfty.{0}) :
    ∃ f : SSet.uliftFunctor.{1, 0}.obj (mapMarked (𝟙 (nerve I)) ∅ (catElements.proj F) : SSet) ⟶
        SSet.mapSpace (sHom (SSet.uliftFunctor.{1, 0}.obj (nerve I)) CatInfty.{0})
          (MapEdge.mapVertex (strictDiagram (overDiagram I))) (MapEdge.mapVertex F),
      HigherCat.IsWeakEquivalence f := by
  have hF := isCoCartesianFibration_catElementsProj F
  have := hF.1
  have hι := isCoCartesianFibration_catElementsProj (strictDiagram (overDiagram I))
  obtain ⟨a, ha⟩ := exists_isEquivalenceOver_pairs I
  obtain ⟨ha, hac, a', ha', hac', h₁, h₂⟩ :=
    exists_inverse_preserving hι OrderedPair.isCoCartesianFibration_second ha
  have := kanComplex_mapMarked (b := 𝟙 (nerve I)) hF ∅
  have := kanComplex_mapMarked (b := nerveMap (OrderedPair.second I) ≫ 𝟙 _) hF (pairEdges I)
  obtain ⟨s, hs, hs'⟩ := (isWeakEquivalence_precomp_diagonal hF (𝟙 _)).exists_homotopyInverse
  obtain ⟨g, hg⟩ := exists_transformationSpace (strictDiagram (overDiagram I)) F
  have hc := areNaturallyEquivalentOver_rfl (q := catElements.proj F) (𝟙 (catElements F) ≫ 𝟙 _)
  rw [Category.comp_id] at hc
  have h := isWeakEquivalence_mapMarkedConj hF hF
    (b := nerveMap (OrderedPair.second I) ≫ 𝟙 (nerve I)) (M := pairEdges I)
    (M' := coCartesianEdges (catElements.proj (strictDiagram (overDiagram I)))) ha hac
    (Category.id_comp _) (fun _ h => h) ha' hac' (Category.id_comp _) (fun _ h => h) h₂
    (areNaturallyEquivalentOver_symm hι h₁) hc hc
  exact ⟨_, (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map.{1}
    ((isWeakEquivalence_of_homotopyInverse s _ hs' hs).comp h)).comp hg⟩

/-- **The space of simplices of elements is that of natural transformations from the initial
segments**: the largest Kan complex of maps over `v` from the nerve of an ordered set `I` to the
elements of a diagram `p` is homotopy equivalent to the mapping space from the functor
`j ↦ {i ≤ j}` to the restriction of `p` along `v`. -/
theorem exists_elementSpace {K : SSet.{0}} (p : SSet.uliftFunctor.{1, 0}.obj K ⟶ CatInfty.{0})
    (v : nerve I ⟶ K) :
    ∃ f : SSet.uliftFunctor.{1, 0}.obj (mapMarked v ∅ (catElements.proj p) : SSet) ⟶
        SSet.mapSpace (sHom (SSet.uliftFunctor.{1, 0}.obj (nerve I)) CatInfty.{0})
          (MapEdge.mapVertex (strictDiagram (overDiagram I)))
          (MapEdge.mapVertex (SSet.uliftFunctor.{1, 0}.map v ≫ p)),
      InfinityFoundations.IsHomotopyEquivalence f := by
  have hp := isCoCartesianFibration_catElementsProj p
  obtain ⟨g, hg⟩ := exists_sectionSpace (SSet.uliftFunctor.{1, 0}.map v ≫ p)
  obtain ⟨φ⟩ := exists_iso_mapMarked_of_isPullback (isPullback_elementsPull CatObj.forget v p) hp
    (𝟙 (nerve I)) ∅
  rw [Category.id_comp] at φ
  have : Quasicategory CatInfty.{0} := quasicategory_catInfty
  have := kanComplex_mapMarked (b := v) hp ∅
  have : KanComplex (SSet.uliftFunctor.{1, 0}.obj (mapMarked v ∅ (catElements.proj p) : SSet)) :=
    (Ulift.kanComplex_iff _).2 inferInstance
  have : KanComplex (SSet.mapSpace (sHom (SSet.uliftFunctor.{1, 0}.obj (nerve I)) CatInfty.{0})
      (MapEdge.mapVertex (strictDiagram (overDiagram I)))
      (MapEdge.mapVertex (SSet.uliftFunctor.{1, 0}.map v ≫ p))) :=
    kanComplex_homSpace_of_quasicategory _ _
  exact ⟨(SSet.uliftFunctor.{1, 0}.mapIso φ).inv ≫ g, isHomotopyEquivalence_of_isWeakEquivalence
    ((HigherCat.isWeakEquivalence_of_isIso (SSet.uliftFunctor.{1, 0}.mapIso φ).inv).comp hg)⟩

end FurtherNotions
