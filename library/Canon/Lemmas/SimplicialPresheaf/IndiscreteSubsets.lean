import Canon.Lemmas.SimplicialPresheaf.GammaLocal
import Canon.Lemmas.SimplicialPresheaf.RelNerve
import Canon.Lemmas.SimplicialPresheaf.SegalLocal

/-! # A special Segal Γ-space that is not complete

The Γ-set of subsets, replaced in one simplicial direction by the nerve of the indiscrete
groupoid on each of its values: an `n`-simplex at `⟨k⟩` is any sequence of `n + 1` subsets of
`{1, …, k}`. It sees Segal's maps in every direction and Segal's Γ-maps as bijections on maps,
and it does not see the completeness map: two different subsets are isomorphic objects.

## Main results

* `CategoryTheory.DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_indiscreteSubsets`
* `CategoryTheory.DiscretePresheaf.not_weakEquivalences_mappingSpacePrecomp_indiscreteSubsets`
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.DiscretePresheaf

open FinPointed

/-- Sequences of subsets: at `(⟨k⟩, [n])` the `(n + 1)`-tuples of subsets of `{1, …, k}`, the
`n`-simplices of the nerve of the indiscrete groupoid on these subsets. -/
def indiscreteSubsets : FinPointed × SimplexCategoryᵒᵖ ⥤ Type where
  obj p := (relNerve fun _ _ : subsetGamma.obj p.1 => True).obj p.2
  map a := TypeCat.ofHom fun z =>
    ⟨fun i => subsetGamma.map a.1 (z.1 (a.2.unop.toOrderHom i)), fun _ _ _ => trivial⟩
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun i => ?_)
    change subsetGamma.map (𝟙 p.1) (z.1 i) = z.1 i
    rw [subsetGamma.map_id]
    rfl
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun i => ?_)
    change subsetGamma.map (a.1 ≫ b.1) (z.1 _) =
      subsetGamma.map b.1 (subsetGamma.map a.1 (z.1 _))
    rw [subsetGamma.map_comp]
    rfl

/-- The sequences of subsets in the `j`th simplicial direction, as a levelwise discrete presheaf
on `Γ × Δ^ι`, constant in the other simplicial directions. -/
abbrev indiscreteSubsetsIn (ι : Type) (j : ι) : FinPointed × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (((Prod.fst FinPointed (ι → SimplexCategory)ᵒᵖ).prod'
      (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙
        (Pi.eval (fun _ : ι => SimplexCategory) j).op)) ⋙ indiscreteSubsets) ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- A sequence of subsets of a disjoint union is a pair of sequences of subsets. -/
theorem bijective_indiscreteSubsets_collapse (n : SimplexCategoryᵒᵖ) (k l : ℕ) :
    Function.Bijective fun z : indiscreteSubsets.obj (of (k + l), n) =>
      (indiscreteSubsets.map ((collapseLeft k l, 𝟙 n) :
          ((of (k + l), n) : FinPointed × SimplexCategoryᵒᵖ) ⟶ (of k, n)) z,
        indiscreteSubsets.map ((collapseRight k l, 𝟙 n) :
          ((of (k + l), n) : FinPointed × SimplexCategoryᵒᵖ) ⟶ (of l, n)) z) := by
  refine ⟨fun z z' h => Subtype.ext (funext fun i => ?_), fun ⟨p, q⟩ => ?_⟩
  · exact (bijective_subsetGamma_collapse k l).1 (Prod.ext
      (congrArg (fun w => w.1.1 i) h) (congrArg (fun w => w.2.1 i) h))
  · choose S hS using fun i => (bijective_subsetGamma_collapse k l).2 (p.1 i, q.1 i)
    exact ⟨⟨S, fun _ _ _ => trivial⟩, Prod.ext
      (Subtype.ext (funext fun i => (Prod.ext_iff.1 (hS i)).1))
      (Subtype.ext (funext fun i => (Prod.ext_iff.1 (hS i)).2))⟩

/-- There is one sequence of subsets of the empty set in each length. -/
theorem nonempty_unique_indiscreteSubsets_zero (n : SimplexCategoryᵒᵖ) :
    Nonempty (Unique (indiscreteSubsets.obj (of 0, n))) := by
  obtain ⟨hu⟩ := nonempty_unique_subsetGamma_zero
  exact ⟨{ default := ⟨fun _ => hu.default, fun _ _ _ => trivial⟩
           uniq := fun z => Subtype.ext (funext fun i => hu.uniq _) }⟩

/-- The sequences of subsets see Segal's maps in every direction, and Segal's Γ-maps, as weak
equivalences of mapping spaces. -/
theorem weakEquivalences_mappingSpacePrecomp_indiscreteSubsets (ι : Type) (j : ι)
    ⦃A B : FinPointed × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}⦄ (s : A ⟶ B)
    (hs : ((⨆ k : ι, MorphismProperty.externalProducts
      ((𝟭 _).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
      (Prod.snd _ _ ⋙ (Pi.eval (fun _ => SimplexCategory) k).op) discreteCorepr
      (MorphismProperty.ofHoms fun p : ℕ × ℕ =>
        SimplicialPresheaf.deltaSegalLocalizer p.1 p.2)) ⊔
      MorphismProperty.externalProducts (Prod.snd _ _) (Prod.fst _ _) discreteCorepr
        GammaObject.localizingMaps) s) :
    SSet.weakEquivalences
      (SimplicialPresheaf.mappingSpacePrecomp s (indiscreteSubsetsIn ι j)) := by
  rcases hs with hs | hs
  · obtain ⟨k, hk⟩ := (MorphismProperty.iSup_iff _ _).1 hs
    have := full_splitDirection (C := FinPointed) k
    have := essSurj_splitDirection (C := FinPointed) k
    by_cases e : j = k
    · subst e
      refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
        ((𝟭 FinPointed).prod (Multisimplex.restrict ({j}ᶜ : Set ι)).op)
        (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙
          (Pi.eval (fun _ => SimplexCategory) j).op)
        (((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ indiscreteSubsets)
        _ (fun c A B s hs => ?_) s hk
      have e' : Prod.sectR c SimplexCategoryᵒᵖ ⋙
          ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ indiscreteSubsets =
          relNerve fun _ _ : subsetGamma.obj c.1 => True :=
        Functor.ext (fun _ => rfl) fun _ _ θ => by
          refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun i => ?_)
          change subsetGamma.map (𝟙 c.1) (z.1 _) = z.1 _
          rw [subsetGamma.map_id]
          rfl
      rw [e']
      obtain ⟨⟨a, b⟩⟩ := hs
      exact (bijective_comp_deltaSegalLocalizer_iff _ a b).2
        (relNerve_existsUnique_filler (fun _ _ _ _ _ => trivial) a b)
    · refine weakEquivalences_mappingSpacePrecomp_of_externalProducts
        ((𝟭 FinPointed).prod (Multisimplex.restrict ({k}ᶜ : Set ι)).op)
        (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙
          (Pi.eval (fun _ => SimplexCategory) k).op)
        (Prod.fst _ _ ⋙ ((Prod.fst _ _).prod' (Prod.snd _ _ ⋙
          (Pi.eval (fun _ : ↥({k}ᶜ : Set ι) => SimplexCategory) ⟨j, e⟩).op)) ⋙ indiscreteSubsets)
        _ (fun c A B s hs => ?_) s hk
      have e' : Prod.sectR c SimplexCategoryᵒᵖ ⋙ Prod.fst _ _ ⋙ ((Prod.fst _ _).prod'
          (Prod.snd _ _ ⋙ (Pi.eval (fun _ : ↥({k}ᶜ : Set ι) => SimplexCategory) ⟨j, e⟩).op)) ⋙
            indiscreteSubsets =
          (Functor.const SimplexCategoryᵒᵖ).obj
            (indiscreteSubsets.obj (c.1, op (c.2.unop ⟨j, e⟩))) :=
        Functor.ext (fun _ => rfl) fun _ _ _ => by
          simp only [Functor.const_obj_obj, Functor.const_obj_map]
          exact indiscreteSubsets.map_id _
      rw [e']
      exact bijective_comp_of_rezkLocalizingMaps _ s (Or.inl hs)
  · have := full_snd_prod'_fst FinPointed (ι → SimplexCategory)ᵒᵖ
    have := essSurj_snd_prod'_fst FinPointed (ι → SimplexCategory)ᵒᵖ
    exact weakEquivalences_mappingSpacePrecomp_of_externalProducts
      (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ) (Prod.fst FinPointed (ι → SimplexCategory)ᵒᵖ)
      (((Prod.snd _ _).prod' (Prod.fst _ _ ⋙ (Pi.eval (fun _ : ι => SimplexCategory) j).op)) ⋙
        indiscreteSubsets)
      GammaObject.localizingMaps
      (fun c _ _ s hs => bijective_comp_of_gammaLocalizingMaps _
        (fun k l => bijective_indiscreteSubsets_collapse (op (c.unop j)) k l)
        (nonempty_unique_indiscreteSubsets_zero _) s hs) s hs

/-- The sequences of subsets do not see the completeness map in their own direction: the map
from the nerve of the walking isomorphism that names `∅` and `{1}` is not constant. -/
theorem not_weakEquivalences_mappingSpacePrecomp_indiscreteSubsets (ι : Type) (j : ι) :
    ∃ (A B : FinPointed × (ι → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (s : A ⟶ B),
      MorphismProperty.externalProducts
        ((𝟭 FinPointed).prod (Multisimplex.restrict ({j}ᶜ : Set ι)).op)
        (Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙ (Pi.eval (fun _ => SimplexCategory) j).op)
        discreteCorepr SimplicialPresheaf.rezkLocalizingMaps s ∧
      ¬ SSet.weakEquivalences
        (SimplicialPresheaf.mappingSpacePrecomp s (indiscreteSubsetsIn ι j)) := by
  have := full_splitDirection (C := FinPointed) j
  have := essSurj_splitDirection (C := FinPointed) j
  let E := SimplicialPresheaf.discrete.map (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)
  let c : FinPointed × (↥({j}ᶜ : Set ι) → SimplexCategory)ᵒᵖ := (of 1, op fun _ => ⦋0⦌)
  let P := (𝟭 FinPointed).prod (Multisimplex.restrict ({j}ᶜ : Set ι)).op
  let Q := Prod.snd FinPointed (ι → SimplexCategory)ᵒᵖ ⋙
    (Pi.eval (fun _ => SimplexCategory) j).op
  refine ⟨_, _, (P.prod' Q).whiskerLeft (extReprMap c E),
    MorphismProperty.ofHoms.mk (⟨c, ⟨Arrow.mk E, Or.inr (MorphismProperty.ofHoms.mk ())⟩⟩ :
      (FinPointed × (↥({j}ᶜ : Set ι) → SimplexCategory)ᵒᵖ) ×
        {f : Arrow (SimplexCategoryᵒᵖ ⥤ SSet.{0}) //
          SimplicialPresheaf.rezkLocalizingMaps f.hom}), fun h => ?_⟩
  have hb := (bijective_whiskerLeft_extReprMap_comp_iff c
    (((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ indiscreteSubsets) P Q E).1
    ((weakEquivalences_mappingSpacePrecomp_iff _ _).1 h)
  have hb' := (bijective_whiskerRight_comp_iff
    (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso) _).1 hb
  let Z : SSet.{0} := Prod.sectR c SimplexCategoryᵒᵖ ⋙
    ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ indiscreteSubsets
  let f : SSet.coherentIso.{0} ⟶ Prod.sectR c SimplexCategoryᵒᵖ ⋙
      ((Prod.fst _ _ ⋙ Prod.fst _ _).prod' (Prod.snd _ _)) ⋙ indiscreteSubsets :=
    { app := fun n => TypeCat.ofHom fun F =>
        ⟨fun i => cond (WalkingIso.equivBool
          ((show ComposableArrows WalkingIso.{0} n.unop.len from F).obj i))
            (Set.univ : Set (Fin 1)) (∅ : Set (Fin 1)), fun _ _ _ => trivial⟩
      naturality := fun m n θ => by
        refine ConcreteCategory.hom_ext _ _ fun F => Subtype.ext (funext fun i => ?_)
        change _ = subsetGamma.map (𝟙 (of 1)) _
        rw [subsetGamma.map_id]
        rfl }
  obtain ⟨v, hv⟩ := hb'.2 f
  have ev : v = SSet.const (SSet.yonedaEquiv v) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  change SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v = f at hv
  rw [ev, SSet.comp_const] at hv
  have e0 := congrArg (fun φ : SSet.coherentIso.{0} ⟶ Z =>
    (show (relNerve fun _ _ : Set (Fin 1) => True) _⦋0⦌ from
      φ.app (op ⦋0⦌) SSet.coherentIso.x₀).1 0) hv
  have e1 := congrArg (fun φ : SSet.coherentIso.{0} ⟶ Z =>
    (show (relNerve fun _ _ : Set (Fin 1) => True) _⦋0⦌ from
      φ.app (op ⦋0⦌) SSet.coherentIso.x₁).1 0) hv
  simp only [const_app_vertex] at e0 e1
  exact Set.empty_ne_univ (α := Fin 1) (e0.symm.trans e1)

end CategoryTheory.DiscretePresheaf
