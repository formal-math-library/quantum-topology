/-
The 3-morphisms of the part on the finite tensor categories are the transformations.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.EndTransformations
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.WrittenStrings
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ModificationDiagrams
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ThreeMorphisms

/-!
# Transformations of bimodule functors as 3-morphisms

Let a natural family of maps write strings.  The 3-morphisms between the images of two bimodule
functors are the images of the transformations between them, one for each, and they form a discrete
space.

## Main results

* `Supplements.existsUnique_functorTrans_map`: the modifications of transformations.
* `Supplements.WritesStrings.bijective_transformation`: the components are the transformations.
* `Supplements.WritesStrings.isWeakEquivalence_component`: the components are contractible.
-/

universe w u

noncomputable section

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat HigherCat.Bridge
open Canon.GammaSpace Canon.MultiSimplicialSpace Published2.DuskinNerve
open BraidedDualizability.BrTensModel.Small (UTrans)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Points
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictFunctor)
open Canon (MultiSimplex)

namespace Supplements

section Levels

/-- The map of first powers that a map of diagrams over finite pointed sets gives. -/
def levelMap {T Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} (i : T ⟶ Y) :
    (toGammaSpace T).level 1 ⟶ Y.obj (1 : ℕ) where
  app K := (i.app (1 : ℕ)).app K
  naturality K K' w := by
    rw [toGammaSpace_level_map]
    exact (i.app (1 : ℕ)).naturality w

/-- The inclusion of the part on the finite tensor categories is injective. -/
theorem mono_levelMap_inclusion {k : Type w} [Field k] [PerfectField k]
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (K : (MultiSimplex 3)ᵒᵖ) :
    Mono ((levelMap (tensorPart.inclusion ι)).app K) := by
  have (l : SimplexCategoryᵒᵖ) : Mono ((((tensorPart.inclusion ι).app (1 : ℕ)).app K).app l) :=
    (mono_iff_injective _).2 ((isComponentInclusion_tensorPart ι (1 : ℕ) K).injective l)
  exact NatTrans.mono_of_mono_app (((tensorPart.inclusion ι).app (1 : ℕ)).app K)

end Levels

variable {k : Type w} [Field k] {C D : Canon.FiniteTensorCat.{w, w, w + 1} k}
  {M N : Canon.FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}

section Functors

variable (M N) in
/-- The transformations of level diagrams, and the modifications of these, that bimodule functors
and their transformations give. -/
abbrev functorTrans : Canon.BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier ⥤
    (levelDiagram (chainPlaces.{w + 2} 1) M.moritaLevel.1 ⟶
      levelDiagram (chainPlaces.{w + 2} 1) N.moritaLevel.1) :=
  moritaHom M N ⋙ Points.levelTrans (chainPlaces 1) _ _

variable {F G : Canon.BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}

/-- The icon of a transformation is an identity over the ends. -/
theorem isEndsIcon_moritaHom_map (t : F ⟶ G) : IsEndsIcon ((moritaHom M N).map t) :=
  isEndsIcon_of_fixesEnds (fun i => by
    fin_cases i
    · exact (M.moritaFunctor_right N F).trans (M.moritaFunctor_right N G).symm
    · exact (M.moritaFunctor_left N F).trans (M.moritaFunctor_left N G).symm)
    (M.moritaFunctor_fixesEnds N t)

/-- The modification of a transformation is an identity at the ends. -/
theorem exists_restrictFunctor_map_eq (t : F ⟶ G) (i : Fin 2) :
    ∃ h, (restrictFunctor (endMap i) _ _).map ((functorTrans M N).map t) = eqToHom h :=
  exists_map_eq_eqToHom (P := endFunctor M.moritaLevel.1 N.moritaLevel.1 i)
    (levelTrans_comp_restrictFunctor (SimplexCategory.δ i) _ _) (endFunctor_moritaHom F G i)
      ((heq_id_iff _).1 (isEndsIcon_moritaHom_map t i))

/-- The modifications that are identities at the ends are those of transformations, each of exactly
one. -/
theorem existsUnique_functorTrans_map {γ : (functorTrans M N).obj F ⟶ (functorTrans M N).obj G}
    (hγ : ∀ i, ∃ h, (restrictFunctor (endMap i) _ _).map γ = eqToHom h) :
    ∃! t : F ⟶ G, (functorTrans M N).map t = γ := by
  have h₁ := full_levelTrans M.moritaLevel.2.1 M.moritaLevel.2.2 N.moritaLevel.2.2
  have h₂ := faithful_levelTrans M.moritaLevel.2.1 M.moritaLevel.2.2 N.moritaLevel.2.2
  let Φ₀ (i : Fin 2) : Canon.LevelHom
      (M.moritaLevel.1.pullback (Canon.ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
      (N.moritaLevel.1.pullback (Canon.ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ⥤
        (restrictObj (endMap i) (levelDiagram (chainPlaces.{w + 2} 1) M.moritaLevel.1) ⟶
          restrictObj (endMap i) (levelDiagram (chainPlaces.{w + 2} 1) N.moritaLevel.1)) :=
    pullbackTrans (SimplexCategory.δ i) _ _
  have h₃ (i : Fin 2) : (Φ₀ i).Faithful := faithful_pullbackTrans (SimplexCategory.δ i)
    M.moritaLevel.2.1 M.moritaLevel.2.2 N.moritaLevel.2.2
  exact existsUnique_map_moritaHom (r := fun i => restrictFunctor (endMap i) _ _) (Φ₀ := Φ₀)
    (fun i => levelTrans_comp_restrictFunctor (SimplexCategory.δ i) _ _) hγ

/-- The chain of icons of strings of a transformation. -/
abbrev transString (t : F ⟶ G) : Fin ((⦋1⦌ : SimplexCategory).len + 1) ⥤
    (Canon.moritaCondition k).StringsWith ![M.moritaLevel, N.moritaLevel] :=
  ComposableArrows.mk₁ ((moritaHom M N).map t) ⋙
    Canon.LevelString.ofHomFunctor (W := fun i => (![M.moritaLevel, N.moritaLevel] i).1)

open MonoidalCategory in
variable (F G) in
/-- There is a transformation between any two bimodule functors, namely zero. -/
theorem nonempty_transformation : Nonempty (F ⟶ G) := by
  refine ⟨⟨{ app _ := 0, naturality := by simp }, fun c m => ?_, fun m d => ?_⟩⟩
  · have := (Canon.BimoduleCategory.left_actionLeft (k := k) (D := D.carrier)
      (M := N.carrier) c).additive
    have h : MonoidalLeftActionStruct.actionHomRight c
        (0 : F.toFunctor.obj m ⟶ G.toFunctor.obj m) = 0 :=
      (MonoidalLeftAction.actionLeft N.carrier c).map_zero _ _
    simp [h]
  · have := (Canon.BimoduleCategory.right_actionRight (k := k) (C := C.carrier)
      (M := N.carrier) d).additive
    have h : MonoidalRightActionStruct.actionHomLeft
        (0 : F.toFunctor.obj m ⟶ G.toFunctor.obj m) d = 0 :=
      (MonoidalRightAction.actionRight N.carrier d).map_zero _ _
    simp [h]

end Functors

namespace WritesStrings

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι)
  [PerfectField k] {U : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace Y)}
  (hU : WritesStrings ι U)
  {F G : ULift.{w + 2} (Canon.BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)}

include hU

/-- The diagram of the image of a transformation is that of its modification. -/
theorem curry_threeDiagram (t : ULift.{w + 2} (F.down ⟶ G.down)) :
    curry (threeDiagram (levelMap (tensorPart.inclusion ι) ≫ ι.app (1 : ℕ))
      ((((hU.cellImages hι).2 C D).2 M N).2 F G t)) =
        arrowDiagram (Chains.ofChain (ComposableArrows.mk₁ ((functorTrans M N).map t.down))) := by
  have h : transString t.down ⋙
      Canon.LevelCondition.stringIncl ![M.moritaLevel, N.moritaLevel] =
        stringChain ((normalMoritaCellData k).cells.anchor.transformation t.down).1.1.1.1 :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hn : ∀ i, IsNormal ((transString t.down).obj i) :=
    isNormal_of_comp_eq (K := triple ⦋1⦌ ⦋1⦌ ⦋1⦌) (X := transString t.down) h
  refine (congrArg curry (hU.partDiagram_eq hι _ h hn)).trans
    ((curry_stringDiagramOver (chainPlaces 1) (transString t.down) hn).trans
      (congrArg (fun F => arrowDiagram (Chains.ofChain F)) ?_))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (F G)

/-- The images of different transformations are different. -/
theorem transformation_injective :
    Function.Injective ((((hU.cellImages hι).2 C D).2 M N).2 F G) := by
  intro t t' h
  have e := eq_of_arrowDiagram_ofChain ((hU.curry_threeDiagram hι t).symm.trans ((congrArg (fun z =>
    curry (threeDiagram (levelMap (tensorPart.inclusion ι) ≫ ι.app (1 : ℕ)) z)) h).trans
      (hU.curry_threeDiagram hι t')))
  have e' : (functorTrans M N).map t.down = (functorTrans M N).map t'.down :=
    eq_of_heq (congr_arg_heq (fun F : ComposableArrows _ 1 => F.map' 0 1) e)
  exact ULift.down_injective ((existsUnique_functorTrans_map
    (exists_restrictFunctor_map_eq t.down)).unique rfl e'.symm)

/-- **The 3-morphisms** between the images of two functors are the images of transformations. -/
theorem transformation_surjective :
    Function.Surjective ((((hU.cellImages hι).2 C D).2 M N).2 F G) := by
  intro z
  obtain ⟨t₀⟩ := nonempty_transformation F.down G.down
  let z₀ := (((hU.cellImages hι).2 C D).2 M N).2 F G ⟨t₀⟩
  obtain ⟨γ, hγ, hγ'⟩ := exists_curry_eq_mk₁ (hU.curry_threeDiagram hι (F := F) (G := G) ⟨t₀⟩)
    (eval_threeDiagram_eq _ z z₀) (comap_inclAt_threeDiagram_eq _ z z₀ 0)
    (comap_inclAt_threeDiagram_eq _ z z₀ 1)
  obtain ⟨t, rfl, -⟩ := existsUnique_functorTrans_map fun i =>
    let ⟨h, h'⟩ := exists_restrictFunctor_map_eq t₀ i
    ⟨h, (hγ' (endMap i) (comap_endMap_threeDiagram_eq _ z z₀ i)).trans h'⟩
  exact ⟨⟨t⟩, eq_of_threeDiagram_eq hι mono_levelMap_inclusion (Chains.ext_of_curry
    (eval_threeDiagram_eq _ _ z) ((hU.curry_threeDiagram hι ⟨t⟩).trans hγ.symm))⟩

/-- **The components of the space of 3-morphisms between the images of two functors** are the
transformations. -/
theorem bijective_transformation :
    Function.Bijective fun t => SSet.π₀.mk ((((hU.cellImages hι).2 C D).2 M N).2 F G t) := by
  refine ⟨fun t t' h => hU.transformation_injective hι F G
    (threeMorphism_eq_of_π₀_eq hι mono_levelMap_inclusion h), fun z => ?_⟩
  obtain ⟨z, rfl⟩ := z.mk_surjective
  obtain ⟨t, rfl⟩ := hU.transformation_surjective hι F G z
  exact ⟨t, rfl⟩

/-- **The components of the space of 3-morphisms** are contractible. -/
theorem isWeakEquivalence_component (t : ULift.{w + 2} (F.down ⟶ G.down)) :
    Canon.IsWeakEquivalence (Limits.terminal.from (Canon.componentsSubcomplex _
      {SSet.π₀.mk ((((hU.cellImages hι).2 C D).2 M N).2 F G t)} : SSet)) :=
  isWeakEquivalence_threeMorphism hι mono_levelMap_inclusion _

end WritesStrings

end Supplements
