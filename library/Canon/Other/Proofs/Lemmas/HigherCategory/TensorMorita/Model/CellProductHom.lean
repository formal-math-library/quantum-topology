import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellFunctorEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellProduct
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.HomString
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelHomProduct

/-!
# Deligne products of bimodule functors as pairs

In the diagram of strings of the Morita 3-category a Deligne product of bimodule functors gives a
string over two points between the pairs of their sources and targets, whose components and
product are the strings of the factors and of the product; products of transformations give
morphisms of these strings that fix all ends.

## Main definitions

* `Canon.BimoduleFunctor.ExternalProduct.moritaPair`: the pair of a product of bimodule functors.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Flake,
Laugwitz, Posur, Projection formulas and induced functors on centers of monoidal categories,
arXiv:2402.10094, Definition A.17; Lischka, Generalised 6j symbols over the category of G-graded
vector spaces, arXiv:2409.09055, Definition 4.13; Heunen, Vicary, Categorical Quantum Mechanics
(lecture notes) (after Segal, 1974).
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type} [Field k]

open LevelCondition TensorMoritaDiagram UnitVect

namespace moritaCondition

variable {P : Type} [Preorder P] {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
  {Ψ : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'} {H : CollageHom C C'}
  (e : CollageProductHom Φ Ψ F G H) (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)
  (hC : C.IsMoritaDiagram) (hΦ : ∀ i j h, IsDeligneProduct k (Φ.functor i j h))
  (hA' : A'.IsMoritaDiagram) (hB' : B'.IsMoritaDiagram)
  (hC' : C'.IsMoritaDiagram) (hΨ : ∀ i j h, IsDeligneProduct k (Ψ.functor i j h))
  (φ : ColourMap 1 2) (p : TwoPart) (hc : twoColour (φ.toFun (fullColour 1)) = some p)
  (hp : (partCollage A B C p).IsMoritaDiagram) (hp' : (partCollage A' B' C' p).IsMoritaDiagram)

include hc in
/-- On one colour the string of a product of morphisms is the string of that colour. -/
theorem restrictStrings_homString_ofProductHom :
    (restrictStrings φ OrderHom.id OrderHom.id).obj
        ((homString (ofProduct Φ hA hB hC hΦ) (ofProduct Ψ hA' hB' hC' hΨ)).obj
          (LevelHom.ofProductHom e)) =
      (homString (ofCollage _ hp) (ofCollage _ hp')).obj
        (LevelHom.ofCollageHom (partHom F G H p)) :=
  (restrictStrings_homString (C := moritaCondition k) (L := ofProduct Φ hA hB hC hΦ)
    (L' := ofProduct Ψ hA' hB' hC' hΨ) _ φ OrderHom.id).trans
    (homString_congr (Subtype.ext (LevelHom.pullback_ofProduct φ p hc))
      (Subtype.ext (LevelHom.pullback_ofProduct φ p hc))
      (LevelHom.pullback_ofProductHom e φ p hc))

include hc in
/-- On one colour the string of a product of icons is the string of that colour. -/
theorem restrictStrings_map_ofProductIcon {F' : CollageHom A A'} {G' : CollageHom B B'}
    {H' : CollageHom C C'} {η : F ⟶ F'} {η' : G ⟶ G'} {ζ : H ⟶ H'}
    (e' : CollageProductHom Φ Ψ F' G' H')
    (he : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      (e.iso h X Y).hom ≫ (ζ.app i j h).app (Φ.obj h X Y) =
        Ψ.map h ((η.app i j h).app X) ((η'.app i j h).app Y) ≫ (e'.iso h X Y).hom) :
    HEq ((restrictStrings φ OrderHom.id OrderHom.id).map
        ((homString (ofProduct Φ hA hB hC hΦ) (ofProduct Ψ hA' hB' hC' hΨ)).map
          (LevelHom.ofProductIcon e e' he)))
      ((homString (ofCollage _ hp) (ofCollage _ hp')).map
        (LevelHom.ofCollageHomFunctor.map (partIcon η η' ζ p))) :=
  (restrictStrings_homString_map (C := moritaCondition k) (L := ofProduct Φ hA hB hC hΦ)
    (L' := ofProduct Ψ hA' hB' hC' hΨ) (LevelHom.ofProductIcon e e' he) φ OrderHom.id).trans
    (homString_map_congr (Subtype.ext (LevelHom.pullback_ofProduct φ p hc))
      (Subtype.ext (LevelHom.pullback_ofProduct φ p hc))
      (LevelHom.pullback_ofProductHom e φ p hc) (LevelHom.pullback_ofProductHom e' φ p hc)
      (LevelHom.pullback_ofProductIcon e φ p e' he hc))

end moritaCondition

namespace BimoduleFunctor.ExternalProduct

variable {C C' P D D' Q : FiniteTensorCat.{0, 0, 1} k}
  {eC : FiniteTensorCat.ExternalProduct C C' P} {eD : FiniteTensorCat.ExternalProduct D D' Q}
  {M N : FiniteBimoduleCat.{0, 0, 1} k C.carrier D.carrier}
  {M' N' : FiniteBimoduleCat.{0, 0, 1} k C'.carrier D'.carrier}
  {R S : FiniteBimoduleCat.{0, 0, 1} k P.carrier Q.carrier}
  {eM : FiniteBimoduleCat.ExternalProduct eC eD M M' R}
  {eN : FiniteBimoduleCat.ExternalProduct eC eD N N' S}
  {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier}
  {F' G' : BimoduleFunctor k C'.carrier D'.carrier M'.carrier N'.carrier}
  {H K : BimoduleFunctor k P.carrier Q.carrier R.carrier S.carrier}
  (h : BimoduleFunctor.ExternalProduct eM eN F F' H)
  (h' : BimoduleFunctor.ExternalProduct eM eN G G' K)

/-- The pair of a Deligne product of bimodule functors. -/
def moritaPair : (moritaStrings k).cat 2 1 1 :=
  (homString eM.moritaPairLevel eN.moritaPairLevel).obj
    (LevelHom.ofProductHom h.collageProductHom)

/-- The first component of the pair is the first factor. -/
theorem moritaPair_fst :
    ((moritaStrings k).restrGamma fstMap 1 1).obj h.moritaPair = (M.moritaFunctor N).obj F :=
  moritaCondition.restrictStrings_homString_ofProductHom h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour fstMap) .fst twoColour_fstMap M.isMoritaDiagram_collage
    N.isMoritaDiagram_collage

/-- The second component of the pair is the second factor. -/
theorem moritaPair_snd :
    ((moritaStrings k).restrGamma sndMap 1 1).obj h.moritaPair = (M'.moritaFunctor N').obj F' :=
  moritaCondition.restrictStrings_homString_ofProductHom h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour sndMap) .snd twoColour_sndMap M'.isMoritaDiagram_collage
    N'.isMoritaDiagram_collage

/-- The product of the pair is the Deligne product. -/
theorem moritaPair_mul :
    ((moritaStrings k).restrGamma mulMap 1 1).obj h.moritaPair = (R.moritaFunctor S).obj H :=
  moritaCondition.restrictStrings_homString_ofProductHom h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour mulMap) .both twoColour_mulMap R.isMoritaDiagram_collage
    S.isMoritaDiagram_collage

/-- The pair starts at the pair of the sources. -/
theorem moritaPair_source :
    ((moritaStrings k).restrB 2 1 (SimplexCategory.δ 1)).obj h.moritaPair = eM.moritaPair :=
  homString_source _

/-- The pair ends at the pair of the targets. -/
theorem moritaPair_target :
    ((moritaStrings k).restrB 2 1 (SimplexCategory.δ 0)).obj h.moritaPair = eN.moritaPair :=
  homString_target _

/-- The pair over the source of the edge is degenerate. -/
theorem moritaPair_left :
    ((moritaStrings k).restrA 2 (SimplexCategory.δ 1) 1).obj h.moritaPair =
      ((moritaStrings k).restrB 2 0 (SimplexCategory.σ 0)).obj eC.moritaPair := by
  refine (restrictStrings_homString (C := moritaCondition k) (L := eM.moritaPairLevel)
    (L' := eN.moritaPairLevel) _ (ColourMap.id 2) (SimplexCategory.δ 1).toOrderHom).trans ?_
  refine (homString_congr (L₀' := eC.moritaPairLevel) (L₁' := eC.moritaPairLevel)
    (F' := LevelHom.id _) ?_ ?_ ?_).trans (homString_id _)
  · exact moritaCondition.pullback_ofProduct_id eM.collageProduct _ _ _ _ _ _ _ _ _
      M.collage_source M'.collage_source R.collage_source eM.collageProduct_source
  · exact moritaCondition.pullback_ofProduct_id eN.collageProduct _ _ _ _ _ _ _ _ _
      N.collage_source N'.collage_source S.collage_source eN.collageProduct_source
  · refine (LevelHom.pullback_id_ofProductHom _ _).trans
      (LevelHom.heq_ofProductHom_id (h.collageProductHom.restrict _) M.collage_source
        M'.collage_source R.collage_source N.collage_source N'.collage_source S.collage_source
        eM.collageProduct_source eN.collageProduct_source (M.collageMap_source N F)
        (M'.collageMap_source N' F') (R.collageMap_source S H) ?_)
    intro i j hij X Y
    fin_cases i; fin_cases j
    exact heq_of_eq (h.collageProductHom_source X Y)

/-- The pair over the target of the edge is degenerate. -/
theorem moritaPair_right :
    ((moritaStrings k).restrA 2 (SimplexCategory.δ 0) 1).obj h.moritaPair =
      ((moritaStrings k).restrB 2 0 (SimplexCategory.σ 0)).obj eD.moritaPair := by
  refine (restrictStrings_homString (C := moritaCondition k) (L := eM.moritaPairLevel)
    (L' := eN.moritaPairLevel) _ (ColourMap.id 2) (SimplexCategory.δ 0).toOrderHom).trans ?_
  refine (homString_congr (L₀' := eD.moritaPairLevel) (L₁' := eD.moritaPairLevel)
    (F' := LevelHom.id _) ?_ ?_ ?_).trans (homString_id _)
  · exact moritaCondition.pullback_ofProduct_id eM.collageProduct _ _ _ _ _ _ _ _ _
      M.collage_target M'.collage_target R.collage_target eM.collageProduct_target
  · exact moritaCondition.pullback_ofProduct_id eN.collageProduct _ _ _ _ _ _ _ _ _
      N.collage_target N'.collage_target S.collage_target eN.collageProduct_target
  · refine (LevelHom.pullback_id_ofProductHom _ _).trans
      (LevelHom.heq_ofProductHom_id (h.collageProductHom.restrict _) M.collage_target
        M'.collage_target R.collage_target N.collage_target N'.collage_target S.collage_target
        eM.collageProduct_target eN.collageProduct_target (M.collageMap_target N F)
        (M'.collageMap_target N' F') (R.collageMap_target S H) ?_)
    intro i j hij X Y
    fin_cases i; fin_cases j
    exact heq_of_eq (h.collageProductHom_target X Y)

variable {η : F ⟶ G} {η' : F' ⟶ G'} {ζ : H ⟶ K} (hζ : h.IsExternalTransformation h' η η' ζ)

/-- The morphism of pairs of a product of transformations. -/
def moritaPairMap : h.moritaPair ⟶ h'.moritaPair :=
  (homString eM.moritaPairLevel eN.moritaPairLevel).map
    (LevelHom.ofProductIcon h.collageProductHom h'.collageProductHom
      fun l X Y ↦ h.collageProductHom_iso_comm h' hζ l X Y)

/-- The icon of a product of transformations has identity components over the two points of the
edge. -/
theorem cellApp_ofProductIcon (U : Fin 2 → Bool) (i : Fin ((⦋1⦌ : SimplexCategory).len + 1))
    (hi : i ≤ i)
    (X : ((LevelData.ofProduct eM.collageProduct).collage U).Cell i i hi) :
    HEq (LevelHom.Icon.cellApp (LevelHom.ofProductIcon h.collageProductHom h'.collageProductHom
        fun l X Y ↦ h.collageProductHom_iso_comm h' hζ l X Y) U hi X)
      (𝟙 ((((LevelHom.ofProductHom h.collageProductHom).hom U).app i i hi).obj X)) := by
  revert X
  change ∀ X, HEq (((twoIcon ((M.collageMap N).map η) ((M'.collageMap N').map η')
      ((R.collageMap S).map ζ) (twoColour U)).app i i hi).app X)
    (𝟙 (((twoHom ((M.collageMap N).obj F) ((M'.collageMap N').obj F') ((R.collageMap S).obj H)
      (twoColour U)).app i i hi).obj X))
  generalize twoColour U = c
  obtain _ | _ | _ | _ := c
  · exact fun X ↦ HEq.rfl
  all_goals
    intro X
    fin_cases i <;> exact HEq.rfl

/-- The first component of the morphism of pairs is the first factor. -/
theorem moritaPairMap_fst :
    HEq (((moritaStrings k).restrGamma fstMap 1 1).map (h.moritaPairMap h' hζ))
      ((M.moritaFunctor N).map η) :=
  moritaCondition.restrictStrings_map_ofProductIcon h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour fstMap) .fst twoColour_fstMap M.isMoritaDiagram_collage
    N.isMoritaDiagram_collage h'.collageProductHom _

/-- The second component of the morphism of pairs is the second factor. -/
theorem moritaPairMap_snd :
    HEq (((moritaStrings k).restrGamma sndMap 1 1).map (h.moritaPairMap h' hζ))
      ((M'.moritaFunctor N').map η') :=
  moritaCondition.restrictStrings_map_ofProductIcon h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour sndMap) .snd twoColour_sndMap M'.isMoritaDiagram_collage
    N'.isMoritaDiagram_collage h'.collageProductHom _

/-- The product of the morphism of pairs is the product of the transformations. -/
theorem moritaPairMap_mul :
    HEq (((moritaStrings k).restrGamma mulMap 1 1).map (h.moritaPairMap h' hζ))
      ((R.moritaFunctor S).map ζ) :=
  moritaCondition.restrictStrings_map_ofProductIcon h.collageProductHom _ _ _ _ _ _ _ _
    (SegalGamma.colour mulMap) .both twoColour_mulMap R.isMoritaDiagram_collage
    S.isMoritaDiagram_collage h'.collageProductHom _

/-- The morphism of pairs fixes all ends. -/
theorem moritaPairMap_fixesEnds (i : Fin 2) :
    HEq (((moritaStrings k).restrA 2 (SimplexCategory.δ i) 1).map (h.moritaPairMap h' hζ))
        (𝟙 (((moritaStrings k).restrA 2 (SimplexCategory.δ i) 1).obj h.moritaPair)) ∧
      HEq (((moritaStrings k).restrB 2 1 (SimplexCategory.δ i)).map (h.moritaPairMap h' hζ))
        (𝟙 (((moritaStrings k).restrB 2 1 (SimplexCategory.δ i)).obj h.moritaPair)) := by
  fin_cases i <;> refine ⟨?_, ?_⟩
  · refine heq_stringIncl_map (C := moritaCondition k) _
      (h.moritaPair_right.trans h'.moritaPair_right.symm) ?_
    intro β γ l U a b hab X
    fin_cases β <;> fin_cases γ <;> (try exact absurd l (by decide))
    · exact HEq.rfl
    · fin_cases a; fin_cases b
      exact h.cellApp_ofProductIcon h' hζ U _ _ X
    · exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      (h.moritaPair_target.trans h'.moritaPair_target.symm) ?_
    intro β γ l U a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      (h.moritaPair_left.trans h'.moritaPair_left.symm) ?_
    intro β γ l U a b hab X
    fin_cases β <;> fin_cases γ <;> (try exact absurd l (by decide))
    · exact HEq.rfl
    · fin_cases a; fin_cases b
      exact h.cellApp_ofProductIcon h' hζ U _ _ X
    · exact HEq.rfl
  · refine heq_stringIncl_map (C := moritaCondition k) _
      (h.moritaPair_source.trans h'.moritaPair_source.symm) ?_
    intro β γ l U a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl

end BimoduleFunctor.ExternalProduct

end Canon

end
