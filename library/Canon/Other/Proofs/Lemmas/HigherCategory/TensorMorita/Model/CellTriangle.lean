import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CellHorizontal
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.HomString

/-!
# Composites of bimodule categories and horizontal composites as strings

A relative tensor product of finite bimodule categories gives the constant string at the diagram
of its collage on `[2]`, a horizontal composite of bimodule functors the string of length `1` of
its morphism of collages, and a horizontal transformation a morphism of these strings fixing both
ends; their faces are the strings of the three categories, functors and transformations.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type} [Field k]

namespace LevelHom

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- Icons with equal ends and equal components are equal. -/
theorem icon_heq_of_app {m : ℕ} {L L' M M' : LevelData k m P} (eL : L = M) (eL' : L' = M')
    {F G : LevelHom L L'} {F' G' : LevelHom M M'} (hF : HEq F F') (hG : HEq G G') {η : F ⟶ G}
    {θ : F' ⟶ G'} (w : ∀ S, HEq (η.app S) (θ.app S)) : HEq η θ := by
  subst eL eL'
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (LevelHom.hom_ext fun S ↦ eq_of_heq (w S))

/-- Extensions of equal icons between equal collages are equal. -/
theorem heq_map_ofCollageHomFunctor {B₀ B₁ B₀' B₁' : Collage k P} (h₀ : B₀ = B₀') (h₁ : B₁ = B₁')
    {F G : CollageHom B₀ B₁} {F' G' : CollageHom B₀' B₁'} (hF : HEq F F') (hG : HEq G G')
    {η : F ⟶ G} {η' : F' ⟶ G'} (h : HEq η η') :
    HEq (ofCollageHomFunctor.map η) (ofCollageHomFunctor.map η') := by
  subst h₀ h₁
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq h
  rfl

/-- The extension of an icon restricts to that of the restricted icon. -/
theorem pullback_map_ofCollageHomFunctor {B B' : Collage k P} {F G : CollageHom B B'}
    (η : F ⟶ G) (f : Q →o P) :
    HEq ((pullbackFunctor (ColourMap.id 1) f).map (ofCollageHomFunctor.map η))
      (ofCollageHomFunctor.map ((CollageHom.restrictFunctor f).map η)) := by
  refine icon_heq_of_app (LevelData.pullback_id_ofCollage B f)
    (LevelData.pullback_id_ofCollage B' f) (pullback_ofCollageHom F f) (pullback_ofCollageHom G f)
    fun S ↦ ?_
  change HEq ((CollageHom.restrictFunctor f).map (UnitVect.colourIcon η (S 0)))
    (UnitVect.colourIcon ((CollageHom.restrictFunctor f).map η) (S 0))
  cases S 0 <;> rfl

end LevelHom

namespace LevelCondition

variable {C : LevelCondition k} {m : ℕ} {P : Type} [Preorder P] {L L' : C.Obj m P}

/-- The morphism of strings of an icon is the identity at both ends. -/
theorem homString_map_ends {F F' : LevelHom L.1 L'.1} (η : F ⟶ F') (i : Fin 2) :
    HEq ((restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ i).toOrderHom).map
        ((homString L L').map η))
      (𝟙 ((restrictStrings (ColourMap.id m) OrderHom.id (SimplexCategory.δ i).toOrderHom).obj
        ((homString L L').obj F))) := by
  fin_cases i
  · refine heq_stringIncl_map _ ((homString_target F).trans (homString_target F').symm) ?_
    intro β γ le S a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl
  · refine heq_stringIncl_map _ ((homString_source F).trans (homString_source F').symm) ?_
    intro β γ le S a b hab X
    fin_cases β; fin_cases γ
    exact HEq.rfl

end LevelCondition

namespace moritaCondition

open LevelCondition

variable {P Q : Type} [Preorder P] [Preorder Q] {B B' : Collage k P} {X X' : Collage k Q}
  (hB : B.IsMoritaDiagram) (hB' : B'.IsMoritaDiagram) (hX : X.IsMoritaDiagram)
  (hX' : X'.IsMoritaDiagram) {f : Q →o P} (e : B.restrict f = X) (e' : B'.restrict f = X')

/-- The diagram of a collage restricts to that of a face. -/
theorem pullback_eq_of_restrict {B : Collage k P} {X : Collage k Q} (hB : B.IsMoritaDiagram)
    (hX : X.IsMoritaDiagram) {f : Q →o P} (e : B.restrict f = X) :
    (ofCollage B hB).pullback (ColourMap.id 1) f = ofCollage X hX := by
  subst e
  exact pullback_ofCollage B hB f hX

include e e'

/-- The string of a morphism of collages restricts to that of a face. -/
theorem restrict_homString {F : CollageHom B B'} {K : CollageHom X X'}
    (hK : HEq (F.restrict f) K) :
    (restrictStrings (C := moritaCondition k) (ColourMap.id 1) f OrderHom.id).obj
        ((homString (ofCollage B hB) (ofCollage B' hB')).obj (LevelHom.ofCollageHom F)) =
      (homString (ofCollage X hX) (ofCollage X' hX')).obj (LevelHom.ofCollageHom K) := by
  have hF : HEq ((LevelHom.ofCollageHom F).pullback (ColourMap.id 1) f)
      (LevelHom.ofCollageHom K) :=
    (LevelHom.pullback_ofCollageHom F f).trans (LevelHom.heq_ofCollageHom e e' hK)
  refine (restrictStrings_homString (C := moritaCondition k) (L := ofCollage B hB)
    (L' := ofCollage B' hB') (LevelHom.ofCollageHom F) (ColourMap.id 1) f).trans ?_
  exact homString_congr (L₀' := ofCollage X hX) (L₁' := ofCollage X' hX')
    (pullback_eq_of_restrict hB hX e) (pullback_eq_of_restrict hB' hX' e')
    (F' := LevelHom.ofCollageHom K) hF

/-- The morphism of strings of an icon of collages restricts to that of a face. -/
theorem restrict_map_homString {F G : CollageHom B B'} {K K₁ : CollageHom X X'}
    (hK : HEq (F.restrict f) K) (hK₁ : HEq (G.restrict f) K₁) {v : F ⟶ G} {w : K ⟶ K₁}
    (hw : HEq ((CollageHom.restrictFunctor f).map v) w) :
    HEq ((restrictStrings (C := moritaCondition k) (ColourMap.id 1) f OrderHom.id).map
        ((homString (ofCollage B hB) (ofCollage B' hB')).map (LevelHom.ofCollageHomFunctor.map v)))
      ((homString (ofCollage X hX) (ofCollage X' hX')).map
        (LevelHom.ofCollageHomFunctor.map w)) := by
  have hv : HEq ((LevelHom.pullbackFunctor (ColourMap.id 1) f).map
      (LevelHom.ofCollageHomFunctor.map v)) (LevelHom.ofCollageHomFunctor.map w) :=
    (LevelHom.pullback_map_ofCollageHomFunctor v f).trans
      (LevelHom.heq_map_ofCollageHomFunctor e e' hK hK₁ hw)
  refine (restrictStrings_homString_map (C := moritaCondition k) (L := ofCollage B hB)
    (L' := ofCollage B' hB') (F := LevelHom.ofCollageHom F) (G := LevelHom.ofCollageHom G)
    (LevelHom.ofCollageHomFunctor.map v) (ColourMap.id 1) f).trans ?_
  exact homString_map_congr (L₀' := ofCollage X hX) (L₁' := ofCollage X' hX')
    (pullback_eq_of_restrict hB hX e) (pullback_eq_of_restrict hB' hX' e')
    (F' := LevelHom.ofCollageHom K) (G' := LevelHom.ofCollageHom K₁)
    ((LevelHom.pullback_ofCollageHom F f).trans (LevelHom.heq_ofCollageHom e e' hK))
    ((LevelHom.pullback_ofCollageHom G f).trans (LevelHom.heq_ofCollageHom e e' hK₁))
    (η' := LevelHom.ofCollageHomFunctor.map w) hv

end moritaCondition

open LevelCondition

namespace BimoduleBalancedFunctor

variable {C D E : FiniteTensorCat.{0, 0, 1} k}
  {M : FiniteBimoduleCat.{0, 0, 1} k C.carrier D.carrier}
  {N : FiniteBimoduleCat.{0, 0, 1} k D.carrier E.carrier}
  {R : FiniteBimoduleCat.{0, 0, 1} k C.carrier E.carrier}
  (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)
  (hB : B.toBalancedFunctor.IsRelativeTensor)

/-- The diagram on a triangle of a relative tensor product of bimodule categories. -/
def moritaLevel : (moritaCondition k).Obj 1 (Fin ((⦋2⦌ : SimplexCategory).len + 1)) :=
  moritaCondition.ofCollage B.collage (B.isMoritaDiagram_collage hB)

/-- The triangle of a relative tensor product of bimodule categories. -/
def moritaTriangle : (moritaStrings k).cat 1 2 0 :=
  constString (B.moritaLevel hB)

/-- The faces of the triangle are the edges of the three bimodule categories. -/
theorem moritaTriangle_faces :
    ((moritaStrings k).restrA 1 (SimplexCategory.δ 2) 0).obj (B.moritaTriangle hB) = M.moritaEdge ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 0).obj (B.moritaTriangle hB) =
        N.moritaEdge ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 0).obj (B.moritaTriangle hB) =
        R.moritaEdge :=
  ⟨congrArg (constString (R := Fin 1)) (moritaCondition.pullback_eq_of_restrict
      (f := (SimplexCategory.δ 2).toOrderHom) (B.isMoritaDiagram_collage hB)
      M.isMoritaDiagram_collage B.collage_first),
    congrArg (constString (R := Fin 1)) (moritaCondition.pullback_eq_of_restrict
      (f := (SimplexCategory.δ 0).toOrderHom) (B.isMoritaDiagram_collage hB)
      N.isMoritaDiagram_collage B.collage_second),
    congrArg (constString (R := Fin 1)) (moritaCondition.pullback_eq_of_restrict
      (f := (SimplexCategory.δ 1).toOrderHom) (B.isMoritaDiagram_collage hB)
      R.isMoritaDiagram_collage B.collage_composed)⟩

end BimoduleBalancedFunctor

namespace BimoduleFunctor.HorizontalComposite

variable {C D E : FiniteTensorCat.{0, 0, 1} k}
  {M M' : FiniteBimoduleCat.{0, 0, 1} k C.carrier D.carrier}
  {N N' : FiniteBimoduleCat.{0, 0, 1} k D.carrier E.carrier}
  {R R' : FiniteBimoduleCat.{0, 0, 1} k C.carrier E.carrier}
  {B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier}
  {B' : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M'.carrier N'.carrier R'.carrier}
  {F F₁ : BimoduleFunctor k C.carrier D.carrier M.carrier M'.carrier}
  {G G₁ : BimoduleFunctor k D.carrier E.carrier N.carrier N'.carrier}
  {H H₁ : BimoduleFunctor k C.carrier E.carrier R.carrier R'.carrier}
  (h : BimoduleFunctor.HorizontalComposite B B' F G H)

/-- The string of a horizontal composite of bimodule functors. -/
def moritaSquare : (moritaStrings k).cat 1 2 1 :=
  (homString (B.moritaLevel h.source_isRelativeTensor)
    (B'.moritaLevel h.target_isRelativeTensor)).obj (LevelHom.ofCollageHom h.collageMap)

/-- The string of a horizontal composite has the two triangles at its ends and the strings of the
three functors as faces. -/
theorem moritaSquare_faces :
    ((moritaStrings k).restrB 1 2 (SimplexCategory.δ 1)).obj h.moritaSquare =
        B.moritaTriangle h.source_isRelativeTensor ∧
      ((moritaStrings k).restrB 1 2 (SimplexCategory.δ 0)).obj h.moritaSquare =
        B'.moritaTriangle h.target_isRelativeTensor ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 2) 1).obj h.moritaSquare =
        (M.moritaFunctor M').obj F ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj h.moritaSquare =
        (N.moritaFunctor N').obj G ∧
      ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj h.moritaSquare =
        (R.moritaFunctor R').obj H :=
  ⟨homString_source _, homString_target _,
    moritaCondition.restrict_homString (f := (SimplexCategory.δ 2).toOrderHom)
      (B.isMoritaDiagram_collage h.source_isRelativeTensor)
      (B'.isMoritaDiagram_collage h.target_isRelativeTensor) M.isMoritaDiagram_collage
      M'.isMoritaDiagram_collage B.collage_first B'.collage_first h.collageMap_first,
    moritaCondition.restrict_homString (f := (SimplexCategory.δ 0).toOrderHom)
      (B.isMoritaDiagram_collage h.source_isRelativeTensor)
      (B'.isMoritaDiagram_collage h.target_isRelativeTensor) N.isMoritaDiagram_collage
      N'.isMoritaDiagram_collage B.collage_second B'.collage_second h.collageMap_second,
    moritaCondition.restrict_homString (f := (SimplexCategory.δ 1).toOrderHom)
      (B.isMoritaDiagram_collage h.source_isRelativeTensor)
      (B'.isMoritaDiagram_collage h.target_isRelativeTensor) R.isMoritaDiagram_collage
      R'.isMoritaDiagram_collage B.collage_composed B'.collage_composed h.collageMap_composed⟩

/-- A horizontal transformation gives a morphism of the strings, fixing the two triangles and with
those of the three transformations as faces. -/
theorem exists_moritaSquare_hom (h₁ : BimoduleFunctor.HorizontalComposite B B' F₁ G₁ H₁)
    {η : F ⟶ F₁} {θ : G ⟶ G₁} {ζ : H ⟶ H₁} (ht : h.IsHorizontalTransformation h₁ η θ ζ) :
    ∃ u : h.moritaSquare ⟶ h₁.moritaSquare,
      HEq (((moritaStrings k).restrA 1 (SimplexCategory.δ 2) 1).map u)
          ((M.moritaFunctor M').map η) ∧
        HEq (((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).map u)
          ((N.moritaFunctor N').map θ) ∧
        HEq (((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).map u)
          ((R.moritaFunctor R').map ζ) ∧
        ∀ i : Fin 2, HEq (((moritaStrings k).restrB 1 2 (SimplexCategory.δ i)).map u)
          (𝟙 (((moritaStrings k).restrB 1 2 (SimplexCategory.δ i)).obj h.moritaSquare)) := by
  obtain ⟨v, v₁, v₂, v₃⟩ := exists_icon h ht
  refine ⟨(homString (B.moritaLevel h.source_isRelativeTensor)
      (B'.moritaLevel h.target_isRelativeTensor)).map (LevelHom.ofCollageHomFunctor.map v),
    moritaCondition.restrict_map_homString (f := (SimplexCategory.δ 2).toOrderHom)
      (B.isMoritaDiagram_collage h.source_isRelativeTensor)
      (B'.isMoritaDiagram_collage h.target_isRelativeTensor) M.isMoritaDiagram_collage
      M'.isMoritaDiagram_collage B.collage_first B'.collage_first h.collageMap_first
      h₁.collageMap_first v₁,
    moritaCondition.restrict_map_homString (f := (SimplexCategory.δ 0).toOrderHom)
      (B.isMoritaDiagram_collage h.source_isRelativeTensor)
      (B'.isMoritaDiagram_collage h.target_isRelativeTensor) N.isMoritaDiagram_collage
      N'.isMoritaDiagram_collage B.collage_second B'.collage_second h.collageMap_second
      h₁.collageMap_second v₂,
    moritaCondition.restrict_map_homString (f := (SimplexCategory.δ 1).toOrderHom)
      (B.isMoritaDiagram_collage h.source_isRelativeTensor)
      (B'.isMoritaDiagram_collage h.target_isRelativeTensor) R.isMoritaDiagram_collage
      R'.isMoritaDiagram_collage B.collage_composed B'.collage_composed h.collageMap_composed
      h₁.collageMap_composed v₃,
    fun i ↦ homString_map_ends (C := moritaCondition k) (m := 1)
      (L := B.moritaLevel h.source_isRelativeTensor)
      (L' := B'.moritaLevel h.target_isRelativeTensor)
      (F := LevelHom.ofCollageHom h.collageMap) (F' := LevelHom.ofCollageHom h₁.collageMap)
      (LevelHom.ofCollageHomFunctor.map v) i⟩

end BimoduleFunctor.HorizontalComposite

end Canon

end
