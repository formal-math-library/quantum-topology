import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageMorita
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CopowerIso

/-!
# Products with the trivial collage

The trivial collage has the code of vector spaces over every pair of points, composed by the
tensor product. For any collage, choices of copowers of its categories make copowers a product of
collages with the trivial one, from either side.

## Main definitions

* `Canon.UnitVect.trivialCollage`: the trivial collage;
* `Canon.UnitVect.leftProduct`, `Canon.UnitVect.rightProduct`: copowers as products of collages.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

namespace UnitVect

open Copower

variable (k P) in
/-- The collage with the code of vector spaces over every pair of points. -/
abbrev trivialCollage : Collage k P where
  hom _ _ _ := code k
  comp _ _ := curriedTensor (code k).Obj
  rightExactLinear_left _ _ :=
    (Collage.point (code k)).rightExactLinear_left (le_refl (0 : Fin 1)) le_rfl
  rightExactLinear_right _ _ :=
    (Collage.point (code k)).rightExactLinear_right (le_refl (0 : Fin 1)) le_rfl
  unit _ := 𝟙_ (code k).Obj
  assoc _ _ _ X Y Z := α_ X Y Z
  assoc_naturality_left _ _ _ _ _ f Y Z := associator_naturality_left f Y Z
  assoc_naturality_middle _ _ _ X _ _ g Z := associator_naturality_middle X g Z
  assoc_naturality_right _ _ _ X Y _ _ e := associator_naturality_right X Y e
  leftUnitor _ := leftUnitorNatIso (code k).Obj
  rightUnitor _ := rightUnitorNatIso (code k).Obj
  pentagon _ _ _ _ W X Y Z := MonoidalCategory.pentagon W X Y Z
  triangle _ _ X Y := MonoidalCategory.triangle X Y

variable (k P) in
/-- The trivial collage is that of the code of vector spaces pulled back to the preorder. -/
theorem trivialCollage_eq :
    trivialCollage k P = (Collage.point (code k)).restrict ⟨fun _ ↦ 0, monotone_const⟩ :=
  rfl

/-- The trivial collage is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_trivialCollage : (trivialCollage k P).IsMoritaDiagram :=
  trivialCollage_eq k P ▸
  (Collage.isMoritaDiagram_point (code k)).restrict _ _

variable (B : Collage k P) (c : ∀ (i j : P) (h : i ≤ j), Copower k (B.Cell i j h))

/-- The exchange of copowers with composition. -/
abbrev copowerInterchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) (V : (code k).Obj)
    (X : B.Cell i j h) (V' : (code k).Obj) (X' : B.Cell j l h') :
    B.mul h h' ((c i j h).obj V X) ((c j l h').obj V' X') ≅
      (c i l (h.trans h')).obj (V ⊗ V') (B.mul h h' X X') :=
  pairIso (B.comp h h') (B.rightExactLinear_left h h') (B.rightExactLinear_right h h')
    (c i j h) (c j l h') (c i l (h.trans h')) V V' X X'

/-- The exchange of copowers with composition on the families. -/
@[reassoc]
theorem mulHom_ι_copowerInterchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) {V V' : (code k).Obj}
    {X : B.Cell i j h} {X' : B.Cell j l h'} (v : Elem V) (v' : Elem V') :
    B.mulHom h h' ((c i j h).ι V X v) ((c j l h').ι V' X' v') ≫
        (copowerInterchange B c h h' V X V' X').hom =
      (c i l (h.trans h')).ι (V ⊗ V') _ (pair v v') :=
  bimap_ι_pairIso_hom _ _ _ _ _ _ v v'

/-- The members of two copowers span their composite. -/
theorem isSpanning_mulHom {i j l : P} (h : i ≤ j) (h' : j ≤ l) (V V' : (code k).Obj)
    (X : B.Cell i j h) (X' : B.Cell j l h') :
    IsSpanningFamily fun t : Elem V × Elem V' ↦
      B.mulHom h h' ((c i j h).ι V X t.1) ((c j l h').ι V' X' t.2) :=
  ((c i j h).isSpanning V X).bimap (B.comp h h')
    (fun X ↦ (B.rightExactLinear_left h h' X).additive)
    (fun Y ↦ (B.rightExactLinear_right h h' Y).additive) ((c j l h').isSpanning V' X')

/-- The members of three copowers span their composite. -/
theorem isSpanning_mulHom₃ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (V V' V'' : (code k).Obj) (X : B.Cell i j h) (X' : B.Cell j l h') (X'' : B.Cell l p h'') :
    IsSpanningFamily fun t : (Elem V × Elem V') × Elem V'' ↦
      B.mulHom (h.trans h') h''
        (B.mulHom h h' ((c i j h).ι V X t.1.1) ((c j l h').ι V' X' t.1.2))
        ((c l p h'').ι V'' X'' t.2) :=
  (isSpanning_mulHom B c h h' V V' X X').bimap (B.comp (h.trans h') h'')
    (fun X ↦ (B.rightExactLinear_left _ _ X).additive)
    (fun Y ↦ (B.rightExactLinear_right _ _ Y).additive) ((c l p h'').isSpanning V'' X'')

/-- Copowers form a product with the trivial collage from the left. -/
def leftProduct : CollageProduct (trivialCollage k P) B B where
  functor i j h := (c i j h).act
  rightExactLinear_left i j h V := (c i j h).rightExactLinear_left V
  rightExactLinear_right i j h X := (c i j h).rightExactLinear_right X
  interchange {i j l} h h' (V : (code k).Obj) X (V' : (code k).Obj) X' :=
    copowerInterchange B c h h' V X V' X'
  unitIso i := ((c i i le_rfl).unitIso (B.unit i)).symm
  interchange_naturality {i j l} h h' {V₁ V₂ : (code k).Obj} f {X₁ X₂} g
      {V₁' V₂' : (code k).Obj} f' {X₁' X₂'} g' := by
    refine (isSpanning_mulHom B c h h' V₁ V₁' X₁ X₁').hom_ext fun ⟨v, v'⟩ ↦ ?_
    rw [B.mulHom_comp_assoc, ι_bimap, ι_bimap, ← B.mulHom_comp_assoc,
      mulHom_ι_copowerInterchange, mulHom_ι_copowerInterchange_assoc]
    rw [ι_bimap]
    exact congrArg (B.mulHom h h' g g' ≫ (c i l (h.trans h')).ι (V₂ ⊗ V₂') _ ·)
      ((pair_tensorHom v v' f f').symm.trans (congrArg (pair v v' ≫ ·) (tensorHom_def f f')))
  interchange_assoc {i j l p} h h' h'' (V : (code k).Obj) X (V' : (code k).Obj) X'
      (V'' : (code k).Obj) X'' := by
    refine (isSpanning_mulHom₃ B c h h' h'' V V' V'' X X' X'').hom_ext fun ⟨⟨v, v'⟩, v''⟩ ↦ ?_
    change B.mulHom _ _ _ _ ≫
        B.mulRight (h.trans h') h'' (copowerInterchange B c h h' V X V' X').hom
          ((c l p h'').obj V'' X'') ≫
        (copowerInterchange B c (h.trans h') h'' (V ⊗ V') (B.mul h h' X X') V'' X'').hom ≫
          bimap (c i p _).act (α_ V V' V'').hom (B.assoc h h' h'' X X' X'').hom =
      _ ≫ (B.assoc h h' h'' ((c i j h).obj V X) ((c j l h').obj V' X')
          ((c l p h'').obj V'' X'')).hom ≫
        B.mulLeft _ _ _ (copowerInterchange B c h' h'' V' X' V'' X'').hom ≫
        (copowerInterchange B c h (h'.trans h'') V X (V' ⊗ V'') (B.mul h' h'' X' X'')).hom
    rw [← B.mulHom_id_right, B.mulHom_comp_assoc, mulHom_ι_copowerInterchange, Category.comp_id,
      mulHom_ι_copowerInterchange_assoc, ι_bimap, B.assoc_naturality_assoc, ← B.mulHom_id_left,
      B.mulHom_comp_assoc, mulHom_ι_copowerInterchange, Category.comp_id,
      mulHom_ι_copowerInterchange]
    exact congrArg ((B.assoc h h' h'' X X' X'').hom ≫ (c i p _).ι (V ⊗ (V' ⊗ V'')) _ ·)
      (pair_associator v v' v'')
  interchange_lu {i j} h (V : (code k).Obj) X := by
    refine ((IsSpanningFamily.id (B.unit i)).bimap (B.comp le_rfl h)
      (fun X ↦ (B.rightExactLinear_left _ _ X).additive)
      (fun Y ↦ (B.rightExactLinear_right _ _ Y).additive)
      ((c i j h).isSpanning V X)).hom_ext fun ⟨_, v⟩ ↦ ?_
    change B.mulHom le_rfl h (𝟙 _) ((c i j h).ι V X v) ≫
        B.mulRight le_rfl h ((c i i le_rfl).ι (𝟙_ _) (B.unit i) (𝟙 _)) _ ≫
          (copowerInterchange B c le_rfl h (𝟙_ _) (B.unit i) V X).hom ≫
            bimap (c i j h).act (λ_ V).hom (B.lu h X).hom = _
    rw [← B.mulHom_id_right, B.mulHom_comp_assoc, Category.id_comp, Category.comp_id,
      mulHom_ι_copowerInterchange_assoc, ι_bimap, pair_leftUnitor]
    exact (B.lu_naturality h ((c i j h).ι V X v)).symm.trans
      (congrArg (· ≫ _) (B.mulHom_id_left le_rfl h (B.unit i) _).symm)
  interchange_ru {i j} h (V : (code k).Obj) X := by
    refine (((c i j h).isSpanning V X).bimap (B.comp h le_rfl)
      (fun X ↦ (B.rightExactLinear_left _ _ X).additive)
      (fun Y ↦ (B.rightExactLinear_right _ _ Y).additive)
      (IsSpanningFamily.id (B.unit j))).hom_ext fun ⟨v, _⟩ ↦ ?_
    change B.mulHom h le_rfl ((c i j h).ι V X v) (𝟙 _) ≫
        B.mulLeft h le_rfl _ ((c j j le_rfl).ι (𝟙_ _) (B.unit j) (𝟙 _)) ≫
          (copowerInterchange B c h le_rfl V X (𝟙_ _) (B.unit j)).hom ≫
            bimap (c i j h).act (ρ_ V).hom (B.ru h X).hom = _
    rw [← B.mulHom_id_left, B.mulHom_comp_assoc, Category.id_comp, Category.comp_id,
      mulHom_ι_copowerInterchange_assoc, ι_bimap, pair_rightUnitor]
    exact (B.ru_naturality h ((c i j h).ι V X v)).symm.trans
      (congrArg (· ≫ _) (B.mulHom_id_right h le_rfl _ (B.unit j)).symm)

/-- Copowers form a product with the trivial collage from the right. -/
def rightProduct : CollageProduct B (trivialCollage k P) B where
  functor i j h := (c i j h).act.flip
  rightExactLinear_left i j h X := (c i j h).rightExactLinear_right X
  rightExactLinear_right i j h V := (c i j h).rightExactLinear_left V
  interchange {i j l} h h' X (V : (code k).Obj) X' (V' : (code k).Obj) :=
    copowerInterchange B c h h' V X V' X'
  unitIso i := ((c i i le_rfl).unitIso (B.unit i)).symm
  interchange_naturality {i j l} h h' {X₁ X₂} g {V₁ V₂ : (code k).Obj} f
      {X₁' X₂'} g' {V₁' V₂' : (code k).Obj} f' := by
    refine (isSpanning_mulHom B c h h' V₁ V₁' X₁ X₁').hom_ext fun ⟨v, v'⟩ ↦ ?_
    rw [B.mulHom_comp_assoc, ι_bimap_flip, ι_bimap_flip, ← B.mulHom_comp_assoc,
      mulHom_ι_copowerInterchange, mulHom_ι_copowerInterchange_assoc]
    rw [ι_bimap_flip]
    exact congrArg (B.mulHom h h' g g' ≫ (c i l (h.trans h')).ι (V₂ ⊗ V₂') _ ·)
      ((pair_tensorHom v v' f f').symm.trans (congrArg (pair v v' ≫ ·) (tensorHom_def f f')))
  interchange_assoc {i j l p} h h' h'' X (V : (code k).Obj) X' (V' : (code k).Obj) X''
      (V'' : (code k).Obj) := by
    refine (isSpanning_mulHom₃ B c h h' h'' V V' V'' X X' X'').hom_ext fun ⟨⟨v, v'⟩, v''⟩ ↦ ?_
    change B.mulHom _ _ _ _ ≫
        B.mulRight (h.trans h') h'' (copowerInterchange B c h h' V X V' X').hom
          ((c l p h'').obj V'' X'') ≫
        (copowerInterchange B c (h.trans h') h'' (V ⊗ V') (B.mul h h' X X') V'' X'').hom ≫
          bimap (c i p _).act.flip (B.assoc h h' h'' X X' X'').hom (α_ V V' V'').hom =
      _ ≫ (B.assoc h h' h'' ((c i j h).obj V X) ((c j l h').obj V' X')
          ((c l p h'').obj V'' X'')).hom ≫
        B.mulLeft _ _ _ (copowerInterchange B c h' h'' V' X' V'' X'').hom ≫
        (copowerInterchange B c h (h'.trans h'') V X (V' ⊗ V'') (B.mul h' h'' X' X'')).hom
    rw [← B.mulHom_id_right, B.mulHom_comp_assoc, mulHom_ι_copowerInterchange, Category.comp_id,
      mulHom_ι_copowerInterchange_assoc, ι_bimap_flip, B.assoc_naturality_assoc, ← B.mulHom_id_left,
      B.mulHom_comp_assoc, mulHom_ι_copowerInterchange, Category.comp_id,
      mulHom_ι_copowerInterchange]
    exact congrArg ((B.assoc h h' h'' X X' X'').hom ≫ (c i p _).ι (V ⊗ (V' ⊗ V'')) _ ·)
      (pair_associator v v' v'')
  interchange_lu {i j} h X (V : (code k).Obj) := by
    refine ((IsSpanningFamily.id (B.unit i)).bimap (B.comp le_rfl h)
      (fun X ↦ (B.rightExactLinear_left _ _ X).additive)
      (fun Y ↦ (B.rightExactLinear_right _ _ Y).additive)
      ((c i j h).isSpanning V X)).hom_ext fun ⟨_, v⟩ ↦ ?_
    change B.mulHom le_rfl h (𝟙 _) ((c i j h).ι V X v) ≫
        B.mulRight le_rfl h ((c i i le_rfl).ι (𝟙_ _) (B.unit i) (𝟙 _)) _ ≫
          (copowerInterchange B c le_rfl h (𝟙_ _) (B.unit i) V X).hom ≫
            bimap (c i j h).act.flip (B.lu h X).hom (λ_ V).hom = _
    rw [← B.mulHom_id_right, B.mulHom_comp_assoc, Category.id_comp, Category.comp_id,
      mulHom_ι_copowerInterchange_assoc, ι_bimap_flip, pair_leftUnitor]
    exact (B.lu_naturality h ((c i j h).ι V X v)).symm.trans
      (congrArg (· ≫ _) (B.mulHom_id_left le_rfl h (B.unit i) _).symm)
  interchange_ru {i j} h X (V : (code k).Obj) := by
    refine (((c i j h).isSpanning V X).bimap (B.comp h le_rfl)
      (fun X ↦ (B.rightExactLinear_left _ _ X).additive)
      (fun Y ↦ (B.rightExactLinear_right _ _ Y).additive)
      (IsSpanningFamily.id (B.unit j))).hom_ext fun ⟨v, _⟩ ↦ ?_
    change B.mulHom h le_rfl ((c i j h).ι V X v) (𝟙 _) ≫
        B.mulLeft h le_rfl _ ((c j j le_rfl).ι (𝟙_ _) (B.unit j) (𝟙 _)) ≫
          (copowerInterchange B c h le_rfl V X (𝟙_ _) (B.unit j)).hom ≫
            bimap (c i j h).act.flip (B.ru h X).hom (ρ_ V).hom = _
    rw [← B.mulHom_id_left, B.mulHom_comp_assoc, Category.id_comp, Category.comp_id,
      mulHom_ι_copowerInterchange_assoc, ι_bimap_flip, pair_rightUnitor]
    exact (B.ru_naturality h ((c i j h).ι V X v)).symm.trans
      (congrArg (· ≫ _) (B.mulHom_id_right h le_rfl _ (B.unit j)).symm)

end UnitVect

end Canon

end
