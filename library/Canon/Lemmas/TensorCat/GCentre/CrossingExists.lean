import Canon.Lemmas.TensorCat.GCentre.Crossing
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Existence of crossings

With an anchor `V` of degree `g` in a category where idempotents split, every object `A` of the
`G`-centre has a crossing of degree `g` (`Grading.Crossing.ofAnchor`): the crossed object is cut
out of `(V ⊗ A) ⊗ V'` by an idempotent built from the half-braiding.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.Crossing

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} {g : G} (a : Anchor k γ g) (A : γ.GCentre)

/-- The morphism `W ⊗ A ⟶ ((V ⊗ A) ⊗ V') ⊗ W` of which the crossing is cut out. -/
def cutIn (W : C) (hW : γ.component g W) : W ⊗ A.1 ⟶ ((a.V ⊗ A.1) ⊗ a.V') ⊗ W :=
  a.incl W ▷ A.1 ≫ (α_ a.V (a.V' ⊗ W) A.1).hom ≫
    a.V ◁ (A.2.β (a.V' ⊗ W) (a.retract_mem hW)).inv ≫ (α_ a.V A.1 (a.V' ⊗ W)).inv ≫
      (α_ (a.V ⊗ A.1) a.V' W).inv

/-- The morphism `((V ⊗ A) ⊗ V') ⊗ W ⟶ W ⊗ A` of which the crossing is cut out. -/
def cutOut (W : C) (hW : γ.component g W) : ((a.V ⊗ A.1) ⊗ a.V') ⊗ W ⟶ W ⊗ A.1 :=
  (α_ (a.V ⊗ A.1) a.V' W).hom ≫ (α_ a.V A.1 (a.V' ⊗ W)).hom ≫
    a.V ◁ (A.2.β (a.V' ⊗ W) (a.retract_mem hW)).hom ≫ (α_ a.V (a.V' ⊗ W) A.1).inv ≫
      a.proj W ▷ A.1

/-- The two morphisms compose to the loop. -/
@[reassoc]
theorem cutIn_cutOut (W : C) (hW : γ.component g W) :
    cutIn a A W hW ≫ cutOut a A W hW = a.d • 𝟙 (W ⊗ A.1) := by
  simp only [cutIn, cutOut, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, a.incl_proj]
  simp

omit [MonoidalLinear k C] in
/-- `cutIn` is natural. -/
theorem cutIn_natural {W W' : C} (hW : γ.component g W) (hW' : γ.component g W') (f : W ⟶ W') :
    f ▷ A.1 ≫ cutIn a A W' hW' = cutIn a A W hW ≫ ((a.V ⊗ A.1) ⊗ a.V') ◁ f := by
  have h := RelativeHalfBraiding.inv_naturality A.2 (a.retract_mem hW) (a.retract_mem hW')
    (a.V' ◁ f)
  simp only [cutIn, Category.assoc]
  rw [← comp_whiskerRight_assoc, a.incl_naturality, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp_assoc]
  monoidal

omit [MonoidalLinear k C] in
/-- `cutOut` is natural. -/
theorem cutOut_natural {W W' : C} (hW : γ.component g W) (hW' : γ.component g W') (f : W ⟶ W') :
    ((a.V ⊗ A.1) ⊗ a.V') ◁ f ≫ cutOut a A W' hW' = cutOut a A W hW ≫ f ▷ A.1 := by
  have h := A.2.naturality (a.retract_mem hW) (a.retract_mem hW') (a.V' ◁ f)
  simp only [cutOut, Category.assoc]
  rw [associator_naturality_right_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, a.proj_naturality,
    comp_whiskerRight]

omit [MonoidalLinear k C] in
/-- `cutIn` at `W ⊗ Y`, for `Y` of degree `1`. -/
theorem cutIn_tensor (W Y : C) (hW : γ.component g W) (hY : γ.component 1 Y)
    (hWY : γ.component g (W ⊗ Y)) :
    cutIn a A (W ⊗ Y) hWY = (α_ W Y A.1).hom ≫ W ◁ (A.2.β Y hY).inv ≫ (α_ W A.1 Y).inv ≫
      cutIn a A W hW ▷ Y ≫ (α_ ((a.V ⊗ A.1) ⊗ a.V') W Y).hom := by
  have hU := a.retract_mem hW
  have hUY : γ.component 1 ((a.V' ⊗ W) ⊗ Y) := (γ.component 1).prop_tensor hU hY
  have n := RelativeHalfBraiding.inv_naturality A.2 hUY (a.retract_mem hWY) (α_ a.V' W Y).hom
  rw [RelativeHalfBraiding.inv_tensor A.2 _ Y hU hY hUY] at n
  simp only [cutIn, a.incl_tensor, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc a.V, n]
  calc
    _ = 𝟙 _ ⊗≫ (a.incl W ▷ (Y ⊗ A.1) ≫ (a.V ⊗ (a.V' ⊗ W)) ◁ (A.2.β Y hY).inv) ⊗≫
        a.V ◁ (A.2.β (a.V' ⊗ W) hU).inv ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [MonoidalLinear k C] in
/-- `cutOut` at `W ⊗ Y`, for `Y` of degree `1`. -/
theorem cutOut_tensor (W Y : C) (hW : γ.component g W) (hY : γ.component 1 Y)
    (hWY : γ.component g (W ⊗ Y)) :
    cutOut a A (W ⊗ Y) hWY = (α_ ((a.V ⊗ A.1) ⊗ a.V') W Y).inv ≫ cutOut a A W hW ▷ Y ≫
      (α_ W A.1 Y).hom ≫ W ◁ (A.2.β Y hY).hom ≫ (α_ W Y A.1).inv := by
  have hU := a.retract_mem hW
  have hUY : γ.component 1 ((a.V' ⊗ W) ⊗ Y) := (γ.component 1).prop_tensor hU hY
  have n := A.2.naturality (a.retract_mem hWY) hUY (α_ a.V' W Y).inv
  rw [A.2.monoidal _ Y hU hY hUY] at n
  simp only [cutOut, a.proj_tensor, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc a.V, ← n]
  calc
    _ = 𝟙 _ ⊗≫ a.V ◁ (A.2.β (a.V' ⊗ W) hU).hom ▷ Y ⊗≫
        ((a.V ⊗ (a.V' ⊗ W)) ◁ (A.2.β Y hY).hom ≫ a.proj W ▷ (Y ⊗ A.1)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The multiple of an idempotent that the composites `cutOut ≫ cutIn` whisker. -/
def cutMap : (a.V ⊗ A.1) ⊗ a.V' ⟶ (a.V ⊗ A.1) ⊗ a.V' :=
  a.restrict fun W hW => cutOut a A W hW ≫ cutIn a A W hW

/-- `cutMap` whiskers to the composites `cutOut ≫ cutIn`. -/
theorem cutMap_whiskerRight (W : C) (hW : γ.component g W) :
    cutMap a A ▷ W = cutOut a A W hW ≫ cutIn a A W hW := by
  refine (a.eq_whiskerRight (fun W hW => cutOut a A W hW ≫ cutIn a A W hW) ?_ ?_ W hW).symm
  · intro W W' hW hW' f
    rw [reassoc_of% cutOut_natural a A hW hW' f, cutIn_natural a A hW hW' f, Category.assoc]
  · intro W Y hW hY hWY
    simp [cutOut_tensor a A W Y hW hY hWY, cutIn_tensor a A W Y hW hY hWY]

/-- The idempotent that cuts out the crossed object. -/
def idem : (a.V ⊗ A.1) ⊗ a.V' ⟶ (a.V ⊗ A.1) ⊗ a.V' :=
  a.d⁻¹ • cutMap a A

/-- `idem` is idempotent. -/
theorem idem_comp_idem : idem a A ≫ idem a A = idem a A := by
  have h : cutMap a A ≫ cutMap a A = a.d • cutMap a A := by
    refine a.eq_of_whiskerRight ?_
    rw [comp_whiskerRight, cutMap_whiskerRight a A _ a.mem, Category.assoc, cutIn_cutOut_assoc,
      MonoidalLinear.smul_whiskerRight, cutMap_whiskerRight a A _ a.mem]
    simp
  simp [idem, h, smul_smul, a.d_ne_zero]

variable [IsIdempotentComplete C]

/-- A chosen splitting of `idem`. -/
theorem exists_splitting : ∃ (B : C) (i : B ⟶ (a.V ⊗ A.1) ⊗ a.V') (r : _ ⟶ B),
    i ≫ r = 𝟙 B ∧ r ≫ i = idem a A :=
  IsIdempotentComplete.idempotents_split _ _ (idem_comp_idem a A)

/-- The underlying object of the crossed object. -/
def obj : C :=
  (exists_splitting a A).choose

/-- Its inclusion in `(V ⊗ A) ⊗ V'`. -/
def objIn : obj a A ⟶ (a.V ⊗ A.1) ⊗ a.V' :=
  (exists_splitting a A).choose_spec.choose

/-- Its projection from `(V ⊗ A) ⊗ V'`. -/
def objOut : (a.V ⊗ A.1) ⊗ a.V' ⟶ obj a A :=
  (exists_splitting a A).choose_spec.choose_spec.choose

theorem objIn_objOut : objIn a A ≫ objOut a A = 𝟙 _ :=
  (exists_splitting a A).choose_spec.choose_spec.choose_spec.1

theorem objOut_objIn : objOut a A ≫ objIn a A = idem a A :=
  (exists_splitting a A).choose_spec.choose_spec.choose_spec.2

/-- The isomorphism `W ⊗ A ≅ B ⊗ W` of the crossing. -/
def objE (W : C) (hW : γ.component g W) : W ⊗ A.1 ≅ obj a A ⊗ W where
  hom := cutIn a A W hW ≫ objOut a A ▷ W
  inv := a.d⁻¹ • (objIn a A ▷ W ≫ cutOut a A W hW)
  hom_inv_id := by
    simp only [Linear.comp_smul, Category.assoc]
    rw [← comp_whiskerRight_assoc, objOut_objIn, idem, MonoidalLinear.smul_whiskerRight,
      cutMap_whiskerRight a A W hW]
    simp [cutIn_cutOut, smul_smul, a.d_ne_zero]
  inv_hom_id := by
    simp only [Linear.smul_comp, Category.assoc]
    rw [← reassoc_of% cutMap_whiskerRight a A W hW, ← comp_whiskerRight, ← comp_whiskerRight,
      ← MonoidalLinear.smul_whiskerRight, ← Linear.comp_smul, ← Linear.smul_comp, ← idem,
      ← objOut_objIn, Category.assoc, objIn_objOut, Category.comp_id, objIn_objOut,
      id_whiskerRight]

theorem objE_natural {W W' : C} (hW : γ.component g W) (hW' : γ.component g W') (f : W ⟶ W') :
    f ▷ A.1 ≫ (objE a A W' hW').hom = (objE a A W hW).hom ≫ obj a A ◁ f := by
  simp only [objE]
  rw [← Category.assoc, cutIn_natural a A hW hW' f, Category.assoc, Category.assoc,
    whisker_exchange]

theorem objE_tensor_right (W Y : C) (hW : γ.component g W) (hY : γ.component 1 Y)
    (hWY : γ.component g (W ⊗ Y)) :
    (objE a A (W ⊗ Y) hWY).hom = (α_ W Y A.1).hom ≫ W ◁ (A.2.β Y hY).inv ≫ (α_ W A.1 Y).inv ≫
      (objE a A W hW).hom ▷ Y ≫ (α_ (obj a A) W Y).hom := by
  simp [objE, cutIn_tensor a A W Y hW hY hWY]

omit [MonoidalPreadditive C] [IsIdempotentComplete C] in
/-- `X ⊗ W` has the degree of `W`, for `X` of degree `1`. -/
theorem left_mem {X W : C} (hX : γ.component 1 X) (hW : γ.component g W) :
    γ.component g (X ⊗ W) := by
  simpa using γ.tensor_mem hX hW

/-- The morphism `(X ⊗ B) ⊗ W ⟶ (B ⊗ X) ⊗ W` that the inverse half-braiding of the crossed
object whiskers. -/
def braidFamily (X : C) (hX : γ.component 1 X) (W : C) (hW : γ.component g W) :
    (X ⊗ obj a A) ⊗ W ≅ (obj a A ⊗ X) ⊗ W :=
  α_ X (obj a A) W ≪≫ whiskerLeftIso X (objE a A W hW).symm ≪≫ (α_ X W A.1).symm ≪≫
    objE a A (X ⊗ W) (left_mem hX hW) ≪≫ (α_ (obj a A) X W).symm

theorem braidFamily_natural (X : C) (hX : γ.component 1 X) {W W' : C} (hW : γ.component g W)
    (hW' : γ.component g W') (f : W ⟶ W') :
    (X ⊗ obj a A) ◁ f ≫ (braidFamily a A X hX W' hW').hom =
      (braidFamily a A X hX W hW).hom ≫ (obj a A ⊗ X) ◁ f := by
  have hn : obj a A ◁ f ≫ (objE a A W' hW').inv = (objE a A W hW).inv ≫ f ▷ A.1 := by
    rw [Iso.comp_inv_eq, Category.assoc, objE_natural a A hW hW' f, Iso.inv_hom_id_assoc]
  simp only [braidFamily, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hn,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    reassoc_of% objE_natural a A (left_mem hX hW) (left_mem hX hW') (X ◁ f),
    associator_inv_naturality_right]

theorem braidFamily_tensor (X : C) (hX : γ.component 1 X) (W Y : C) (hW : γ.component g W)
    (hY : γ.component 1 Y) (hWY : γ.component g (W ⊗ Y)) :
    (braidFamily a A X hX (W ⊗ Y) hWY).hom = (α_ (X ⊗ obj a A) W Y).inv ≫
      (braidFamily a A X hX W hW).hom ▷ Y ≫ (α_ (obj a A ⊗ X) W Y).hom := by
  have hXW := left_mem hX hW
  have hXWY : γ.component g ((X ⊗ W) ⊗ Y) := by simpa using γ.tensor_mem hXW hY
  have h1 : (objE a A (X ⊗ (W ⊗ Y)) (left_mem hX hWY)).hom = (α_ X W Y).inv ▷ A.1 ≫
      (objE a A ((X ⊗ W) ⊗ Y) hXWY).hom ≫ obj a A ◁ (α_ X W Y).hom := by
    rw [reassoc_of% objE_natural a A (left_mem hX hWY) hXWY (α_ X W Y).inv,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have h2 : (objE a A (W ⊗ Y) hWY).inv = (α_ (obj a A) W Y).inv ≫ (objE a A W hW).inv ▷ Y ≫
      (α_ W A.1 Y).hom ≫ W ◁ (A.2.β Y hY).hom ≫ (α_ W Y A.1).inv := by
    apply Iso.inv_ext
    rw [objE_tensor_right a A W Y hW hY hWY]
    simp
  simp only [braidFamily, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, h1, h2,
    objE_tensor_right a A (X ⊗ W) Y hXW hY hXWY]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (objE a A W hW).inv ▷ Y ⊗≫
        (X ⊗ W) ◁ ((A.2.β Y hY).hom ≫ (A.2.β Y hY).inv) ⊗≫
          (objE a A (X ⊗ W) hXW).hom ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The inverse half-braiding of the crossed object at `X`. -/
def objβInv (X : C) (hX : γ.component 1 X) : X ⊗ obj a A ⟶ obj a A ⊗ X :=
  a.restrict fun W hW => (braidFamily a A X hX W hW).hom

theorem objβInv_whiskerRight (X : C) (hX : γ.component 1 X) (W : C) (hW : γ.component g W) :
    objβInv a A X hX ▷ W = (braidFamily a A X hX W hW).hom :=
  (a.eq_whiskerRight (fun W hW => (braidFamily a A X hX W hW).hom)
    (fun hW hW' f => braidFamily_natural a A X hX hW hW' f)
    (fun W Y hW hY hWY => braidFamily_tensor a A X hX W Y hW hY hWY) W hW).symm

/-- The morphism the inverse of the family whiskers. -/
def objβHom (X : C) (hX : γ.component 1 X) : obj a A ⊗ X ⟶ X ⊗ obj a A :=
  a.restrict fun W hW => (braidFamily a A X hX W hW).inv

theorem objβHom_whiskerRight (X : C) (hX : γ.component 1 X) (W : C) (hW : γ.component g W) :
    objβHom a A X hX ▷ W = (braidFamily a A X hX W hW).inv := by
  refine (a.eq_whiskerRight (fun W hW => (braidFamily a A X hX W hW).inv) ?_ ?_ W hW).symm
  · intro W W' hW hW' f
    rw [Iso.comp_inv_eq, Category.assoc, braidFamily_natural a A X hX hW hW' f,
      Iso.inv_hom_id_assoc]
  · intro W Y hW hY hWY
    apply Iso.inv_ext
    rw [braidFamily_tensor a A X hX W Y hW hY hWY]
    simp [← comp_whiskerRight_assoc]

/-- The isomorphism at `X ⊗ W`, for `X` of degree `1`. -/
theorem objE_tensor_left (X W : C) (hX : γ.component 1 X) (hW : γ.component g W)
    (hXW : γ.component g (X ⊗ W)) :
    (objE a A (X ⊗ W) hXW).hom = (α_ X W A.1).hom ≫ X ◁ (objE a A W hW).hom ≫
      (α_ X (obj a A) W).inv ≫ objβInv a A X hX ▷ W ≫ (α_ (obj a A) X W).hom := by
  rw [objβInv_whiskerRight a A X hX W hW]
  simp [braidFamily]

/-- The half-braiding of the crossed object. -/
def objβ (X : C) (hX : γ.component 1 X) : obj a A ⊗ X ≅ X ⊗ obj a A where
  hom := objβHom a A X hX
  inv := objβInv a A X hX
  hom_inv_id := a.eq_of_whiskerRight (by
    rw [comp_whiskerRight, objβHom_whiskerRight a A X hX _ a.mem,
      objβInv_whiskerRight a A X hX _ a.mem, Iso.inv_hom_id, id_whiskerRight])
  inv_hom_id := a.eq_of_whiskerRight (by
    rw [comp_whiskerRight, objβHom_whiskerRight a A X hX _ a.mem,
      objβInv_whiskerRight a A X hX _ a.mem, Iso.hom_inv_id, id_whiskerRight])

theorem objβInv_natural {X X' : C} (hX : γ.component 1 X) (hX' : γ.component 1 X') (f : X ⟶ X') :
    f ▷ obj a A ≫ objβInv a A X' hX' = objβInv a A X hX ≫ obj a A ◁ f := by
  refine a.eq_of_whiskerRight ?_
  have h := objE_natural a A (left_mem hX a.mem) (left_mem hX' a.mem) (f ▷ a.V)
  rw [objE_tensor_left a A X a.V hX a.mem, objE_tensor_left a A X' a.V hX' a.mem] at h
  simp only [Category.assoc] at h
  rw [associator_naturality_left_assoc, cancel_epi, ← whisker_exchange_assoc, cancel_epi,
    associator_inv_naturality_left_assoc, cancel_epi, ← associator_naturality_middle] at h
  simp only [← Category.assoc, cancel_mono] at h
  simpa only [comp_whiskerRight] using h

theorem objβInv_tensor (X X' : C) (hX : γ.component 1 X) (hX' : γ.component 1 X')
    (h : γ.component 1 (X ⊗ X')) :
    objβInv a A (X ⊗ X') h = (α_ X X' (obj a A)).hom ≫ X ◁ objβInv a A X' hX' ≫
      (α_ X (obj a A) X').inv ≫ objβInv a A X hX ▷ X' ≫ (α_ (obj a A) X X').hom := by
  refine a.eq_of_whiskerRight ?_
  have n := objE_natural a A (left_mem h a.mem) (left_mem hX (left_mem hX' a.mem))
    (α_ X X' a.V).hom
  rw [objE_tensor_left a A (X ⊗ X') a.V h a.mem,
    objE_tensor_left a A X (X' ⊗ a.V) hX (left_mem hX' a.mem),
    objE_tensor_left a A X' a.V hX' a.mem] at n
  rw [← cancel_mono ((α_ (obj a A) (X ⊗ X') a.V).hom ≫ obj a A ◁ (α_ X X' a.V).hom),
    ← cancel_epi ((α_ (X ⊗ X') a.V A.1).hom ≫ (X ⊗ X') ◁ (objE a A a.V a.mem).hom ≫
      (α_ (X ⊗ X') (obj a A) a.V).inv)]
  simp only [Category.assoc] at n ⊢
  rw [← n]
  monoidal

/-- The crossed object. -/
def objCentre : γ.GCentre :=
  ⟨obj a A,
    { β := objβ a A
      monoidal := fun X X' hX hX' h => by
        rw [← cancel_epi (objβ a A (X ⊗ X') h).inv, Iso.inv_hom_id]
        change 𝟙 _ = objβInv a A (X ⊗ X') h ≫ _
        rw [objβInv_tensor a A X X' hX hX' h]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← comp_whiskerRight_assoc]
        change 𝟙 _ = _ ≫ _ ≫ _ ≫ ((objβ a A X hX).inv ≫ (objβ a A X hX).hom) ▷ X' ≫ _
        rw [Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc]
        change 𝟙 _ = _ ≫ X ◁ ((objβ a A X' hX').inv ≫ (objβ a A X' hX').hom) ≫ _
        rw [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
      naturality := fun {X X'} hX hX' f => by
        rw [← cancel_epi (objβ a A X hX).inv, Iso.inv_hom_id_assoc]
        change objβInv a A X hX ≫ _ = _
        rw [← Category.assoc, ← objβInv_natural a A hX hX' f, Category.assoc]
        change _ ≫ (objβ a A X' hX').inv ≫ (objβ a A X' hX').hom = _
        rw [Iso.inv_hom_id, Category.comp_id] }⟩

/-- The crossing of `A` of degree `g` made from an anchor. -/
def ofAnchor : Crossing γ g A where
  pt := objCentre a A
  e := objE a A
  natural hW hW' f := objE_natural a A hW hW' f
  tensor_right W Y hW hY h := objE_tensor_right a A W Y hW hY h
  tensor_left X W hX hW h := objE_tensor_left a A X W hX hW h

end TensorCat.Grading.Crossing
