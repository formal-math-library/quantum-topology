import Canon.Other.Proofs.Lemmas.Category.ModularExtension.OddAmbient.Monoidal

/-!
# The braiding of the extension by the odd objects

The braiding of the extension is that of the ambient category, scaled by the phase on two odd
objects. Its hexagons reduce to those of the ambient category and, on three odd objects, to the
comparison of the even projections by the braiding.

## Main results

* `Canon.OddAmbient.Coefficients.hexagon_braidHom`
* `Canon.OddAmbient.Coefficients.hexagon_braidInv`
* `Canon.OddAmbient.Coefficients.braidedCategory`
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon

universe v u

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RigidCategory B]

namespace OddAmbient

variable (A : OddAmbient B)

theorem oddScale₂_one (X Y : A.carrier) : A.oddScale₂ 1 X Y = 𝟙 _ := by
  simp [oddScale₂]

@[reassoc]
theorem oddScale₂_comp (z w : ℂ) (X Y : A.carrier) :
    A.oddScale₂ z X Y ≫ A.oddScale₂ w X Y = A.oddScale₂ (z * w) X Y := by
  simp only [oddScale₂, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, tensorHom_comp_tensorHom,
    A.oddProj_idem]
  module

@[reassoc]
theorem oddScale₂_prodProj (z : ℂ) (X Y : A.carrier) :
    A.oddScale₂ z X Y ≫ A.prodProj X Y = A.prodProj X Y ≫ A.oddScale₂ z X Y := by
  simp only [oddScale₂, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, ← A.prodProj_naturality]

@[reassoc]
theorem oddScale₂_braiding (b : BraidedCategory A.carrier) (z : ℂ) (X Y : A.carrier) :
    A.oddScale₂ z X Y ≫ (b.braiding X Y).hom = (b.braiding X Y).hom ≫ A.oddScale₂ z Y X := by
  simp only [oddScale₂, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id,
    @BraidedCategory.braiding_naturality _ _ _ b]

@[reassoc]
theorem prodProj_braidingWith (b : BraidedCategory A.carrier) (X Y : A.carrier) :
    A.prodProj X Y ≫ (b.braiding X Y).hom = (b.braiding X Y).hom ≫ A.prodProj Y X := by
  simp only [prodProj, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    Category.comp_id, Category.assoc, A.oddProj_naturality]
  rw [← Category.assoc, @BraidedCategory.braiding_naturality _ _ _ b, Category.assoc]

@[reassoc]
theorem whiskerLeft_evenProj_oddScale₂ (z : ℂ) (X Z : A.carrier) :
    X ◁ A.evenProj Z ≫ A.oddScale₂ z X Z = X ◁ A.evenProj Z := by
  have h : A.evenProj Z ≫ A.oddProj Z = 0 := by simp [oddProj]
  simp [oddScale₂, ← id_tensorHom, tensorHom_comp_tensorHom, h]

/-- Maps out of an even triple product factor through the even part. -/
theorem prodProj_left_evenProj {X Y W : A.carrier}
    (h : A.even.prop (A.prodObj (A.prodObj X Y) W)) :
    (A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W) ≫ A.evenProj ((X ⊗ Y) ⊗ W) =
      A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W := by
  rw [← A.prodπ_prodι₃]
  simp only [Category.assoc]
  rw [← Category.assoc (A.prodι _ W) (A.prodι X Y ▷ W), A.comp_evenProj h]

namespace Coefficients

variable {A} (K : A.Coefficients)

/-- The two sides of a hexagon of the scaled braiding, between the projections to the products of
the extension, agree on homogeneous objects. -/
theorem hexagon_homogeneous (b : BraidedCategory A.carrier) (z : ℂ)
    (hz : ∀ {X Y W : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd W →
      X ◁ A.evenProj (Y ⊗ W) ≫ (α_ X Y W).inv ≫ (b.braiding X Y).hom ▷ W ≫ (α_ Y X W).hom ≫
          Y ◁ A.evenProj (X ⊗ W) =
        (z ^ 2 / (Real.sqrt K.ratio : ℂ)) •
          (X ◁ A.evenProj (Y ⊗ W) ≫ (α_ X Y W).inv ≫ A.evenProj (X ⊗ Y) ▷ W ≫
            (b.braiding X Y).hom ▷ W ≫ (α_ Y X W).hom ≫ Y ◁ A.evenProj (X ⊗ W)))
    {X Y W : A.carrier} (hX : A.IsHomogeneous X) (hY : A.IsHomogeneous Y)
    (hW : A.IsHomogeneous W) :
    (A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W) ≫ A.oddScale₃ K.assocScalar X Y W ≫
        (α_ X Y W).hom ≫ X ◁ A.prodProj Y W ≫ A.prodProj X (Y ⊗ W) ≫
        A.oddScale₂ z X (Y ⊗ W) ≫ (b.braiding X (Y ⊗ W)).hom ≫
        A.oddScale₃ K.assocScalar Y W X ≫ (α_ Y W X).hom ≫
        Y ◁ A.prodProj W X ≫ A.prodProj Y (W ⊗ X) =
      (A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W) ≫ A.oddScale₂ z X Y ▷ W ≫
        (b.braiding X Y).hom ▷ W ≫ A.oddScale₃ K.assocScalar Y X W ≫ (α_ Y X W).hom ≫
        Y ◁ A.oddScale₂ z X W ≫ Y ◁ (b.braiding X W).hom ≫
        Y ◁ A.prodProj W X ≫ A.prodProj Y (W ⊗ X) := by
  have hex : ∀ {T : A.carrier} (g : Y ⊗ W ⊗ X ⟶ T),
      (α_ X Y W).hom ≫ (b.braiding X (Y ⊗ W)).hom ≫ (α_ Y W X).hom ≫ g =
        (b.braiding X Y).hom ▷ W ≫ (α_ Y X W).hom ≫ Y ◁ (b.braiding X W).hom ≫ g :=
    fun g => by simpa only [Category.assoc] using congrArg (· ≫ g) (b.hexagon_forward X Y W)
  have absorb : ∀ {T : A.carrier} (g : X ⊗ Y ⊗ W ⟶ T),
      A.even.prop (A.prodObj (A.prodObj X Y) W) →
        (A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W) ≫ (α_ X Y W).hom ≫
            A.evenProj (X ⊗ Y ⊗ W) ≫ g =
          (A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W) ≫ (α_ X Y W).hom ≫ g := fun g h => by
    rw [← A.evenProj_naturality_assoc, ← Category.assoc _ (A.evenProj _),
      A.prodProj_left_evenProj h]
  rcases hX with hX | hX
  · simp only [A.oddScale₃_of_even _ (.inl hX), A.oddScale₃_of_even _ (.inr (.inl hX)),
      A.oddScale₃_of_even _ (.inr (.inr hX)), A.prodProj_of_even_left hX,
      A.oddScale₂_of_even_left _ hX, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    rcases hY with hY | hY
    · simp only [A.prodProj_of_even_left hY, whiskerLeft_id, Category.id_comp]
      rw [hex]
    rcases hW with hW | hW
    · simp only [A.prodProj_of_even_right Y hW, whiskerLeft_id, Category.id_comp]
      rw [hex]
    have h := absorb ((b.braiding X (Y ⊗ W)).hom ≫ (α_ Y W X).hom ≫
      Y ◁ A.prodProj W X ≫ A.prodProj Y (W ⊗ X))
      (A.even_prodObj_of_isOdd (A.isOdd_prodObj_of_even_left hX hY) hW)
    simp only [A.prodProj_of_even_left hX, id_whiskerRight, Category.id_comp] at h
    rw [A.prodProj_of_isOdd hY hW, A.whiskerLeft_evenProj hX, h, hex]
  rcases hY with hY | hY
  · simp only [A.oddScale₃_of_even _ (.inl hY), A.oddScale₃_of_even _ (.inr (.inl hY)),
      A.prodProj_of_even_left hY, A.prodProj_of_even_right X hY, A.oddScale₂_of_even_right _ X hY,
      id_whiskerRight, whiskerLeft_id, Category.id_comp]
    rcases hW with hW | hW
    · simp only [A.prodProj_of_even_right X (A.even.prop_tensor _ _ hY hW),
        A.oddScale₂_of_even_right _ X (A.even.prop_tensor _ _ hY hW),
        A.oddScale₂_of_even_right _ X hW, whiskerLeft_id, Category.id_comp]
      rw [hex]
    simp only [A.prodProj_of_isOdd hX (hW.tensor_left hY),
      A.oddScale₂_of_isOdd _ hX (hW.tensor_left hY), A.oddScale₂_of_isOdd _ hX hW,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, whiskerLeft_id,
      Category.id_comp]
    have h := absorb ((b.braiding X (Y ⊗ W)).hom ≫ (α_ Y W X).hom ≫
      Y ◁ A.prodProj W X ≫ A.prodProj Y (W ⊗ X))
      (A.even_prodObj_of_isOdd (A.isOdd_prodObj_of_even_right hX hY) hW)
    simp only [A.prodProj_of_even_right X hY, A.prodProj_of_even_left hY, id_whiskerRight,
      Category.id_comp, Category.comp_id] at h
    rw [Category.comp_id, h, hex]
  rcases hW with hW | hW
  · simp only [A.oddScale₃_of_even _ (.inr (.inl hW)), A.oddScale₃_of_even _ (.inr (.inr hW)),
      A.prodProj_of_even_right Y hW, A.prodProj_of_isOdd hX (hY.tensor_right hW),
      A.oddScale₂_of_isOdd _ hX (hY.tensor_right hW), A.oddScale₂_of_isOdd _ hX hY,
      A.oddScale₂_of_even_right _ X hW, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp]
    rw [absorb _ (A.even.prop.prop_of_retract
      ⟨A.prodι _ W, A.prodπ _ W, A.prodι_π _ W⟩
      (A.even.prop_tensor _ _ (A.even_prodObj_of_isOdd hX hY) hW)), hex]
  simp only [A.oddScale₃_of_isOdd _ hX hY hW, A.oddScale₃_of_isOdd _ hY hW hX,
    A.oddScale₃_of_isOdd _ hY hX hW, A.oddScale₂_of_isOdd _ hX hY, A.oddScale₂_of_isOdd _ hX hW,
    A.prodProj_of_isOdd hY hW, A.prodProj_of_isOdd hX hY, A.prodProj_of_isOdd hW hX,
    A.evenProj_whiskerLeft_prodProj_assoc, A.whiskerLeft_evenProj_oddScale₂_assoc,
    A.evenProj_whiskerLeft_prodProj, A.evenProj_whiskerRight_prodProj,
    MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp, smul_smul]
  have hbr : ∀ {T : A.carrier} (g : Y ⊗ W ⊗ X ⟶ T),
      (b.braiding X (Y ⊗ W)).hom ≫ (α_ Y W X).hom ≫ g = (α_ X Y W).inv ≫
        (b.braiding X Y).hom ▷ W ≫ (α_ Y X W).hom ≫ Y ◁ (b.braiding X W).hom ≫ g := fun g => by
    rw [← hex, Iso.inv_hom_id_assoc]
  have hP : Y ◁ (b.braiding X W).hom ≫ Y ◁ A.evenProj (W ⊗ X) =
      Y ◁ A.evenProj (X ⊗ W) ≫ Y ◁ (b.braiding X W).hom := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← A.evenProj_naturality,
      MonoidalCategory.whiskerLeft_comp]
  have h1 := congrArg (fun f => A.evenProj (X ⊗ Y) ▷ W ≫ (α_ X Y W).hom ≫ f ≫
    Y ◁ (b.braiding X W).hom) (hz hX hY hW)
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc] at h1
  rw [reassoc_of% (K.evenProj_left_right_left hX hY hW), Linear.smul_comp, smul_smul] at h1
  rw [hbr, hP, h1, smul_smul]
  congr 1
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, ← assocScalar]
  linear_combination (z ^ 2 * K.assocScalar) * K.assocScalar_mul_self

/-- The two sides of a hexagon of the scaled braiding, between the projections to the products of
the extension, agree on objects of the extension. -/
theorem hexagon_between_prodProj (b : BraidedCategory A.carrier) (z : ℂ)
    (hz : ∀ {X Y W : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd W →
      X ◁ A.evenProj (Y ⊗ W) ≫ (α_ X Y W).inv ≫ (b.braiding X Y).hom ▷ W ≫ (α_ Y X W).hom ≫
          Y ◁ A.evenProj (X ⊗ W) =
        (z ^ 2 / (Real.sqrt K.ratio : ℂ)) •
          (X ◁ A.evenProj (Y ⊗ W) ≫ (α_ X Y W).inv ≫ A.evenProj (X ⊗ Y) ▷ W ≫
            (b.braiding X Y).hom ▷ W ≫ (α_ Y X W).hom ≫ Y ◁ A.evenProj (X ⊗ W)))
    {X Y W : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y) (hW : A.inExtension W) :
    (A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W) ≫
        A.oddScale₃ K.assocScalar X Y W ≫ (α_ X Y W).hom ≫ X ◁ A.prodProj Y W ≫
        A.prodProj X (Y ⊗ W) ≫ A.oddScale₂ z X (Y ⊗ W) ≫ (b.braiding X (Y ⊗ W)).hom ≫
        A.oddScale₃ K.assocScalar Y W X ≫ (α_ Y W X).hom ≫
        Y ◁ A.prodProj W X ≫ A.prodProj Y (W ⊗ X) =
      (A.prodProj X Y ▷ W ≫ A.prodProj (X ⊗ Y) W) ≫ A.oddScale₂ z X Y ▷ W ≫
        (b.braiding X Y).hom ▷ W ≫ A.oddScale₃ K.assocScalar Y X W ≫ (α_ Y X W).hom ≫
        Y ◁ A.oddScale₂ z X W ≫ Y ◁ (b.braiding X W).hom ≫
        Y ◁ A.prodProj W X ≫ A.prodProj Y (W ⊗ X) := by
  have right : ∀ {U U' U₁ U₁' V V' : A.carrier} {f : U ⟶ U'} {f₁ : U₁ ⟶ U₁'} {p : U ⟶ U₁}
      {p' : U' ⟶ U₁'}, p ≫ f₁ = f ≫ p' → ∀ g : V ⟶ V',
      (f ⊗ₘ g) ≫ p' ▷ V' = p ▷ V ≫ (f₁ ⊗ₘ g) := fun e g => by
    simp [← tensorHom_id, tensorHom_comp_tensorHom, e]
  have left : ∀ {U U' U₁ U₁' V V' : A.carrier} {f : U ⟶ U'} {f₁ : U₁ ⟶ U₁'} {p : U ⟶ U₁}
      {p' : U' ⟶ U₁'}, p ≫ f₁ = f ≫ p' → ∀ g : V ⟶ V',
      (g ⊗ₘ f) ≫ V' ◁ p' = V ◁ p ≫ (g ⊗ₘ f₁) := fun e g => by
    simp [← id_tensorHom, tensorHom_comp_tensorHom, e]
  have natQ : ∀ {U V U' V' : A.carrier} (f : U ⟶ U') (g : V ⟶ V'),
      (f ⊗ₘ g) ≫ A.prodProj U' V' = A.prodProj U V ≫ (f ⊗ₘ g) := fun f g =>
    (A.prodProj_naturality f g).symm
  have natS : ∀ {U V U' V' : A.carrier} (f : U ⟶ U') (g : V ⟶ V'),
      (f ⊗ₘ g) ≫ A.oddScale₂ z U' V' = A.oddScale₂ z U V ≫ (f ⊗ₘ g) := fun f g =>
    (A.oddScale₂_naturality z f g).symm
  have natS₃ : ∀ {U V R U' V' R' : A.carrier} (f : U ⟶ U') (g : V ⟶ V') (h : R ⟶ R'),
      ((f ⊗ₘ g) ⊗ₘ h) ≫ A.oddScale₃ K.assocScalar U' V' R' =
        A.oddScale₃ K.assocScalar U V R ≫ ((f ⊗ₘ g) ⊗ₘ h) := fun f g h =>
    (A.oddScale₃_naturality _ f g h).symm
  have natβ : ∀ {U V U' V' : A.carrier} (f : U ⟶ U') (g : V ⟶ V'),
      (f ⊗ₘ g) ≫ (b.braiding U' V').hom = (b.braiding U V).hom ≫ (g ⊗ₘ f) := fun f g =>
    @BraidedCategory.braiding_naturality _ _ _ b _ _ _ _ f g
  refine A.tensor_hom_ext_homogeneous₃ hX hY hW fun H M N i j l hH hM hN => ?_
  have e := congrArg (· ≫ (j ⊗ₘ (l ⊗ₘ i))) (K.hexagon_homogeneous b z hz hH hM hN)
  simp only [Category.assoc] at e
  simp only [Category.assoc, reassoc_of% (right (natQ i j).symm l),
    reassoc_of% (right (natS i j).symm l), reassoc_of% (right (natβ i j).symm l),
    reassoc_of% (left (natQ j l).symm i), reassoc_of% (left (natS i l).symm j),
    reassoc_of% (left (natβ i l).symm j), reassoc_of% (left (natQ l i).symm j),
    reassoc_of% (natQ (i ⊗ₘ j) l), reassoc_of% (natQ i (j ⊗ₘ l)),
    reassoc_of% (natS i (j ⊗ₘ l)), reassoc_of% (natβ i (j ⊗ₘ l)), natQ j (l ⊗ₘ i),
    reassoc_of% (natS₃ i j l), reassoc_of% (natS₃ j i l), reassoc_of% (natS₃ j l i),
    associator_naturality_assoc]
  exact e

/-- A hexagon of the scaled braiding. -/
theorem hexagon_scaled (b : BraidedCategory A.carrier) (z : ℂ)
    (hz : ∀ {X Y W : A.carrier}, A.IsOdd X → A.IsOdd Y → A.IsOdd W →
      X ◁ A.evenProj (Y ⊗ W) ≫ (α_ X Y W).inv ≫ (b.braiding X Y).hom ▷ W ≫ (α_ Y X W).hom ≫
          Y ◁ A.evenProj (X ⊗ W) =
        (z ^ 2 / (Real.sqrt K.ratio : ℂ)) •
          (X ◁ A.evenProj (Y ⊗ W) ≫ (α_ X Y W).inv ≫ A.evenProj (X ⊗ Y) ▷ W ≫
            (b.braiding X Y).hom ▷ W ≫ (α_ Y X W).hom ≫ Y ◁ A.evenProj (X ⊗ W)))
    {X Y W : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y) (hW : A.inExtension W) :
    K.assocHom X Y W ≫
        (A.prodι X (A.prodObj Y W) ≫ A.oddScale₂ z X (A.prodObj Y W) ≫
          (b.braiding X (A.prodObj Y W)).hom ≫ A.prodπ (A.prodObj Y W) X) ≫
        K.assocHom Y W X =
      A.prodHom (A.prodι X Y ≫ A.oddScale₂ z X Y ≫ (b.braiding X Y).hom ≫ A.prodπ Y X) (𝟙 W) ≫
        K.assocHom Y X W ≫
        A.prodHom (𝟙 Y)
          (A.prodι X W ≫ A.oddScale₂ z X W ≫ (b.braiding X W).hom ≫ A.prodπ W X) := by
  have main := K.hexagon_between_prodProj b z hz hX hY hW
  have main' := congrArg (fun f => A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W ≫ f ≫
    Y ◁ A.prodπ W X ≫ A.prodπ Y (A.prodObj W X)) main
  simp only [Category.assoc, A.prodι₃_prodProj_assoc, A.prodProj_π₃'] at main'
  have hmid : X ◁ A.prodπ Y W ≫ A.prodProj X (A.prodObj Y W) ≫
        A.oddScale₂ z X (A.prodObj Y W) ≫ (b.braiding X (A.prodObj Y W)).hom ≫
        A.prodProj (A.prodObj Y W) X ≫ A.prodι Y W ▷ X =
      X ◁ A.prodProj Y W ≫ A.prodProj X (Y ⊗ W) ≫ A.oddScale₂ z X (Y ⊗ W) ≫
        (b.braiding X (Y ⊗ W)).hom := by
    rw [← A.prodProj_braidingWith_assoc b, A.oddScale₂_prodProj_assoc, A.prodProj_idem_assoc,
      ← b.braiding_naturality_right X (A.prodι Y W), ← id_tensorHom, ← id_tensorHom,
      A.oddScale₂_naturality_assoc, A.prodProj_naturality_assoc,
      tensorHom_comp_tensorHom_assoc, A.prodπ_ι, Category.id_comp, id_tensorHom]
  have hone : ∀ U V : A.carrier,
      (A.prodι U V ≫ A.oddScale₂ z U V ≫ (b.braiding U V).hom ≫ A.prodπ V U) ≫ A.prodι V U =
        A.prodι U V ≫ A.oddScale₂ z U V ≫ (b.braiding U V).hom := fun U V => by
    simp only [Category.assoc, A.prodπ_ι]
    rw [← A.prodProj_braidingWith b, A.oddScale₂_prodProj_assoc, A.prodι_proj_assoc]
  have htwo : ∀ U V : A.carrier,
      A.prodπ U V ≫ (A.prodι U V ≫ A.oddScale₂ z U V ≫ (b.braiding U V).hom ≫ A.prodπ V U) =
        A.oddScale₂ z U V ≫ (b.braiding U V).hom ≫ A.prodπ V U := fun U V => by
    rw [A.prodπ_ι_assoc, ← A.oddScale₂_prodProj_assoc, A.prodProj_braidingWith_assoc b,
      A.prodProj_π]
  calc _ = A.prodι (A.prodObj X Y) W ≫ A.prodι X Y ▷ W ≫ A.oddScale₃ K.assocScalar X Y W ≫
        (α_ X Y W).hom ≫ (X ◁ A.prodπ Y W ≫ A.prodProj X (A.prodObj Y W) ≫
        A.oddScale₂ z X (A.prodObj Y W) ≫ (b.braiding X (A.prodObj Y W)).hom ≫
        A.prodProj (A.prodObj Y W) X ≫ A.prodι Y W ▷ X) ≫
        A.oddScale₃ K.assocScalar Y W X ≫ (α_ Y W X).hom ≫ Y ◁ A.prodπ W X ≫
        A.prodπ Y (A.prodObj W X) := by
          simp only [assocHom, Category.assoc, A.prodπ_ι_assoc]
    _ = _ := by
          rw [hmid]
          simp only [assocHom, Category.assoc, A.prodHom_prodι_assoc, A.prodπ_prodHom,
            tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc, hone,
            ← MonoidalCategory.whiskerLeft_comp_assoc, htwo]
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          exact main'

theorem braidHom_inv_id (X Y : A.carrier) : K.braidHom X Y ≫ K.braidInv X Y = 𝟙 _ := by
  simp only [braidHom, braidInv, Category.assoc, A.prodπ_ι_assoc]
  rw [← A.prodProj_braidingWith_assoc A.braided, Iso.hom_inv_id_assoc,
    A.oddScale₂_prodProj_assoc, A.oddScale₂_comp_assoc, K.phase_mul_conj, A.oddScale₂_one,
    Category.id_comp, A.prodι_proj_assoc, A.prodι_π]

theorem braidInv_eq (X Y : A.carrier) :
    K.braidInv Y X = A.prodι X Y ≫ A.oddScale₂ (conj K.phase) X Y ≫
      ((reverseBraiding A.carrier).braiding X Y).hom ≫ A.prodπ Y X :=
  congrArg (A.prodι X Y ≫ ·)
    (A.oddScale₂_braiding_assoc (reverseBraiding A.carrier) _ X Y _).symm

theorem braidInv_hom_id (X Y : A.carrier) : K.braidInv X Y ≫ K.braidHom X Y = 𝟙 _ := by
  simp only [braidHom, braidInv, Category.assoc, A.prodπ_ι_assoc]
  rw [← A.oddScale₂_prodProj_assoc, A.oddScale₂_comp_assoc, mul_comm, K.phase_mul_conj,
    A.oddScale₂_one, Category.id_comp, A.prodProj_braidingWith_assoc A.braided,
    Iso.inv_hom_id_assoc, A.prodProj_π, A.prodι_π]

/-- The braiding of the extension is natural. -/
theorem braidHom_naturality {X X' Y Y' : A.carrier} (f : X ⟶ X') (g : Y ⟶ Y') :
    A.prodHom f g ≫ K.braidHom X' Y' = K.braidHom X Y ≫ A.prodHom g f := by
  simp only [braidHom, A.prodHom_prodι_assoc, Category.assoc, A.prodπ_prodHom]
  rw [← A.oddScale₂_naturality_assoc, BraidedCategory.braiding_naturality_assoc]

/-- The first hexagon of the extension. -/
theorem hexagon_braidHom {X Y W : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y)
    (hW : A.inExtension W) :
    K.assocHom X Y W ≫ K.braidHom X (A.prodObj Y W) ≫ K.assocHom Y W X =
      A.prodHom (K.braidHom X Y) (𝟙 W) ≫ K.assocHom Y X W ≫
        A.prodHom (𝟙 Y) (K.braidHom X W) :=
  K.hexagon_scaled A.braided K.phase K.evenProj_braiding hX hY hW

/-- The first hexagon for the inverse braiding of the extension. -/
theorem hexagon_braidInv {X Y W : A.carrier} (hX : A.inExtension X) (hY : A.inExtension Y)
    (hW : A.inExtension W) :
    K.assocHom X Y W ≫ K.braidInv (A.prodObj Y W) X ≫ K.assocHom Y W X =
      A.prodHom (K.braidInv Y X) (𝟙 W) ≫ K.assocHom Y X W ≫
        A.prodHom (𝟙 Y) (K.braidInv W X) := by
  simp only [braidInv_eq]
  exact K.hexagon_scaled (reverseBraiding A.carrier) (conj K.phase) K.evenProj_braiding_inv
    hX hY hW

/-- The braiding of the extension as an isomorphism. -/
def braidIso (X Y : K.Extension) : X ⊗ Y ≅ Y ⊗ X :=
  ObjectProperty.isoMk _
    { hom := K.braidHom X.obj Y.obj
      inv := K.braidInv X.obj Y.obj
      hom_inv_id := K.braidHom_inv_id X.obj Y.obj
      inv_hom_id := K.braidInv_hom_id X.obj Y.obj }

instance braidedCategory : BraidedCategory K.Extension where
  braiding := K.braidIso
  braiding_naturality_right X {_ _} f :=
    K.hom_ext (K.braidHom_naturality (𝟙 X.obj) f.hom)
  braiding_naturality_left {_ _} f Z :=
    K.hom_ext (K.braidHom_naturality f.hom (𝟙 Z.obj))
  hexagon_forward X Y W := K.hom_ext (K.hexagon_braidHom X.property Y.property W.property)
  hexagon_reverse X Y W :=
    (Iso.inv_eq_inv ((α_ X Y W).symm ≪≫ K.braidIso (X ⊗ Y) W ≪≫ (α_ W X Y).symm)
      (whiskerLeftIso X (K.braidIso Y W) ≪≫ (α_ X W Y).symm ≪≫
        whiskerRightIso (K.braidIso X W) Y)).1
      (K.hom_ext ((Category.assoc _ _ _).trans
        ((K.hexagon_braidInv W.property X.property Y.property).trans
          (Category.assoc _ _ _).symm)))

@[simp]
theorem braiding_hom_hom (X Y : K.Extension) :
    (β_ X Y).hom.hom = K.braidHom X.obj Y.obj :=
  rfl

end Coefficients

end OddAmbient

end Canon

end
