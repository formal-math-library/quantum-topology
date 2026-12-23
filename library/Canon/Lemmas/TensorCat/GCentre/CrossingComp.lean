import Canon.Lemmas.TensorCat.GCentre.CrossingOps

/-!
# Composition of crossings

Let `c` be a crossing of degree `h` of `A` and `c'` one of degree `g` of the crossed object.  With
an anchor of degree `g` they compose to a crossing of degree `g * h` of `A`
(`Grading.Crossing.comp`), whose isomorphism at `W₁ ⊗ W₂` is the composite of those of `c` at
`W₂` and of `c'` at `W₁` (`Grading.Crossing.comp_e_tensor`).
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading.Crossing

open CategoryTheory MonoidalCategory

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C} {g h : G} {A : γ.GCentre} (c : Crossing γ h A) (c' : Crossing γ g c.pt)

/-- The composite of the isomorphisms of `c` at `W₂` and of `c'` at `W₁`. -/
@[simps!]
def pairE (W₁ W₂ : C) (h₁ : γ.component g W₁) (h₂ : γ.component h W₂) :
    (W₁ ⊗ W₂) ⊗ A.1 ≅ c'.pt.1 ⊗ (W₁ ⊗ W₂) :=
  α_ W₁ W₂ A.1 ≪≫ whiskerLeftIso W₁ (c.e W₂ h₂) ≪≫ (α_ W₁ c.pt.1 W₂).symm ≪≫
    whiskerRightIso (c'.e W₁ h₁) W₂ ≪≫ α_ c'.pt.1 W₁ W₂

/-- The composite is natural in the first variable. -/
theorem pairE_natural_left {W₁ W₁' W₂ : C} (h₁ : γ.component g W₁) (h₁' : γ.component g W₁')
    (h₂ : γ.component h W₂) (f : W₁ ⟶ W₁') :
    (f ▷ W₂) ▷ A.1 ≫ (pairE c c' W₁' W₂ h₁' h₂).hom =
      (pairE c c' W₁ W₂ h₁ h₂).hom ≫ c'.pt.1 ◁ f ▷ W₂ := by
  simp only [pairE_hom]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ (W₂ ⊗ A.1) ≫ W₁' ◁ (c.e W₂ h₂).hom) ⊗≫ (c'.e W₁' h₁').hom ▷ W₂ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ W₁ ◁ (c.e W₂ h₂).hom ⊗≫ (f ▷ c.pt.1 ≫ (c'.e W₁' h₁').hom) ▷ W₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [c'.natural h₁ h₁' f]; monoidal

/-- The composite is natural in the second variable. -/
theorem pairE_natural_right {W₁ W₂ W₂' : C} (h₁ : γ.component g W₁) (h₂ : γ.component h W₂)
    (h₂' : γ.component h W₂') (f : W₂ ⟶ W₂') :
    (W₁ ◁ f) ▷ A.1 ≫ (pairE c c' W₁ W₂' h₁ h₂').hom =
      (pairE c c' W₁ W₂ h₁ h₂).hom ≫ c'.pt.1 ◁ W₁ ◁ f := by
  simp only [pairE_hom]
  calc
    _ = 𝟙 _ ⊗≫ W₁ ◁ (f ▷ A.1 ≫ (c.e W₂' h₂').hom) ⊗≫ (c'.e W₁ h₁).hom ▷ W₂' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ W₁ ◁ (c.e W₂ h₂).hom ⊗≫
        ((W₁ ⊗ c.pt.1) ◁ f ≫ (c'.e W₁ h₁).hom ▷ W₂') ⊗≫ 𝟙 _ := by
      rw [c.natural h₂ h₂' f]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- An object of degree `1` may be moved from the first variable to the second. -/
theorem pairE_middle {W₁ Y W₂ : C} (h₁ : γ.component g W₁) (hY : γ.component 1 Y)
    (h₂ : γ.component h W₂) (hl : γ.component g (W₁ ⊗ Y)) (hr : γ.component h (Y ⊗ W₂)) :
    (pairE c c' (W₁ ⊗ Y) W₂ hl h₂).hom = (α_ W₁ Y W₂).hom ▷ A.1 ≫
      (pairE c c' W₁ (Y ⊗ W₂) h₁ hr).hom ≫ c'.pt.1 ◁ (α_ W₁ Y W₂).inv := by
  simp only [pairE_hom, c.tensor_left Y W₂ hY h₂ hr, c'.tensor_right W₁ Y h₁ hY hl]
  calc
    _ = 𝟙 _ ⊗≫ W₁ ◁ Y ◁ (c.e W₂ h₂).hom ⊗≫ W₁ ◁ (c.pt.2.β Y hY).inv ▷ W₂ ⊗≫
        (c'.e W₁ h₁).hom ▷ (Y ⊗ W₂) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by monoidal

/-- The composite at `W₁` and `W₂ ⊗ Y`, for `Y` of degree `1`. -/
theorem pairE_right {W₁ W₂ Y : C} (h₁ : γ.component g W₁) (h₂ : γ.component h W₂)
    (hY : γ.component 1 Y) (hr : γ.component h (W₂ ⊗ Y)) :
    (pairE c c' W₁ (W₂ ⊗ Y) h₁ hr).hom = (α_ W₁ W₂ Y).inv ▷ A.1 ≫ (α_ (W₁ ⊗ W₂) Y A.1).hom ≫
      (W₁ ⊗ W₂) ◁ (A.2.β Y hY).inv ≫ (α_ (W₁ ⊗ W₂) A.1 Y).inv ≫
        (pairE c c' W₁ W₂ h₁ h₂).hom ▷ Y ≫ (α_ c'.pt.1 (W₁ ⊗ W₂) Y).hom ≫
          c'.pt.1 ◁ (α_ W₁ W₂ Y).hom := by
  simp only [pairE_hom, c.tensor_right W₂ Y h₂ hY hr]
  monoidal

/-- The composite at `X ⊗ W₁` and `W₂`, for `X` of degree `1`. -/
theorem pairE_left {X W₁ W₂ : C} (hX : γ.component 1 X) (h₁ : γ.component g W₁)
    (h₂ : γ.component h W₂) (hl : γ.component g (X ⊗ W₁)) :
    (pairE c c' (X ⊗ W₁) W₂ hl h₂).hom = (α_ X W₁ W₂).hom ▷ A.1 ≫ (α_ X (W₁ ⊗ W₂) A.1).hom ≫
      X ◁ (pairE c c' W₁ W₂ h₁ h₂).hom ≫ (α_ X c'.pt.1 (W₁ ⊗ W₂)).inv ≫
        (c'.pt.2.β X hX).inv ▷ (W₁ ⊗ W₂) ≫ (α_ c'.pt.1 X (W₁ ⊗ W₂)).hom ≫
          c'.pt.1 ◁ (α_ X W₁ W₂).inv := by
  simp only [pairE_hom, c'.tensor_left X W₁ hX h₁ hl]
  monoidal

variable [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
  (a : Anchor k γ g)

/-- The isomorphism of the composite crossing at `W`, as a morphism. -/
def compHom (W : C) (hW : γ.component (g * h) W) : W ⊗ A.1 ⟶ c'.pt.1 ⊗ W :=
  a.d⁻¹ • (a.incl W ▷ A.1 ≫ (pairE c c' a.V (a.V' ⊗ W) a.mem (a.retract_mem_mul hW)).hom ≫
    c'.pt.1 ◁ a.proj W)

omit [MonoidalLinear k C] in
/-- The morphisms of the composite crossing are natural. -/
theorem compHom_natural {W W' : C} (hW : γ.component (g * h) W) (hW' : γ.component (g * h) W')
    (f : W ⟶ W') :
    f ▷ A.1 ≫ compHom c c' a W' hW' = compHom c c' a W hW ≫ c'.pt.1 ◁ f := by
  simp only [compHom, Linear.comp_smul, Linear.smul_comp, Category.assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, a.incl_naturality, comp_whiskerRight_assoc,
    reassoc_of% pairE_natural_right c c' a.mem (a.retract_mem_mul hW) (a.retract_mem_mul hW')
      (a.V' ◁ f), ← MonoidalCategory.whiskerLeft_comp, a.proj_naturality,
    MonoidalCategory.whiskerLeft_comp]

/-- The composite crossing at a tensor product `W₁ ⊗ W₂`. -/
theorem compHom_tensor (W₁ W₂ : C) (h₁ : γ.component g W₁) (h₂ : γ.component h W₂)
    (h12 : γ.component (g * h) (W₁ ⊗ W₂)) :
    compHom c c' a (W₁ ⊗ W₂) h12 = (pairE c c' W₁ W₂ h₁ h₂).hom := by
  have hY : γ.component 1 (a.V' ⊗ W₁) := a.retract_mem h₁
  have hYW : γ.component h ((a.V' ⊗ W₁) ⊗ W₂) := by simpa using γ.tensor_mem hY h₂
  have hVY : γ.component g (a.V ⊗ (a.V' ⊗ W₁)) := a.double_mem h₁
  have n2 := pairE_natural_right c c' a.mem hYW (a.retract_mem_mul h12) (α_ a.V' W₁ W₂).hom
  have n1 := pairE_natural_left c c' hVY h₁ h₂ (a.proj W₁)
  have m := pairE_middle c c' a.mem hY h₂ hVY hYW
  rw [compHom, a.incl_tensor, a.proj_tensor]
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% n2, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← reassoc_of% m, ← n1,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight, a.incl_proj]
  simp [smul_smul, inv_mul_cancel₀ a.d_ne_zero]

/-- The composite of two crossings. -/
def comp : Crossing γ (g * h) A where
  pt := c'.pt
  e W hW :=
    { hom := compHom c c' a W hW
      inv := a.d⁻¹ • (c'.pt.1 ◁ a.incl W ≫
        (pairE c c' a.V (a.V' ⊗ W) a.mem (a.retract_mem_mul hW)).inv ≫ a.proj W ▷ A.1)
      hom_inv_id := by
        have hVY := γ.tensor_mem a.mem (a.retract_mem_mul hW)
        rw [Linear.comp_smul, ← reassoc_of% compHom_natural c c' a hW hVY (a.incl W),
          compHom_tensor c c' a a.V _ a.mem (a.retract_mem_mul hW), Iso.hom_inv_id_assoc,
          ← comp_whiskerRight, a.incl_proj]
        simp [smul_smul, inv_mul_cancel₀ a.d_ne_zero]
      inv_hom_id := by
        have hVY := γ.tensor_mem a.mem (a.retract_mem_mul hW)
        rw [Linear.smul_comp, Category.assoc, Category.assoc,
          compHom_natural c c' a hVY hW (a.proj W),
          compHom_tensor c c' a a.V _ a.mem (a.retract_mem_mul hW), Iso.inv_hom_id_assoc,
          ← MonoidalCategory.whiskerLeft_comp, a.incl_proj]
        simp [smul_smul, inv_mul_cancel₀ a.d_ne_zero] }
  natural hW hW' f := compHom_natural c c' a hW hW' f
  tensor_right W Y hW hY hWY := by
    have hU := a.retract_mem_mul hW
    have hUY : γ.component h ((a.V' ⊗ W) ⊗ Y) := by simpa using γ.tensor_mem hU hY
    have n2 := pairE_natural_right c c' a.mem hUY (a.retract_mem_mul hWY) (α_ a.V' W Y).hom
    change compHom c c' a (W ⊗ Y) hWY = _ ≫ _ ≫ _ ≫ compHom c c' a W hW ▷ Y ≫ _
    simp only [compHom, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    congr 1
    rw [a.incl_tensor, a.proj_tensor]
    simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% n2, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, pairE_right c c' a.mem hU hY hUY]
    calc
      _ = 𝟙 _ ⊗≫ (a.incl W ▷ (Y ⊗ A.1) ≫ (a.V ⊗ (a.V' ⊗ W)) ◁ (A.2.β Y hY).inv) ⊗≫
          (pairE c c' a.V (a.V' ⊗ W) a.mem hU).hom ▷ Y ⊗≫
            c'.pt.1 ◁ a.proj W ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  tensor_left X W hX hW hXW := by
    have hU := a.retract_mem_mul hW
    have hXV : γ.component g (X ⊗ a.V) := by simpa using γ.tensor_mem hX a.mem
    have hp := γ.tensor_mem hXV hU
    have hq : γ.component (g * h) (X ⊗ (a.V ⊗ (a.V' ⊗ W))) := by
      simpa using γ.tensor_mem hX (γ.tensor_mem a.mem hU)
    have e1 : compHom c c' a (X ⊗ W) hXW = a.d⁻¹ • ((X ◁ a.incl W) ▷ A.1 ≫
        compHom c c' a _ hq ≫ c'.pt.1 ◁ X ◁ a.proj W) := by
      rw [reassoc_of% compHom_natural c c' a hXW hq (X ◁ a.incl W),
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, a.incl_proj]
      simp [smul_smul, inv_mul_cancel₀ a.d_ne_zero]
    have e2 : compHom c c' a _ hq = (α_ X a.V (a.V' ⊗ W)).inv ▷ A.1 ≫
        (pairE c c' (X ⊗ a.V) (a.V' ⊗ W) hXV hU).hom ≫
          c'.pt.1 ◁ (α_ X a.V (a.V' ⊗ W)).hom := by
      rw [← compHom_tensor c c' a _ _ hXV hU hp,
        reassoc_of% compHom_natural c c' a hq hp (α_ X a.V (a.V' ⊗ W)).inv,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
    change compHom c c' a (X ⊗ W) hXW = _ ≫ X ◁ compHom c c' a W hW ≫ _
    rw [e1, e2, pairE_left c c' hX a.mem hU hXV]
    simp only [compHom, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    congr 1
    calc
      _ = 𝟙 _ ⊗≫ X ◁ a.incl W ▷ A.1 ⊗≫ X ◁ (pairE c c' a.V (a.V' ⊗ W) a.mem hU).hom ⊗≫
          ((c'.pt.2.β X hX).inv ▷ (a.V ⊗ (a.V' ⊗ W)) ≫ (c'.pt.1 ⊗ X) ◁ a.proj W) ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- The composite crossing at a tensor product. -/
theorem comp_e_tensor (W₁ W₂ : C) (h₁ : γ.component g W₁) (h₂ : γ.component h W₂)
    (h12 : γ.component (g * h) (W₁ ⊗ W₂)) :
    ((comp c c' a).e (W₁ ⊗ W₂) h12).hom = (pairE c c' W₁ W₂ h₁ h₂).hom :=
  compHom_tensor c c' a W₁ W₂ h₁ h₂ h12

include a in
/-- To lie over a morphism it is enough to do so at the tensor products. -/
theorem isOver_of_tensor {B : γ.GCentre} {d : Crossing γ (g * h) A} {d' : Crossing γ (g * h) B}
    {f : A ⟶ B} {m : d.pt ⟶ d'.pt}
    (H : ∀ W₁ W₂, γ.component g W₁ → γ.component h W₂ → ∀ h12 : γ.component (g * h) (W₁ ⊗ W₂),
      (d.e (W₁ ⊗ W₂) h12).hom ≫ m.f ▷ (W₁ ⊗ W₂) =
        (W₁ ⊗ W₂) ◁ f.f ≫ (d'.e (W₁ ⊗ W₂) h12).hom) :
    d.IsOver d' f m := fun W hW => by
  have hVY := γ.tensor_mem a.mem (a.retract_mem_mul hW)
  have hH := H a.V _ a.mem (a.retract_mem_mul hW) hVY
  have key : a.d • ((d.e W hW).hom ≫ m.f ▷ W) = a.d • (W ◁ f.f ≫ (d'.e W hW).hom) := by
    calc a.d • ((d.e W hW).hom ≫ m.f ▷ W)
        = (d.e W hW).hom ≫ d.pt.1 ◁ (a.incl W ≫ a.proj W) ≫ m.f ▷ W := by
          rw [a.incl_proj]; simp
      _ = a.incl W ▷ A.1 ≫ ((d.e _ hVY).hom ≫ m.f ▷ _) ≫ d'.pt.1 ◁ a.proj W := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange,
            ← reassoc_of% d.natural hW hVY (a.incl W), Category.assoc]
      _ = a.incl W ▷ A.1 ≫ ((a.V ⊗ (a.V' ⊗ W)) ◁ f.f ≫ a.proj W ▷ B.1) ≫ (d'.e W hW).hom := by
          rw [hH, Category.assoc, Category.assoc, d'.natural hVY hW (a.proj W)]
      _ = _ := by
          rw [whisker_exchange, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight,
            a.incl_proj, Category.assoc]
          simp
  exact smul_right_injective _ a.d_ne_zero key

end TensorCat.Grading.Crossing
