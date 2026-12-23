/-
Polynomiality of the gauge action on the changes of the constraints, and its derivative.
-/
import Canon.Lemmas.AlgebraicGeometry.OpenOrbits
import Canon.Lemmas.Ocneanu.GaugeSpace
import Canon.Lemmas.Ocneanu.HomPoly

/-!
# The gauge action is polynomial

For a multifusion category `C` over a field `k` the action
`TensorCat.Ocneanu.gaugeAct : Gauge C × Gauge C × Change C → Change C` of pairs of gauges on
the changes of the constraints is a polynomial map between finite-dimensional spaces: each of
its components is a composite of whiskerings of the components of its arguments.  Its
derivative at `(1, 1, x)` is the linear map `TensorCat.Ocneanu.gaugeActDeriv k x`, given by the
Leibniz rule; in the direction `(η, -η, 0)` it is the first-order gauge transformation of `x`
by `η`.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory PolyMap

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [Linear k C] [MonoidalPreadditive C] [IsMultifusion k C]

/-- The derivative of the gauge action at `(1, 1, x)`, as a linear map: the direction
`(g, h, y)` is sent to the change with the associator component
`g.m X Y ▷ Z ≫ x.a X Y Z + g.m (X ⊗ Y) Z ≫ x.a X Y Z + y.a X Y Z + x.a X Y Z ≫ h.m X (Y ⊗ Z) +
x.a X Y Z ≫ X ◁ h.m Y Z` and the unitor components
`g.e ▷ X ≫ x.l X + g.m 𝟙 X ≫ x.l X + y.l X` and `X ◁ g.e ≫ x.r X + g.m X 𝟙 ≫ x.r X + y.r X`. -/
def gaugeActDeriv (x : Change C) : Gauge C × Gauge C × Change C →ₗ[k] Change C where
  toFun p :=
    { a := fun X Y Z => p.1.m X Y ▷ Z ≫ x.a X Y Z + p.1.m (X ⊗ Y) Z ≫ x.a X Y Z +
        p.2.2.a X Y Z + x.a X Y Z ≫ p.2.1.m X (Y ⊗ Z) + x.a X Y Z ≫ X ◁ p.2.1.m Y Z
      l := fun X => p.1.e ▷ X ≫ x.l X + p.1.m (𝟙_ C) X ≫ x.l X + p.2.2.l X
      r := fun X => X ◁ p.1.e ≫ x.r X + p.1.m X (𝟙_ C) ≫ x.r X + p.2.2.r X
      a_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        rw [reassoc_of% p.1.tensorHom_comp_m_whiskerRight, reassoc_of% p.1.m_naturality,
          x.a_naturality, p.2.2.a_naturality, reassoc_of% x.a_naturality,
          p.2.1.m_naturality, reassoc_of% x.a_naturality,
          p.2.1.tensorHom_comp_whiskerLeft_m]
      l_naturality := fun {X Y} f => by
        have h1 : (𝟙_ C ◁ f) ≫ p.1.e ▷ Y = p.1.e ▷ X ≫ (𝟙_ C ◁ f) := whisker_exchange _ _
        have h2 : (𝟙_ C ◁ f) ≫ p.1.m (𝟙_ C) Y = p.1.m (𝟙_ C) X ≫ (𝟙_ C ◁ f) := by
          simpa using p.1.m_naturality (𝟙 (𝟙_ C)) f
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        rw [reassoc_of% h1, reassoc_of% h2, x.l_naturality, p.2.2.l_naturality]
      r_naturality := fun {X Y} f => by
        have h1 : (f ▷ 𝟙_ C) ≫ Y ◁ p.1.e = X ◁ p.1.e ≫ (f ▷ 𝟙_ C) :=
          (whisker_exchange _ _).symm
        have h2 : (f ▷ 𝟙_ C) ≫ p.1.m Y (𝟙_ C) = p.1.m X (𝟙_ C) ≫ (f ▷ 𝟙_ C) := by
          simpa using p.1.m_naturality f (𝟙 (𝟙_ C))
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        rw [reassoc_of% h1, reassoc_of% h2, x.r_naturality, p.2.2.r_naturality] }
  map_add' p q := by
    refine Change.ext (funext fun X => funext fun Y => funext fun Z => ?_) (funext fun X => ?_)
      (funext fun X => ?_)
    · simp only [Prod.fst_add, Prod.snd_add, Gauge.add_m, Change.add_a,
        MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp, Preadditive.comp_add]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Gauge.add_m, Gauge.add_e, Change.add_l,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Gauge.add_m, Gauge.add_e, Change.add_r,
        MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
      abel
  map_smul' t p := by
    have : MonoidalLinear k C := IsMultitensor.monoidalLinear
    refine Change.ext (funext fun X => funext fun Y => funext fun Z => ?_) (funext fun X => ?_)
      (funext fun X => ?_)
    · simp only [Prod.smul_fst, Prod.smul_snd, Gauge.smul_m, Change.smul_a,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, RingHom.id_apply, smul_add]
    · simp only [Prod.smul_fst, Prod.smul_snd, Gauge.smul_m, Gauge.smul_e, Change.smul_l,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp, RingHom.id_apply, smul_add]
    · simp only [Prod.smul_fst, Prod.smul_snd, Gauge.smul_m, Gauge.smul_e, Change.smul_r,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, RingHom.id_apply, smul_add]

/-- The associator component of the derivative of the gauge action. -/
@[simp] theorem gaugeActDeriv_a (x : Change C) (p : Gauge C × Gauge C × Change C) (X Y Z : C) :
    (gaugeActDeriv k x p).a X Y Z = p.1.m X Y ▷ Z ≫ x.a X Y Z + p.1.m (X ⊗ Y) Z ≫ x.a X Y Z +
      p.2.2.a X Y Z + x.a X Y Z ≫ p.2.1.m X (Y ⊗ Z) + x.a X Y Z ≫ X ◁ p.2.1.m Y Z := rfl

/-- The left unitor component of the derivative of the gauge action. -/
@[simp] theorem gaugeActDeriv_l (x : Change C) (p : Gauge C × Gauge C × Change C) (X : C) :
    (gaugeActDeriv k x p).l X = p.1.e ▷ X ≫ x.l X + p.1.m (𝟙_ C) X ≫ x.l X + p.2.2.l X := rfl

/-- The right unitor component of the derivative of the gauge action. -/
@[simp] theorem gaugeActDeriv_r (x : Change C) (p : Gauge C × Gauge C × Change C) (X : C) :
    (gaugeActDeriv k x p).r X = X ◁ p.1.e ≫ x.r X + p.1.m X (𝟙_ C) ≫ x.r X + p.2.2.r X := rfl

section Components

variable (X Y Z : C)

omit [IsMultifusion k C] in
/-- The projection of a triple `(g, h, y)` to the gauge `g`, as a linear map. -/
abbrev tripleFst : Gauge C × Gauge C × Change C →ₗ[k] Gauge C :=
  LinearMap.fst k (Gauge C) (Gauge C × Change C)

omit [IsMultifusion k C] in
/-- The projection of a triple `(g, h, y)` to the gauge `h`, as a linear map. -/
abbrev tripleSnd : Gauge C × Gauge C × Change C →ₗ[k] Gauge C :=
  LinearMap.fst k (Gauge C) (Change C) ∘ₗ LinearMap.snd k (Gauge C) (Gauge C × Change C)

omit [IsMultifusion k C] in
/-- The projection of a triple `(g, h, y)` to the change `y`, as a linear map. -/
abbrev tripleThd : Gauge C × Gauge C × Change C →ₗ[k] Change C :=
  LinearMap.snd k (Gauge C) (Change C) ∘ₗ LinearMap.snd k (Gauge C) (Gauge C × Change C)

/-- The associator component of the gauge action is polynomial. -/
theorem isPolyMap_gaugeAct_a :
    IsPolyMap k (fun p : Gauge C × Gauge C × Change C => (gaugeAct p).a X Y Z) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.1.m X Y) :=
    (Gauge.mHom k X Y ∘ₗ tripleFst k).isPolyMap
  have h₂ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.1.m (X ⊗ Y) Z) :=
    (Gauge.mHom k (X ⊗ Y) Z ∘ₗ tripleFst k).isPolyMap
  have h₃ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.2.2.a X Y Z) :=
    (Change.aHom k X Y Z ∘ₗ tripleThd k).isPolyMap
  have h₄ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.2.1.m X (Y ⊗ Z)) :=
    (Gauge.mHom k X (Y ⊗ Z) ∘ₗ tripleSnd k).isPolyMap
  have h₅ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.2.1.m Y Z) :=
    (Gauge.mHom k Y Z ∘ₗ tripleSnd k).isPolyMap
  exact (h₁.whiskerRight Z).homComp (h₂.homComp (h₃.homComp (h₄.homComp (h₅.whiskerLeft X))))

/-- The left unitor component of the gauge action is polynomial. -/
theorem isPolyMap_gaugeAct_l :
    IsPolyMap k (fun p : Gauge C × Gauge C × Change C => (gaugeAct p).l X) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.1.e) :=
    (Gauge.eHom (C := C) k ∘ₗ tripleFst k).isPolyMap
  have h₂ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.1.m (𝟙_ C) X) :=
    (Gauge.mHom k (𝟙_ C) X ∘ₗ tripleFst k).isPolyMap
  have h₃ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.2.2.l X) :=
    (Change.lHom k X ∘ₗ tripleThd k).isPolyMap
  exact (h₁.whiskerRight X).homComp (h₂.homComp h₃)

/-- The right unitor component of the gauge action is polynomial. -/
theorem isPolyMap_gaugeAct_r :
    IsPolyMap k (fun p : Gauge C × Gauge C × Change C => (gaugeAct p).r X) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.1.e) :=
    (Gauge.eHom (C := C) k ∘ₗ tripleFst k).isPolyMap
  have h₂ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.1.m X (𝟙_ C)) :=
    (Gauge.mHom k X (𝟙_ C) ∘ₗ tripleFst k).isPolyMap
  have h₃ : IsPolyMap k (fun p : Gauge C × Gauge C × Change C => p.2.2.r X) :=
    (Change.rHom k X ∘ₗ tripleThd k).isPolyMap
  exact (h₁.whiskerLeft X).homComp (h₂.homComp h₃)

variable (x : Change C)

/-- The derivative at `(1, 1, x)` of the associator component of the gauge action. -/
theorem hasPolyDeriv_gaugeAct_a :
    HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => (gaugeAct p).a X Y Z)
      ((1 : Gauge C), (1 : Gauge C), x) (Change.aHom k X Y Z ∘ₗ gaugeActDeriv k x) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.1.m X Y)
      ((1 : Gauge C), (1 : Gauge C), x) (Gauge.mHom k X Y ∘ₗ tripleFst k) :=
    (Gauge.mHom k X Y ∘ₗ tripleFst k).hasPolyDeriv _
  have h₂ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.1.m (X ⊗ Y) Z)
      ((1 : Gauge C), (1 : Gauge C), x) (Gauge.mHom k (X ⊗ Y) Z ∘ₗ tripleFst k) :=
    (Gauge.mHom k (X ⊗ Y) Z ∘ₗ tripleFst k).hasPolyDeriv _
  have h₃ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.2.2.a X Y Z)
      ((1 : Gauge C), (1 : Gauge C), x)
      (Change.aHom k X Y Z ∘ₗ tripleThd k) :=
    (Change.aHom k X Y Z ∘ₗ tripleThd k).hasPolyDeriv _
  have h₄ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.2.1.m X (Y ⊗ Z))
      ((1 : Gauge C), (1 : Gauge C), x)
      (Gauge.mHom k X (Y ⊗ Z) ∘ₗ tripleSnd k) :=
    (Gauge.mHom k X (Y ⊗ Z) ∘ₗ tripleSnd k).hasPolyDeriv _
  have h₅ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.2.1.m Y Z)
      ((1 : Gauge C), (1 : Gauge C), x)
      (Gauge.mHom k Y Z ∘ₗ tripleSnd k) :=
    (Gauge.mHom k Y Z ∘ₗ tripleSnd k).hasPolyDeriv _
  refine ((h₁.whiskerRight Z).homComp
    (h₂.homComp (h₃.homComp (h₄.homComp (h₅.whiskerLeft X))))).congr_deriv fun δ => ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    Linear.rightComp_apply, Linear.leftComp_apply, Gauge.mHom, Change.aHom, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply, Gauge.one_m, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, gaugeActDeriv_a,
    whiskerRightHom_apply, whiskerLeftHom_apply, Preadditive.comp_add]
  abel

/-- The derivative at `(1, 1, x)` of the left unitor component of the gauge action. -/
theorem hasPolyDeriv_gaugeAct_l :
    HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => (gaugeAct p).l X)
      ((1 : Gauge C), (1 : Gauge C), x) (Change.lHom k X ∘ₗ gaugeActDeriv k x) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.1.e)
      ((1 : Gauge C), (1 : Gauge C), x) (Gauge.eHom k ∘ₗ tripleFst k) :=
    (Gauge.eHom (C := C) k ∘ₗ tripleFst k).hasPolyDeriv _
  have h₂ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.1.m (𝟙_ C) X)
      ((1 : Gauge C), (1 : Gauge C), x) (Gauge.mHom k (𝟙_ C) X ∘ₗ tripleFst k) :=
    (Gauge.mHom k (𝟙_ C) X ∘ₗ tripleFst k).hasPolyDeriv _
  have h₃ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.2.2.l X)
      ((1 : Gauge C), (1 : Gauge C), x) (Change.lHom k X ∘ₗ tripleThd k) :=
    (Change.lHom k X ∘ₗ tripleThd k).hasPolyDeriv _
  refine ((h₁.whiskerRight X).homComp (h₂.homComp h₃)).congr_deriv fun δ => ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    Linear.rightComp_apply, Linear.leftComp_apply, Gauge.mHom, Gauge.eHom, Change.lHom,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply, Gauge.one_m,
    Gauge.one_e, id_whiskerRight, Category.id_comp, gaugeActDeriv_l, whiskerRightHom_apply]
  abel

/-- The derivative at `(1, 1, x)` of the right unitor component of the gauge action. -/
theorem hasPolyDeriv_gaugeAct_r :
    HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => (gaugeAct p).r X)
      ((1 : Gauge C), (1 : Gauge C), x) (Change.rHom k X ∘ₗ gaugeActDeriv k x) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.1.e)
      ((1 : Gauge C), (1 : Gauge C), x) (Gauge.eHom k ∘ₗ tripleFst k) :=
    (Gauge.eHom (C := C) k ∘ₗ tripleFst k).hasPolyDeriv _
  have h₂ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.1.m X (𝟙_ C))
      ((1 : Gauge C), (1 : Gauge C), x) (Gauge.mHom k X (𝟙_ C) ∘ₗ tripleFst k) :=
    (Gauge.mHom k X (𝟙_ C) ∘ₗ tripleFst k).hasPolyDeriv _
  have h₃ : HasPolyDeriv k (fun p : Gauge C × Gauge C × Change C => p.2.2.r X)
      ((1 : Gauge C), (1 : Gauge C), x) (Change.rHom k X ∘ₗ tripleThd k) :=
    (Change.rHom k X ∘ₗ tripleThd k).hasPolyDeriv _
  refine ((h₁.whiskerLeft X).homComp (h₂.homComp h₃)).congr_deriv fun δ => ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    Linear.rightComp_apply, Linear.leftComp_apply, Gauge.mHom, Gauge.eHom, Change.rHom,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply, Gauge.one_m,
    Gauge.one_e, MonoidalCategory.whiskerLeft_id, Category.id_comp, gaugeActDeriv_r,
    whiskerLeftHom_apply]
  abel

end Components

section Assembly

/-- The gauge action of a multifusion category is a polynomial map. -/
theorem isPolyMap_gaugeAct :
    IsPolyMap k (gaugeAct : Gauge C × Gauge C × Change C → Change C) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine IsPolyMap.of_comp_injective (Change.evalOut k) (Change.evalOut_injective k) ?_
  exact IsPolyMap.prodMk
    (p := fun (v : Gauge C × Gauge C × Change C) (a b c : SimpleClass C) =>
      (gaugeAct v).a a.out b.out c.out)
    (q := fun v : Gauge C × Gauge C × Change C =>
      ((fun a : SimpleClass C => (gaugeAct v).l a.out),
        fun a : SimpleClass C => (gaugeAct v).r a.out))
    (isPolyMap_pi.2 fun a => isPolyMap_pi.2 fun b => isPolyMap_pi.2 fun c =>
      isPolyMap_gaugeAct_a k a.out b.out c.out)
    (IsPolyMap.prodMk (isPolyMap_pi.2 fun a => isPolyMap_gaugeAct_l k a.out)
      (isPolyMap_pi.2 fun a => isPolyMap_gaugeAct_r k a.out))

/-- The derivative of the gauge action at `(1, 1, x)` is `gaugeActDeriv k x`. -/
theorem hasPolyDeriv_gaugeAct (x : Change C) :
    HasPolyDeriv k gaugeAct ((1 : Gauge C), (1 : Gauge C), x) (gaugeActDeriv k x) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine HasPolyDeriv.of_comp_injective (Change.evalOut k) (Change.evalOut_injective k) ?_
  have ha : HasPolyDeriv k (fun (v : Gauge C × Gauge C × Change C) (a b c : SimpleClass C) =>
      (gaugeAct v).a a.out b.out c.out) ((1 : Gauge C), (1 : Gauge C), x)
      ((LinearMap.pi fun a : SimpleClass C => LinearMap.pi fun b : SimpleClass C =>
        LinearMap.pi fun c : SimpleClass C => Change.aHom k a.out b.out c.out) ∘ₗ
          gaugeActDeriv k x) :=
    hasPolyDeriv_pi.2 fun a => (hasPolyDeriv_pi.2 fun b => (hasPolyDeriv_pi.2 fun c =>
      (hasPolyDeriv_gaugeAct_a k a.out b.out c.out x).congr_deriv fun _ => rfl).congr_deriv
        fun _ => rfl).congr_deriv fun _ => rfl
  have hl : HasPolyDeriv k (fun (v : Gauge C × Gauge C × Change C) (a : SimpleClass C) =>
      (gaugeAct v).l a.out) ((1 : Gauge C), (1 : Gauge C), x)
      ((LinearMap.pi fun a : SimpleClass C => Change.lHom k a.out) ∘ₗ gaugeActDeriv k x) :=
    hasPolyDeriv_pi.2 fun a => (hasPolyDeriv_gaugeAct_l k a.out x).congr_deriv fun _ => rfl
  have hr : HasPolyDeriv k (fun (v : Gauge C × Gauge C × Change C) (a : SimpleClass C) =>
      (gaugeAct v).r a.out) ((1 : Gauge C), (1 : Gauge C), x)
      ((LinearMap.pi fun a : SimpleClass C => Change.rHom k a.out) ∘ₗ gaugeActDeriv k x) :=
    hasPolyDeriv_pi.2 fun a => (hasPolyDeriv_gaugeAct_r k a.out x).congr_deriv fun _ => rfl
  exact (ha.prodMk (hl.prodMk hr)).congr_deriv fun _ => rfl

/-- The gauge action has a derivative at `(1, 1, x)`; in the direction `(η, -η, 0)` it is the
first-order gauge transformation of `x` by `η`. -/
theorem exists_hasPolyDeriv_gaugeAct (x : Change C) :
    ∃ L : Gauge C × Gauge C × Change C →ₗ[k] Change C,
      PolyMap.HasPolyDeriv k gaugeAct ((1 : Gauge C), (1 : Gauge C), x) L ∧
      ∀ η : Gauge C,
        (∀ X Y Z : C, (L (η, -η, 0)).a X Y Z =
          η.m X Y ▷ Z ≫ x.a X Y Z + η.m (X ⊗ Y) Z ≫ x.a X Y Z -
            x.a X Y Z ≫ η.m X (Y ⊗ Z) - x.a X Y Z ≫ X ◁ η.m Y Z) ∧
        (∀ X : C, (L (η, -η, 0)).l X = η.e ▷ X ≫ x.l X + η.m (𝟙_ C) X ≫ x.l X) ∧
        ∀ X : C, (L (η, -η, 0)).r X = X ◁ η.e ≫ x.r X + η.m X (𝟙_ C) ≫ x.r X := by
  refine ⟨gaugeActDeriv k x, hasPolyDeriv_gaugeAct k x, fun η => ⟨fun X Y Z => ?_, fun X => ?_,
    fun X => ?_⟩⟩
  · have h : X ◁ (-η.m Y Z) = -(X ◁ η.m Y Z) := (tensorLeft X).map_neg
    simp only [gaugeActDeriv_a, Gauge.neg_m, Change.zero_a, add_zero, h, Preadditive.comp_neg]
    abel
  · simp only [gaugeActDeriv_l, Change.zero_l, add_zero]
  · simp only [gaugeActDeriv_r, Change.zero_r, add_zero]

end Assembly

end TensorCat.Ocneanu
