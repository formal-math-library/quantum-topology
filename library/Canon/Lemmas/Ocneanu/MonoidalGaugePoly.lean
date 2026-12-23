/-
Polynomiality of the defect of a tensor structure on the identity functor and of the rescaling
action, and their derivatives.
-/
import Canon.Lemmas.Ocneanu.GaugeActPoly
import Canon.Lemmas.Ocneanu.MonoidalGauge

/-!
# The defect of a gauge as a tensor structure, and the rescaling action, are polynomial

For a multifusion category `C` over a field `k`:

* `TensorCat.Ocneanu.monoidalDefect u` collects the defects of the associativity axiom and of
  the left unit axiom of the gauge `u`, read as a tensor structure on the identity functor, at
  the representatives of the classes of simple objects.  It is a polynomial map of `u`
  (`isPolyMap_monoidalDefect`) and its derivative is given by the Leibniz rule
  (`exists_hasPolyDeriv_monoidalDefect`).
* The action `TensorCat.Ocneanu.rescaleAct` of pairs of natural endomorphisms of the identity
  functor on the gauges is a polynomial map (`isPolyMap_rescaleAct`); its derivative at
  `(1, 1, x)` is `rescaleActDeriv k x`, and in the direction `(η, -η, 0)` it is the first-order
  rescaling of `x` by `η` (`exists_hasPolyDeriv_rescaleAct`).
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory PolyMap

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [Linear k C] [MonoidalPreadditive C] [IsMultifusion k C]

section Defect

/-- The space in which the defects of the associativity and left unit axioms of a tensor
structure on the identity functor take their values: families of morphisms indexed by tuples of
classes of simple objects. -/
abbrev MonoidalDefectSpace (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] :
    Type (max u v) :=
  (∀ a b c : SimpleClass C, ((a.out ⊗ b.out) ⊗ c.out ⟶ a.out ⊗ (b.out ⊗ c.out))) ×
    (∀ a : SimpleClass C, (𝟙_ C ⊗ a.out ⟶ a.out))

/-- The defects of the associativity axiom and of the left unit axiom of a gauge, read as a
tensor structure on the identity functor, at the representatives of the classes of simple
objects. -/
noncomputable def monoidalDefect (u : Gauge C) : MonoidalDefectSpace C :=
  (fun a b c =>
      u.m a.out b.out ▷ c.out ≫ u.m (a.out ⊗ b.out) c.out ≫ (α_ a.out b.out c.out).hom -
        (α_ a.out b.out c.out).hom ≫ a.out ◁ u.m b.out c.out ≫ u.m a.out (b.out ⊗ c.out),
    fun a => u.e ▷ a.out ≫ u.m (𝟙_ C) a.out ≫ (λ_ a.out).hom - (λ_ a.out).hom)

omit [Linear k C] [MonoidalPreadditive C] [IsMultifusion k C] in
/-- The defect of a monoidal gauge vanishes. -/
theorem Gauge.IsMonoidal.monoidalDefect_eq_zero {u : Gauge C} (hu : u.IsMonoidal) :
    monoidalDefect u = 0 :=
  Prod.ext (funext fun _ => funext fun _ => funext fun _ => sub_eq_zero.2 (hu.associativity _ _ _))
    (funext fun _ => sub_eq_zero.2 (hu.left_unitality _))

/-- The defect map of the tensor structures on the identity functor is polynomial. -/
theorem isPolyMap_monoidalDefect :
    IsPolyMap k (monoidalDefect : Gauge C → MonoidalDefectSpace C) := by
  classical
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hm : ∀ X Y : C, IsPolyMap k (fun v : Gauge C => v.m X Y) := fun X Y =>
    (Gauge.mHom k X Y).isPolyMap
  have he : IsPolyMap k (fun v : Gauge C => v.e) := (Gauge.eHom (C := C) k).isPolyMap
  refine IsPolyMap.prodMk (p := fun v : Gauge C => (monoidalDefect v).1)
    (q := fun v : Gauge C => (monoidalDefect v).2) ?_ ?_
  · refine isPolyMap_pi.2 fun a => isPolyMap_pi.2 fun b => isPolyMap_pi.2 fun c => ?_
    exact (((hm _ _).whiskerRight _).homComp ((hm _ _).homComp (isPolyMap_const _))).sub
      ((isPolyMap_const _).homComp (((hm _ _).whiskerLeft _).homComp (hm _ _)))
  · refine isPolyMap_pi.2 fun a => ?_
    exact ((he.whiskerRight _).homComp ((hm _ _).homComp (isPolyMap_const _))).sub
      (isPolyMap_const _)

/-- The derivative of the defect map at `x`: the linearised associativity and left unit axioms
of a tensor structure on the identity functor. -/
theorem exists_hasPolyDeriv_monoidalDefect (x : Gauge C) :
    ∃ L : Gauge C →ₗ[k] MonoidalDefectSpace C, HasPolyDeriv k monoidalDefect x L ∧
      ∀ v : Gauge C,
        (∀ a b c : SimpleClass C, (L v).1 a b c =
          v.m a.out b.out ▷ c.out ≫ x.m (a.out ⊗ b.out) c.out ≫ (α_ a.out b.out c.out).hom +
            x.m a.out b.out ▷ c.out ≫ v.m (a.out ⊗ b.out) c.out ≫ (α_ a.out b.out c.out).hom -
            (α_ a.out b.out c.out).hom ≫ a.out ◁ v.m b.out c.out ≫ x.m a.out (b.out ⊗ c.out) -
            (α_ a.out b.out c.out).hom ≫ a.out ◁ x.m b.out c.out ≫ v.m a.out (b.out ⊗ c.out)) ∧
        ∀ a : SimpleClass C, (L v).2 a =
          v.e ▷ a.out ≫ x.m (𝟙_ C) a.out ≫ (λ_ a.out).hom +
            x.e ▷ a.out ≫ v.m (𝟙_ C) a.out ≫ (λ_ a.out).hom := by
  classical
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hm : ∀ X Y : C, HasPolyDeriv k (fun v : Gauge C => v.m X Y) x (Gauge.mHom k X Y) :=
    fun X Y => (Gauge.mHom k X Y).hasPolyDeriv x
  have he : HasPolyDeriv k (fun v : Gauge C => v.e) x (Gauge.eHom (C := C) k) :=
    (Gauge.eHom (C := C) k).hasPolyDeriv x
  have hc : ∀ {X Y : C} (f : X ⟶ Y), HasPolyDeriv k (fun _ : Gauge C => f) x 0 := fun f =>
    hasPolyDeriv_const f x
  have hassoc : ∀ a b c : SimpleClass C, ∃ L : Gauge C →ₗ[k]
      ((a.out ⊗ b.out) ⊗ c.out ⟶ a.out ⊗ (b.out ⊗ c.out)),
      HasPolyDeriv k (fun v : Gauge C => (monoidalDefect v).1 a b c) x L ∧
      ∀ v : Gauge C, L v =
        v.m a.out b.out ▷ c.out ≫ x.m (a.out ⊗ b.out) c.out ≫ (α_ a.out b.out c.out).hom +
          x.m a.out b.out ▷ c.out ≫ v.m (a.out ⊗ b.out) c.out ≫ (α_ a.out b.out c.out).hom -
          (α_ a.out b.out c.out).hom ≫ a.out ◁ v.m b.out c.out ≫ x.m a.out (b.out ⊗ c.out) -
          (α_ a.out b.out c.out).hom ≫ a.out ◁ x.m b.out c.out ≫ v.m a.out (b.out ⊗ c.out) := by
    intro a b c
    refine ⟨_, (((hm _ _).whiskerRight _).homComp ((hm _ _).homComp (hc _))).sub
      ((hc _).homComp (((hm _ _).whiskerLeft _).homComp (hm _ _))), fun v => ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      Linear.rightComp_apply, Linear.leftComp_apply, whiskerRightHom_apply,
      whiskerLeftHom_apply, Preadditive.comp_add, Gauge.mHom, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Limits.comp_zero, Limits.zero_comp, add_zero, zero_add]
    abel
  have hunit : ∀ a : SimpleClass C, ∃ L : Gauge C →ₗ[k] (𝟙_ C ⊗ a.out ⟶ a.out),
      HasPolyDeriv k (fun v : Gauge C => (monoidalDefect v).2 a) x L ∧
      ∀ v : Gauge C, L v =
        v.e ▷ a.out ≫ x.m (𝟙_ C) a.out ≫ (λ_ a.out).hom +
          x.e ▷ a.out ≫ v.m (𝟙_ C) a.out ≫ (λ_ a.out).hom := by
    intro a
    refine ⟨_, ((he.whiskerRight _).homComp ((hm _ _).homComp (hc _))).sub (hc _), fun v => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      Linear.rightComp_apply, Linear.leftComp_apply, whiskerRightHom_apply, Gauge.mHom,
      Gauge.eHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Limits.comp_zero,
      add_zero, sub_zero]
  choose L₁ hL₁ hL₁' using hassoc
  choose L₂ hL₂ hL₂' using hunit
  refine ⟨LinearMap.prod
    (LinearMap.pi fun a => LinearMap.pi fun b => LinearMap.pi fun c => L₁ a b c)
    (LinearMap.pi fun a => L₂ a), ?_, fun v => ⟨fun a b c => hL₁' a b c v, fun a => hL₂' a v⟩⟩
  refine HasPolyDeriv.prodMk (p := fun v : Gauge C => (monoidalDefect v).1)
    (q := fun v : Gauge C => (monoidalDefect v).2) ?_ ?_
  · refine hasPolyDeriv_pi.2 fun a => hasPolyDeriv_pi.2 fun b => hasPolyDeriv_pi.2 fun c => ?_
    exact hL₁ a b c
  · refine hasPolyDeriv_pi.2 fun a => ?_
    exact hL₂ a

end Defect

section Action

/-- The derivative of the rescaling action at `(1, 1, x)`, as a linear map: the direction
`(σ, τ, y)` is sent to the gauge with the components
`τ X ▷ Y ≫ x.m X Y + X ◁ τ Y ≫ x.m X Y + y.m X Y + x.m X Y ≫ σ (X ⊗ Y)` and
`y.e + x.e ≫ σ 𝟙`. -/
def rescaleActDeriv (x : Gauge C) : End (𝟭 C) × End (𝟭 C) × Gauge C →ₗ[k] Gauge C where
  toFun p :=
    { m := fun X Y => idApp p.2.1 X ▷ Y ≫ x.m X Y + X ◁ idApp p.2.1 Y ≫ x.m X Y +
        p.2.2.m X Y + x.m X Y ≫ idApp p.1 (X ⊗ Y)
      e := p.2.2.e + x.e ≫ idApp p.1 (𝟙_ C)
      m_naturality := fun {X₁ X₂ Y₁ Y₂} f g => by
        have h1 : (f ⊗ₘ g) ≫ idApp p.2.1 Y₁ ▷ Y₂ = idApp p.2.1 X₁ ▷ X₂ ≫ (f ⊗ₘ g) := by
          rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
            tensorHom_comp_tensorHom, idApp_naturality, Category.comp_id, Category.id_comp]
        have h2 : (f ⊗ₘ g) ≫ Y₁ ◁ idApp p.2.1 Y₂ = X₁ ◁ idApp p.2.1 X₂ ≫ (f ⊗ₘ g) := by
          rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
            tensorHom_comp_tensorHom, idApp_naturality, Category.comp_id, Category.id_comp]
        simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
        rw [reassoc_of% h1, reassoc_of% h2, x.m_naturality, p.2.2.m_naturality,
          reassoc_of% x.m_naturality, idApp_naturality] }
  map_add' p q := by
    refine Gauge.ext (funext fun X => funext fun Y => ?_) ?_
    · simp only [Prod.fst_add, Prod.snd_add, Gauge.add_m, idApp_add,
        MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp, Preadditive.comp_add]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, Gauge.add_e, idApp_add, Preadditive.comp_add]
      abel
  map_smul' t p := by
    have : MonoidalLinear k C := IsMultitensor.monoidalLinear
    refine Gauge.ext (funext fun X => funext fun Y => ?_) ?_
    · simp only [Prod.smul_fst, Prod.smul_snd, Gauge.smul_m, idApp_smul,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, RingHom.id_apply, smul_add]
    · simp only [Prod.smul_fst, Prod.smul_snd, Gauge.smul_e, idApp_smul, Linear.comp_smul,
        RingHom.id_apply, smul_add]

/-- The component at two objects of the derivative of the rescaling action. -/
@[simp] theorem rescaleActDeriv_m (x : Gauge C) (p : End (𝟭 C) × End (𝟭 C) × Gauge C) (X Y : C) :
    (rescaleActDeriv k x p).m X Y = idApp p.2.1 X ▷ Y ≫ x.m X Y + X ◁ idApp p.2.1 Y ≫ x.m X Y +
      p.2.2.m X Y + x.m X Y ≫ idApp p.1 (X ⊗ Y) := rfl

/-- The component at the unit object of the derivative of the rescaling action. -/
@[simp] theorem rescaleActDeriv_e (x : Gauge C) (p : End (𝟭 C) × End (𝟭 C) × Gauge C) :
    (rescaleActDeriv k x p).e = p.2.2.e + x.e ≫ idApp p.1 (𝟙_ C) := rfl

omit [MonoidalPreadditive C] [IsMultifusion k C] in
/-- The projection of a triple `(s, t, y)` to `s`, as a linear map. -/
abbrev rescaleFst : End (𝟭 C) × End (𝟭 C) × Gauge C →ₗ[k] End (𝟭 C) :=
  LinearMap.fst k (End (𝟭 C)) (End (𝟭 C) × Gauge C)

omit [MonoidalPreadditive C] [IsMultifusion k C] in
/-- The projection of a triple `(s, t, y)` to `t`, as a linear map. -/
abbrev rescaleSnd : End (𝟭 C) × End (𝟭 C) × Gauge C →ₗ[k] End (𝟭 C) :=
  LinearMap.fst k (End (𝟭 C)) (Gauge C) ∘ₗ LinearMap.snd k (End (𝟭 C)) (End (𝟭 C) × Gauge C)

omit [MonoidalPreadditive C] [IsMultifusion k C] in
/-- The projection of a triple `(s, t, y)` to the gauge `y`, as a linear map. -/
abbrev rescaleThd : End (𝟭 C) × End (𝟭 C) × Gauge C →ₗ[k] Gauge C :=
  LinearMap.snd k (End (𝟭 C)) (Gauge C) ∘ₗ LinearMap.snd k (End (𝟭 C)) (End (𝟭 C) × Gauge C)

/-- The component at two objects of the rescaling action is polynomial. -/
theorem isPolyMap_rescaleAct_m (X Y : C) :
    IsPolyMap k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => (rescaleAct p).m X Y) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : IsPolyMap k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => idApp p.2.1 X) :=
    (idAppHom k X ∘ₗ rescaleSnd k).isPolyMap
  have h₂ : IsPolyMap k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => idApp p.2.1 Y) :=
    (idAppHom k Y ∘ₗ rescaleSnd k).isPolyMap
  have h₃ : IsPolyMap k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => p.2.2.m X Y) :=
    (Gauge.mHom k X Y ∘ₗ rescaleThd k).isPolyMap
  have h₄ : IsPolyMap k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => idApp p.1 (X ⊗ Y)) :=
    (idAppHom k (X ⊗ Y) ∘ₗ rescaleFst k).isPolyMap
  exact (h₁.whiskerRight Y).homComp ((h₂.whiskerLeft X).homComp (h₃.homComp h₄))

omit [MonoidalPreadditive C] in
/-- The component at the unit object of the rescaling action is polynomial. -/
theorem isPolyMap_rescaleAct_e :
    IsPolyMap k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => (rescaleAct p).e) := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : IsPolyMap k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => p.2.2.e) :=
    (Gauge.eHom (C := C) k ∘ₗ rescaleThd k).isPolyMap
  have h₂ : IsPolyMap k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => idApp p.1 (𝟙_ C)) :=
    (idAppHom k (𝟙_ C) ∘ₗ rescaleFst k).isPolyMap
  exact h₁.homComp h₂

/-- The rescaling action of a multifusion category is a polynomial map. -/
theorem isPolyMap_rescaleAct :
    IsPolyMap k (rescaleAct : End (𝟭 C) × End (𝟭 C) × Gauge C → Gauge C) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine IsPolyMap.of_comp_injective (Gauge.evalOut k) (Gauge.evalOut_injective k) ?_
  exact IsPolyMap.prodMk
    (p := fun (v : End (𝟭 C) × End (𝟭 C) × Gauge C) (a b : SimpleClass C) =>
      (rescaleAct v).m a.out b.out)
    (q := fun v : End (𝟭 C) × End (𝟭 C) × Gauge C => (rescaleAct v).e)
    (isPolyMap_pi.2 fun a => isPolyMap_pi.2 fun b => isPolyMap_rescaleAct_m k a.out b.out)
    (isPolyMap_rescaleAct_e k)

/-- The derivative at `(1, 1, x)` of the component at two objects of the rescaling action. -/
theorem hasPolyDeriv_rescaleAct_m (x : Gauge C) (X Y : C) :
    HasPolyDeriv k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => (rescaleAct p).m X Y)
      ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (Gauge.mHom k X Y ∘ₗ rescaleActDeriv k x) := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : HasPolyDeriv k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => idApp p.2.1 X)
      ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (idAppHom k X ∘ₗ rescaleSnd k) :=
    (idAppHom k X ∘ₗ rescaleSnd k).hasPolyDeriv _
  have h₂ : HasPolyDeriv k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => idApp p.2.1 Y)
      ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (idAppHom k Y ∘ₗ rescaleSnd k) :=
    (idAppHom k Y ∘ₗ rescaleSnd k).hasPolyDeriv _
  have h₃ : HasPolyDeriv k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => p.2.2.m X Y)
      ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (Gauge.mHom k X Y ∘ₗ rescaleThd k) :=
    (Gauge.mHom k X Y ∘ₗ rescaleThd k).hasPolyDeriv _
  have h₄ : HasPolyDeriv k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => idApp p.1 (X ⊗ Y))
      ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (idAppHom k (X ⊗ Y) ∘ₗ rescaleFst k) :=
    (idAppHom k (X ⊗ Y) ∘ₗ rescaleFst k).hasPolyDeriv _
  refine ((h₁.whiskerRight Y).homComp
    ((h₂.whiskerLeft X).homComp (h₃.homComp h₄))).congr_deriv fun δ => ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    Linear.rightComp_apply, Linear.leftComp_apply, Gauge.mHom, idAppHom_apply, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply, idApp_one, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, rescaleActDeriv_m,
    whiskerRightHom_apply, whiskerLeftHom_apply, Preadditive.comp_add]
  abel

/-- The derivative at `(1, 1, x)` of the component at the unit object of the rescaling
action. -/
theorem hasPolyDeriv_rescaleAct_e (x : Gauge C) :
    HasPolyDeriv k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => (rescaleAct p).e)
      ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (Gauge.eHom k ∘ₗ rescaleActDeriv k x) := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have h₁ : HasPolyDeriv k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => p.2.2.e)
      ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (Gauge.eHom (C := C) k ∘ₗ rescaleThd k) :=
    (Gauge.eHom (C := C) k ∘ₗ rescaleThd k).hasPolyDeriv _
  have h₂ : HasPolyDeriv k (fun p : End (𝟭 C) × End (𝟭 C) × Gauge C => idApp p.1 (𝟙_ C))
      ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (idAppHom k (𝟙_ C) ∘ₗ rescaleFst k) :=
    (idAppHom k (𝟙_ C) ∘ₗ rescaleFst k).hasPolyDeriv _
  refine (h₁.homComp h₂).congr_deriv fun δ => ?_
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    Linear.rightComp_apply, Linear.leftComp_apply, Gauge.eHom, idAppHom_apply, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.fst_apply, LinearMap.snd_apply, idApp_one, Category.comp_id,
    rescaleActDeriv_e]

/-- The derivative of the rescaling action at `(1, 1, x)` is `rescaleActDeriv k x`. -/
theorem hasPolyDeriv_rescaleAct (x : Gauge C) :
    HasPolyDeriv k rescaleAct ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) (rescaleActDeriv k x) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine HasPolyDeriv.of_comp_injective (Gauge.evalOut k) (Gauge.evalOut_injective k) ?_
  have hm : HasPolyDeriv k (fun (v : End (𝟭 C) × End (𝟭 C) × Gauge C) (a b : SimpleClass C) =>
      (rescaleAct v).m a.out b.out) ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x)
      ((LinearMap.pi fun a : SimpleClass C => LinearMap.pi fun b : SimpleClass C =>
        Gauge.mHom k a.out b.out) ∘ₗ rescaleActDeriv k x) :=
    hasPolyDeriv_pi.2 fun a => (hasPolyDeriv_pi.2 fun b =>
      (hasPolyDeriv_rescaleAct_m k x a.out b.out).congr_deriv fun _ => rfl).congr_deriv
        fun _ => rfl
  exact (hm.prodMk (hasPolyDeriv_rescaleAct_e k x)).congr_deriv fun _ => rfl

/-- The rescaling action has a derivative at `(1, 1, x)`; in the direction `(η, -η, 0)` it is
the first-order rescaling of `x` by `η`. -/
theorem exists_hasPolyDeriv_rescaleAct (x : Gauge C) :
    ∃ L : End (𝟭 C) × End (𝟭 C) × Gauge C →ₗ[k] Gauge C,
      HasPolyDeriv k rescaleAct ((1 : End (𝟭 C)), (1 : End (𝟭 C)), x) L ∧
      ∀ η : End (𝟭 C),
        (∀ X Y : C, (L (η, -η, 0)).m X Y =
          x.m X Y ≫ idApp η (X ⊗ Y) - idApp η X ▷ Y ≫ x.m X Y - X ◁ idApp η Y ≫ x.m X Y) ∧
        (L (η, -η, 0)).e = x.e ≫ idApp η (𝟙_ C) := by
  refine ⟨rescaleActDeriv k x, hasPolyDeriv_rescaleAct k x, fun η => ⟨fun X Y => ?_, ?_⟩⟩
  · have h1 : (-idApp η X) ▷ Y = -(idApp η X ▷ Y) := (tensorRight Y).map_neg
    have h2 : X ◁ (-idApp η Y) = -(X ◁ idApp η Y) := (tensorLeft X).map_neg
    simp only [rescaleActDeriv_m, idApp_neg, Gauge.zero_m, add_zero, h1, h2,
      Preadditive.neg_comp]
    abel
  · simp only [rescaleActDeriv_e, Gauge.zero_e, zero_add]

end Action

end TensorCat.Ocneanu
