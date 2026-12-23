import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.CStar.ModuleWeight
import Canon.Lemmas.TensorCat.ModuleCategory

/-!
# The trace of a unitary module category

Let `M` be a unitary module category over a C*-fusion category `C`, with a C*-positive dagger,
and `X` an object of `M`. The trace `TensorCat.moduleTrace C X m` on the endomorphisms of an
object `m` gives a simple object `j` the weight `TensorCat.moduleWeight C X j`, the
Frobenius–Perron dimension of the internal Hom from `X` to `j`.

* `TensorCat.moduleTrace_id`: the trace of the identity of `m` is the weight of `m`.
* `TensorCat.moduleTrace_comp_comm`, `TensorCat.moduleTrace_star`,
  `TensorCat.moduleTrace_comp_dagger_nonneg`: the trace is tracial across objects, commutes with
  the star and is positive.
* `TensorCat.moduleTrace_actionHom`: the trace of `x ⊙ y` on `c ⊙ m` is the Frobenius–Perron
  trace of `x` times the trace of `y`; `TensorCat.moduleTrace_actionHomLeft` and
  `TensorCat.moduleTrace_actionHomRight` are the cases `y = 𝟙` and `x = 𝟙`.
* `TensorCat.moduleTrace_comp_dagger_eq_zero_iff`: the trace is faithful on the objects `c ⊙ X`.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

section Sums

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
/-- For a bilinear action the module product of morphisms commutes with finite sums in the first
variable. -/
theorem ActionLinear.sum_actionHom {ι : Type*} (s : Finset ι) {c c' : C} (f : ι → (c ⟶ c'))
    {m m' : M} (g : m ⟶ m') : (∑ i ∈ s, f i) ⊙ₗₘ g = ∑ i ∈ s, f i ⊙ₗₘ g :=
  map_sum (AddMonoidHom.mk' (fun f : c ⟶ c' => f ⊙ₗₘ g)
    fun f f' => ActionLinear.add_actionHom k f f' g) f s

include k in
/-- For a bilinear action the module product of morphisms commutes with finite sums in the
second variable. -/
theorem ActionLinear.actionHom_sum {ι : Type*} (s : Finset ι) {c c' : C} (f : c ⟶ c')
    {m m' : M} (g : ι → (m ⟶ m')) : f ⊙ₗₘ (∑ i ∈ s, g i) = ∑ i ∈ s, f ⊙ₗₘ g i :=
  map_sum (AddMonoidHom.mk' (fun g : m ⟶ m' => f ⊙ₗₘ g)
    fun g g' => ActionLinear.actionHom_add k f g g') g s

end Sums

section U5b

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [IsSemisimple M] [DaggerCategory M]
  [IsUnitaryModuleCategory C M] (hM : IsCStarPositive M)

include hM

/-- The trace of the identity of an object of a unitary module category is the weight of the
object. -/
theorem moduleTrace_id (X m : M) : moduleTrace C X m (𝟙 m) = (moduleWeight C X m : ℂ) := by
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).1
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  have := IsCStarCat.of_isUnitaryModuleCategory C M hM
  have := Fintype.ofFinite (SimpleClass M)
  rw [moduleTrace, wTrace_id, moduleWeight_eq_finsum C X m, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm]

omit [IsSemisimple M] in
/-- The trace of a unitary module category is tracial across objects. -/
theorem moduleTrace_comp_comm (X : M) {m m' : M} (f : m ⟶ m') (g : m' ⟶ m) :
    moduleTrace C X m (f ≫ g) = moduleTrace C X m' (g ≫ f) := by
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).1
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  have := IsCStarCat.of_isUnitaryModuleCategory C M hM
  exact wTrace_comp_comm _ f g

/-- The trace of the adjoint of an endomorphism is the conjugate of its trace. -/
theorem moduleTrace_star (X m : M) (x : End m) :
    moduleTrace C X m (star x) = starRingEnd ℂ (moduleTrace C X m x) := by
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).1
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  have := IsCStarCat.of_isUnitaryModuleCategory C M hM
  exact wTrace_star _ m x

/-- The trace of a unitary module category is positive. -/
theorem moduleTrace_comp_dagger_nonneg (X : M) {m m' : M} (f : m ⟶ m') :
    0 ≤ moduleTrace C X m (f ≫ dagger f) := by
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).1
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  have := IsCStarCat.of_isUnitaryModuleCategory C M hM
  exact wTrace_comp_dagger_nonneg _ (fun j => moduleWeight_nonneg C X j.out) f

/-- **Multiplicativity of the trace of a unitary module category.** The trace of `x ⊙ y` on
`c ⊙ m` is the Frobenius–Perron trace of `x` times the trace of `y`. -/
theorem moduleTrace_actionHom (X : M) {c : C} {m : M} (x : End c) (y : End m) :
    moduleTrace C X (c ⊙ₗ m) (x ⊙ₗₘ y) = fpTrace c x * moduleTrace C X m y := by
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).1
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  have := IsCStarCat.of_isUnitaryModuleCategory C M hM
  obtain ⟨dc⟩ := nonempty_isometricDecomposition c
  obtain ⟨dm⟩ := nonempty_isometricDecomposition m
  have hid : 𝟙 (c ⊙ₗ m) = ∑ a, ∑ b,
      (dagger (dc.v a) ⊙ₗₘ dagger (dm.v b)) ≫ (dc.v a ⊙ₗₘ dm.v b) := by
    have h1 : 𝟙 (c ⊙ₗ m) = 𝟙 c ⊙ₗₘ 𝟙 m := by simp
    rw [h1, ← dc.sum_dagger_comp, ← dm.sum_dagger_comp, ActionLinear.sum_actionHom ℂ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ActionLinear.actionHom_sum ℂ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [actionHom_comp]
  have hterm : ∀ (a : dc.J) (b : dm.J),
      moduleTrace C X (c ⊙ₗ m)
          ((dagger (dc.v a) ⊙ₗₘ dagger (dm.v b)) ≫ (dc.v a ⊙ₗₘ dm.v b) ≫ (x ⊙ₗₘ y)) =
        ((FPdim (dc.cls a).out : ℂ) * daggerInner (dc.v a ≫ x) (dc.v a)) *
          ((moduleWeight C X (dm.cls b).out : ℂ) * daggerInner (dm.v b ≫ y) (dm.v b)) := by
    intro a b
    rw [moduleTrace_comp_comm C hM X]
    have h2 : ((dc.v a ⊙ₗₘ dm.v b) ≫ (x ⊙ₗₘ y)) ≫ (dagger (dc.v a) ⊙ₗₘ dagger (dm.v b)) =
        (daggerInner (dc.v a ≫ x) (dc.v a) * daggerInner (dm.v b ≫ y) (dm.v b)) •
          𝟙 ((dc.cls a).out ⊙ₗ (dm.cls b).out) := by
      have h3 : ((dc.v a ⊙ₗₘ dm.v b) ≫ (x ⊙ₗₘ y)) ≫ (dagger (dc.v a) ⊙ₗₘ dagger (dm.v b)) =
          (dc.v a ≫ x ≫ dagger (dc.v a)) ⊙ₗₘ (dm.v b ≫ y ≫ dagger (dm.v b)) := by
        rw [Category.assoc, ← actionHom_comp, ← actionHom_comp]
      rw [h3, dc.comp_comp_dagger_self x a, dm.comp_comp_dagger_self y b,
        ActionLinear.smul_actionHom, ActionLinear.actionHom_smul, smul_smul]
      simp
    rw [h2, map_smul, moduleTrace_id C hM, moduleWeight_action, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  have hx : (x ⊙ₗₘ y : c ⊙ₗ m ⟶ c ⊙ₗ m) = ∑ a, ∑ b,
      (dagger (dc.v a) ⊙ₗₘ dagger (dm.v b)) ≫ (dc.v a ⊙ₗₘ dm.v b) ≫ (x ⊙ₗₘ y) := by
    conv_lhs => rw [← Category.id_comp (x ⊙ₗₘ y), hid]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Category.assoc]
  have hx' : moduleTrace C X (c ⊙ₗ m) (x ⊙ₗₘ y) = ∑ a, ∑ b,
      moduleTrace C X (c ⊙ₗ m)
        ((dagger (dc.v a) ⊙ₗₘ dagger (dm.v b)) ≫ (dc.v a ⊙ₗₘ dm.v b) ≫ (x ⊙ₗₘ y)) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
  have hy : moduleTrace C X m y = ∑ b,
      (moduleWeight C X (dm.cls b).out : ℂ) * daggerInner (dm.v b ≫ y) (dm.v b) :=
    wTrace_eq_sum _ dm y
  rw [hx', fpTrace_eq_sum dc, hy, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact hterm a b

/-- The trace of `x ⊙ 𝟙` on `c ⊙ m` is the Frobenius–Perron trace of `x` times the weight of
`m`. -/
theorem moduleTrace_actionHomLeft (X : M) {c : C} (x : End c) (m : M) :
    moduleTrace C X (c ⊙ₗ m) (x ⊵ₗ m) = fpTrace c x * (moduleWeight C X m : ℂ) := by
  rw [← moduleTrace_id C hM, ← moduleTrace_actionHom C hM X x (𝟙 m)]
  congr 1
  exact (actionHom_id x m).symm

/-- The trace of `𝟙 ⊙ y` on `c ⊙ m` is the Frobenius–Perron dimension of `c` times the trace of
`y`. -/
theorem moduleTrace_actionHomRight (X : M) (c : C) {m : M} (y : End m) :
    moduleTrace C X (c ⊙ₗ m) (c ⊴ₗ y) = (FPdim c : ℂ) * moduleTrace C X m y := by
  rw [← fpTrace_id, ← moduleTrace_actionHom C hM X (𝟙 c) y]
  congr 1
  exact (id_actionHom c y).symm

/-- The trace of a unitary module category is faithful on the objects `c ⊙ X`. -/
theorem moduleTrace_comp_dagger_eq_zero_iff (X : M) {c : C} {m : M} (f : c ⊙ₗ X ⟶ m) :
    moduleTrace C X (c ⊙ₗ X) (f ≫ dagger f) = 0 ↔ f = 0 := by
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).1
  have := (IsUnitaryModuleCategory.isLocallyFinite_and_finite C M).2
  have := IsCStarCat.of_isUnitaryModuleCategory C M hM
  refine wTrace_comp_dagger_eq_zero_iff _ (fun j => moduleWeight_nonneg C X j.out) ?_ f
  rintro i ⟨u, hu⟩
  exact moduleWeight_pos C X (f := dagger u) fun h => hu ((dagger_eq_zero_iff u).1 h)

end U5b

end TensorCat
