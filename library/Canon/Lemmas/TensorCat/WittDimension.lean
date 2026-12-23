import Canon.TensorCat.Witt
import Canon.Lemmas.DeligneProduct.Rigid
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.FibonacciGlobalDim
import Canon.Lemmas.NumberTheory.GoldenSquareRoot
import Canon.Lemmas.TensorCat.DeligneGlobalDim
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.GlobalDimCenter
import Canon.Lemmas.TensorCat.GlobalDimPositive

/-!
# The global dimension modulo squares of totally positive numbers

Over an algebraically closed field `k` of characteristic zero, the global dimension of a
fusion category is a totally positive number, that of a Deligne product is the product of the
global dimensions of the factors, and that of the Drinfeld centre of a fusion category is a
square.  Hence the class of the global dimension in the quotient of the group of units of `k`
by the subgroup of the `u` with `u a² = b²` for totally positive `a` and `b` is the same for
Witt equivalent braided fusion categories, is multiplicative on Deligne products, and is
trivial on the Drinfeld centres.  The class of the Fibonacci category over the complex numbers
is not trivial.

* `TensorCat.totallyPositiveSquareUnits k`: the subgroup of the units.
* `TensorCat.globalDimClass k C`: the class of the global dimension of a fusion category.
* `TensorCat.globalDimClass_eq_of_isWittEquivalent`,
  `TensorCat.globalDimClass_eq_mul_of_isDeligneProduct`,
  `TensorCat.globalDimClass_eq_one_of_isBraidedEquivalent_center`,
  `TensorCat.globalDimClass_fib_ne_one`: the four properties above.
-/

universe w v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

section Units

variable {k : Type w} [Field k] [CharZero k]

private theorem isTotallyPositiveB_one : IsTotallyPositiveB (1 : k) := by
  intro z hz
  rw [← Rat.cast_one, MinpolyRoots.aeval_minpoly_ratCast_iff] at hz
  exact ⟨1, one_pos, by rw [hz]; norm_cast⟩

private theorem isTotallyPositiveB_mul {x y : k} (hx : IsTotallyPositiveB x)
    (hy : IsTotallyPositiveB y) : IsTotallyPositiveB (x * y) :=
  MinpolyRoots.forall_root_mul (S := {z : ℂ | ∃ r : ℝ, 0 < r ∧ z = r})
    (fun _ ⟨r, hr, ha⟩ _ ⟨s, hs, hb⟩ =>
      ⟨r * s, mul_pos hr hs, by rw [ha, hb, Complex.ofReal_mul]⟩) hx hy

private theorem ne_zero_of_isTotallyPositiveB {x : k} (hx : IsTotallyPositiveB x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨s, hs, e⟩ := hx 0 (by rw [minpoly.zero]; simp)
  have : s = 0 := by exact_mod_cast e.symm
  linarith

variable (k) in
/-- The units `u` of a field of characteristic zero with `u a² = b²` for some totally positive
numbers `a` and `b`, a subgroup of the group of units. -/
def totallyPositiveSquareUnits : Subgroup kˣ where
  carrier := {u | ∃ a b : k, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧
    (u : k) * a ^ 2 = b ^ 2}
  mul_mem' := by
    rintro u v ⟨a, b, ha, hb, e⟩ ⟨c, d, hc, hd, e'⟩
    refine ⟨a * c, b * d, isTotallyPositiveB_mul ha hc, isTotallyPositiveB_mul hb hd, ?_⟩
    rw [Units.val_mul, mul_pow, mul_pow, ← e, ← e']
    ring
  one_mem' := ⟨1, 1, isTotallyPositiveB_one, isTotallyPositiveB_one, by simp⟩
  inv_mem' := by
    rintro u ⟨a, b, ha, hb, e⟩
    refine ⟨b, a, hb, ha, ?_⟩
    rw [← e, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ u.ne_zero]

theorem mem_totallyPositiveSquareUnits {u : kˣ} :
    u ∈ totallyPositiveSquareUnits k ↔
      ∃ a b : k, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧ (u : k) * a ^ 2 = b ^ 2 :=
  Iff.rfl

end Units

section Class

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The global dimension of a fusion category over an algebraically closed field of
characteristic zero, for a choice of duals, as a unit of the field. -/
noncomputable def globalDimUnit [IsFusion k C] : kˣ :=
  letI : RigidCategory C := IsMultitensor.rigidCategory k C
  Units.mk0 (globalDim k C) (ne_zero_of_isTotallyPositiveB (isTotallyPositive_globalDim k C))

/-- The unit `TensorCat.globalDimUnit` is the global dimension for every choice of duals. -/
theorem val_globalDimUnit [IsFusion k C] [R : RightRigidCategory C] :
    (globalDimUnit k C : k) = globalDim k C := by
  rw [globalDimUnit, Units.val_mk0]
  exact @globalDim_eq_of_equivalence k _ _ C _ _ _ _ R C _ _ _ _
    (IsMultitensor.rigidCategory k C).toRightRigidCategory _ _ (𝟭 C) _ _ _ _

/-- The class of the global dimension of a fusion category over an algebraically closed field
`k` of characteristic zero, in the group of units of `k` modulo the units `u` with
`u a² = b²` for totally positive `a` and `b`. -/
noncomputable def globalDimClass [IsFusion k C] : kˣ ⧸ totallyPositiveSquareUnits k :=
  QuotientGroup.mk (globalDimUnit k C)

variable {k C}
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Two fusion categories have the same class of global dimensions exactly when
`dim C · a² = dim D · b²` for some totally positive `a` and `b`. -/
theorem globalDimClass_eq_iff [IsFusion k C] [IsFusion k D] [RightRigidCategory C]
    [RightRigidCategory D] :
    globalDimClass k C = globalDimClass k D ↔
      ∃ a b : k, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧
        globalDim k C * a ^ 2 = globalDim k D * b ^ 2 := by
  have hC : globalDim k C ≠ 0 := by
    rw [← val_globalDimUnit k C]
    exact (globalDimUnit k C).ne_zero
  have key : ∀ a b : k, ((globalDimUnit k C)⁻¹ * globalDimUnit k D : kˣ) * b ^ 2 = a ^ 2 ↔
      globalDim k C * a ^ 2 = globalDim k D * b ^ 2 := fun a b => by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, val_globalDimUnit, val_globalDimUnit,
      mul_assoc, inv_mul_eq_iff_eq_mul₀ hC, eq_comm]
  rw [globalDimClass, globalDimClass, QuotientGroup.eq, mem_totallyPositiveSquareUnits]
  constructor
  · rintro ⟨b, a, hb, ha, e⟩
    exact ⟨a, b, ha, hb, (key a b).1 e⟩
  · rintro ⟨a, b, ha, hb, e⟩
    exact ⟨b, a, hb, ha, (key a b).2 e⟩

/-- The class of the global dimension of a fusion category is trivial exactly when
`dim C · a² = b²` for some totally positive `a` and `b`. -/
theorem globalDimClass_eq_one_iff [IsFusion k C] [RightRigidCategory C] :
    globalDimClass k C = 1 ↔
      ∃ a b : k, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧ globalDim k C * a ^ 2 = b ^ 2 := by
  rw [globalDimClass, QuotientGroup.eq_one_iff, mem_totallyPositiveSquareUnits,
    val_globalDimUnit]

end Class

section Invariance

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- A product `P` of a braided fusion category `C` with the Drinfeld centre of a fusion
category is a fusion category, and its global dimension is that of `C` times the square of a
totally positive number. -/
theorem IsProductWithCenter.isFusion_and_globalDim [IsFusion k C] [RightRigidCategory C]
    {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
    [BraidedCategory P] (h : IsProductWithCenter k C P) :
    IsFusion k P ∧ ∀ [RightRigidCategory P],
      ∃ a : k, IsTotallyPositiveB a ∧ globalDim k P = globalDim k C * a ^ 2 := by
  obtain ⟨A, _, _, _, _, _, _, hA, pA, lA, hI, T, _, hT, -⟩ := h
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory k (DrinfeldCenter A)
  have hrigid : Nonempty (RigidCategory P) := by
    let _ : RigidCategory C := IsMultitensor.rigidCategory k C
    have := IsLocallyFinite.hasFiniteBiproducts k C
    have := IsLocallyFinite.hasFiniteBiproducts k (DrinfeldCenter A)
    exact hT.nonempty_rigidCategory
  have hP : IsFusion k P := by
    let _ : RigidCategory P := hrigid.some
    exact isFusion_of_isDeligneProduct hT
  refine ⟨hP, ?_⟩
  intro RP
  exact ⟨globalDim k A, isTotallyPositive_globalDim k A, by
    rw [globalDim_eq_mul_of_isDeligneProduct hT, globalDim_drinfeldCenter_eq_sq k A]⟩

/-- **The class of the global dimension is a Witt invariant.**  Witt equivalent braided fusion
categories over an algebraically closed field of characteristic zero have the same class of
global dimensions. -/
theorem globalDimClass_eq_of_isWittEquivalent [IsFusion k C] [IsFusion k D]
    (h : IsWittEquivalent k C D) : globalDimClass k C = globalDimClass k D := by
  obtain ⟨-, -, P₁, _, _, _, _, _, _, _, P₂, _, _, _, _, _, _, _, h₁, h₂, F, hB, hF, hE⟩ := h
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  obtain ⟨hP₁, key₁⟩ := h₁.isFusion_and_globalDim
  obtain ⟨hP₂, key₂⟩ := h₂.isFusion_and_globalDim
  let _ : RigidCategory P₁ := IsMultitensor.rigidCategory k P₁
  let _ : RigidCategory P₂ := IsMultitensor.rigidCategory k P₂
  obtain ⟨a, ha, ea⟩ := key₁
  obtain ⟨b, hb, eb⟩ := key₂
  have := hF.1
  have := hF.2.1
  exact globalDimClass_eq_iff.2
    ⟨a, b, ha, hb, by rw [← ea, ← eb, globalDim_eq_of_equivalence k F]⟩

omit [BraidedCategory C] [BraidedCategory D] in
/-- **The class of the global dimension is multiplicative on Deligne products.**  If a monoidal
functor `T : C × D ⥤ E` exhibits the fusion category `E` as the Deligne product of the fusion
categories `C` and `D`, the class of `E` is the product of the classes of `C` and `D`. -/
theorem globalDimClass_eq_mul_of_isDeligneProduct [IsFusion k C] [IsFusion k D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k E] {T : C × D ⥤ E} [T.Monoidal]
    (hT : IsDeligneProduct k T) :
    globalDimClass k E = globalDimClass k C * globalDimClass k D := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  rw [globalDimClass, globalDimClass, globalDimClass, ← QuotientGroup.mk_mul]
  refine congrArg _ (Units.ext ?_)
  rw [Units.val_mul, val_globalDimUnit, val_globalDimUnit, val_globalDimUnit,
    globalDim_eq_mul_of_isDeligneProduct hT]

/-- **The class of the global dimension is trivial on the Drinfeld centres.**  A braided fusion
category that is braided equivalent to the Drinfeld centre of a fusion category has the
trivial class of global dimensions: its global dimension is a square. -/
theorem globalDimClass_eq_one_of_isBraidedEquivalent_center [IsFusion k C]
    {A : Type u₂} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
    [MonoidalPreadditive A] [MonoidalLinear k A] [IsFusion k A]
    (h : IsBraidedEquivalent k C (DrinfeldCenter A)) : globalDimClass k C = 1 := by
  obtain ⟨F, hB, hF, hE⟩ := h
  have hZ : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory k (DrinfeldCenter A)
  have := hF.1
  have := hF.2.1
  refine globalDimClass_eq_one_iff.2 ⟨1, globalDim k A, isTotallyPositiveB_one,
    isTotallyPositive_globalDim k A, ?_⟩
  rw [one_pow, mul_one, ← globalDim_drinfeldCenter_eq_sq k A, globalDim_eq_of_equivalence k F]

end Invariance

open FSymbol.Fibonacci in
/-- The class of the global dimension of the Fibonacci category over the complex numbers is
not trivial: the global dimension `x`, a root of `x² - 5x + 5`, is not the square of a
quotient of totally positive numbers. -/
theorem globalDimClass_fib_ne_one :
    haveI := Fib.isFusion complexDatum
    globalDimClass ℂ (Fib complexDatum) ≠ 1 := by
  have := Fib.isFusion complexDatum
  let _ : RigidCategory (Fib complexDatum) := IsMultitensor.rigidCategory ℂ (Fib complexDatum)
  rw [Ne, globalDimClass_eq_one_iff]
  rintro ⟨a, b, ha, hb, e⟩
  exact MinpolyRoots.mul_sq_ne_sq_of_quadratic (Fib.globalDim_sq complexDatum) ha hb e

end TensorCat
