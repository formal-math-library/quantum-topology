/-
Characters, crossed homomorphisms and representations of the group of a punctured torus.
-/
import Canon.Lemmas.Gauge.TorusSU2
import Canon.Lemmas.SU2Rep.TraceFrame
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# The group of a torus minus a disc

A free group `F` with a basis `c 0`, `c 1` is the fundamental group of a torus minus a disc.  The
representations of `F` in `SU(2)` that extend to a solid torus send `c 0` and `c 1` to powers of one
matrix.

## Main definitions and results

* `Torus.logarithm c x y`: the homomorphism to the real numbers with the values `x` and `y`.
* `Torus.solidTorus c n`: the representations that extend to a solid torus, to whose core the loop
  `c k` is homotopic `n k` times.
* `Torus.crossed c χ x y`: the crossed homomorphism with the values `x` and `y`.
* `Torus.exists_curve_iff`: the normal velocities of the curves in `solidTorus c n` are the crossed
  homomorphisms that vanish at the boundary of a disc.
* `Torus.exists_int_intersection`: the intersection number of two logarithms of a character of order
  three of the lens space `L(3, 2)` is `1/3` up to integers.
-/

open Matrix SU2Rep
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker.Torus

variable {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F)

/-- A homomorphism given on the basis has the given values there. -/
theorem lift_basis {H : Type*} [Group H] (f : Fin (2 * 1) → H) (i : Fin (2 * 1)) :
    c.lift f (c i) = f i := by
  simp

/-- A property of the two generators that passes to products and inverses holds for all elements. -/
theorem induction {P : F → Prop} (h1 : P 1) (h : ∀ i, P (c i)) (hinv : ∀ γ, P γ → P γ⁻¹)
    (hmul : ∀ γ δ, P γ → P δ → P (γ * δ)) (γ : F) : P γ := by
  obtain ⟨x, rfl⟩ := c.repr.symm.surjective γ
  induction x using FreeGroup.induction_on with
  | C1 => rwa [map_one]
  | of i => exact h i
  | inv_of i hi =>
    rw [map_inv]
    exact hinv _ hi
  | mul x y hx hy =>
    rw [map_mul]
    exact hmul _ _ hx hy

/-- The homomorphism to the real numbers with the values `x` and `y` at the two generators. -/
def logarithm (x y : ℝ) : Additive F →+ ℝ :=
  MonoidHom.toAdditiveLeft (c.lift ![Multiplicative.ofAdd x, Multiplicative.ofAdd y])

/-- The value at the first generator. -/
theorem logarithm_zero (x y : ℝ) : logarithm c x y (Additive.ofMul (c 0)) = x := by
  simp [logarithm]

/-- The value at the second generator. -/
theorem logarithm_one (x y : ℝ) : logarithm c x y (Additive.ofMul (c 1)) = y := by
  simp [logarithm]

/-- The representations that extend to a solid torus, when the loop `c k` is homotopic there to the
`n k`-th power of the core. -/
def solidTorus (n : Fin (2 * 1) → ℤ) : Set (F →* specialUnitaryGroup (Fin 2) ℂ) :=
  {ρ | ∃ C : specialUnitaryGroup (Fin 2) ℂ, ∀ k, ρ (c k) = C ^ n k}

/-- The affine maps `v ↦ χ(γ)² v + z(γ)` of the complex line, for the crossed homomorphism `z` with
the values `x` and `y` at the two generators. -/
def affine (χ : F →* Circle) (x y : ℂ) : F →* Equiv.Perm ℂ :=
  c.lift fun i =>
    (Equiv.mulLeft₀ ((χ (c i) : ℂ) ^ 2) (pow_ne_zero _ (Circle.coe_ne_zero _))).trans
      (Equiv.addLeft (![x, y] i))

/-- The crossed homomorphism with the values `x` and `y` at the two generators, for the action of
`F` on the complex numbers through `χ²`. -/
def crossed (χ : F →* Circle) (x y : ℂ) (γ : F) : ℂ := affine c χ x y γ 0

/-- The affine maps in terms of the crossed homomorphism. -/
theorem affine_apply (χ : F →* Circle) (x y : ℂ) (γ : F) (v : ℂ) :
    affine c χ x y γ v = crossed c χ x y γ + (χ γ : ℂ) ^ 2 * v := by
  refine induction c (P := fun γ => ∀ v, affine c χ x y γ v =
    crossed c χ x y γ + (χ γ : ℂ) ^ 2 * v) ?_ ?_ ?_ ?_ γ v
  · simp [crossed]
  · intro i v
    simp [crossed, affine]
  · intro γ h v
    have h0 : (χ γ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
    simp only [map_inv, crossed, Circle.coe_inv] at h ⊢
    rw [Equiv.Perm.inv_eq_iff_eq, h]
    have h' := h ((affine c χ x y γ)⁻¹ 0)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h'
    field_simp
    linear_combination h'
  · intro γ δ h h' v
    simp only [map_mul, crossed, Equiv.Perm.mul_apply, Circle.coe_mul] at h h' ⊢
    rw [h' v, h (_ + _), h (affine c χ x y δ 0)]
    ring

/-- The function `crossed c χ x y` is a crossed homomorphism. -/
theorem crossed_mul (χ : F →* Circle) (x y : ℂ) (γ δ : F) :
    crossed c χ x y (γ * δ) = crossed c χ x y γ + (χ γ : ℂ) ^ 2 * crossed c χ x y δ := by
  rw [← affine_apply, crossed, map_mul, Equiv.Perm.mul_apply]
  rfl

/-- Its value at the first generator is `x`. -/
theorem crossed_zero (χ : F →* Circle) (x y : ℂ) : crossed c χ x y (c 0) = x := by
  simp [crossed, affine]

/-- Its value at the second generator is `y`. -/
theorem crossed_one (χ : F →* Circle) (x y : ℂ) : crossed c χ x y (c 1) = y := by
  simp [crossed, affine]

/-- The curves in `SU(2)` that are differentiable at time `0`. -/
def smoothCurves : Subgroup (ℝ → specialUnitaryGroup (Fin 2) ℂ) where
  carrier := {g | ∀ i j, DifferentiableAt ℝ (fun t => (g t).1 i j) 0}
  one_mem' _ _ := differentiableAt_const _
  mul_mem' {g h} hg hh i j := (hasDerivAt_mul_apply (g := g) (h := h)
    (D := .of fun i j => deriv (fun t => (g t).1 i j) 0)
    (E := .of fun i j => deriv (fun t => (h t).1 i j) 0)
    (fun i j => (hg i j).hasDerivAt) (fun i j => (hh i j).hasDerivAt) i j).differentiableAt
  inv_mem' {g} hg i j := (hasDerivAt_inv_apply (g := g)
    (D := .of fun i j => deriv (fun t => (g t).1 i j) 0)
    (fun i j => (hg i j).hasDerivAt) i j).differentiableAt

/-- Let the loop `δ` be homotopic to the core of a solid torus.  Through a representation in
`solidTorus c n` there is a curve in this set for which the velocity at `δ` has a given upper right
entry. -/
theorem exists_curve {n : Fin (2 * 1) → ℤ} {δ : F}
    (hδ : ∀ C : specialUnitaryGroup (Fin 2) ℂ, c.lift (fun k => C ^ n k) δ = C)
    {σ : F →* specialUnitaryGroup (Fin 2) ℂ} (hσ : σ ∈ solidTorus c n) (ζ : ℂ) :
    ∃ (ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ) (X : F → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ t, ρ t ∈ solidTorus c n) ∧ ρ 0 = σ ∧
      (∀ γ j k, HasDerivAt (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) j k) (X γ j k) 0) ∧
      X δ 0 1 = ζ := by
  obtain ⟨C₀, hC₀⟩ := hσ
  set C : ℝ → specialUnitaryGroup (Fin 2) ℂ := fun t => su2Curve ![0, ζ.re, ζ.im] t * C₀ with hC
  have hCs : C ∈ smoothCurves := smoothCurves.mul_mem (y := fun _ => C₀)
    (fun j k => (hasDerivAt_su2Curve ![0, ζ.re, ζ.im] j k).differentiableAt)
    fun j k => differentiableAt_const _
  set ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ := fun t => c.lift fun k => C t ^ n k with hρ
  have hρs : ∀ γ, (fun t => ρ t γ) ∈ smoothCurves := by
    refine induction c ?_ ?_ ?_ ?_
    · simp only [map_one]
      exact smoothCurves.one_mem
    · intro k
      simp only [hρ, lift_basis]
      exact smoothCurves.zpow_mem hCs (n k)
    · intro γ h
      simp only [map_inv]
      exact smoothCurves.inv_mem h
    · intro γ δ h h'
      simp only [map_mul]
      exact smoothCurves.mul_mem h h'
  refine ⟨ρ, fun γ => .of fun j k => deriv (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) j k) 0,
    fun t => ⟨C t, lift_basis c _⟩, ?_, fun γ j k => DifferentiableAt.hasDerivAt
      (smoothCurves.mul_mem (hρs γ) (y := fun _ => (ρ 0 γ)⁻¹) (fun _ _ => differentiableAt_const _)
        j k), ?_⟩
  · refine c.ext_hom _ _ fun k => ?_
    simp only [hρ, hC, lift_basis, su2Curve_zero, one_mul, hC₀ k]
  · have h1 : ∀ t, (ρ t δ).1 * (ρ 0 δ)⁻¹.1 = (su2Curve ![0, ζ.re, ζ.im] t).1 := by
      intro t
      have : ρ t δ * (ρ 0 δ)⁻¹ = su2Curve ![0, ζ.re, ζ.im] t := by
        simp only [hρ, hδ]
        simp only [hC, su2Curve_zero, one_mul]
        group
      exact congrArg Subtype.val this
    simp only [of_apply, h1]
    rw [(hasDerivAt_su2Curve _ 0 1).deriv]
    simp [su2Mat]

/-- The unitary matrix of size one with a given entry. -/
def unitaryOne (u : Circle) : unitaryGroup (Fin 1) ℂ :=
  ⟨diagonal fun _ => (u : ℂ), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext i
    simp [Complex.mul_conj]⟩

/-- The determinant of a matrix of size one is its entry. -/
theorem unitaryOne_det (u : Circle) : (unitaryOne u).1.det = u := by
  simp [unitaryOne]

/-- The unit matrix of size one. -/
theorem unitaryOne_one : unitaryOne 1 = 1 := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [unitaryOne]

/-- The matrix with the entry `u` is an involution if `u² = 1`. -/
theorem unitaryOne_sq (u : Circle) (h : u ^ 2 = 1) : unitaryOne u ^ 2 = 1 := by
  ext i j
  rw [Subsingleton.elim i j, pow_two]
  have h' : (u : ℂ) * u = 1 := by
    rw [← pow_two]
    exact_mod_cast congrArg Subtype.val h
  simpa [unitaryOne] using h'

/-- The matrix depends continuously on its entry. -/
theorem continuous_unitaryOne : Continuous unitaryOne := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal ?_) _
  fun_prop

section Velocity

variable {χ : F →* Circle} {z w : F → ℂ}

/-- A crossed homomorphism vanishes at `1`. -/
theorem isCrossed_one (hz : ∀ γ δ, z (γ * δ) = z γ + (χ γ : ℂ) ^ 2 * z δ) : z 1 = 0 := by
  simpa using hz 1 1

/-- The value of a crossed homomorphism at an inverse. -/
theorem isCrossed_inv (hz : ∀ γ δ, z (γ * δ) = z γ + (χ γ : ℂ) ^ 2 * z δ) (γ : F) :
    z γ⁻¹ = -((χ γ : ℂ) ^ 2)⁻¹ * z γ := by
  have h := hz γ γ⁻¹
  rw [mul_inv_cancel, isCrossed_one hz] at h
  have h0 : (χ γ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  field_simp
  linear_combination -h

/-- The subgroup on which two crossed homomorphisms agree. -/
def equalizer (hz : ∀ γ δ, z (γ * δ) = z γ + (χ γ : ℂ) ^ 2 * z δ)
    (hw : ∀ γ δ, w (γ * δ) = w γ + (χ γ : ℂ) ^ 2 * w δ) : Subgroup F where
  carrier := {γ | z γ = w γ}
  one_mem' := (isCrossed_one hz).trans (isCrossed_one hw).symm
  mul_mem' {γ δ} (h h' : _ = _) := show _ = _ by rw [hz, hw, h, h']
  inv_mem' {γ} (h : _ = _) := show _ = _ by rw [isCrossed_inv hz, isCrossed_inv hw, h]

/-- A crossed homomorphism is determined by its values at the generators. -/
theorem crossed_ext (hz : ∀ γ δ, z (γ * δ) = z γ + (χ γ : ℂ) ^ 2 * z δ)
    (hw : ∀ γ δ, w (γ * δ) = w γ + (χ γ : ℂ) ^ 2 * w δ) (h : ∀ i, z (c i) = w (c i)) : z = w :=
  funext fun γ => induction c (P := (· ∈ equalizer hz hw)) (one_mem _) h (fun _ => inv_mem)
    (fun _ _ => mul_mem) γ

/-- A family of crossed homomorphisms is continuous if its values at the generators are. -/
theorem continuous_of_isCrossed {P : Type*} [TopologicalSpace P] {χ : P → F →* Circle}
    {z : P → F → ℂ} (hχ : ∀ γ, Continuous fun p => (χ p γ : ℂ))
    (hz : ∀ p γ δ, z p (γ * δ) = z p γ + (χ p γ : ℂ) ^ 2 * z p δ)
    (h : ∀ i, Continuous fun p => z p (c i)) : Continuous z := by
  refine continuous_pi fun γ => ?_
  refine induction c (P := fun γ => Continuous fun p => z p γ) ?_ h ?_ ?_ γ
  · simp only [fun p => isCrossed_one (hz p)]
    exact continuous_const
  · intro γ h
    simp only [fun p => isCrossed_inv (hz p) γ]
    exact (((hχ γ).pow 2).inv₀ fun p => pow_ne_zero _ (Circle.coe_ne_zero _)).neg.mul h
  · intro γ δ h h'
    simp only [fun p => hz p γ δ]
    exact h.add (((hχ γ).pow 2).mul h')

/-- The upper right entry of the velocity of a curve of representations, at an abelian one, is a
crossed homomorphism. -/
theorem velocity_mul {ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ}
    {X : F → Matrix (Fin 2) (Fin 2) ℂ} (h0 : ρ 0 = Gauge.torusSU2.comp χ)
    (hX : ∀ γ j k, HasDerivAt (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) j k) (X γ j k) 0) (γ δ : F) :
    X (γ * δ) 0 1 = X γ 0 1 + (χ γ : ℂ) ^ 2 * X δ 0 1 := by
  have hcoe : ∀ γ, (ρ 0 γ).1 = !![(χ γ : ℂ), 0; 0, (χ γ : ℂ)⁻¹] := by
    intro γ
    rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Gauge.coe_torusSU2]
  have hinv : (ρ 0 γ)⁻¹.1 = !![(χ γ : ℂ)⁻¹, 0; 0, (χ γ : ℂ)] := by
    rw [← map_inv, hcoe]
    simp
  have hone : ∀ γ, (ρ 0 γ).1 * (ρ 0 γ)⁻¹.1 = 1 := fun γ => Gauge.coe_mul_coe_inv _
  have hone' : (ρ 0 γ)⁻¹.1 * (ρ 0 γ).1 = 1 := by simpa using Gauge.coe_mul_coe_inv (ρ 0 γ)⁻¹
  have key : ∀ t, ((ρ t (γ * δ)).1 * (ρ 0 (γ * δ))⁻¹.1) 0 1 =
      ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) 0 0 * ((χ γ : ℂ) ^ 2 * ((ρ t δ).1 * (ρ 0 δ)⁻¹.1) 0 1) +
        ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) 0 1 * ((ρ t δ).1 * (ρ 0 δ)⁻¹.1) 1 1 := by
    intro t
    have h1 : (ρ t (γ * δ)).1 * (ρ 0 (γ * δ))⁻¹.1 = ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) *
        ((ρ 0 γ).1 * ((ρ t δ).1 * (ρ 0 δ)⁻¹.1) * (ρ 0 γ)⁻¹.1) := by
      rw [map_mul, map_mul, _root_.mul_inv_rev]
      calc (ρ t γ).1 * (ρ t δ).1 * ((ρ 0 δ)⁻¹.1 * (ρ 0 γ)⁻¹.1)
          = (ρ t γ).1 * 1 * ((ρ t δ).1 * (ρ 0 δ)⁻¹.1 * (ρ 0 γ)⁻¹.1) := by
            simp only [mul_one, Matrix.mul_assoc]
        _ = _ := by
            rw [← hone']
            simp only [Matrix.mul_assoc]
    rw [h1, hinv, hcoe]
    generalize ((ρ t γ).1 * _) = M
    generalize ((ρ t δ).1 * _) = N
    have hχ : (χ γ : ℂ) ≠ 0 := Circle.coe_ne_zero _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  have hd := ((hX γ 0 0).mul ((hX δ 0 1).const_mul ((χ γ : ℂ) ^ 2))).add
    ((hX γ 0 1).mul (hX δ 1 1))
  rw [(hX (γ * δ) 0 1).unique (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall key))]
  simp [hone]
  ring

/-- The diagonal torus of `SU(2)` is a circle. -/
theorem torusSU2_injective : Function.Injective Gauge.torusSU2 := by
  intro u v h
  have h' := congrFun (congrFun (congrArg Subtype.val h) 0) 0
  simp only [Gauge.coe_torusSU2, diagonal_apply_eq, cons_val_zero] at h'
  exact Circle.coe_injective h'

/-- If `c i` is homotopic to the core of the solid torus, then `c j * c i ^ (-n j)` bounds a disc
there. -/
theorem apply_disc {n : Fin (2 * 1) → ℤ} {i j : Fin (2 * 1)} (hi : n i = 1)
    {ρ : F →* specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ∈ solidTorus c n) :
    ρ (c j * c i ^ (-n j)) = 1 := by
  obtain ⟨C, hC⟩ := hρ
  rw [map_mul, map_zpow, hC, hC, hi, zpow_one, ← _root_.zpow_add, add_neg_cancel, zpow_zero]

/-- The characters that extend to a solid torus are those that are trivial on the boundary of a
disc. -/
theorem comp_mem_solidTorus_iff {n : Fin (2 * 1) → ℤ} {i j : Fin (2 * 1)} (hi : n i = 1)
    (hij : i ≠ j) : Gauge.torusSU2.comp χ ∈ solidTorus c n ↔ χ (c j * c i ^ (-n j)) = 1 := by
  refine ⟨fun h => torusSU2_injective ((apply_disc c hi h).trans (map_one _).symm), fun h =>
    ⟨Gauge.torusSU2 (χ (c i)), fun k => ?_⟩⟩
  rw [← map_zpow]
  refine congrArg Gauge.torusSU2 ?_
  rcases eq_or_ne k i with rfl | hk
  · rw [hi, zpow_one]
  · rw [show k = j by omega]
    rwa [map_mul, map_zpow, _root_.zpow_neg, mul_inv_eq_one] at h

/-- The normal velocities, at an abelian representation, of the curves of representations that
extend to a solid torus: if `c i` is homotopic to the core, they are the crossed homomorphisms that
vanish at the boundary `c j * c i ^ (-n j)` of a disc. -/
theorem exists_curve_iff {n : Fin (2 * 1) → ℤ} {i j : Fin (2 * 1)} (hi : n i = 1) (hij : i ≠ j)
    (hχ : Gauge.torusSU2.comp χ ∈ solidTorus c n) :
    (∃ (ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ) (X : F → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ t, ρ t ∈ solidTorus c n) ∧ ρ 0 = Gauge.torusSU2.comp χ ∧
      (∀ γ j k, HasDerivAt (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) j k) (X γ j k) 0) ∧
      ∀ γ, z γ = X γ 0 1) ↔
    (∀ γ δ, z (γ * δ) = z γ + (χ γ : ℂ) ^ 2 * z δ) ∧ z (c j * c i ^ (-n j)) = 0 := by
  have hzero : ∀ {ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ} {X : F → Matrix (Fin 2) (Fin 2) ℂ},
      (∀ t, ρ t ∈ solidTorus c n) →
      (∀ γ j k, HasDerivAt (fun t => ((ρ t γ).1 * (ρ 0 γ)⁻¹.1) j k) (X γ j k) 0) →
      X (c j * c i ^ (-n j)) 0 1 = 0 := by
    intro ρ X hρ hX
    refine (hX _ 0 1).unique ?_
    simp only [apply_disc c hi (hρ _)]
    exact hasDerivAt_const _ _
  constructor
  · rintro ⟨ρ, X, hρ, h0, hX, hz⟩
    refine ⟨fun γ δ => ?_, ?_⟩
    · rw [hz, hz, hz, velocity_mul h0 hX]
    · rw [hz, hzero hρ hX]
  · rintro ⟨hz, h⟩
    obtain ⟨ρ, X, hρ, h0, hX, h1⟩ := exists_curve c (δ := c i)
      (fun C => by rw [lift_basis, hi, zpow_one]) hχ (z (c i))
    have hw := velocity_mul h0 hX
    refine ⟨ρ, X, hρ, h0, hX, fun γ => congrFun (crossed_ext c (w := fun γ => X γ 0 1) hz hw ?_) γ⟩
    have hpow : z (c i ^ (-n j)) = X (c i ^ (-n j)) 0 1 :=
      zpow_mem (K := equalizer (w := fun γ => X γ 0 1) hz hw) (show z (c i) = X (c i) 0 1 from
        h1.symm) _
    have hj : z (c j) = X (c j) 0 1 := by
      have h' := hzero hρ hX
      rw [hw, ← hpow] at h'
      rw [hz] at h
      exact add_right_cancel (h.trans h'.symm)
    intro k
    rcases eq_or_ne k i with rfl | hk
    · exact h1.symm
    · rwa [show k = j by omega]

end Velocity

/-- A real number all of whose multiples are integers is zero. -/
theorem eq_zero_of_forall_int {x : ℝ} (h : ∀ s : ℝ, ∃ m : ℤ, s * x = m) : x = 0 := by
  by_contra hx
  obtain ⟨m, hm⟩ := h (1 / (2 * x))
  have h1 : (2 * m : ℝ) = 1 := by
    rw [← hm]
    field_simp
  have h2 : (2 * m : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- The logarithms of a one-parameter group of characters that extend to a solid torus vanish on the
boundary of a disc. -/
theorem logarithm_disc {n : Fin (2 * 1) → ℤ} {i j : Fin (2 * 1)} (hi : n i = 1) (hij : i ≠ j)
    {e : (Additive F →+ ℝ) → F →* Circle}
    (he : ∀ v γ, e v γ = Circle.exp (2 * π * v (Additive.ofMul γ))) {v : Additive F →+ ℝ}
    (h : ∀ s : ℝ, Gauge.torusSU2.comp (e (s • v)) ∈ solidTorus c n) :
    v (Additive.ofMul (c j)) = n j * v (Additive.ofMul (c i)) := by
  refine sub_eq_zero.1 (eq_zero_of_forall_int fun s => ?_)
  have h' := (comp_mem_solidTorus_iff c hi hij).1 (h s)
  rw [he, Circle.exp_eq_one] at h'
  obtain ⟨m, hm⟩ := h'
  refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  rw [mul_comm (m : ℝ)] at hm
  rw [← hm]
  simp only [ofMul_mul, ofMul_zpow, AddMonoidHom.smul_apply, map_add, map_zsmul, smul_eq_mul,
    zsmul_eq_mul]
  push_cast
  ring

/-- The intersection number of two logarithms of a character of order three, whose multiples extend
to the two solid tori of a lens space, is `1/3` up to integers. -/
theorem exists_int_intersection {e : (Additive F →+ ℝ) → F →* Circle}
    (he : ∀ v γ, e v γ = Circle.exp (2 * π * v (Additive.ofMul γ))) {v₁ v₂ : Additive F →+ ℝ}
    (h₁ : ∀ s : ℝ, Gauge.torusSU2.comp (e (s • v₁)) ∈ solidTorus c ![-2, 1])
    (h₁' : e v₁ = e (logarithm c (2 / 3) (-1 / 3)))
    (h₂ : ∀ s : ℝ, Gauge.torusSU2.comp (e (s • v₂)) ∈ solidTorus c ![1, -2])
    (h₂' : e v₂ = e (logarithm c (2 / 3) (-1 / 3))) :
    ∃ m : ℤ, v₁ (Additive.ofMul (c 0)) * v₂ (Additive.ofMul (c 1)) -
      v₁ (Additive.ofMul (c 1)) * v₂ (Additive.ofMul (c 0)) = 1 / 3 + m := by
  have e₁ : v₁ (Additive.ofMul (c 0)) = ((-2 : ℤ) : ℝ) * v₁ (Additive.ofMul (c 1)) :=
    logarithm_disc c (n := ![-2, 1]) (i := 1) (j := 0) rfl (by decide) he h₁
  have e₂ : v₂ (Additive.ofMul (c 1)) = ((-2 : ℤ) : ℝ) * v₂ (Additive.ofMul (c 0)) :=
    logarithm_disc c (n := ![1, -2]) (i := 0) (j := 1) rfl (by decide) he h₂
  have hint : ∀ x y : ℝ, Circle.exp (2 * π * x) = Circle.exp (2 * π * y) → ∃ m : ℤ, x = y + m := by
    intro x y h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)⟩
  have f₁ := DFunLike.congr_fun h₁' (c 1)
  have f₂ := DFunLike.congr_fun h₂' (c 0)
  rw [he, he, logarithm_one] at f₁
  rw [he, he, logarithm_zero] at f₂
  obtain ⟨x, hx⟩ := hint _ _ f₁
  obtain ⟨y, hy⟩ := hint _ _ f₂
  refine ⟨-1 - y + 2 * x + 3 * x * y, ?_⟩
  rw [e₁, e₂, hx, hy]
  push_cast
  ring

end ComparisonTheorems.Walker.Torus
