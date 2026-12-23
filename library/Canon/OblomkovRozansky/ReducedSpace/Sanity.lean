/-
Tests for the reduced space and its potential.
-/
import Canon.OblomkovRozansky.ReducedSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.FiniteType

/-!
# Tests for the reduced space `𝒳̄_2` and its potential

* The two copies of `B`, each freely, and the torus `T_sc` act as in the source.
* The source's map `(X, g₁, Y₁, g₂, Y₂) ↦ ((g₁⁻¹ X g₁)₊, g₁⁻¹ g₂, Y₂)` from `𝒳_2` is onto and
  respects the actions of the second copy of `B` and of `T_sc`.  The potential of `𝒳_2` is minus
  the pullback of the reduced potential, up to the pairing of the part of `g₁⁻¹ X g₁` below the
  diagonal with `Y₁ - Ad g Y₂`.
* The space is an affine variety: its functions are finitely generated, and each character of them
  is the value at a single point.
* The potential is regular, is invariant under `B²` and has weight `t²`.  It vanishes for every `X`
  exactly where `Ad g Y` is strictly upper triangular, and has the source's value for two strands.
-/

namespace FurtherTheory.ReducedSpaceSanity

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky

variable {n : ℕ}

/-! ### The action -/

/-- The action of the two copies of `B`. -/
theorem borel_smul (b : Fin 2 → borelSubgroup n) (z : ReducedPoint n) :
    let s : EquivGroup Unit n 2 := ((), b, 1)
    (s • z).X * (b 0 : GL (Fin n) ℂ).val = (b 0 : GL (Fin n) ℂ).val * z.X ∧
      (s • z).g * (b 1 : GL (Fin n) ℂ) = (b 0 : GL (Fin n) ℂ) * z.g ∧
      (s • z).Y * (b 1 : GL (Fin n) ℂ).val = (b 1 : GL (Fin n) ℂ).val * z.Y := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ReducedPoint.smul_X, Matrix.mul_assoc]
  · simp [ReducedPoint.smul_g, mul_assoc]
  · simp [ReducedPoint.smul_Y, Matrix.mul_assoc]

/-- Each copy of `B` acts freely. -/
theorem borel_free (b : borelSubgroup n) (z : ReducedPoint n) (k : Fin 2)
    (h : (((), Pi.mulSingle k b, 1) : EquivGroup Unit n 2) • z = z) : b = 1 := by
  have hg := congrArg ReducedPoint.g h
  fin_cases k
  · exact Subtype.ext (by simpa [ReducedPoint.smul_g] using hg)
  · exact Subtype.ext (by simpa [ReducedPoint.smul_g] using hg)

/-- The pair `(λ, μ) = (2, 3)` multiplies `X` by `1/4`, fixes `g` and multiplies `Y` by `36`. -/
theorem torus_values (z : ReducedPoint n) :
    let s : EquivGroup Unit n 2 := ((), 1, Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero)
    (s • z).X = (1 / 4 : ℂ) • z.X ∧ (s • z).g = z.g ∧ (s • z).Y = (36 : ℂ) • z.Y := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ReducedPoint.smul_X]
    norm_num
  · simp [ReducedPoint.smul_g]
  · simp [ReducedPoint.smul_Y]
    norm_num

/-! ### The map from `𝒳_2` -/

/-- The upper triangular part of a matrix. -/
def upperPart (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => if j < i then 0 else A i j

/-- The map `(X, g₁, Y₁, g₂, Y₂) ↦ ((g₁⁻¹ X g₁)₊, g₁⁻¹ g₂, Y₂)`. -/
def projection (z : (configurationSpace n 2).Point) : (reducedSpace n).Point :=
  ReducedPoint.mk (upperPart (((z.g 0)⁻¹).val * z.X * (z.g 0).val)) ((z.g 0)⁻¹ * z.g 1) (z.Y 1)
    (fun _ _ h => if_pos h) (z.Y_strict 1)

/-- The map is onto. -/
theorem projection_surjective : Function.Surjective (projection (n := n)) := fun w => by
  refine ⟨⟨w.X, ![1, w.g], ![0, w.Y], fun k i j h => ?_⟩, ReducedPoint.ext ?_ ?_ rfl⟩
  · fin_cases k
    exacts [rfl, w.strictlyUpper i j h]
  · ext i j
    by_cases h : j < i
    · simp [projection, upperPart, h, w.upper h]
    · simp [projection, upperPart, h]
  · simp [projection]

/-- The map forgets the action of `G` and respects those of the second copy of `B` and of
`T_sc`. -/
theorem projection_smul (h : GL (Fin n) ℂ) (b : borelSubgroup n) (t : ℂˣ × ℂˣ)
    (z : (configurationSpace n 2).Point) :
    projection (((h, ![1, b], t) : EquivGroup (GL (Fin n) ℂ) n 2) • z) =
      (((), ![1, b], t) : EquivGroup Unit n 2) • projection z := by
  have e : ((h * z.g 0 * 1⁻¹)⁻¹).val * (((t.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (h.val * z.X * (h⁻¹).val)) *
      (h * z.g 0 * 1⁻¹).val = ((t.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (((z.g 0)⁻¹).val * z.X * (z.g 0).val) := by
    simp only [inv_one, mul_one, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  refine ReducedPoint.ext (Matrix.ext fun i j => ?_) ?_ ?_
  · show (if j < i then 0 else (((h * z.g 0 * 1⁻¹)⁻¹).val *
      (((t.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (h.val * z.X * (h⁻¹).val)) * (h * z.g 0 * 1⁻¹).val) i j) =
      (((t.1⁻¹ ^ 2 : ℂˣ) : ℂ) • ((1 : GL (Fin n) ℂ).val *
        upperPart (((z.g 0)⁻¹).val * z.X * (z.g 0).val) * ((1 : GL (Fin n) ℂ)⁻¹).val)) i j
    rw [e]
    by_cases hij : j < i <;> simp [upperPart, hij]
  · show (h * z.g 0 * 1⁻¹)⁻¹ * (h * z.g 1 * (b : GL (Fin n) ℂ)⁻¹) =
      1 * ((z.g 0)⁻¹ * z.g 1) * (b : GL (Fin n) ℂ)⁻¹
    group
  · rfl

/-- The trace pairs an upper triangular matrix with a strictly upper triangular one to zero. -/
theorem trace_mul_eq_zero {A C : Matrix (Fin n) (Fin n) ℂ} (hA : A.BlockTriangular id)
    (hC : ∀ i j, j ≤ i → C i j = 0) : (A * C).trace = 0 :=
  Finset.sum_eq_zero fun i _ => (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun j _ => by
    rcases lt_or_ge j i with h | h
    · simp [hA h]
    · simp [hC j i h])

/-- Up to the pairing of the part of `g₁⁻¹ X g₁` below the diagonal with `Y₁ - Ad g Y₂` the
potential of `𝒳_2` is minus the reduced potential. -/
theorem potential_eq (z : (configurationSpace n 2).Point) :
    let w := projection z
    potential n z = ((((z.g 0)⁻¹).val * z.X * (z.g 0).val - w.X) *
      (z.Y 0 - w.g.val * w.Y * (w.g⁻¹).val)).trace - reducedPotential n w := by
  intro w
  have e : potential n z = (((z.g 0)⁻¹).val * z.X * (z.g 0).val *
      (z.Y 0 - w.g.val * w.Y * (w.g⁻¹).val)).trace := by
    rw [show ((z.g 0)⁻¹).val * z.X * (z.g 0).val * (z.Y 0 - w.g.val * w.Y * (w.g⁻¹).val) =
      ((z.g 0)⁻¹).val * (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val -
        (z.g 1).val * z.Y 1 * ((z.g 1)⁻¹).val)) * (z.g 0).val by
      simp [w, projection, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, _root_.mul_inv_rev],
      Matrix.trace_units_conj']
    rfl
  rw [e, reducedPotential, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_sub w.X, Matrix.trace_sub,
    trace_mul_eq_zero w.upper (z.Y_strict 0)]
  ring

/-! ### The functions -/

/-- The functions are finitely generated. -/
theorem ring_fg : (reducedSpace n).ring.FG :=
  Subalgebra.fg_def.2 ⟨_, (((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_singleton _)).union (Set.finite_range _), rfl⟩

/-- Each character of the algebra of functions is the value at a single point. -/
theorem existsUnique_point (φ : (reducedSpace n).ring →ₐ[ℂ] ℂ) :
    ∃! z : (reducedSpace n).Point, ∀ a, φ a = a.1 z := by
  let R := reducedRing n
  let A : Matrix (Fin n) (Fin n) R := of fun i j => ⟨_, g_mem_reducedRing i j⟩
  have hA : (A.map φ).det * φ ⟨_, detInv_mem_reducedRing⟩ = 1 := by
    have h : A.det * (⟨_, detInv_mem_reducedRing⟩ : R) = 1 := Subtype.ext (funext fun z => by
      have e : A.det.1 z = z.g.val.det :=
        ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp R.val).map_det A
      show A.det.1 z * (z.g.val.det)⁻¹ = 1
      rw [e]
      exact mul_inv_cancel₀ ((isUnit_iff_isUnit_det _).1 z.g.isUnit).ne_zero)
    have e : φ A.det = (A.map φ).det := φ.map_det A
    rw [← e]
    exact (map_mul φ _ _).symm.trans ((congrArg φ h).trans (map_one φ))
  let z : ReducedPoint n := ReducedPoint.mk (of fun i j => φ ⟨_, X_mem_reducedRing i j⟩)
    (GeneralLinearGroup.mkOfDetNeZero (A.map φ) (left_ne_zero_of_mul_eq_one hA))
    (of fun i j => φ ⟨_, Y_mem_reducedRing i j⟩)
    (fun i j h => by
      show φ ⟨_, X_mem_reducedRing i j⟩ = 0
      rw [← map_zero φ]
      exact congrArg φ (Subtype.ext (funext fun w => w.upper h)))
    (fun i j h => by
      show φ ⟨_, Y_mem_reducedRing i j⟩ = 0
      rw [← map_zero φ]
      exact congrArg φ (Subtype.ext (funext fun w => w.strictlyUpper i j h)))
  refine ⟨z, fun ⟨a, ha⟩ => ?_, fun w hw => ?_⟩
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | rfl) | ⟨q, rfl⟩
      · rfl
      · rfl
      · exact eq_inv_of_mul_eq_one_right hA
      · rfl
    | algebraMap c => exact φ.commutes c
    | add x y hx hy ix iy => exact (map_add φ ⟨x, hx⟩ ⟨y, hy⟩).trans (congrArg₂ _ ix iy)
    | mul x y hx hy ix iy => exact (map_mul φ ⟨x, hx⟩ ⟨y, hy⟩).trans (congrArg₂ _ ix iy)
  · refine ReducedPoint.ext (Matrix.ext fun i j => ?_) (Units.ext (Matrix.ext fun i j => ?_))
      (Matrix.ext fun i j => ?_)
    · exact (hw ⟨_, X_mem_reducedRing i j⟩).symm
    · exact (hw ⟨_, g_mem_reducedRing i j⟩).symm
    · exact (hw ⟨_, Y_mem_reducedRing i j⟩).symm

/-! ### The potential -/

/-- The potential is a regular function. -/
theorem reducedPotential_mem : reducedPotential n ∈ (reducedSpace n).ring := by
  have hg : ∀ i j, (fun z : ReducedPoint n => (z.g⁻¹).val i j) ∈ reducedRing n := fun i j => by
    simpa [Matrix.coe_units_inv] using matrixInv_mem g_mem_reducedRing detInv_mem_reducedRing i j
  have h : ∀ i j, (fun z : ReducedPoint n => (z.X * (z.g.val * z.Y * (z.g⁻¹).val)) i j) ∈
      reducedRing n :=
    matrixMul_mem X_mem_reducedRing (matrixMul_mem (matrixMul_mem g_mem_reducedRing
      Y_mem_reducedRing) hg)
  show (fun z : ReducedPoint n => (z.X * (z.g.val * z.Y * (z.g⁻¹).val)).trace) ∈ reducedRing n
  convert Subalgebra.sum_mem _ (t := Finset.univ) fun i _ => h i i using 1
  funext z
  simp [Matrix.trace]

/-- The potential is invariant under `B²` and has weight `t²`. -/
theorem reducedPotential_smul (s : EquivGroup Unit n 2) (z : (reducedSpace n).Point) :
    reducedPotential n (s • z) = (s.2.2.2 : ℂ) ^ 2 * reducedPotential n z := by
  obtain ⟨u, b, l, m⟩ := s
  have key : (b 0 : GL (Fin n) ℂ).val * z.X * ((b 0 : GL (Fin n) ℂ)⁻¹).val *
      (((b 0 : GL (Fin n) ℂ) * z.g * (b 1 : GL (Fin n) ℂ)⁻¹).val *
        ((b 1 : GL (Fin n) ℂ).val * z.Y * ((b 1 : GL (Fin n) ℂ)⁻¹).val) *
        (((b 0 : GL (Fin n) ℂ) * z.g * (b 1 : GL (Fin n) ℂ)⁻¹)⁻¹).val) =
      (b 0 : GL (Fin n) ℂ).val * (z.X * (z.g.val * z.Y * (z.g⁻¹).val)) *
        ((b 0 : GL (Fin n) ℂ)⁻¹).val := by
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
      Units.inv_mul_cancel_left]
  show ((((l⁻¹ ^ 2 : ℂˣ) : ℂ) •
      ((b 0 : GL (Fin n) ℂ).val * z.X * ((b 0 : GL (Fin n) ℂ)⁻¹).val)) *
    (((b 0 : GL (Fin n) ℂ) * z.g * (b 1 : GL (Fin n) ℂ)⁻¹).val *
      (((l ^ 2 * m ^ 2 : ℂˣ) : ℂ) •
        ((b 1 : GL (Fin n) ℂ).val * z.Y * ((b 1 : GL (Fin n) ℂ)⁻¹).val)) *
      (((b 0 : GL (Fin n) ℂ) * z.g * (b 1 : GL (Fin n) ℂ)⁻¹)⁻¹).val)).trace = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, key, Matrix.trace_smul, Matrix.trace_units_conj,
    smul_smul, smul_eq_mul, reducedPotential]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  field_simp

/-- The potential vanishes for every `X` exactly where `Ad g Y` is strictly upper triangular. -/
theorem reducedPotential_eq_zero_iff (g : GL (Fin n) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : ∀ i j, j ≤ i → Y i j = 0) :
    (∀ X hX, reducedPotential n (ReducedPoint.mk X g Y hX hY) = 0) ↔
      ∀ i j, j ≤ i → (g.val * Y * (g⁻¹).val) i j = 0 := by
  constructor
  · intro h i j hij
    have hX : (Matrix.single j i (1 : ℂ)).BlockTriangular id := fun p q hqp => by
      rw [Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij.not_gt hqp
    simpa [reducedPotential, Matrix.trace_single_mul] using h _ hX
  · exact fun h X hX => trace_mul_eq_zero hX h

/-- The potential of two strands. -/
theorem reducedPotential_two (z : (reducedSpace 2).Point) :
    reducedPotential 2 z = -(((z.X 0 0 - z.X 1 1) * z.g.val 0 0 + z.X 0 1 * z.g.val 1 0) *
      z.g.val 1 0 * z.Y 0 1 / z.g.val.det) := by
  have hX : z.X 1 0 = 0 := z.upper (by decide)
  have hY : z.Y 0 0 = 0 ∧ z.Y 1 0 = 0 ∧ z.Y 1 1 = 0 :=
    ⟨z.strictlyUpper _ _ le_rfl, z.strictlyUpper _ _ (by decide), z.strictlyUpper _ _ le_rfl⟩
  simp [reducedPotential, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hX, hY,
    Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
  ring

end

end FurtherTheory.ReducedSpaceSanity
