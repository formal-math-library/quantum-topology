/-
Tests for the spaces of Oblomkov and Rozansky and their potential.
-/
import Canon.OblomkovRozansky.FreeHilbert
import Canon.OblomkovRozansky.Space
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.FiniteType

/-!
# Tests for the spaces `𝒳_ℓ` and the potential

* The torus `T_sc` scales the two matrices of a point of the free flag Hilbert scheme, and the
  matrices of a point of `𝒳_ℓ`.  Its scaling is an action, gives the product of the two matrices the
  weight `t²`, and only pairs of signs act trivially.
* Each factor of `G × B^ℓ × T_sc` acts as in the source: `h` by conjugation on `X` and on the
  left of every `g_k`, `b` on the right of `g_k` and by conjugation on `Y_k`, and `(λ, μ)` by the
  weights `λ⁻²` on `X` and `λ² μ²` on `Y_k`.
* The group `G` acts freely once there is a copy of `G × 𝔫`, and the projections `π_ij` respect the
  actions.
* The `Y_k` are exactly the strictly upper triangular matrices, so their `n`-th powers vanish.
* The entries of the matrices `g Y g⁻¹` are regular, a complex conjugate of a coordinate is not.
* The space is an affine variety: its functions are finitely generated, and each character of them
  is the value at a single point.
* The potential of `𝒳_2` has the source's values, is antisymmetric in the two copies, is invariant
  under `G × B²` and has weight `t²`; on the slice of the action of `G` it is that of the slice,
  and it vanishes for every `X` only where the two adjoint matrices agree.
-/

namespace OblomkovRozansky.SpaceSanity

noncomputable section

open Matrix MatrixFactorization

variable {n ℓ : ℕ}

/-- `(λ, μ) = (2, 3)` turns `(1, 1)` into `(1/4, 36)`. -/
theorem torusScaling_values :
    torusScaling (Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero) ((1 : ℂ), (1 : ℂ)) =
      (1 / 4, 36) := by
  refine Prod.ext ?_ ?_ <;> simp [torusScaling] <;> norm_num

/-- The torus scales the two matrices of a point of the free flag Hilbert scheme. -/
theorem freeTriple_torusScaling (t : ℂˣ × ℂˣ) (p : FreeTriple n) :
    (((((), 1, t) : EquivGroup Unit n 1) • p).X, ((((), 1, t) : EquivGroup Unit n 1) • p).Y) =
      torusScaling t (p.X, p.Y) := by
  refine Prod.ext ?_ ?_
  · show ((((), 1, t) : EquivGroup Unit n 1) • p).pair 0 = _
    rw [FreeTriple.pair_smul]
    simp [torusScaling, conj, FreeTriple.pair, FreeTriple.pairFactor, FreeTriple.matrixPart]
  · show ((((), 1, t) : EquivGroup Unit n 1) • p).pair 1 = _
    rw [FreeTriple.pair_smul]
    simp [torusScaling, conj, FreeTriple.pair, FreeTriple.pairFactor, FreeTriple.matrixPart]

/-- The scaling is an action. -/
theorem torusScaling_mul {M N : Type*} [MulAction ℂ M] [MulAction ℂ N] (s t : ℂˣ × ℂˣ)
    (p : M × N) : torusScaling (s * t) p = torusScaling s (torusScaling t p) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [torusScaling, Prod.fst_mul, Prod.snd_mul, smul_smul, ← Units.val_mul]
    congr 2
    simp [mul_pow, mul_comm, mul_left_comm, mul_assoc]

/-- The product of the two matrices has weight `t²`: `(λ, μ)` multiplies it by `μ²`. -/
theorem torusScaling_fst_mul_snd (t : ℂˣ × ℂˣ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (torusScaling t (X, Y)).1 * (torusScaling t (X, Y)).2 = (t.2 : ℂ) ^ 2 • (X * Y) := by
  simp only [torusScaling, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  field_simp

/-- The pair `(λ, μ)` acts trivially exactly when `λ² = μ² = 1`. -/
theorem torusScaling_eq_self_iff (t : ℂˣ × ℂˣ) :
    (∀ p : ℂ × ℂ, torusScaling t p = p) ↔ t.1 ^ 2 = 1 ∧ t.2 ^ 2 = 1 := by
  constructor
  · intro h
    have h1 : t.1 ^ 2 = 1 := by
      simpa [torusScaling, ← Units.val_pow_eq_pow_val] using congrArg Prod.fst (h (1, 1))
    refine ⟨h1, ?_⟩
    simpa [torusScaling, h1, ← Units.val_pow_eq_pow_val] using congrArg Prod.snd (h (1, 1))
  · rintro ⟨h1, h2⟩ p
    simp [torusScaling, h1, h2, inv_pow, -Units.val_pow_eq_pow_val]

/-- In the space an element acts by the formulas of `smul_X`, `smul_g` and `smul_Y`. -/
theorem space_smul (s : EquivGroup (GL (Fin n) ℂ) n ℓ) (z : ConfigPoint n ℓ) :
    (s • (show (configurationSpace n ℓ).Point from z) : (configurationSpace n ℓ).Point) =
      (s • z : ConfigPoint n ℓ) :=
  rfl

/-- On `𝒳_ℓ` the torus scales `X` and the family of the `Y_k`, and fixes the `g_k`. -/
theorem torus_smul (t : ℂˣ × ℂˣ) (z : ConfigPoint n ℓ) :
    let s : EquivGroup (GL (Fin n) ℂ) n ℓ := (1, 1, t)
    ((s • z).X, (s • z).Y) = torusScaling t (z.X, z.Y) ∧ (s • z).g = z.g := by
  refine ⟨Prod.ext ?_ (funext fun k => ?_), funext fun k => ?_⟩ <;>
  simp [smul_X, smul_g, smul_Y, torusScaling]

/-- `G` conjugates `X`, multiplies the `g_k` on the left and leaves the `Y_k`. -/
theorem group_smul_values (h : GL (Fin n) ℂ) (z : ConfigPoint n ℓ) :
    let s : EquivGroup (GL (Fin n) ℂ) n ℓ := (h, 1, 1)
    (s • z).X = h.val * z.X * (h⁻¹).val ∧ (∀ k, (s • z).g k = h * z.g k) ∧
      ∀ k, (s • z).Y k = z.Y k := by
  refine ⟨?_, fun k => ?_, fun k => ?_⟩ <;> simp [smul_X, smul_g, smul_Y]

/-- `B` leaves `X`, multiplies `g_k` on the right by the inverse and conjugates `Y_k`, each copy
on its own pair. -/
theorem borel_smul_values (b : Fin ℓ → borelSubgroup n) (z : ConfigPoint n ℓ) :
    let s : EquivGroup (GL (Fin n) ℂ) n ℓ := (1, b, 1)
    (s • z).X = z.X ∧ (∀ k, (s • z).g k * (b k : GL (Fin n) ℂ) = z.g k) ∧
      ∀ k, (s • z).Y k * (b k : GL (Fin n) ℂ).val = (b k : GL (Fin n) ℂ).val * z.Y k := by
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · simp [smul_X]
  · simp [smul_g, mul_assoc]
  · simp [smul_Y, Matrix.mul_assoc]

/-- `(λ, μ) = (2, 3)` multiplies `X` by `1/4`, fixes the `g_k` and multiplies the `Y_k` by
`36`. -/
theorem scaling_values (z : ConfigPoint n ℓ) :
    let s : EquivGroup (GL (Fin n) ℂ) n ℓ :=
      (1, 1, Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero)
    (s • z).X = (1 / 4 : ℂ) • z.X ∧ (∀ k, (s • z).g k = z.g k) ∧
      ∀ k, (s • z).Y k = (36 : ℂ) • z.Y k := by
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · simp [smul_X]
    norm_num
  · simp [smul_g]
  · simp [smul_Y]
    norm_num

/-- With a copy of `G × 𝔫` the group `G` acts freely. -/
theorem group_free (k : Fin ℓ) (h : GL (Fin n) ℂ) (z : ConfigPoint n ℓ)
    (e : (((h, 1, 1) : EquivGroup (GL (Fin n) ℂ) n ℓ) • z) = z) : h = 1 := by
  have := congrArg (fun w => w.g k) e
  simpa [smul_g] using this

/-- The copies of a point that `f` picks.  The pairs of copies give the projections `π_ij`. -/
def pick {m : ℕ} (f : Fin m → Fin ℓ) (z : ConfigPoint n ℓ) : ConfigPoint n m :=
  ⟨z.X, z.g ∘ f, z.Y ∘ f, fun k => z.Y_strict (f k)⟩

/-- The projections respect the actions. -/
theorem pick_smul {m : ℕ} (f : Fin m → Fin ℓ) (h : GL (Fin n) ℂ) (b : Fin ℓ → borelSubgroup n)
    (t : ℂˣ × ℂˣ) (z : ConfigPoint n ℓ) :
    pick f (((h, b, t) : EquivGroup (GL (Fin n) ℂ) n ℓ) • z) =
      ((h, b ∘ f, t) : EquivGroup (GL (Fin n) ℂ) n m) • pick f z :=
  rfl

/-- Every matrix, group element and strictly upper triangular matrix occur. -/
theorem exists_point (X : Matrix (Fin n) (Fin n) ℂ) (g : GL (Fin n) ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : ∀ i j, j ≤ i → Y i j = 0) :
    ∃ z : ConfigPoint n ℓ, z.X = X ∧ ∀ k, z.g k = g ∧ z.Y k = Y :=
  ⟨⟨X, fun _ => g, fun _ => Y, fun _ => hY⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The identity is no `Y`: the diagonal and the lower triangle vanish. -/
theorem Y_ne_one (z : ConfigPoint (n + 1) ℓ) (k : Fin ℓ) : z.Y k ≠ 1 := fun h => by
  simpa [h] using z.Y_strict k 0 0 le_rfl

/-- The `Y` of a point of `𝒳_ℓ` for `GL 2` square to zero. -/
theorem Y_sq_eq_zero (z : ConfigPoint 2 ℓ) (k : Fin ℓ) : z.Y k * z.Y k = 0 := by
  have h00 := z.Y_strict k 0 0 le_rfl
  have h10 := z.Y_strict k 1 0 (by decide)
  have h11 := z.Y_strict k 1 1 le_rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, h11]

/-- The entries of `g Y g⁻¹` are regular functions. -/
theorem adjoint_entry_mem (k : Fin ℓ) (i j : Fin n) :
    (fun z : ConfigPoint n ℓ => ((z.g k).val * z.Y k * ((z.g k)⁻¹).val) i j) ∈
      (configurationSpace n ℓ).ring := by
  refine matrixMul_mem (matrixMul_mem (g_mem_configRing k) (Y_mem_configRing k)) (fun p q => ?_) i j
  simpa [Matrix.coe_units_inv] using
    matrixInv_mem (g_mem_configRing k) (detInv_mem_configRing k) p q

/-- The functions are finitely generated. -/
theorem ring_fg : (configurationSpace n ℓ).ring.FG :=
  Subalgebra.fg_def.2 ⟨_, (((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _), rfl⟩

/-- Each character of the algebra of functions is the value at a single point. -/
theorem existsUnique_point (φ : (configurationSpace n ℓ).ring →ₐ[ℂ] ℂ) :
    ∃! z : (configurationSpace n ℓ).Point, ∀ a, φ a = a.1 z := by
  let R := configRing n ℓ
  let A (k : Fin ℓ) : Matrix (Fin n) (Fin n) R := of fun i j => ⟨_, g_mem_configRing k i j⟩
  have hA (k : Fin ℓ) : ((A k).map φ).det * φ ⟨_, detInv_mem_configRing k⟩ = 1 := by
    have h : (A k).det * (⟨_, detInv_mem_configRing k⟩ : R) = 1 := Subtype.ext (funext fun z => by
      have e : (A k).det.1 z = (z.g k).val.det :=
        ((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp R.val).map_det (A k)
      show (A k).det.1 z * ((z.g k).val.det)⁻¹ = 1
      rw [e]
      exact mul_inv_cancel₀ ((isUnit_iff_isUnit_det _).1 (z.g k).isUnit).ne_zero)
    have e : φ (A k).det = ((A k).map φ).det := φ.map_det (A k)
    rw [← e]
    exact (map_mul φ _ _).symm.trans ((congrArg φ h).trans (map_one φ))
  let z : ConfigPoint n ℓ :=
    { X := of fun i j => φ ⟨_, X_mem_configRing i j⟩
      g := fun k => GeneralLinearGroup.mkOfDetNeZero ((A k).map φ)
        (left_ne_zero_of_mul_eq_one (hA k))
      Y := fun k => of fun i j => φ ⟨_, Y_mem_configRing k i j⟩
      Y_strict := fun k i j h => by
        show φ ⟨_, Y_mem_configRing k i j⟩ = 0
        rw [← map_zero φ]
        exact congrArg φ (Subtype.ext (funext fun w => w.Y_strict k i j h)) }
  refine ⟨z, fun ⟨a, ha⟩ => ?_, fun w hw => ?_⟩
  · induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
      · rfl
      · rfl
      · exact eq_inv_of_mul_eq_one_right (hA k)
      · rfl
    | algebraMap c => exact φ.commutes c
    | add x y hx hy ix iy => exact (map_add φ ⟨x, hx⟩ ⟨y, hy⟩).trans (congrArg₂ _ ix iy)
    | mul x y hx hy ix iy => exact (map_mul φ ⟨x, hx⟩ ⟨y, hy⟩).trans (congrArg₂ _ ix iy)
  · refine ConfigPoint.ext (Matrix.ext fun i j => ?_)
      (funext fun k => Units.ext (Matrix.ext fun i j => ?_)) (funext fun k => Matrix.ext fun i j => ?_)
    · exact (hw ⟨_, X_mem_configRing i j⟩).symm
    · exact (hw ⟨_, g_mem_configRing k i j⟩).symm
    · exact (hw ⟨_, Y_mem_configRing k i j⟩).symm

/-- The point of `𝔤𝔩₁` with coordinate `t`. -/
def line (t : ℂ) : ConfigPoint 1 0 :=
  ⟨of fun _ _ => t, finZeroElim, finZeroElim, fun k => k.elim0⟩

/-- A regular function is a polynomial on a line in `X`. -/
theorem exists_eval_eq {a : ConfigPoint 1 0 → ℂ} (ha : a ∈ configRing 1 0) :
    ∃ p : Polynomial ℂ, ∀ t, a (line t) = p.eval t := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨q, -⟩) | ⟨k, -⟩) | ⟨q, -⟩
    · exact ⟨Polynomial.X, fun t => by simp [line]⟩
    · exact q.1.elim0
    · exact k.elim0
    · exact q.1.elim0
  | algebraMap c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, fun t => by simp [hp, hq]⟩

/-- The complex conjugate of the coordinate of `𝔤𝔩₁` is not regular. -/
theorem conj_not_mem :
    (fun z : ConfigPoint 1 0 => starRingEnd ℂ (z.X 0 0)) ∉ (configurationSpace 1 0).ring := by
  intro h
  obtain ⟨p, hp⟩ := exists_eval_eq h
  have hreal : p = Polynomial.X :=
    Polynomial.eq_of_infinite_eval_eq p Polynomial.X
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono (by
        rintro _ ⟨r, rfl⟩
        show p.eval (r : ℂ) = Polynomial.X.eval (r : ℂ)
        rw [← hp, Polynomial.eval_X]
        simp [line]))
  have h' := hp Complex.I
  rw [hreal, Polynomial.eval_X] at h'
  have := congrArg Complex.im h'
  simp [line] at this
  norm_num at this

/-- The matrix `E₀₁`. -/
def upperUnit : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

theorem upperUnit_strict (i j : Fin 2) (h : j ≤ i) : upperUnit i j = 0 := by
  revert h
  fin_cases i <;> fin_cases j <;> simp [upperUnit]

/-- The matrix `1 + E₁₀`. -/
def lowerUnipotent : GL (Fin 2) ℂ :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- At `g₁ = g₂ = 1`, `Y₁ = 5 E₀₁`, `Y₂ = 2 E₀₁` the potential is `3 X₁₀`. -/
theorem potential_identity (X : Matrix (Fin 2) (Fin 2) ℂ) :
    potential 2 ⟨X, 1, ![(5 : ℂ) • upperUnit, (2 : ℂ) • upperUnit],
      fun k i j h => by fin_cases k <;> simp [upperUnit_strict i j h]⟩ = 3 * X 1 0 := by
  simp [potential, upperUnit, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- With `g₁ = 1 + E₁₀`, `Y₁ = E₀₁`, `Y₂ = 0` and `X = E₀₀` the potential is `-1`: it is
`g₁ Y₁ g₁⁻¹` that is paired with `X`. -/
theorem potential_adjoint :
    potential 2 ⟨!![1, 0; 0, 0], ![lowerUnipotent, 1], ![upperUnit, 0],
      fun k i j h => by fin_cases k <;> simp [upperUnit_strict i j h]⟩ = -1 := by
  simp [potential, upperUnit, lowerUnipotent, Matrix.trace, Fin.sum_univ_two]

/-- Exchanging the two copies changes the sign of the potential. -/
theorem potential_swap (z : ConfigPoint n 2) :
    potential n ⟨z.X, ![z.g 1, z.g 0], ![z.Y 1, z.Y 0],
      fun k => by fin_cases k <;> exact z.Y_strict _⟩ = -potential n z := by
  simp [potential, Matrix.mul_sub, Matrix.trace_sub]

/-- On `𝒳_3` the potentials of the pairs of copies `(1, 2)` and `(2, 3)` add up to that of
`(1, 3)`, which the convolution uses. -/
theorem potential_add (z : ConfigPoint n 3) :
    potential n (pick ![0, 1] z) + potential n (pick ![1, 2] z) = potential n (pick ![0, 2] z) := by
  simp [potential, pick, Matrix.mul_sub, Matrix.trace_sub]

/-- The group `G × B²` leaves the potential and `(λ, μ) = (2, 3)` multiplies it by `9`. -/
theorem potential_weight (h : GL (Fin n) ℂ) (b : Fin 2 → borelSubgroup n) (z : ConfigPoint n 2) :
    potential n (((h, b, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = potential n z ∧
      potential n (((1, 1, Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero) :
        EquivGroup (GL (Fin n) ℂ) n 2) • z) = 9 * potential n z := by
  constructor <;> rw [potential_smul] <;> simp
  norm_num

/-- The point `(X, 1, Y, 1, Y)` over a triple `(X, Y, v)`. -/
def diagonalPoint (p : FreeTriple n) : ConfigPoint n 2 :=
  ⟨p.X, fun _ => 1, fun _ => p.Y, fun _ _ _ h => p.strictlyUpper h⟩

/-- On the diagonal the group `B × T_sc` acts on `X` and the `Y` as on the free flag Hilbert
scheme. -/
theorem diagonalPoint_smul (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    diagonalPoint (h • p) =
      ((FreeTriple.matrixPart h, fun _ => h.2.1 0, h.2.2) : EquivGroup (GL (Fin n) ℂ) n 2) •
        diagonalPoint p := by
  refine ConfigPoint.ext ?_ ?_ ?_
  · show (h • p).pair 0 = _
    rw [FreeTriple.pair_smul]
    simp [diagonalPoint, smul_X, conj, FreeTriple.pair, FreeTriple.pairFactor,
      FreeTriple.matrixPart]
  · funext k
    simp [diagonalPoint, smul_g, FreeTriple.matrixPart]
  · funext k
    show (h • p).pair 1 = _
    rw [FreeTriple.pair_smul]
    simp [diagonalPoint, smul_Y, conj, FreeTriple.pair, FreeTriple.pairFactor,
      FreeTriple.matrixPart]

/-- For upper triangular `X`, `g₁ = 1` and `Y₁` strictly upper triangular the first term drops
out: what is left is minus the reduced potential `Tr (X Ad g Y)`. -/
theorem potential_reduced (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.BlockTriangular id)
    (g : GL (Fin n) ℂ) (Y₁ Y : Matrix (Fin n) (Fin n) ℂ) (h₁ : ∀ i j, j ≤ i → Y₁ i j = 0)
    (hY : ∀ i j, j ≤ i → Y i j = 0) :
    potential n ⟨X, ![1, g], ![Y₁, Y], fun k => by fin_cases k <;> assumption⟩ =
      -(X * (g.val * Y * (g⁻¹).val)).trace := by
  have h0 : (X * Y₁).trace = 0 := Finset.sum_eq_zero fun i _ => by
    refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun j _ => ?_)
    rcases lt_or_ge j i with h | h
    · simp [hX h]
    · simp [h₁ j i h]
  simp [potential, Matrix.mul_sub, Matrix.trace_sub, h0]

/-- In the coordinates `(g₁⁻¹ X g₁, g₁⁻¹ g₂, Y₁, Y₂)` of the slice of the free action of `G` the
potential is `Tr (X' (Y₁ - Ad g Y₂))`. -/
theorem potential_slice (z : ConfigPoint n 2) :
    potential n z = (((z.g 0)⁻¹).val * z.X * (z.g 0).val *
      (z.Y 0 - ((z.g 0)⁻¹ * z.g 1).val * z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val)).trace := by
  have h : ((z.g 0)⁻¹).val * z.X * (z.g 0).val *
      (z.Y 0 - ((z.g 0)⁻¹ * z.g 1).val * z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val) =
      ((z.g 0)⁻¹).val * (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val -
        (z.g 1).val * z.Y 1 * ((z.g 1)⁻¹).val)) * (z.g 0).val := by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, _root_.mul_inv_rev]
  rw [h, Matrix.trace_units_conj']
  rfl

/-- The potential is linear in `X`: it vanishes for every `X` exactly where the two adjoint
matrices agree. -/
theorem potential_eq_zero_iff (g : Fin 2 → GL (Fin n) ℂ) (Y : Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (hY : ∀ k i j, j ≤ i → Y k i j = 0) :
    (∀ X, potential n ⟨X, g, Y, hY⟩ = 0) ↔
      (g 0).val * Y 0 * ((g 0)⁻¹).val = (g 1).val * Y 1 * ((g 1)⁻¹).val := by
  constructor
  · intro h
    refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
    simpa [potential, Matrix.trace_single_mul] using h (Matrix.single j i 1)
  · intro h X
    simp only [potential, h, sub_self, Matrix.mul_zero, Matrix.trace_zero]

end

end OblomkovRozansky.SpaceSanity
