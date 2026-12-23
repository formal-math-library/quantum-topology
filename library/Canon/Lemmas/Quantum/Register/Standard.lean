import Canon.Lemmas.Quantum.Register.Closure
import Canon.Lemmas.Quantum.Register.Generate
import Canon.Lemmas.JonesRep.LieSeed
import Canon.Lemmas.JonesRep.SuTwo
import Mathlib.NumberTheory.Niven

/-!
# The Hadamard, `π/8` and controlled NOT matrices are universal

For every `n`, every matrix of `SU(2ⁿ)` is a limit of products of Hadamard, `π/8` and controlled
NOT matrices placed on the `n` qubits, up to phases
(`Quantum.Register.specialUnitaryGroup_subset_closure_standard`).

The proof shows that the Lie algebra of the closure contains all traceless skew-Hermitian
matrices (`mem_lie_standard`).

* One qubit. The matrix `g = T H T⁷ H` has determinant `1` and trace `1 + 1/√2 = 2 cos θ`
  (`seed_mul_self_sub`), and `θ` is not a rational multiple of `π`, because `1 + 1/√2` is not an
  algebraic integer (`irrational_seedAngle_div_pi`). So the powers of `g` are dense in a
  one-parameter group and `g - g⁻¹` lies in the Lie algebra (`JonesRep.sub_mem_lieSet_of_cubic`).
  Conjugating by `T⁴ = diag(1, -1)` and by `H` gives `i σᶻ` and `i σˣ`, which do not commute and
  so generate all traceless skew-Hermitian matrices of size two (`mem_lie_one`).
* Two qubits. Conjugating `i Id ⊗ σᶻ` by the controlled NOT matrix gives `i σᶻ ⊗ σᶻ`
  (`cnot_mul_diagonal_mul_cnot`).
* Adding a qubit: `Quantum.Register.mem_of_place_mem`.
-/

namespace Quantum.Register

open Matrix NormedSpace JonesRep

section L2

open scoped Matrix.Norms.L2Operator

/-- The Hadamard matrix on the bit strings of one qubit. -/
noncomputable def hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun x y => (if x 0 && y 0 then -1 else 1) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The matrix `diag(1, e^{πi/4})` on the bit strings of one qubit. -/
noncomputable def piEighth : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.diagonal fun x => if x 0 then Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) else 1

/-- The controlled NOT matrix on the bit strings of two qubits, the qubit `0` being the
control. -/
def cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun x y => if x 0 = y 0 ∧ x 1 = xor (y 0) (y 1) then 1 else 0

/-- The family of the Hadamard, `π/8` and controlled NOT matrices. -/
noncomputable def standard : Fin 3 → Σ k : ℕ, Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  ![⟨1, hadamard⟩, ⟨1, piEighth⟩, ⟨2, cnot⟩]

/-! ### Matrices on one qubit -/

/-- A sum over the bit strings of one qubit has two terms. -/
theorem sum_fin_one_bool {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ x, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm (fun b => f (fun _ => b)) f
    (fun b => by congr 1)]
  simp [add_comm]

/-- A statement about all bit strings of one qubit has two cases. -/
theorem forall_fin_one_bool {P : (Fin 1 → Bool) → Prop} :
    (∀ x, P x) ↔ P (fun _ => false) ∧ P (fun _ => true) := by
  constructor
  · intro h
    exact ⟨h _, h _⟩
  · rintro ⟨h0, h1⟩ x
    have : x = fun _ => x 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [this]
    cases x 0 <;> assumption

/-- The matrix on one qubit with the rows `(a, b)` and `(c, d)`. -/
def mk2 (a b c d : ℂ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun x y => if x 0 then (if y 0 then d else c) else (if y 0 then b else a)

theorem mk2_mul (a b c d a' b' c' d' : ℂ) :
    mk2 a b c d * mk2 a' b' c' d' =
      mk2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext x y
  rw [Matrix.mul_apply, sum_fin_one_bool]
  revert x y
  simp [forall_fin_one_bool, mk2]

theorem mk2_add (a b c d a' b' c' d' : ℂ) :
    mk2 a b c d + mk2 a' b' c' d' = mk2 (a + a') (b + b') (c + c') (d + d') := by
  ext x y
  revert x y
  simp [forall_fin_one_bool, mk2]

theorem mk2_sub (a b c d a' b' c' d' : ℂ) :
    mk2 a b c d - mk2 a' b' c' d' = mk2 (a - a') (b - b') (c - c') (d - d') := by
  ext x y
  revert x y
  simp [forall_fin_one_bool, mk2]

theorem mk2_smul (z a b c d : ℂ) : z • mk2 a b c d = mk2 (z * a) (z * b) (z * c) (z * d) := by
  ext x y
  revert x y
  simp [mk2]

theorem mk2_one : mk2 1 0 0 1 = 1 := by
  ext x y
  revert x y
  simp [forall_fin_one_bool, mk2, Matrix.one_apply, funext_iff]

theorem mk2_zero : mk2 0 0 0 0 = 0 := by
  ext x y
  revert x y
  simp [mk2]

theorem mk2_conjTranspose (a b c d : ℂ) :
    (mk2 a b c d)ᴴ = mk2 (star a) (star c) (star b) (star d) := by
  ext x y
  revert x y
  simp [forall_fin_one_bool, mk2, Matrix.conjTranspose_apply]

theorem diagonal_eq_mk2 (f : (Fin 1 → Bool) → ℂ) :
    diagonal f = mk2 (f fun _ => false) 0 0 (f fun _ => true) := by
  ext x y
  revert x y
  simp [forall_fin_one_bool, mk2, Matrix.diagonal_apply, funext_iff]

theorem mk2_apply_false_true (a b c d : ℂ) : mk2 a b c d (fun _ => false) (fun _ => true) = b := by
  simp [mk2]

/-- The Cayley–Hamilton identity for a matrix of size two with determinant `1`. -/
theorem mk2_mul_self_sub (p q r t c : ℂ) (htr : p + t = c) (hdet : p * t - q * r = 1) :
    mk2 p q r t * mk2 p q r t - c • mk2 p q r t + 1 = 0 := by
  rw [mk2_mul, mk2_smul, mk2_sub, ← mk2_one, mk2_add, ← mk2_zero]
  congr 1
  · linear_combination p * htr - hdet
  · linear_combination q * htr
  · linear_combination r * htr
  · linear_combination t * htr - hdet

/-! ### The numbers `1/√2` and `e^{πi/4}` -/

/-- The square of `1/√2` is `1/2`. -/
theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- `e^{πi/4} = (1 + i)/√2`. -/
theorem exp_pi_div_four :
    Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) =
      (1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp
    linarith
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four, hs]
  push_cast
  ring

theorem hadamard_eq :
    hadamard = mk2 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
  ext x y
  revert x y
  simp [forall_fin_one_bool, mk2, hadamard]

theorem piEighth_eq :
    piEighth = mk2 1 0 0 ((1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
  rw [piEighth, diagonal_eq_mk2, ← exp_pi_div_four]
  simp

theorem mk2_diag_pow (w : ℂ) (e : ℕ) : mk2 1 0 0 w ^ e = mk2 1 0 0 (w ^ e) := by
  induction e with
  | zero => rw [pow_zero, pow_zero, mk2_one]
  | succ e ih =>
    rw [pow_succ, ih, mk2_mul, pow_succ]
    congr 1 <;> ring

/-- The Hadamard matrix is an involution. -/
theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  have hs := inv_sqrt_two_mul_self
  rw [hadamard_eq, mk2_mul, ← mk2_one]
  congr 1
  · linear_combination 2 * hs
  · ring
  · ring
  · linear_combination 2 * hs

/-- The matrix `diag(1, -1)` on one qubit. -/
def zMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  diagonal fun x => sgn (x 0)

theorem zMat_eq : zMat = mk2 1 0 0 (-1) := by
  rw [zMat, diagonal_eq_mk2]
  simp [sgn]

/-- The fourth power of the `π/8` matrix is `diag(1, -1)`. -/
theorem piEighth_pow_four : piEighth ^ 4 = zMat := by
  have hs := inv_sqrt_two_mul_self
  have hI := Complex.I_mul_I
  rw [piEighth_eq, mk2_diag_pow, zMat_eq]
  congr 1
  have h2 : ((1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = Complex.I := by
    linear_combination (1 + Complex.I) ^ 2 * hs + (1 / 2 : ℂ) * hI
  rw [show ((1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 =
    (((1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2) ^ 2 by ring, h2, Complex.I_sq]

theorem zMat_mul_self : zMat * zMat = 1 := by
  rw [zMat_eq, mk2_mul, ← mk2_one]
  congr 1 <;> ring

/-- The seed: the matrix `T H T⁷ H`, a rotation by an irrational multiple of `π`. -/
noncomputable def seed : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  piEighth * hadamard * piEighth ^ 7 * hadamard

theorem seed_eq :
    seed = mk2 ((1 + (1 - Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) / 2)
      ((1 - (1 - Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) / 2)
      (((1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ - 1) / 2)
      (((1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + 1) / 2) := by
  have hs := inv_sqrt_two_mul_self
  have hI := Complex.I_mul_I
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hsdef
  have h2 : ((1 + Complex.I) * s) ^ 2 = Complex.I := by
    linear_combination (1 + Complex.I) ^ 2 * hs + (1 / 2 : ℂ) * hI
  have h7 : ((1 + Complex.I) * s) ^ 7 = (1 - Complex.I) * s := by
    rw [show ((1 + Complex.I) * s) ^ 7 =
      (((1 + Complex.I) * s) ^ 2) ^ 3 * ((1 + Complex.I) * s) by ring, h2]
    linear_combination (s * (Complex.I + Complex.I ^ 2 - 1)) * hI
  have hab : (1 + Complex.I) * s * ((1 - Complex.I) * s) = 1 := by
    linear_combination (1 - Complex.I * Complex.I) * hs - (1 / 2 : ℂ) * hI
  rw [seed, piEighth_eq, hadamard_eq, mk2_diag_pow, h7, mk2_mul, mk2_mul, mk2_mul]
  congr 1
  · linear_combination (1 + (1 - Complex.I) * s) * hs
  · linear_combination (1 - (1 - Complex.I) * s) * hs
  · linear_combination ((1 + Complex.I) * s - 1) * hs - (s * s) * hab
  · linear_combination ((1 + Complex.I) * s + 1) * hs + (s * s) * hab

/-- The inverse `H T H T⁷` of the seed. -/
noncomputable def seedInv : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  mk2 ((1 + (1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) / 2)
    (((1 - Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ - 1) / 2)
    ((1 - (1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) / 2)
    (((1 - Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ + 1) / 2)

theorem exp_mul_conj_exp :
    (1 + Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((1 - Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      1 := by
  have hs := inv_sqrt_two_mul_self
  have hI := Complex.I_mul_I
  linear_combination (1 - Complex.I * Complex.I) * hs - (1 / 2 : ℂ) * hI

theorem seed_mul_seedInv : seed * seedInv = 1 := by
  have hab := exp_mul_conj_exp
  rw [seed_eq, seedInv, mk2_mul, ← mk2_one]
  congr 1
  · linear_combination (1 / 2 : ℂ) * hab
  · ring
  · ring
  · linear_combination (1 / 2 : ℂ) * hab

theorem seedInv_mul_seed : seedInv * seed = 1 := by
  have hab := exp_mul_conj_exp
  rw [seed_eq, seedInv, mk2_mul, ← mk2_one]
  congr 1
  · linear_combination (1 / 2 : ℂ) * hab
  · ring
  · ring
  · linear_combination (1 / 2 : ℂ) * hab

/-- The seed has determinant `1` and trace `1 + 1/√2`, so it satisfies
`g² - (1 + 1/√2) g + 1 = 0`. -/
theorem seed_mul_self_sub :
    seed * seed - (1 + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • seed + 1 = 0 := by
  have hab := exp_mul_conj_exp
  rw [seed_eq]
  refine mk2_mul_self_sub _ _ _ _ _ ?_ ?_
  · ring
  · linear_combination (1 / 2 : ℂ) * hab

/-- The angle `θ` with `2 cos θ = 1 + 1/√2`: the seed is a rotation by `2θ`. -/
noncomputable def seedAngle : ℝ :=
  Real.arccos ((1 + (Real.sqrt 2)⁻¹) / 2)

theorem two_mul_cos_seedAngle : 2 * Real.cos seedAngle = 1 + (Real.sqrt 2)⁻¹ := by
  have h1 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have h2 : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  rw [seedAngle, Real.cos_arccos (by linarith) (by linarith)]
  ring

/-- The angle of the seed is not a rational multiple of `π`: `2 cos θ = 1 + 1/√2` is not an
algebraic integer. -/
theorem irrational_seedAngle_div_pi : Irrational (seedAngle / Real.pi) := by
  rintro ⟨q, hq⟩
  have hθ : seedAngle = q * Real.pi := by
    rw [hq]
    field_simp
  have h1 := Real.isIntegral_two_mul_cos_rat_mul_pi q
  rw [← hθ, two_mul_cos_seedAngle] at h1
  have h2 : IsIntegral ℤ ((Real.sqrt 2)⁻¹) := by
    have := h1.sub isIntegral_one
    simpa using this
  have h3 : IsIntegral ℤ ((Real.sqrt 2)⁻¹ ^ 2) := h2.pow 2
  have h4 : ((Real.sqrt 2)⁻¹ ^ 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h4] at h3
  obtain ⟨k, hk⟩ := (h3.exists_int_iff_exists_rat).1 ⟨1 / 2, rfl⟩
  have h5 : (2 : ℝ) * k = 1 := by
    rw [← hk]
    norm_num
  have h6 : 2 * k = 1 := by exact_mod_cast h5
  omega

/-! ### The Lie algebra on one qubit -/

theorem place_hadamard_mem (n p : ℕ) (h : p + 1 ≤ n) :
    place hadamard n p h ∈ closed standard n :=
  place_mem_closed (G := standard) 0 p h

theorem place_piEighth_mem (n p : ℕ) (h : p + 1 ≤ n) :
    place piEighth n p h ∈ closed standard n :=
  place_mem_closed (G := standard) 1 p h

theorem place_cnot_mem (n p : ℕ) (h : p + 2 ≤ n) : place cnot n p h ∈ closed standard n :=
  place_mem_closed (G := standard) 2 p h

theorem hadamard_mem_closed : hadamard ∈ closed standard 1 := by
  have := place_hadamard_mem 1 0 (by norm_num)
  rwa [place_full] at this

theorem piEighth_mem_closed : piEighth ∈ closed standard 1 := by
  have := place_piEighth_mem 1 0 (by norm_num)
  rwa [place_full] at this

theorem cnot_mem_closed : cnot ∈ closed standard 2 := by
  have := place_cnot_mem 2 0 (by norm_num)
  rwa [place_full] at this

theorem seed_mem_closed : seed ∈ closed standard 1 :=
  mul_mem (mul_mem (mul_mem piEighth_mem_closed hadamard_mem_closed)
    (pow_mem piEighth_mem_closed 7)) hadamard_mem_closed

/-- The difference of the seed and its inverse lies in the Lie algebra of the closure. -/
theorem seed_sub_seedInv_mem_lie : seed - seedInv ∈ lie standard 1 := by
  show seed - seedInv ∈ lieSet (closed standard 1 : Set (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
  refine sub_mem_lieSet_of_cubic_complex isClosed_closed seed_mul_seedInv seedInv_mul_seed
    (fun k => pow_mem seed_mem_closed k) (θ := seedAngle) ?_ irrational_seedAngle_div_pi
  have h : (2 * (Real.cos seedAngle : ℂ)) = 1 + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, two_mul_cos_seedAngle]
    push_cast
    rfl
  rw [h, seed_mul_self_sub, mul_zero]

/-- The matrix `i diag(1, -1)` lies in the Lie algebra of the closure on one qubit. -/
theorem I_smul_zMat_mem_lie : Complex.I • zMat ∈ lie standard 1 := by
  have hs := inv_sqrt_two_mul_self
  have hW := seed_sub_seedInv_mem_lie
  have hZ : zMat ∈ closed standard 1 := by
    rw [← piEighth_pow_four]
    exact pow_mem piEighth_mem_closed 4
  have hW' := conj_mem_lie hZ hZ zMat_mul_self zMat_mul_self hW
  have e : Complex.I • zMat = (-(Real.sqrt 2)⁻¹ : ℝ) •
      ((seed - seedInv) + zMat * (seed - seedInv) * zMat) := by
    rw [seed_eq, seedInv, zMat_eq, mk2_sub, mk2_mul, mk2_mul, mk2_add, ← Complex.coe_smul,
      mk2_smul, mk2_smul]
    push_cast
    congr 1
    · linear_combination (-2 * Complex.I) * hs
    · ring
    · ring
    · linear_combination (2 * Complex.I) * hs
  rw [e]
  exact (lie standard 1).smul_mem _ ((lie standard 1).add_mem hW hW')

/-- The matrix `i σˣ` lies in the Lie algebra of the closure on one qubit. -/
theorem I_smul_xMat_mem_lie : mk2 0 Complex.I Complex.I 0 ∈ lie standard 1 := by
  have hs := inv_sqrt_two_mul_self
  have h := conj_mem_lie hadamard_mem_closed hadamard_mem_closed hadamard_mul_self
    hadamard_mul_self I_smul_zMat_mem_lie
  have e : hadamard * (Complex.I • zMat) * hadamard = mk2 0 Complex.I Complex.I 0 := by
    rw [hadamard_eq, zMat_eq, mk2_smul, mk2_mul, mk2_mul]
    congr 1
    · ring
    · linear_combination (2 * Complex.I) * hs
    · linear_combination (2 * Complex.I) * hs
    · ring
  rwa [e] at h

/-- **One qubit.** The Lie algebra of the closure of the circuits of Hadamard and `π/8` matrices
on one qubit, up to phases, contains all traceless skew-Hermitian matrices. -/
theorem mem_lie_one {X : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ} (hX : Xᴴ = -X)
    (hX0 : X.trace = 0) : X ∈ lie standard 1 := by
  refine mem_of_bracket_mem_of_card_eq_two
    (N := (lie standard 1 : Set (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))) (by simp)
    (fun _ ha _ hb => (lie standard 1).add_mem ha hb)
    (fun c _ ha => (lie standard 1).smul_mem c ha) (fun _ ha _ hb => lieClosed_lie _ ha _ hb)
    I_smul_zMat_mem_lie I_smul_xMat_mem_lie ?_ ?_ ?_ hX hX0
  · exact conjTranspose_I_smul_diagonal _ fun x => star_sgn _
  · rw [mk2_conjTranspose, ← neg_one_smul ℂ (mk2 0 Complex.I Complex.I 0), mk2_smul]
    congr 1 <;> simp
  · rw [zMat_eq, mk2_smul, mk2_mul, mk2_mul]
    intro h
    have := congrFun (congrFun h fun _ => false) fun _ => true
    rw [mk2_apply_false_true, mk2_apply_false_true] at this
    norm_num at this

/-! ### Two qubits and the induction -/

/-- A statement about all bit strings of two qubits has four cases. -/
theorem forall_fin_two_bool {P : (Fin 2 → Bool) → Prop} :
    (∀ x, P x) ↔ P ![false, false] ∧ P ![false, true] ∧ P ![true, false] ∧ P ![true, true] := by
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨h00, h01, h10, h11⟩ x
    have : x = ![x 0, x 1] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    cases x 0 <;> cases x 1 <;> assumption

/-- A sum over the bit strings of two qubits has four terms. -/
theorem sum_fin_two_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    ∑ x, f x = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← Fintype.sum_equiv (finTwoArrowEquiv Bool).symm (fun b => f ![b.1, b.2]) f
    (fun b => by simp [finTwoArrowEquiv])]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  abel

/-- The controlled NOT matrix is an involution. -/
theorem cnot_mul_self : cnot * cnot = 1 := by
  ext x y
  rw [Matrix.mul_apply, sum_fin_two_bool]
  revert x y
  simp [forall_fin_two_bool, cnot, Matrix.one_apply, funext_iff, Fin.forall_fin_two]

/-- Conjugation by the controlled NOT matrix turns the sign of the second qubit into the product
of the signs of the two qubits: `CNOT (Id ⊗ Z) CNOT = Z ⊗ Z`. -/
theorem cnot_mul_diagonal_mul_cnot :
    cnot * (Complex.I • diagonal fun x : Fin 2 → Bool => sgn (x 1)) * cnot =
      Complex.I • diagonal fun x : Fin 2 → Bool => sgn (x 0) * sgn (x 1) := by
  ext x y
  rw [Matrix.mul_apply, sum_fin_two_bool]
  simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_diagonal]
  revert x y
  simp [forall_fin_two_bool, cnot, sgn, Matrix.diagonal_apply, funext_iff, Fin.forall_fin_two]

/-- The matrix `i Z ⊗ Z` lies in the Lie algebra of the closure on two qubits. -/
theorem I_smul_diagonal_sgn_mem_lie :
    (Complex.I • diagonal fun x : Fin 2 → Bool => sgn (x 0) * sgn (x 1)) ∈ lie standard 2 := by
  have hZ : place (Complex.I • zMat) 2 1 (by norm_num) ∈ lie standard 2 :=
    place_mem_lie _ I_smul_zMat_mem_lie
  have h := conj_mem_lie cnot_mem_closed cnot_mem_closed cnot_mul_self cnot_mul_self hZ
  have e : place (Complex.I • zMat) 2 1 (by norm_num) =
      Complex.I • diagonal fun x : Fin 2 → Bool => sgn (x 1) := by
    rw [place_smul, zMat, place_diagonal]
    rfl
  rw [e, cnot_mul_diagonal_mul_cnot] at h
  exact h

/-- The matrix `i diag(sgn (x a) sgn (x b))` for two different qubits `a`, `b` is skew-Hermitian
and traceless. -/
theorem I_smul_diagonal_sgn_mul_sgn {n : ℕ} {a b : Fin n} (hab : b ≠ a) :
    (Complex.I • diagonal fun x : Fin n → Bool => sgn (x a) * sgn (x b))ᴴ =
        -(Complex.I • diagonal fun x : Fin n → Bool => sgn (x a) * sgn (x b)) ∧
      (Complex.I • diagonal fun x : Fin n → Bool => sgn (x a) * sgn (x b)).trace = 0 :=
  ⟨conjTranspose_I_smul_diagonal _ fun x => by rw [star_mul', star_sgn, star_sgn],
    trace_I_smul_diagonal_sgn a (fun x => sgn (x b)) fun x => by
      rw [Function.update_of_ne hab]⟩

/-- **All qubits.** For `n ≥ 1` the Lie algebra of the closure of the circuits of Hadamard,
`π/8` and controlled NOT matrices on `n` qubits, up to phases, contains all traceless
skew-Hermitian matrices: by induction on `n`, adding one qubit at a time. -/
theorem mem_lie_standard_of_pos : ∀ n : ℕ, 1 ≤ n →
    ∀ X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, Xᴴ = -X → X.trace = 0 →
      X ∈ lie standard n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun X hX hX0 => mem_lie_one hX hX0
  | succ n hn ih =>
    intro X hX hX0
    refine mem_of_place_mem hn lieClosed_lie (fun Y hY hY0 => place_mem_lie _ (ih Y hY hY0))
      (fun Y hY hY0 => place_mem_lie _ (ih Y hY hY0)) ?_ ?_ hX hX0
    · rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl : n = 1 := by omega
        exact I_smul_diagonal_sgn_mem_lie
      · obtain ⟨hs, ht⟩ := I_smul_diagonal_sgn_mul_sgn (n := n) (a := ⟨0, by omega⟩)
          (b := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
        have := place_mem_lie (G := standard) (by omega : 0 + n ≤ n + 1) (ih _ hs ht)
        rw [place_smul, place_diagonal] at this
        convert this using 5 with x
        · simp only [window]
          congr 2
        · simp only [window]
    · rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl : n = 1 := by omega
        exact I_smul_diagonal_sgn_mem_lie
      · obtain ⟨hs, ht⟩ := I_smul_diagonal_sgn_mul_sgn (n := n) (a := ⟨n - 2, by omega⟩)
          (b := ⟨n - 1, by omega⟩) (by simp [Fin.ext_iff]; omega)
        have := place_mem_lie (G := standard) (by omega : 1 + n ≤ n + 1) (ih _ hs ht)
        rw [place_smul, place_diagonal] at this
        convert this using 5 with x
        · simp only [window]
          congr 2
          exact Fin.ext (by simp; omega)
        · simp only [window]
          congr 2
          exact Fin.ext (by simp; omega)

/-- The Lie algebra of the closure of the circuits of Hadamard, `π/8` and controlled NOT
matrices, up to phases, contains all traceless skew-Hermitian matrices. -/
theorem mem_lie_standard (n : ℕ) {X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hX : Xᴴ = -X)
    (hX0 : X.trace = 0) : X ∈ lie standard n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : X = 0 := by
      ext x y
      have h := hX0
      rw [Matrix.trace, Finset.sum_eq_single x (fun b _ hb => absurd (Subsingleton.elim b x) hb)
        (fun hx => absurd (Finset.mem_univ x) hx)] at h
      rw [Subsingleton.elim y x, Matrix.zero_apply]
      exact h
    rw [h0]
    exact (lie standard 0).zero_mem
  · exact mem_lie_standard_of_pos n hn X hX hX0

/-- The closure of the circuits of Hadamard, `π/8` and controlled NOT matrices on `n` qubits, up
to phases, contains the special unitary group. -/
theorem specialUnitaryGroup_subset_closed (n : ℕ) :
    (Matrix.specialUnitaryGroup (Fin n → Bool) ℂ :
      Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ⊆ closed standard n :=
  fun _ hu => mem_closed_of_forall_mem_lie (fun _ hX hX0 => mem_lie_standard n hX hX0) hu

end L2

/-- **The Hadamard, `π/8` and controlled NOT matrices are universal.** For every `n`, every
matrix of `SU(2ⁿ)` is a limit of matrices `z • U` with `U` a product of these matrices placed on
the qubits of the register and `z` a complex number of absolute value `1`. -/
theorem specialUnitaryGroup_subset_closure_standard (n : ℕ) :
    (Matrix.specialUnitaryGroup (Fin n → Bool) ℂ :
      Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ⊆
      closure {V | ∃ z : ℂ, ∃ U ∈ Submonoid.closure (placed standard n), ‖z‖ = 1 ∧ V = z • U} :=
  fun _ hu => specialUnitaryGroup_subset_closed n hu

end Quantum.Register
