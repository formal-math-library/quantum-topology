/-
On the tilting modules of quantum `sl₂` the divided powers are genuine; on small modules they are
the powers divided by the quantum factorials.
-/
import Canon.Lemmas.QuantumSl2.TiltingBasic

/-!
# Genuine divided powers

The divided powers of a tilting module of quantum `sl₂` satisfy `[r]! E^(r) = E ^ r`,
`[r]! F^(r) = F ^ r` and shift the weights by `2 r`: this holds on the unit, passes from `X` to
`V ⊗ X` by the coproduct, and passes to retracts of finite direct sums.  When `q ^ 2` is a
primitive root of unity of order `ℓ` and all weights have absolute value less than `ℓ`, such
divided powers are the powers divided by the quantum factorials, and then every morphism of
weight modules commutes with them.

* `QuantumSl2.IsTilting.isGenuine`: the divided powers of a tilting module are genuine.
* `QuantumSl2.LusztigModule.IsGenuine.isSmall`: genuine divided powers on a module with weights
  in `(-ℓ, ℓ)` are the powers divided by the quantum factorials.
* `QuantumSl2.LusztigModule.homOfIsSmall`: a morphism of weight modules between two such modules,
  as a morphism of weight modules with divided powers.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

namespace LusztigModule

variable {q : kˣ}

/-- The divided powers of the unit are genuine. -/
theorem isGenuine_unit : IsGenuine (𝟙_ (LusztigModule q)) := by
  have key : ∀ r : ℕ, QuantumGroup.qFactorial q r •
      (if r = 0 then (1 : Matrix Unit Unit k) else 0) = (0 : Matrix Unit Unit k) ^ r := by
    intro r
    rcases r with _ | r
    · rw [if_pos rfl, QuantumGroup.qFactorial_zero, one_smul, pow_zero]
    · rw [if_neg (Nat.succ_ne_zero r), smul_zero, zero_pow (Nat.succ_ne_zero r)]
  have wt : ∀ (r : ℕ) (i j : Unit),
      (if r = 0 then (1 : Matrix Unit Unit k) else 0) i j ≠ 0 → r = 0 := by
    intro r i j h
    by_contra hr
    exact h (by rw [if_neg hr]; rfl)
  refine ⟨key, key, fun r i j h => ?_, fun r i j h => ?_⟩
  · change (0 : ℤ) = 0 + 2 * (r : ℤ)
    rw [wt r i j h]
    rfl
  · change (0 : ℤ) = 0 - 2 * (r : ℤ)
    rw [wt r i j h]
    rfl

/-- An entry of `M K` vanishes where the entry of `M` does. -/
private theorem ne_zero_of_mul_K {T : WeightModuleB q} {M : Matrix T.ι T.ι k} {i j : T.ι}
    (h : (M * T.K) i j ≠ 0) : M i j ≠ 0 := by
  rw [WeightModuleB.K, Matrix.mul_diagonal] at h
  exact left_ne_zero_of_mul h

/-- The powers of `K⁻¹` on the fundamental module are diagonal. -/
private theorem exists_stdKinv_pow_eq (n : ℕ) :
    ∃ d : Fin 2 → k, stdKinv q ^ n = Matrix.diagonal d :=
  ⟨_, Matrix.diagonal_pow _ n⟩

/-- If `e r` raises the weights of `T` by `2 r`, so does `stepE T e r` on `V ⊗ T`. -/
private theorem stepE_wt (T : WeightModuleB q) (e : ℕ → Matrix T.ι T.ι k)
    (he : ∀ r i j, e r i j ≠ 0 → T.wt i = T.wt j + 2 * r) (r : ℕ) (p p' : Fin 2 × T.ι)
    (h : stepE T e r p p' ≠ 0) :
    (stdModule q ⊗ T).wt p = (stdModule q ⊗ T).wt p' + 2 * r := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := p'
  change (stdModule q).wt a + T.wt i = (stdModule q).wt b + T.wt j + 2 * (r : ℤ)
  cases r with
  | zero =>
    rw [stepE, Matrix.kroneckerMap_apply] at h
    have hab : a = b := by
      by_contra hne
      exact h (by rw [Matrix.one_apply_ne hne, zero_mul])
    rw [hab, he 0 i j (right_ne_zero_of_mul h)]
    ring
  | succ r =>
    rw [stepE, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.kroneckerMap_apply] at h
    by_cases h1 : (1 : Matrix (Fin 2) (Fin 2) k) a b * e (r + 1) i j = 0
    · rw [h1, zero_add] at h
      have h2 := right_ne_zero_of_smul h
      rw [(stdModule q).E_wt a b (left_ne_zero_of_mul h2),
        he r i j (ne_zero_of_mul_K (right_ne_zero_of_mul h2))]
      push_cast
      ring
    · have hab : a = b := by
        by_contra hne
        exact h1 (by rw [Matrix.one_apply_ne hne, zero_mul])
      rw [hab, he (r + 1) i j (right_ne_zero_of_mul h1)]
      ring

/-- If `f r` lowers the weights of `T` by `2 r`, so does `stepF T f r` on `V ⊗ T`. -/
private theorem stepF_wt (T : WeightModuleB q) (f : ℕ → Matrix T.ι T.ι k)
    (hf : ∀ r i j, f r i j ≠ 0 → T.wt i = T.wt j - 2 * r) (r : ℕ) (p p' : Fin 2 × T.ι)
    (h : stepF T f r p p' ≠ 0) :
    (stdModule q ⊗ T).wt p = (stdModule q ⊗ T).wt p' - 2 * r := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, j⟩ := p'
  change (stdModule q).wt a + T.wt i = (stdModule q).wt b + T.wt j - 2 * (r : ℤ)
  cases r with
  | zero =>
    rw [stepF, Matrix.kroneckerMap_apply] at h
    have hab : a = b := by
      by_contra hne
      exact h (by rw [Matrix.one_apply_ne hne, zero_mul])
    rw [hab, hf 0 i j (right_ne_zero_of_mul h)]
    ring
  | succ r =>
    obtain ⟨d, hd⟩ := exists_stdKinv_pow_eq (q := q) (r + 1)
    obtain ⟨d', hd'⟩ := exists_stdKinv_pow_eq (q := q) r
    rw [stepF, hd, hd', Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.kroneckerMap_apply, Matrix.mul_diagonal] at h
    by_cases h1 : Matrix.diagonal d a b * f (r + 1) i j = 0
    · rw [h1, zero_add] at h
      have h2 := right_ne_zero_of_smul h
      rw [(stdModule q).F_wt a b (left_ne_zero_of_mul (left_ne_zero_of_mul h2)),
        hf r i j (right_ne_zero_of_mul h2)]
      push_cast
      ring
    · have hab : a = b := by
        by_contra hne
        exact h1 (by rw [Matrix.diagonal_apply_ne _ hne, zero_mul])
      rw [hab, hf (r + 1) i j (right_ne_zero_of_mul h1)]
      ring

/-- If the divided powers of `X` are genuine, so are those of `V ⊗ X`. -/
theorem IsGenuine.std_tensor {X : LusztigModule q} (hX : IsGenuine X) :
    IsGenuine (std q ⊗ X) := by
  refine ⟨fun r => ?_, fun r => ?_, fun r p p' h => ?_, fun r p p' h => ?_⟩
  · change QuantumGroup.qFactorial q r • tensorDivE (std q) X r = (stdModule q ⊗ X.obj).E ^ r
    rw [tensorDivE_std]
    exact qFactorial_smul_stepE X.obj X.divE hX.1 r
  · change QuantumGroup.qFactorial q r • tensorDivF (std q) X r = (stdModule q ⊗ X.obj).F ^ r
    rw [tensorDivF_std]
    exact qFactorial_smul_stepF X.obj X.divF hX.2.1 r
  · exact stepE_wt X.obj X.divE hX.2.2.1 r p p'
      fun h0 => h ((congrFun (congrFun (tensorDivE_std X r) p) p').trans h0)
  · exact stepF_wt X.obj X.divF hX.2.2.2 r p p'
      fun h0 => h ((congrFun (congrFun (tensorDivF_std X r) p) p').trans h0)

/-- For a retract of a finite direct sum, the matrices of the projections times those of the
inclusions add up to the identity matrix. -/
theorem sum_mul_eq_one_of_retract {X : LusztigModule q} {J : Type} [Fintype J]
    (B : J → LusztigModule q) (i : ∀ j, X ⟶ B j) (p : ∀ j, B j ⟶ X)
    (h : ∑ j, i j ≫ p j = 𝟙 X) : ∑ j, (p j).1.1 * (i j).1.1 = 1 :=
  (sum_val_val Finset.univ fun j => i j ≫ p j).symm.trans (congrArg (fun f : X ⟶ X => f.1.1) h)

/-- The divided power `E^(r)` of a retract of a finite direct sum is the sum of the divided
powers of the summands, carried over by the inclusions and projections. -/
theorem divE_eq_sum_of_retract {X : LusztigModule q} {J : Type} [Fintype J]
    (B : J → LusztigModule q) (i : ∀ j, X ⟶ B j) (p : ∀ j, B j ⟶ X)
    (h : ∑ j, i j ≫ p j = 𝟙 X) (r : ℕ) :
    X.divE r = ∑ j, (p j).1.1 * (B j).divE r * (i j).1.1 := by
  have h1 := sum_mul_eq_one_of_retract B i p h
  calc X.divE r = (∑ j, (p j).1.1 * (i j).1.1) * X.divE r := by rw [h1, Matrix.one_mul]
    _ = ∑ j, (p j).1.1 * (B j).divE r * (i j).1.1 := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_assoc, hom_mul_divE, Matrix.mul_assoc]

/-- The divided power `F^(r)` of a retract of a finite direct sum is the sum of the divided
powers of the summands, carried over by the inclusions and projections. -/
theorem divF_eq_sum_of_retract {X : LusztigModule q} {J : Type} [Fintype J]
    (B : J → LusztigModule q) (i : ∀ j, X ⟶ B j) (p : ∀ j, B j ⟶ X)
    (h : ∑ j, i j ≫ p j = 𝟙 X) (r : ℕ) :
    X.divF r = ∑ j, (p j).1.1 * (B j).divF r * (i j).1.1 := by
  have h1 := sum_mul_eq_one_of_retract B i p h
  calc X.divF r = (∑ j, (p j).1.1 * (i j).1.1) * X.divF r := by rw [h1, Matrix.one_mul]
    _ = ∑ j, (p j).1.1 * (B j).divF r * (i j).1.1 := by
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_assoc, hom_mul_divF, Matrix.mul_assoc]

/-- Genuine divided powers pass to retracts of finite direct sums. -/
theorem IsGenuine.of_retract {X : LusztigModule q} {J : Type} [Fintype J]
    (B : J → LusztigModule q) (hB : ∀ j, IsGenuine (B j)) (i : ∀ j, X ⟶ B j)
    (p : ∀ j, B j ⟶ X) (h : ∑ j, i j ≫ p j = 𝟙 X) : IsGenuine X := by
  have h1 := sum_mul_eq_one_of_retract B i p h
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · rw [divE_eq_sum_of_retract B i p h, Finset.smul_sum]
    calc ∑ j, QuantumGroup.qFactorial q r • ((p j).1.1 * (B j).divE r * (i j).1.1)
        = ∑ j, (p j).1.1 * (i j).1.1 * X.obj.E ^ r := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, (hB j).1 r, Matrix.mul_assoc,
            ← hom_mul_E_pow, Matrix.mul_assoc]
      _ = X.obj.E ^ r := by rw [← Matrix.sum_mul, h1, Matrix.one_mul]
  · rw [divF_eq_sum_of_retract B i p h, Finset.smul_sum]
    calc ∑ j, QuantumGroup.qFactorial q r • ((p j).1.1 * (B j).divF r * (i j).1.1)
        = ∑ j, (p j).1.1 * (i j).1.1 * X.obj.F ^ r := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, (hB j).2.1 r, Matrix.mul_assoc,
            ← hom_mul_F_pow, Matrix.mul_assoc]
      _ = X.obj.F ^ r := by rw [← Matrix.sum_mul, h1, Matrix.one_mul]
  · have hw : WtShift X.obj.wt X.obj.wt (2 * r) (X.divE r) := by
      rw [divE_eq_sum_of_retract B i p h]
      refine WtShift.sum _ fun j _ => ?_
      have hj : WtShift (B j).obj.wt (B j).obj.wt (2 * r) ((B j).divE r) := (hB j).2.2.1 r
      exact (((wtShift_hom (p j).1).mul hj).mul (wtShift_hom (i j).1)).congr (by ring)
    exact hw
  · have hw : WtShift X.obj.wt X.obj.wt (-(2 * r)) (X.divF r) := by
      rw [divF_eq_sum_of_retract B i p h]
      refine WtShift.sum _ fun j _ => ?_
      have hj : WtShift (B j).obj.wt (B j).obj.wt (-(2 * r)) ((B j).divF r) := fun a b hab => by
        rw [(hB j).2.2.2 r a b hab]
        ring
      exact (((wtShift_hom (p j).1).mul hj).mul (wtShift_hom (i j).1)).congr (by ring)
    intro a b hab
    rw [hw a b hab]
    ring

/-- Between two weight modules with divided powers that are the powers divided by the quantum
factorials, the matrix of every morphism of weight modules commutes with the divided powers. -/
theorem IsSmall.hom_mem_homSubmodule {X Y : LusztigModule q} (hX : IsSmall X) (hY : IsSmall Y)
    (φ : X.obj ⟶ Y.obj) : φ ∈ homSubmodule X Y := fun r => by
  rw [(hX r).1, (hX r).2, (hY r).1, (hY r).2, QuantumGroup.dividedPowerB,
    QuantumGroup.dividedPowerB, QuantumGroup.dividedPowerB, QuantumGroup.dividedPowerB,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hom_mul_E_pow,
    hom_mul_F_pow]
  exact ⟨rfl, rfl⟩

/-- Between two weight modules with divided powers that are the powers divided by the
quantum factorials every morphism of weight modules commutes with the divided powers. -/
def homOfIsSmall {X Y : LusztigModule q} (hX : IsSmall X) (hY : IsSmall Y) (φ : X.obj ⟶ Y.obj) :
    X ⟶ Y :=
  ⟨φ, hX.hom_mem_homSubmodule hY φ⟩

/-- The divided powers of the tensor powers of the fundamental module are genuine. -/
theorem isGenuine_tensorPow_std (q : kˣ) (n : ℕ) :
    IsGenuine (BraidRep.tensorPow (std q) n) := by
  induction n with
  | zero => exact isGenuine_unit
  | succ n ih => exact ih.std_tensor

end LusztigModule

/-- The divided powers of a tilting module are genuine. -/
theorem IsTilting.isGenuine {q : kˣ} {X : LusztigModule q} (hX : IsTilting q X) :
    LusztigModule.IsGenuine X := by
  obtain ⟨J, _, a, i, p, h⟩ := hX
  exact LusztigModule.IsGenuine.of_retract _
    (fun j => LusztigModule.isGenuine_tensorPow_std q (a j)) i p h

/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the quantum factorial
`[r]!` vanishes for `r ≥ ℓ`. -/
theorem qFactorial_sq_eq_zero_of_le {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {r : ℕ} (hr : ℓ ≤ r) :
    QuantumGroup.qFactorial (s ^ 2) r = 0 := by
  induction r, hr using Nat.le_induction with
  | base =>
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    have h0 := (FundamentalQuotient.qInt_sq_eq_zero_iff_dvd hℓ hs (m + 1)).2 dvd_rfl
    push_cast at h0
    rw [QuantumGroup.qFactorial_succ, h0, mul_zero]
  | succ r _ ih => rw [QuantumGroup.qFactorial_succ, ih, zero_mul]

/-- When `q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, genuine divided
powers on a module with all weights of absolute value less than `ℓ` are the powers divided by
the quantum factorials. -/
theorem LusztigModule.IsGenuine.isSmall {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) {X : LusztigModule (s ^ 2)}
    (hX : LusztigModule.IsGenuine X) (hwt : ∀ i, |X.obj.wt i| < ℓ) : LusztigModule.IsSmall X := by
  intro r
  rw [QuantumGroup.dividedPowerB, QuantumGroup.dividedPowerB]
  rcases Nat.lt_or_ge r ℓ with hr | hr
  · have h0 := FundamentalQuotient.qFactorial_ne_zero_of_lt hℓ hs r hr
    rw [Ring.inverse_eq_inv', ← hX.1 r, ← hX.2.1 r, smul_smul, smul_smul, inv_mul_cancel₀ h0,
      one_smul, one_smul]
    exact ⟨rfl, rfl⟩
  · rw [qFactorial_sq_eq_zero_of_le hℓ hs hr, Ring.inverse_zero, zero_smul, zero_smul]
    constructor
    · ext i j
      by_contra h
      have h1 := hX.2.2.1 r i j h
      have hi := abs_lt.1 (hwt i)
      have hj := abs_lt.1 (hwt j)
      omega
    · ext i j
      by_contra h
      have h1 := hX.2.2.2 r i j h
      have hi := abs_lt.1 (hwt i)
      have hj := abs_lt.1 (hwt j)
      omega

end QuantumSl2
