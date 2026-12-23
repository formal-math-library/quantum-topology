import Canon.Analysis.CStarAlgebra.UniversalUnitary
import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Canon.Lemmas.QuantumGroup.Corep.FiniteAbelianGroups
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Matrices of functions on finite abelian groups

A unitary matrix of functions on a finite abelian group with the comultiplication law is a unitary
representation of the group.  A unitary representation of the cyclic group of order four, that is
a unitary `g` with `g ^ 4 = 1`, corresponds to the representation of Klein's four-group by the
commuting involutions `g²` and `((1 - i) g + (1 + i) g³) / 2`, with the same intertwiners.  The
file does not depend on corepresentations.

## Main definitions

* `CompactMatrixQuantumGroup.AbelianGroup.pointValue`: the value of a matrix of functions.
* `CompactMatrixQuantumGroup.AbelianGroup.kleinValues`: the representation of Klein's group.
-/

noncomputable section

open Matrix CStarMinTensor
open scoped TensorProduct

namespace CompactMatrixQuantumGroup.AbelianGroup

variable {H : Type} [Fintype H] [DecidableEq H] [AddCommGroup H] {d : ℕ}

/-- Evaluation at a pair of points on the algebraic tensor square. -/
def evalPair (g h : H) : (H → ℂ) ⊗[ℂ] (H → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ
    TensorProduct.map (LinearMap.proj (φ := fun _ : H => ℂ) g)
      (LinearMap.proj (φ := fun _ : H => ℂ) h)

omit [Fintype H] [DecidableEq H] [AddCommGroup H] in
theorem evalPair_tmul (g h : H) (u v : H → ℂ) : evalPair g h (u ⊗ₜ v) = u g * v h := by
  simp [evalPair]

/-- The value of a matrix of functions at a point. -/
def pointValue (v : Matrix (Fin d) (Fin d) (H → ℂ)) (g : H) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => v i j g

variable {v : Matrix (Fin d) (Fin d) (H → ℂ)}

omit [DecidableEq H] [AddCommGroup H] in
theorem pointValue_mem_unitary (hu : v ∈ unitary (Matrix (Fin d) (Fin d) (H → ℂ))) (g : H) :
    pointValue v g ∈ unitary (Matrix (Fin d) (Fin d) ℂ) :=
  Matrix.map_mem_unitary (Pi.evalStarAlgHom ℂ (fun _ : H => ℂ) g) hu

theorem pointValue_add (hc : ∀ i j, groupComul (v i j) = ∑ k, tmul (v i k) (v k j)) (g h : H) :
    pointValue v (g + h) = pointValue v g * pointValue v h := by
  ext i j
  have e : ofAlgTensor (H → ℂ) (H → ℂ) (∑ a, ∑ b, v i j (a + b) • (delta a ⊗ₜ delta b)) =
      ofAlgTensor (H → ℂ) (H → ℂ) (∑ k, v i k ⊗ₜ v k j) :=
    (hc i j).trans (map_sum _ _ _).symm
  have e' := congrArg (evalPair g h) (ofAlgTensor_injective e)
  refine Eq.trans ?_ (e'.trans ?_)
  · simp [pointValue, evalPair_tmul, delta_apply]
  · simp [pointValue, evalPair_tmul, Matrix.mul_apply]

theorem pointValue_zero (hu : v ∈ unitary (Matrix (Fin d) (Fin d) (H → ℂ)))
    (hc : ∀ i j, groupComul (v i j) = ∑ k, tmul (v i k) (v k j)) : pointValue v 0 = 1 := by
  have h : pointValue v 0 = pointValue v 0 * pointValue v 0 := by
    rw [← pointValue_add hc, add_zero]
  have h₁ := (Unitary.mem_iff.1 (pointValue_mem_unitary hu 0)).1
  calc pointValue v 0 = star (pointValue v 0) * pointValue v 0 * pointValue v 0 := by
        rw [h₁, one_mul]
    _ = 1 := by rw [mul_assoc, ← h, h₁]

/-- The matrix of functions of a family of matrices. -/
def functionMatrix (ρ : H → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) (H → ℂ) :=
  Matrix.of fun i j g => ρ g i j

omit [Fintype H] [DecidableEq H] [AddCommGroup H] in
theorem functionMatrix_mem_unitary {ρ : H → Matrix (Fin d) (Fin d) ℂ}
    (hu : ∀ g, ρ g ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) :
    functionMatrix ρ ∈ unitary (Matrix (Fin d) (Fin d) (H → ℂ)) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j g
  · refine Eq.trans ?_ ((congrFun (congrFun (Unitary.mem_iff.1 (hu g)).1 i) j).trans ?_)
    · simp [functionMatrix, Matrix.mul_apply, Finset.sum_apply]
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · refine Eq.trans ?_ ((congrFun (congrFun (Unitary.mem_iff.1 (hu g)).2 i) j).trans ?_)
    · simp [functionMatrix, Matrix.mul_apply, Finset.sum_apply]
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem groupComul_functionMatrix {ρ : H → Matrix (Fin d) (Fin d) ℂ}
    (hm : ∀ g h, ρ (g + h) = ρ g * ρ h) (i j : Fin d) :
    groupComul (functionMatrix ρ i j) =
      ∑ k, tmul (functionMatrix ρ i k) (functionMatrix ρ k j) := by
  simp only [tmul, ← map_sum, groupComul_apply, comulFun]
  refine congrArg _ (Eq.symm ?_)
  have hk : ∀ k, functionMatrix ρ i k ⊗ₜ[ℂ] functionMatrix ρ k j =
      ∑ g, ∑ h, (ρ g i k * ρ h k j) • (delta g ⊗ₜ[ℂ] delta h) := fun k => by
    conv_lhs => rw [← sum_smul_delta (functionMatrix ρ i k),
      ← sum_smul_delta (functionMatrix ρ k j)]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun h _ => TensorProduct.smul_tmul_smul _ _ _ _
  simp only [hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_smul]
  refine congrArg (· • _) ?_
  simp [functionMatrix, hm, Matrix.mul_apply]

/-- The second involution `((1 - i) g + (1 + i) g³) / 2` of a matrix of order four. -/
def secondInvolution (g : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 - Complex.I) / 2) • g + ((1 + Complex.I) / 2) • g ^ 3

/-- The matrix of order four with the square `a` and the second involution `b`. -/
def quarterTurn (a b : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  b * (((1 + Complex.I) / 2) • 1 + ((1 - Complex.I) / 2) • a)

variable {g a b : Matrix (Fin d) (Fin d) ℂ}

theorem star_eq_pow_three (hu : g ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (h4 : g ^ 4 = 1) :
    star g = g ^ 3 := by
  calc star g = star g * g ^ 4 := by rw [h4, mul_one]
    _ = g ^ 3 := by rw [pow_succ' g 3, ← mul_assoc, (Unitary.mem_iff.1 hu).1, one_mul]

theorem secondInvolution_sq (h4 : g ^ 4 = 1) : secondInvolution g * secondInvolution g = 1 := by
  have e₁ : g * g ^ 3 = 1 := by rw [← pow_succ', h4]
  have e₂ : g ^ 3 * g = 1 := by rw [← pow_succ, h4]
  have e₃ : g ^ 3 * g ^ 3 = g * g := by
    rw [← pow_add, show (3 + 3 : ℕ) = 4 + 2 from rfl, pow_add, h4, one_mul, pow_two]
  simp only [secondInvolution, add_mul, mul_add, smul_mul_smul_comm, e₁, e₂, e₃]
  match_scalars <;> field_simp <;> ring_nf <;> norm_num [Complex.I_sq]

theorem star_secondInvolution (hu : g ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (h4 : g ^ 4 = 1) :
    star (secondInvolution g) = secondInvolution g := by
  have hs := star_eq_pow_three hu h4
  have hs3 : star (g ^ 3) = g := by rw [← hs, star_star]
  simp only [secondInvolution, star_add, star_smul, hs, hs3]
  simp [sub_eq_add_neg, add_comm]

theorem commute_secondInvolution (g : Matrix (Fin d) (Fin d) ℂ) :
    Commute (g ^ 2) (secondInvolution g) :=
  (((Commute.refl g).pow_left 2).smul_right _).add_right ((Commute.pow_pow_self g 2 3).smul_right _)

theorem quarterTurn_sq (hb : b * b = 1) (ha : a * a = 1) (hab : Commute a b) :
    quarterTurn a b * quarterTurn a b = a := by
  have hc : Commute (((1 + Complex.I) / 2) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      ((1 - Complex.I) / 2) • a) b :=
    ((Commute.one_left b).smul_left _).add_left (hab.smul_left _)
  rw [quarterTurn, mul_assoc, ← mul_assoc _ b, hc.eq, mul_assoc b, ← mul_assoc b b, hb, one_mul]
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, ha]
  match_scalars <;> field_simp <;> ring_nf <;> norm_num [Complex.I_sq]

theorem quarterTurn_pow_four (hb : b * b = 1) (ha : a * a = 1) (hab : Commute a b) :
    quarterTurn a b ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two, quarterTurn_sq hb ha hab, ha]

theorem quarterTurn_mem_unitary (hau : star a = a) (hbu : star b = b) (hb : b * b = 1)
    (ha : a * a = 1) :
    quarterTurn a b ∈ unitary (Matrix (Fin d) (Fin d) ℂ) := by
  have hb' : b ∈ unitary (Matrix (Fin d) (Fin d) ℂ) :=
    Unitary.mem_iff.2 ⟨by rw [hbu, hb], by rw [hbu, hb]⟩
  refine mul_mem hb' (Unitary.mem_iff.2 ⟨?_, ?_⟩) <;>
  · simp only [star_add, star_smul, star_one, hau, add_mul, mul_add, smul_mul_smul_comm, one_mul,
      mul_one, ha, Complex.star_def, map_div₀, map_add, map_sub, map_one, map_ofNat,
      Complex.conj_I]
    match_scalars <;> field_simp <;> ring_nf <;> norm_num [Complex.I_sq]

theorem secondInvolution_quarterTurn (hb : b * b = 1) (ha : a * a = 1) (hab : Commute a b) :
    secondInvolution (quarterTurn a b) = b := by
  have h3 : quarterTurn a b ^ 3 =
      b * (((1 + Complex.I) / 2) • a + ((1 - Complex.I) / 2) • 1) := by
    rw [pow_succ', pow_two, quarterTurn_sq hb ha hab, quarterTurn, mul_assoc, add_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul, ha]
  rw [secondInvolution, h3, quarterTurn, ← mul_smul_comm, ← mul_smul_comm, ← mul_add]
  refine (congrArg (b * ·) ?_).trans (mul_one b)
  simp only [smul_add, smul_smul]
  match_scalars <;> field_simp <;> ring_nf <;> norm_num [Complex.I_sq]

theorem quarterTurn_secondInvolution (h4 : g ^ 4 = 1) :
    quarterTurn (g ^ 2) (secondInvolution g) = g := by
  have e₁ : g * g ^ 2 = g ^ 3 := (pow_succ' g 2).symm
  have e₂ : g ^ 3 * g ^ 2 = g := by
    rw [← pow_add, show (3 + 2 : ℕ) = 4 + 1 from rfl, pow_add, h4, one_mul, pow_one]
  simp only [quarterTurn, secondInvolution, add_mul, mul_add, smul_mul_smul_comm, mul_one, e₁,
    e₂]
  match_scalars <;> field_simp <;> ring_nf <;> norm_num [Complex.I_sq]

/-- A matrix intertwines two matrices of order four exactly when it intertwines their squares and
second involutions. -/
theorem intertwines_iff {e : ℕ} {g : Matrix (Fin d) (Fin d) ℂ} {g' : Matrix (Fin e) (Fin e) ℂ}
    (h4 : g ^ 4 = 1) (h4' : g' ^ 4 = 1) (T : Matrix (Fin e) (Fin d) ℂ) :
    T * g = g' * T ↔
      T * g ^ 2 = g' ^ 2 * T ∧ T * secondInvolution g = secondInvolution g' * T := by
  constructor
  · intro h
    have hp : ∀ k : ℕ, T * g ^ k = g' ^ k * T := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
    refine ⟨hp 2, ?_⟩
    simp only [secondInvolution, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      h, hp 3]
  · rintro ⟨h2, hB⟩
    have key : ∀ X : Matrix (Fin d) (Fin d) ℂ, ∀ Y : Matrix (Fin e) (Fin e) ℂ, T * X = Y * T →
        T * (secondInvolution g * X) = (secondInvolution g' * Y) * T := fun X Y hXY => by
      rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc, hXY, ← Matrix.mul_assoc]
    rw [← quarterTurn_secondInvolution h4, ← quarterTurn_secondInvolution h4']
    refine key _ _ ?_
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, h2]

/-- The representation of Klein's four-group by `g²` and the second involution of `g`. -/
def kleinValues (g : Matrix (Fin d) (Fin d) ℂ) (x : ZMod 2 × ZMod 2) : Matrix (Fin d) (Fin d) ℂ :=
  (g ^ 2) ^ x.1.val * secondInvolution g ^ x.2.val

theorem kleinValues_add (h4 : g ^ 4 = 1) (x y : ZMod 2 × ZMod 2) :
    kleinValues g (x + y) = kleinValues g x * kleinValues g y := by
  have ha : (g ^ 2) ^ 2 = 1 := by rw [← pow_mul, h4]
  have hb : secondInvolution g ^ 2 = 1 := by rw [pow_two, secondInvolution_sq h4]
  simp only [kleinValues, Prod.fst_add, Prod.snd_add, ZMod.val_add, ← pow_eq_pow_mod _ ha,
    ← pow_eq_pow_mod _ hb]
  rw [pow_add (g ^ 2), pow_add (secondInvolution g)]
  exact Commute.mul_mul_mul_comm ((commute_secondInvolution g).pow_pow _ _) _ _

theorem kleinValues_mem_unitary (hu : g ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (h4 : g ^ 4 = 1)
    (x : ZMod 2 × ZMod 2) : kleinValues g x ∈ unitary (Matrix (Fin d) (Fin d) ℂ) := by
  have hs := star_secondInvolution hu h4
  have hq := secondInvolution_sq h4
  exact mul_mem (pow_mem (pow_mem hu 2) _)
    (pow_mem (Unitary.mem_iff.2 ⟨by rw [hs, hq], by rw [hs, hq]⟩) _)

theorem pow_intertwines {e : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} {Y : Matrix (Fin e) (Fin e) ℂ}
    {T : Matrix (Fin e) (Fin d) ℂ} (h : T * X = Y * T) (k : ℕ) : T * X ^ k = Y ^ k * T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

/-- A matrix intertwines two matrices of order four exactly when it intertwines their
representations of Klein's four-group. -/
theorem intertwines_kleinValues_iff {e : ℕ} {g' : Matrix (Fin e) (Fin e) ℂ} (h4 : g ^ 4 = 1)
    (h4' : g' ^ 4 = 1) (T : Matrix (Fin e) (Fin d) ℂ) :
    (∀ x, T * kleinValues g x = kleinValues g' x * T) ↔ T * g = g' * T := by
  refine ⟨fun h => (intertwines_iff h4 h4' T).2 ⟨?_, ?_⟩, fun h x => ?_⟩
  · simpa [kleinValues, ZMod.val_one] using h (1, 0)
  · simpa [kleinValues, ZMod.val_one] using h (0, 1)
  · obtain ⟨ha, hb⟩ := (intertwines_iff h4 h4' T).1 h
    rw [kleinValues, kleinValues, ← Matrix.mul_assoc, pow_intertwines ha, Matrix.mul_assoc,
      pow_intertwines hb, ← Matrix.mul_assoc]

/-- A representation of the cyclic group is given by the value at `1`. -/
theorem pow_val_eq {ρ : ZMod 4 → Matrix (Fin d) (Fin d) ℂ} (h0 : ρ 0 = 1)
    (hm : ∀ x y, ρ (x + y) = ρ x * ρ y) (x : ZMod 4) : ρ 1 ^ x.val = ρ x := by
  have h : ∀ k : ℕ, ρ 1 ^ k = ρ (k : ZMod 4) := by
    intro k
    induction k with
    | zero => rw [pow_zero, Nat.cast_zero, h0]
    | succ k ih => rw [pow_succ, ih, ← hm, Nat.cast_succ]
  rw [h, ZMod.natCast_zmod_val]

theorem pow_four_eq_one {ρ : ZMod 4 → Matrix (Fin d) (Fin d) ℂ} (h0 : ρ 0 = 1)
    (hm : ∀ x y, ρ (x + y) = ρ x * ρ y) : ρ 1 ^ 4 = 1 := by
  calc ρ 1 ^ 4 = ρ 1 ^ (3 : ZMod 4).val * ρ 1 := pow_succ (ρ 1) 3
    _ = ρ (3 + 1) := by rw [pow_val_eq h0 hm, hm]
    _ = 1 := h0

/-- A matrix intertwines two representations of the cyclic group when it intertwines their values
at `1`. -/
theorem intertwines_cyclic_iff {e : ℕ} {ρ : ZMod 4 → Matrix (Fin d) (Fin d) ℂ}
    {σ : ZMod 4 → Matrix (Fin e) (Fin e) ℂ} (h0 : ρ 0 = 1)
    (hm : ∀ x y, ρ (x + y) = ρ x * ρ y) (h0' : σ 0 = 1) (hm' : ∀ x y, σ (x + y) = σ x * σ y)
    (T : Matrix (Fin e) (Fin d) ℂ) : (∀ x, T * ρ x = σ x * T) ↔ T * ρ 1 = σ 1 * T := by
  refine ⟨fun h => h 1, fun h x => ?_⟩
  rw [← pow_val_eq h0 hm, ← pow_val_eq h0' hm', pow_intertwines h]

/-- Every unitary representation of Klein's four-group comes from a unitary of order four. -/
theorem exists_kleinValues_eq {ρ : ZMod 2 × ZMod 2 → Matrix (Fin d) (Fin d) ℂ}
    (hu : ∀ x, ρ x ∈ unitary (Matrix (Fin d) (Fin d) ℂ)) (h0 : ρ 0 = 1)
    (hm : ∀ x y, ρ (x + y) = ρ x * ρ y) :
    ∃ t ∈ unitary (Matrix (Fin d) (Fin d) ℂ), t ^ 4 = 1 ∧ ∀ x, kleinValues t x = ρ x := by
  have hsq : ∀ x, ρ x * ρ x = 1 := fun x => by
    rw [← hm, show x + x = 0 from by revert x; decide, h0]
  have hstar : ∀ x, star (ρ x) = ρ x := fun x => by
    calc star (ρ x) = star (ρ x) * (ρ x * ρ x) := by rw [hsq, mul_one]
      _ = ρ x := by rw [← mul_assoc, (Unitary.mem_iff.1 (hu x)).1, one_mul]
  have hab : Commute (ρ (1, 0)) (ρ (0, 1)) := by
    change ρ (1, 0) * ρ (0, 1) = ρ (0, 1) * ρ (1, 0)
    rw [← hm, ← hm, add_comm]
  refine ⟨quarterTurn (ρ (1, 0)) (ρ (0, 1)),
    quarterTurn_mem_unitary (hstar _) (hstar _) (hsq _) (hsq _),
    quarterTurn_pow_four (hsq _) (hsq _) hab, fun x => ?_⟩
  rw [kleinValues, pow_two, quarterTurn_sq (hsq _) (hsq _) hab,
    secondInvolution_quarterTurn (hsq _) (hsq _) hab]
  obtain ⟨x₁, x₂⟩ := x
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain rfl | rfl := h2 x₁ <;> obtain rfl | rfl := h2 x₂ <;>
    simp only [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul, mul_one]
  · exact h0.symm
  · exact (hm _ _).symm

end CompactMatrixQuantumGroup.AbelianGroup
