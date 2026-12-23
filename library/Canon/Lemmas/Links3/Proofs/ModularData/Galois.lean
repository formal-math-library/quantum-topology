import Canon.Lemmas.Links3.Proofs.ModularData.InvertibleLabels
import Canon.Lemmas.PerronFrobenius.Basic
import Canon.Published3.ModularData.Galois

/-!
# Modular data with Galois symmetry

The classification of the modular categories of small rank uses conditions on the numerical data
of such a category. They say that these are the data of a modular symbol with Galois symmetry. The
permutations of the labels and the signs are the same.

## Main results

* `Published3.Links.GaloisSymmetry.isPremodularData`: the data of a modular symbol are pre-modular
  data.
* `Published3.Links.GaloisSymmetry.isCongruenceData_iff`: the conditions agree.
* `Published3.Links.GaloisSymmetry.perm_eq_galoisPermutation`,
  `Published3.Links.GaloisSymmetry.sign_eq_galoisSign`: permutations and signs agree.
-/

open Finset Matrix
open ModularData (IsCongruenceData IsPremodularData)
open Published3.ModularData

noncomputable section

namespace Published3.Links.GaloisSymmetry

section Dimension

variable {I F : Type*} [Fintype I] [Field F] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I F} {d θ : I → F}

/-- The fusion rule of pre-modular data has a Frobenius–Perron dimension. -/
theorem exists_dimension (h : IsPremodularData N dual one S d θ) : ∃ f : I → ℝ, (∀ x, 1 ≤ f x) ∧
    ∀ x y, f x * f y = ∑ z, (N x y z : ℝ) * f z := by
  have : Nonempty I := ⟨one⟩
  let A (x : I) : Matrix I I ℝ := of fun y z => (N x y z : ℝ)
  have hone (x : I) : N one x x = 1 := by rw [← h.hN1 x, h.hfrob x, h.hdual]
  have hpos (y z : I) : 0 < (∑ x, A x) y z := by
    have h1 := h.hassoc z (dual y) y z
    have h2 : 0 < ∑ w, N z (dual y) w * N w y z := by
      rw [h1]
      refine lt_of_lt_of_le Nat.one_pos (le_trans ?_ (single_le_sum_of_canonicallyOrdered
        (f := fun w => N (dual y) y w * N z w z) (mem_univ one)))
      rw [h.hcomm, h.hN1, h.hcomm, hone]
    obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero h2.ne'
    rw [Matrix.sum_apply]
    refine sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨w, mem_univ w, ?_⟩
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (right_ne_zero_of_mul hw))
  have hmul (x y : I) : A x * A y = ∑ w, (N x y w : ℝ) • A w := by
    ext z u
    rw [mul_apply, Matrix.sum_apply]
    have h1 := congrArg (Nat.cast (R := ℝ)) (h.hassoc y x z u)
    simp only [Nat.cast_sum, Nat.cast_mul, h.hcomm y x] at h1
    exact h1.symm
  have hcomm (x : I) : (∑ y, A y) * A x = A x * ∑ y, A y := by
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun y _ => by rw [hmul, hmul]; simp only [h.hcomm y x]
  obtain ⟨v, -, hv, hBv, -⟩ := PerronFrobenius.exists_pos_eigenvector hpos
  choose f hf using fun x => PerronFrobenius.eigenvector_unique hpos hv hBv (w := A x *ᵥ v) (by
    rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hBv, mulVec_smul])
  have hff (x y : I) : f x * f y = ∑ z, (N x y z : ℝ) * f z := by
    refine mul_right_cancel₀ (hv one).ne' ?_
    have h1 := congrFun (congrArg (· *ᵥ v) (hmul x y)) one
    simp only [← mulVec_mulVec, hf, mulVec_smul, sum_mulVec, smul_mulVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h1
    rw [sum_mul, mul_assoc, mul_left_comm, h1]
    exact sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
  have hf0 (x : I) : 0 ≤ f x := by
    refine nonneg_of_mul_nonneg_left (b := v one) ?_ (hv one)
    rw [← smul_eq_mul, ← Pi.smul_apply, ← hf]
    exact sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (hv y).le
  have hf1 : 1 ≤ f one := by
    refine le_of_mul_le_mul_right (a := v one) ?_ (hv one)
    rw [← smul_eq_mul (f one), ← Pi.smul_apply, ← hf]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun y => A one one y * v y)
      (fun y _ => mul_nonneg (Nat.cast_nonneg _) (hv y).le) (mem_univ one))
    exact congrArg (· * v one) ((congrArg Nat.cast (hone one)).trans Nat.cast_one).symm
  have hfd (x : I) : 1 ≤ f x * f (dual x) := by
    refine hf1.trans ?_
    rw [hff]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun z => (N x (dual x) z : ℝ) * f z)
      (fun z _ => mul_nonneg (Nat.cast_nonneg _) (hf0 z)) (mem_univ one))
    rw [h.hN1, Nat.cast_one, one_mul]
  have hfp (x : I) : 0 < f x :=
    (hf0 x).lt_of_ne fun h0 => not_lt_of_ge (hfd x) (by rw [← h0, zero_mul]; exact one_pos)
  have hdual (x y z : I) : N (dual x) (dual y) (dual z) = N x y z := by
    rw [h.hfrob, h.hdual, h.hcomm, h.hfrob, h.hdual, h.hcomm, h.hfrob, h.hdual, h.hcomm]
  have hBf (g : I → ℝ) (hg : ∀ x y, g x * g y = ∑ z, (N x y z : ℝ) * g z) :
      (∑ x, A x) *ᵥ g = (∑ x, g x) • g := by
    rw [sum_mulVec]
    refine funext fun y => ?_
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    exact sum_congr rfl fun x _ => (hg x y).symm
  obtain ⟨c, hc⟩ := PerronFrobenius.eigenvector_unique hpos hfp (hBf f hff)
    (w := fun x => f (dual x)) (by
      rw [hBf _ fun x y => by
        rw [hff, ← Equiv.sum_comp h.hdual.toPerm]
        exact sum_congr rfl fun z _ => by rw [Function.Involutive.coe_toPerm, hdual]]
      exact congrArg (· • _) (Equiv.sum_comp h.hdual.toPerm f))
  have hc1 : c = 1 := by
    have h1 : ∑ x, f (dual x) = ∑ x, f x := Equiv.sum_comp h.hdual.toPerm f
    have h2 : ∑ x, f (dual x) = c * ∑ x, f x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => congrFun hc x
    exact mul_right_cancel₀ (sum_pos (fun x _ => hfp x) univ_nonempty).ne'
      ((h2.symm.trans h1).trans (one_mul _).symm)
  refine ⟨f, fun x => ?_, hff⟩
  have h1 := hfd x
  rw [show f (dual x) = c * f x from congrFun hc x, hc1, one_mul] at h1
  exact (one_le_sq_iff₀ (hf0 x)).1 (by rwa [pow_two])

end Dimension

variable {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L} (M : ModularSymbol Λ)

/-- The quantum dimensions are real. -/
theorem star_quantumDim (i : L) : star (M.quantumDim i) = M.quantumDim i := by
  rw [ModularFusionRule.quantumDim, ← M.sTilde_dual, Λ.dual_unit]

/-- The quantum dimensions are the first row of the `S`-matrix. -/
theorem quantumDim_eq (i : L) : M.quantumDim i = M.sTilde Λ.unit i :=
  M.isSymm.apply Λ.unit i

/-- Conjugation moves the first label of the `S`-matrix to its dual. -/
theorem sTilde_dual_left (i j : L) : M.sTilde (Λ.dual i) j = star (M.sTilde i j) := by
  rw [← M.isSymm.apply, M.sTilde_dual, M.isSymm.apply]

/-- The entries of the square of the `S`-matrix. -/
theorem sum_S_mul_S (i j : L) : ∑ a, M.S i a * M.S a j = if i = Λ.dual j then 1 else 0 := by
  rw [← mul_apply, ← pow_two, M.S_sq]
  rfl

/-- The formula of Verlinde, for three labels on an equal footing. -/
theorem N_dual_eq_sum (i j l : L) : (M.N i j (Λ.dual l) : ℂ) =
    ∑ a, M.S Λ.unit a ^ 2 * (fusionCharacter M.toModularFusionRule a i *
      fusionCharacter M.toModularFusionRule a j * fusionCharacter M.toModularFusionRule a l) := by
  have hs (i a : L) : M.S i a = M.S Λ.unit a * fusionCharacter M.toModularFusionRule a i := by
    rw [S_eq_mul_sTilde M i a, S_eq_mul_sTilde M Λ.unit a, sTilde_eq_mul_fusionCharacter _ i a,
      mul_assoc]
  have h1 (a : L) : ∑ k, (M.N i j k : ℂ) * M.S k a =
      M.S Λ.unit a * (fusionCharacter M.toModularFusionRule a i *
        fusionCharacter M.toModularFusionRule a j) := by
    rw [← sum_N_mul_fusionCharacter, mul_sum]
    exact sum_congr rfl fun k _ => by rw [hs k a]; ring
  have h2 : ∑ a, (∑ k, (M.N i j k : ℂ) * M.S k a) * M.S a l = M.N i j (Λ.dual l) := by
    simp only [sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, sum_S_mul_S, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [← h2]
  refine sum_congr rfl fun a _ => ?_
  have h3 : M.S a l = M.S l a := by
    rw [S_eq_mul_sTilde, S_eq_mul_sTilde M l, M.isSymm.apply]
  rw [h1, h3, hs l a]
  ring

/-- The `S`-matrix is symmetric. -/
theorem S_comm (i j : L) : M.S i j = M.S j i := by
  rw [S_eq_mul_sTilde, S_eq_mul_sTilde M j, M.isSymm.apply]

/-- The `S`-matrix is invertible. -/
theorem isUnit_S : IsUnit M.S := by
  refine IsUnit.of_mul_eq_one (M.S.submatrix id Λ.dual) (Matrix.ext fun i j => ?_)
  rw [mul_apply, one_apply]
  refine (sum_S_mul_S M i (Λ.dual j)).trans ?_
  rw [Λ.dual_involutive]

/-- The twists are not zero. -/
theorem twist_ne_zero (i : L) : M.twist i ≠ 0 := fun h => by
  have h1 := M.norm_T i
  rw [show M.T i i = 0 from h, norm_zero] at h1
  exact zero_ne_one h1

/-- The `T`-matrix is the diagonal matrix of the twists. -/
theorem T_eq_diagonal : M.T = diagonal M.twist :=
  M.isDiag_T.diagonal_diag.symm

/-- The normalised Gauss sum. -/
def gauss : ℂ := M.S Λ.unit Λ.unit * ∑ i, M.quantumDim i ^ 2 * M.twist i

/-- The relation of the modular group, entry by entry. -/
theorem sum_S_mul_twist_mul_S (i j : L) :
    M.twist i * M.twist j * ∑ a, M.S i a * M.twist a * M.S a j = gauss M * M.S i j := by
  have h1 : (∑ i, M.T i i * M.sTilde i Λ.unit ^ 2) * M.S Λ.unit Λ.unit = gauss M := by
    rw [gauss, mul_comm]
    exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)
  have h2 := M.modular_rel
  rw [h1] at h2
  have h3 : M.T * (M.S * M.T * M.S) * M.T = gauss M • M.S := by
    refine (isUnit_S M).mul_left_cancel ?_
    rw [Matrix.mul_smul, ← pow_two, ← h2, pow_succ, pow_two]
    simp only [Matrix.mul_assoc]
  have h4 := congrFun (congrFun h3 i) j
  rw [T_eq_diagonal, mul_diagonal, diagonal_mul, mul_apply, Matrix.smul_apply, smul_eq_mul] at h4
  rw [← h4, mul_right_comm]
  refine congrArg (_ * · * _) (sum_congr rfl fun a _ => ?_)
  rw [mul_diagonal]

/-- The normalised Gauss sum is not zero. -/
theorem gauss_ne_zero : gauss M ≠ 0 := fun h => by
  have h1 : M.S * M.T * M.S = 0 := Matrix.ext fun i j => by
    have h2 := sum_S_mul_twist_mul_S M i j
    rw [h, zero_mul] at h2
    rw [Matrix.zero_apply, ← (mul_eq_zero.1 h2).resolve_left
      (mul_ne_zero (twist_ne_zero M i) (twist_ne_zero M j)), T_eq_diagonal, mul_apply]
    exact sum_congr rfl fun a _ => by rw [mul_diagonal]
  rw [(isUnit_S M).mul_left_eq_zero, (isUnit_S M).mul_right_eq_zero] at h1
  exact twist_ne_zero M Λ.unit (congrFun (congrFun h1 Λ.unit) Λ.unit)

/-- The rows of the `S`-matrix are the characters of the labels, up to the first entry. -/
theorem S_eq_mul (i a : L) :
    M.S i a = M.S Λ.unit a * fusionCharacter M.toModularFusionRule a i := by
  rw [S_comm, S_eq_mul_fusionCharacter]

/-- The character of the dual label is the conjugate. -/
theorem fusionCharacter_dual_left (a i : L) : fusionCharacter M.toModularFusionRule (Λ.dual a) i =
    fusionCharacter M.toModularFusionRule a (Λ.dual i) := by
  rw [fusionCharacter_dual, fusionCharacter, fusionCharacter, star_div₀, M.sTilde_dual,
    M.sTilde_dual]

/-- The square of the first entry of the `S`-matrix. -/
theorem sq_S_unit_unit_mul_sum : M.S Λ.unit Λ.unit ^ 2 * ∑ i, M.quantumDim i ^ 2 = 1 := by
  rw [mul_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_)
    ((sum_S_mul_S M Λ.unit Λ.unit).trans (if_pos Λ.dual_unit.symm))
  rw [S_comm M Λ.unit i, S_eq_mul_sTilde M i, ModularFusionRule.quantumDim]
  ring

/-- The `S`-matrix of a modular symbol may be replaced by its negative. -/
theorem exists_neg : ∃ M' : ModularSymbol Λ, M'.toModularFusionRule = M.toModularFusionRule ∧
    M'.T = M.T ∧ M'.S = -M.S :=
  ⟨{ M with
    S := -M.S
    sTilde_eq := by rw [M.sTilde_eq, Matrix.neg_apply, inv_neg, smul_neg, neg_smul, neg_neg]
    modular_rel := by
      rw [Matrix.neg_mul, Odd.neg_pow (by decide), M.modular_rel, neg_sq, Matrix.neg_apply,
        mul_neg, neg_smul]
    S_sq := by rw [neg_sq, M.S_sq] }, rfl, rfl, rfl⟩

variable {M} {N : L → L → L → ℕ} (hN : ∀ i j k, M.N i j k = N i j k)

include hN

/-- The data of a modular symbol, with the inverse twists, are pre-modular data. -/
theorem isPremodularData : IsPremodularData N Λ.dual Λ.unit M.sTilde M.quantumDim
    (fun i => (M.twist i)⁻¹) where
  hdual := Λ.dual_involutive
  hN1 y := by
    have h1 := N_dual_eq_sum M y (Λ.dual y) Λ.unit
    rw [Λ.dual_unit, hN, Rat.cast_natCast] at h1
    refine Nat.cast_injective (R := ℂ) (h1.trans ?_)
    refine Eq.trans (sum_congr rfl fun a _ => ?_) ((sum_S_mul_S M y (Λ.dual y)).trans
      ((if_pos (Λ.dual_involutive y).symm).trans Nat.cast_one.symm))
    rw [S_eq_mul M y a, S_comm M a, S_eq_mul M (Λ.dual y) a, fusionCharacter_unit]
    ring
  hfrob x y z := by
    have h1 := N_dual_eq_sum M x y (Λ.dual z)
    have h2 := N_dual_eq_sum M z (Λ.dual y) (Λ.dual x)
    rw [Λ.dual_involutive, hN, Rat.cast_natCast] at h1 h2
    refine Nat.cast_injective (R := ℂ) (h1.trans (Eq.trans ?_ h2.symm))
    refine Fintype.sum_equiv Λ.dual_involutive.toPerm _ _ fun a => ?_
    rw [Function.Involutive.coe_toPerm]
    simp only [fusionCharacter_dual_left, Λ.dual_involutive _]
    have h3 : M.S Λ.unit (Λ.dual a) = M.S Λ.unit a := by
      rw [S_eq_mul_sTilde, S_eq_mul_sTilde M Λ.unit a, ← M.isSymm.apply, sTilde_dual_left,
        ← M.isSymm.apply Λ.unit a]
      exact congrArg _ (star_quantumDim M a)
    rw [h3]
    ring
  hcomm x y z := by
    have h1 := N_dual_eq_sum M x y (Λ.dual z)
    have h2 := N_dual_eq_sum M y x (Λ.dual z)
    rw [Λ.dual_involutive, hN, Rat.cast_natCast] at h1 h2
    refine Nat.cast_injective (R := ℂ) (h1.trans (Eq.trans ?_ h2.symm))
    exact sum_congr rfl fun a _ => by ring
  hassoc x y z u := by
    have h1 : (fun u => ∑ w, (M.N x y w : ℂ) * M.N w z u - ∑ w, (M.N y z w : ℂ) * M.N x w u) =
        0 := by
      refine eq_zero_of_vecMul_sTilde M.toModularFusionRule (funext fun a => ?_)
      simp only [vecMul, dotProduct, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
      rw [sum_comm, sum_comm (f := fun u w => (M.N y z w : ℂ) * _)]
      simp only [← mul_sum, sum_N_mul_sTilde, mul_left_comm _ (M.sTilde z a)]
      rw [sum_N_mul_fusionCharacter, Pi.zero_apply, sub_eq_zero]
      simp only [← mul_assoc]
      rw [← sum_mul, sum_N_mul_sTilde]
      ring
    have h2 := sub_eq_zero.1 (congrFun h1 u)
    simp only [hN, Rat.cast_natCast] at h2
    exact_mod_cast h2
  hS x y z := by
    have h1 := sum_N_mul_sTilde M.toModularFusionRule y z x
    simp only [hN, Rat.cast_natCast] at h1
    simp only [M.isSymm.apply _ x]
    rw [h1, sTilde_eq_mul_fusionCharacter _ y x, ← quantumDim_eq]
    ring
  hsymm x y := M.isSymm.apply y x
  hone x := rfl
  hSdual x y := by rw [sTilde_dual_left, M.sTilde_dual, star_star]
  hd := M.sTilde_ne_zero
  hddual x := (sTilde_dual_left M x Λ.unit).trans (star_quantumDim M x)
  hd1 := M.sTilde_unit_unit
  hθ x y := by
    have h1 (i j : L) : ∑ a, M.S i a * M.twist a * M.S a j =
        gauss M * M.S Λ.unit Λ.unit * ((M.twist i)⁻¹ * (M.twist j)⁻¹ * M.sTilde i j) := by
      rw [← mul_right_inj' (mul_ne_zero (twist_ne_zero M i) (twist_ne_zero M j)),
        sum_S_mul_twist_mul_S, S_eq_mul_sTilde]
      have := twist_ne_zero M i
      have := twist_ne_zero M j
      field_simp
    have h2 (z : L) : gauss M * M.S Λ.unit Λ.unit * ((M.twist z)⁻¹ * M.quantumDim z) =
        ∑ a, M.S z a * M.twist a * M.S a Λ.unit := by
      rw [h1, show M.twist Λ.unit = 1 from M.T_unit, inv_one, mul_one, ModularFusionRule.quantumDim]
    have h3 (a : L) : ∑ z, (M.N x y z : ℂ) * M.S z a = M.S x a *
        fusionCharacter M.toModularFusionRule a y := by
      rw [S_eq_mul M x, mul_assoc, ← sum_N_mul_fusionCharacter, mul_sum]
      exact sum_congr rfl fun z _ => by rw [S_eq_mul M z, mul_left_comm]
    refine mul_left_cancel₀ (mul_ne_zero (gauss_ne_zero M) (S_unit_unit_ne_zero M)) ?_
    calc gauss M * M.S Λ.unit Λ.unit * ((M.twist x)⁻¹ * (M.twist y)⁻¹ * M.sTilde x y)
        = ∑ a, (∑ z, (M.N x y z : ℂ) * M.S z a) * (M.twist a * M.S a Λ.unit) := by
          rw [← h1]
          refine sum_congr rfl fun a _ => ?_
          rw [h3, S_comm M a y, S_comm M a Λ.unit, S_eq_mul M y]
          ring
      _ = gauss M * M.S Λ.unit Λ.unit * ∑ z, (N x y z : ℂ) * ((M.twist z)⁻¹ * M.quantumDim z) := by
          simp only [sum_mul, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [mul_left_comm, h2, mul_sum, hN, Rat.cast_natCast]
          exact sum_congr rfl fun a _ => by ring
  hθdual x := congrArg _ (M.T_dual x)
  hθ1 := inv_eq_one.2 M.T_unit
  hθ0 x := inv_ne_zero (twist_ne_zero M x)

omit hN

variable {S : Matrix L L ℂ} {d θ : L → ℂ} {D γ : ℂ}

/-- **The Galois permutations agree**, for a modular fusion rule with the same `S`-matrix. -/
theorem perm_eq_galoisPermutation (h : IsCongruenceData N Λ.dual Λ.unit S d θ D γ)
    {F : ModularFusionRule Λ} (hF : F.sTilde = S) : h.perm = galoisPermutation F := by
  have h1 (a i : L) : fusionCharacter F a i = S i a / d a := by
    rw [fusionCharacter, hF, h.pre.hsymm Λ.unit, h.pre.hone]
  refine MonoidHom.ext fun σ => Equiv.ext fun a => fusionCharacter_injective F (funext fun i => ?_)
  rw [h1, ← h.map_div_dim, ← h1]
  exact map_fusionCharacter F σ a i

/-- The first entry of the `S`-matrix is the inverse of `D`, up to a sign. -/
theorem S_unit_unit_eq_or (h : IsCongruenceData N Λ.dual Λ.unit S d θ D γ) (hM : M.sTilde = S) :
    M.S Λ.unit Λ.unit = D⁻¹ ∨ M.S Λ.unit Λ.unit = -D⁻¹ := by
  refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  have h1 : ∑ i, M.quantumDim i ^ 2 = D ^ 2 := by
    rw [h.sq]
    exact sum_congr rfl fun i _ => by rw [ModularFusionRule.quantumDim, hM, h.pre.hone]
  rw [inv_pow, ← h1]
  exact eq_inv_of_mul_eq_one_left (sq_S_unit_unit_mul_sum M)

/-- **The Galois signs agree**, for a modular symbol with the same `S`-matrix. -/
theorem sign_eq_galoisSign (h : IsCongruenceData N Λ.dual Λ.unit S d θ D γ) (hM : M.sTilde = S)
    (σ : RingAut ℂ) (i : L) : h.sign σ i = ((galoisSign M σ i : ℤ) : ℂ) := by
  refine congrFun (h.sign_eq (σ := σ) (π := galoisPermutation M.toModularFusionRule σ)
    (ε := fun i => ((galoisSign M σ i : ℤ) : ℂ)) fun x y => ?_) i
  have h1 : σ (M.S x y) = ((galoisSign M σ x : ℤ) : ℂ) *
      M.S (galoisPermutation M.toModularFusionRule σ x) y :=
    (existsUnique_map_S M σ (map_fusionCharacter M.toModularFusionRule σ x)).choose_spec.1 y
  rw [S_eq_mul_sTilde, S_eq_mul_sTilde M (galoisPermutation _ _ _), hM] at h1
  obtain h2 | h2 := S_unit_unit_eq_or h hM
  · rwa [h2, inv_mul_eq_div, inv_mul_eq_div] at h1
  · rw [h2, neg_mul, neg_mul, inv_mul_eq_div, inv_mul_eq_div, map_neg, mul_neg] at h1
    exact neg_injective h1

/-- **The two conditions agree**: the data in the proof are those of a modular symbol with Galois
symmetry, for the inverse twists and the inverse cube root. -/
theorem isCongruenceData_iff : IsCongruenceData N Λ.dual Λ.unit S d θ D γ ↔
    ∃ M : ModularSymbol Λ, (∀ i j k, M.N i j k = N i j k) ∧ M.sTilde = S ∧ M.quantumDim = d ∧
      (∀ i, M.twist i = (θ i)⁻¹) ∧ M.S Λ.unit Λ.unit = D⁻¹ ∧ HasGaloisSymmetry M γ⁻¹ := by
  constructor
  · intro h
    obtain ⟨M, hN, hM, hθ⟩ : ∃ M : ModularSymbol Λ, (∀ i j k, M.N i j k = N i j k) ∧
        M.sTilde = S ∧ ∀ i, M.twist i = (θ i)⁻¹ := InvertibleLabels.exists_modularSymbol h
    obtain ⟨M, hN, hM, hθ, hD⟩ : ∃ M : ModularSymbol Λ, (∀ i j k, M.N i j k = N i j k) ∧
        M.sTilde = S ∧ (∀ i, M.twist i = (θ i)⁻¹) ∧ M.S Λ.unit Λ.unit = D⁻¹ := by
      obtain h1 | h1 := S_unit_unit_eq_or h hM
      · exact ⟨M, hN, hM, hθ, h1⟩
      · obtain ⟨M', h2, h3, h4⟩ := exists_neg M
        refine ⟨M', fun i j k => ?_, ?_, fun i => ?_, ?_⟩
        · rw [h2, hN]
        · rw [h2, hM]
        · rw [← hθ, ModularSymbol.twist, h3, ModularSymbol.twist]
        · rw [h4, Matrix.neg_apply, h1, neg_neg]
    have hd : M.quantumDim = d := funext fun i => by
      rw [ModularFusionRule.quantumDim, hM, h.pre.hone]
    refine ⟨M, hN, hM, hd, hθ, hD, fun i => ?_, ?_, fun σ i => ?_⟩
    · obtain ⟨m, hm, h1⟩ := h.twist i
      rw [hθ]
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [inv_pow, h1, inv_one]⟩
    · rw [hd, hD, inv_pow]
      simp only [hθ]
      rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h.D_ne_zero,
        eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 3 h.gamma_ne_zero), mul_comm]
      exact h.gamma_cube_mul_sum
    · rw [← perm_eq_galoisPermutation h hM]
      have h1 := congrArg (·⁻¹) (h.galois_perm_twist σ i)
      simp only [← map_inv₀, inv_div] at h1
      simpa only [hθ, inv_div_inv] using h1
  · rintro ⟨M, hN, rfl, rfl, hθ, hD, h⟩
    obtain rfl : θ = fun i => (M.twist i)⁻¹ := funext fun i => by rw [hθ, inv_inv]
    have hp := isPremodularData hN
    have hD0 : D ≠ 0 := fun h0 => S_unit_unit_ne_zero M (by rw [hD, h0, _root_.inv_zero])
    have hγ : γ ≠ 0 := fun h0 => gauss_ne_zero M (by
      rw [gauss, ← h.pow_three, h0, _root_.inv_zero, zero_pow three_ne_zero])
    have hdet : IsUnit M.sTilde.det := by
      rw [M.sTilde_eq, det_smul]
      exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (S_unit_unit_ne_zero M)))).mul
        ((isUnit_iff_isUnit_det _).1 (isUnit_S M))
    have hsq : D ^ 2 = ∑ x, M.quantumDim x ^ 2 := by
      have h1 := sq_S_unit_unit_mul_sum M
      rw [hD, inv_pow, inv_mul_eq_one₀ (pow_ne_zero 2 hD0)] at h1
      exact h1
    exact {
      pre := hp
      det := hdet
      sq := hsq
      cube := by
        have h1 := ModularData.gaussSum_mul_gaussSum hdet hp.hdual hp.hfrob hp.hcomm hp.hS hp.hsymm
          hp.hone hp.hd hp.hddual hp.hd1 hp.hθ hp.hθ1 hp.hθ0
        have h2 := h.pow_three
        simp only [inv_inv, mul_comm _ (M.quantumDim _ ^ 2)] at h1
        rw [hD, inv_pow, eq_comm, inv_mul_eq_iff_eq_mul₀ hD0] at h2
        rw [← hsq, h2] at h1
        have h3 : (∑ x, M.quantumDim x ^ 2 * (M.twist x)⁻¹) * (D * (γ ^ 3)⁻¹) =
            D * γ ^ 3 * (D * (γ ^ 3)⁻¹) := by
          rw [h1]
          field_simp
        rw [mul_comm]
        exact (mul_right_cancel₀ (mul_ne_zero hD0 (inv_ne_zero (pow_ne_zero 3 hγ))) h3).symm
      twist := fun x => by
        obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (h.isOfFinOrder_twist x)
        exact ⟨m, hm, by rw [inv_pow, h1, inv_one]⟩
      fp := exists_dimension hp
      galois := fun σ => by
        refine ⟨galoisPermutation M.toModularFusionRule σ, fun x => ((galoisSign M σ x : ℤ) : ℂ),
          fun x => ?_, fun x y => ?_, fun x => ?_⟩
        · exact (Int.units_eq_one_or (galoisSign M σ x)).imp (fun h1 => by simp only [h1]; simp)
            fun h1 => by simp only [h1]; simp
        · have h1 : σ (M.S x y) = ((galoisSign M σ x : ℤ) : ℂ) *
              M.S (galoisPermutation M.toModularFusionRule σ x) y :=
            (existsUnique_map_S M σ
              (map_fusionCharacter M.toModularFusionRule σ x)).choose_spec.1 y
          rwa [S_eq_mul_sTilde, S_eq_mul_sTilde M (galoisPermutation _ _ _), hD, inv_mul_eq_div,
            inv_mul_eq_div] at h1
        · have h1 := congrArg (·⁻¹) (h.map_map_twist_div σ x)
          simp only [← map_inv₀, inv_div] at h1
          simpa only [div_eq_inv_mul, mul_comm γ⁻¹] using h1 }

end Published3.Links.GaloisSymmetry
