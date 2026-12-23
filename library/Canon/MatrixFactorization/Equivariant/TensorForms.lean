import Canon.MatrixFactorization.Equivariant.Linear
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Fields on a tensor product

The exterior product of forms with values in two representations, and the two ways in which a
field on one factor acts on it: on the left factor directly, on the right factor with the Koszul
sign of passing the left one.
-/

noncomputable section

open scoped TensorProduct

namespace MatrixFactorization

namespace Forms

variable {I : Type*} [LinearOrder I] {Z : Type*} {V₀ V V' V'' : Type*} [AddCommGroup V₀]
  [Module ℂ V₀] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup V'']
  [Module ℂ V'']

/-- A product with a left factor that comes from another space by a map commuting with the
signs. -/
theorem mul_map_left (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V) (σ₀ : V₀ →ₗ[ℂ] V₀)
    (L : V₀ →ₗ[ℂ] V) (h : ∀ v, σ (L v) = L (σ₀ v)) (x : Finset I → Z → V₀)
    (y : Finset I → Z → V') :
    mul B σ (fun S z => L (x S z)) y = mul (B.comp L) σ₀ x y := by
  have hk : ∀ (k : ℕ) v, (σ ^ k) (L v) = L ((σ₀ ^ k) v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro v; simp [pow_succ', ih, h]
  funext S z
  simp [mul, hk]

/-- A function factor comes out of a product on the left. -/
theorem mul_smul_left (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V) (c : Z → ℂ)
    (x : Finset I → Z → V) (y : Finset I → Z → V') :
    mul B σ (fun S z => c z • x S z) y = fun S z => c z • mul B σ x y S z := by
  funext S z
  simp [mul, Finset.smul_sum, smul_comm (c z)]

/-- A function factor comes out of a product on the right. -/
theorem mul_smul_right (B : V →ₗ[ℂ] V' →ₗ[ℂ] V'') (σ : V →ₗ[ℂ] V) (c : Z → ℂ)
    (x : Finset I → Z → V) (y : Finset I → Z → V') :
    mul B σ x (fun S z => c z • y S z) = fun S z => c z • mul B σ x y S z := by
  funext S z
  simp [mul, Finset.smul_sum, smul_comm (c z)]

/-- The exterior product of forms with values in two spaces, the first graded by `σ`. -/
abbrev tensor (σ : V →ₗ[ℂ] V) (x : Finset I → Z → V) (y : Finset I → Z → V') :
    Finset I → Z → V ⊗[ℂ] V' :=
  mul (TensorProduct.mk ℂ V V') σ x y

theorem tensor_const [Fintype I] (σ : V →ₗ[ℂ] V) (v : V) (w : V') :
    tensor σ (single (∅ : Finset I) fun _ : Z => v) (single ∅ fun _ => w) =
      single ∅ fun _ => v ⊗ₜ[ℂ] w := by
  rw [tensor, mul_single, if_pos (Finset.disjoint_empty_left _), Finset.empty_union]
  congr 1
  funext z
  simp

/-- The twist of a form by an operator of parity `p` that passes it. -/
def passing (σ : V →ₗ[ℂ] V) (p : ℤ) (x : Finset I → Z → V) : Finset I → Z → V :=
  fun S z => ((-1 : ℂ) ^ p) ^ S.card • (σ ^ p.natAbs) (x S z)

omit [LinearOrder I] in
@[simp] theorem passing_zero (σ : V →ₗ[ℂ] V) (x : Finset I → Z → V) : passing σ 0 x = x := by
  funext S z
  simp [passing]

omit [LinearOrder I] in
@[simp] theorem passing_one (σ : V →ₗ[ℂ] V) (x : Finset I → Z → V) :
    passing σ 1 x = totalSign σ x := by
  funext S z
  simp [passing, totalSign]

omit [LinearOrder I] in
@[simp] theorem passing_neg_one (σ : V →ₗ[ℂ] V) (x : Finset I → Z → V) :
    passing σ (-1) x = totalSign σ x := by
  funext S z
  simp [passing, totalSign]

end Forms

/-- The powers of an involution depend only on the parity. -/
theorem involution_pow_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : V →ₗ[ℂ] V}
    (hσ : ∀ v, σ (σ v) = v) {k l : ℕ} (h : k % 2 = l % 2) : σ ^ k = σ ^ l := by
  have h2 : σ ^ 2 = 1 := LinearMap.ext fun v => by simp [pow_two, hσ]
  rw [← Nat.mod_add_div k 2, ← Nat.mod_add_div l 2, pow_add, pow_add, pow_mul, pow_mul, h2,
    one_pow, one_pow, h]

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W W' V V' : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

variable (S) in
/-- A field acting on the left factor of a tensor product. -/
def leftField (V : Type*) [AddCommGroup V] [Module ℂ V] (f : S.Field W W') :
    S.Field (W ⊗[ℂ] V) (W' ⊗[ℂ] V) :=
  fun T z => (f T z).rTensor V

variable (S) in
/-- A field of parity `p` acting on the right factor of a tensor product. -/
def rightField (σ : W →ₗ[ℂ] W) (p : ℤ) (g : S.Field V V') :
    S.Field (W ⊗[ℂ] V) (W ⊗[ℂ] V') :=
  fun T z => TensorProduct.map (σ ^ (p + T.card).natAbs) (g T z)

variable {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {τ : V →ₗ[ℂ] V} {τ' : V' →ₗ[ℂ] V'}

theorem act_leftField (hσ : ∀ w, σ (σ w) = w) (hτ : ∀ v, τ (τ v) = v) (f : S.Field W W')
    (x : Finset (Root n ℓ) → S.Point → W) (y : Finset (Root n ℓ) → S.Point → V) :
    S.act (TensorProduct.map σ τ) (TensorProduct.map σ' τ) (S.leftField V f)
        (Forms.tensor σ x y) =
      Forms.tensor σ' (S.act σ σ' f x) y := by
  rw [act, act]
  show Forms.mul _ _ (fun T z => LinearMap.rTensorHom V (f T z)) _ = _
  rw [Forms.mul_map_left _ _ (conjParity σ σ') (LinearMap.rTensorHom V) fun L => by
    refine TensorProduct.ext' fun w v => ?_
    simp [hτ]]
  exact (Forms.mul_assoc' (LinearMap.id : (W →ₗ[ℂ] W') →ₗ[ℂ] W →ₗ[ℂ] W')
    (TensorProduct.mk ℂ W' V) (TensorProduct.mk ℂ W V) _ (conjParity σ σ') σ σ'
    (fun _ _ _ => rfl) (fun L w => by simp [hσ]) f x y).symm

theorem rightField_sum {α : Type*} (σ : W →ₗ[ℂ] W) (p : ℤ) (s : Finset α)
    (g : α → S.Field V V') :
    S.rightField σ p (∑ i ∈ s, g i) = ∑ i ∈ s, S.rightField σ p (g i) := by
  funext T z
  refine TensorProduct.ext' fun w v => ?_
  simp [rightField, Finset.sum_apply, LinearMap.sum_apply, TensorProduct.tmul_sum]

theorem rightField_single (σ : W →ₗ[ℂ] W) (p : ℤ) (U : Finset (Root n ℓ))
    (L : S.Point → V →ₗ[ℂ] V') :
    S.rightField σ p (Forms.single U L) =
      Forms.single U fun z => TensorProduct.map (σ ^ (p + U.card).natAbs) (L z) := by
  funext T z
  by_cases h : T = U
  · subst h
    simp [rightField, Forms.single_apply_self]
  · simp [rightField, Forms.single_apply_ne h, TensorProduct.map_zero_right]

theorem act_rightField (hσ : ∀ w, σ (σ w) = w) (hτ : ∀ v, τ (τ v) = v) {p : ℤ}
    {g : S.Field V V'}
    (hpar : ∀ T z v, τ' (g T z v) = (-1 : ℂ) ^ (p + T.card) • g T z (τ v))
    (x : Finset (Root n ℓ) → S.Point → W) (y : Finset (Root n ℓ) → S.Point → V) :
    S.act (TensorProduct.map σ τ) (TensorProduct.map σ τ') (S.rightField σ p g)
        (Forms.tensor σ x y) =
      Forms.tensor σ (Forms.passing σ p x) (S.act τ τ' g y) := by
  classical
  rw [← Forms.sum_single g, rightField_sum, act, act, Forms.sum_mul, Forms.sum_mul,
    Forms.tensor, Forms.tensor, Forms.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [rightField_single]
  have hcf : ∀ (k : ℕ) z, (conjParity τ τ' ^ k) (g U z) =
      ((-1 : ℂ) ^ (p + U.card)) ^ k • g U z := fun k z =>
    conjParity_pow_of_parity hτ hpar U z k
  have hcf' : ∀ (k j : ℕ) (L : V →ₗ[ℂ] V'),
      (conjParity (TensorProduct.map σ τ) (TensorProduct.map σ τ') ^ k)
        (TensorProduct.map (σ ^ j) L) =
      TensorProduct.map (σ ^ j) ((conjParity τ τ' ^ k) L) := by
    intro k j L
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply]
      refine TensorProduct.ext' fun w v => ?_
      have hs : σ ((σ ^ j) (σ w)) = (σ ^ j) w := by
        rw [← Module.End.mul_apply, ← pow_succ', ← Module.End.mul_apply, ← pow_succ,
          involution_pow_eq hσ (show (j + 1 + 1) % 2 = j % 2 by omega)]
      simp [hs]
  refine Forms.eq_of_single
    (fun x => Forms.mul _ _ (Forms.single U fun z =>
      TensorProduct.map (σ ^ (p + (U.card : ℤ)).natAbs) (g U z))
      (Forms.mul (TensorProduct.mk ℂ W V) σ x y))
    (fun x => Forms.mul (TensorProduct.mk ℂ W V') σ (Forms.passing σ p x)
      (Forms.mul _ _ (Forms.single U (g U)) y))
    (fun a b => by rw [Forms.add_mul, Forms.mul_add]) (fun a b => ?_) (fun A a => ?_) x
  · rw [← Forms.add_mul]
    congr 1
    funext T z
    simp [Forms.passing]
  refine Forms.eq_of_single
    (fun y => Forms.mul _ _ (Forms.single U fun z =>
      TensorProduct.map (σ ^ (p + (U.card : ℤ)).natAbs) (g U z))
      (Forms.mul (TensorProduct.mk ℂ W V) σ (Forms.single A a) y))
    (fun y => Forms.mul (TensorProduct.mk ℂ W V') σ (Forms.passing σ p (Forms.single A a))
      (Forms.mul _ _ (Forms.single U (g U)) y))
    (fun a b => by rw [Forms.mul_add, Forms.mul_add]) (fun a b => by
      rw [Forms.mul_add, Forms.mul_add]) (fun C b => ?_) y
  have hpass : Forms.passing σ p (Forms.single A a) =
      Forms.single A fun z => ((-1 : ℂ) ^ p) ^ A.card • (σ ^ p.natAbs) (a z) := by
    funext T z
    by_cases h : T = A
    · subst h; simp [Forms.passing, Forms.single_apply_self]
    · simp [Forms.passing, Forms.single_apply_ne h]
  rw [hpass, Forms.mul_single, Forms.mul_single]
  by_cases hAC : Disjoint A C
  · rw [if_pos hAC, Forms.mul_single]
    by_cases hUC : Disjoint U C
    · rw [if_pos hUC, Forms.mul_single]
      by_cases hUA : Disjoint U A
      · rw [if_pos (Finset.disjoint_union_right.2 ⟨hUA, hUC⟩),
          if_pos (Finset.disjoint_union_right.2 ⟨hUA.symm, hAC⟩),
          ← Finset.union_assoc, ← Finset.union_assoc, Finset.union_comm A U]
        congr 1
        funext z
        simp only [hcf', hcf, LinearMap.id_coe, id_eq, map_smul, LinearMap.smul_apply,
          TensorProduct.mk_apply, TensorProduct.map_tmul, smul_smul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
        have hexp : (σ ^ (p + (U.card : ℤ)).natAbs) ((σ ^ C.card) (a z)) =
            (σ ^ (U ∪ C).card) ((σ ^ p.natAbs) (a z)) := by
          rw [← Module.End.mul_apply, ← pow_add, ← Module.End.mul_apply, ← pow_add,
            involution_pow_eq hσ (show ((p + (U.card : ℤ)).natAbs + C.card) % 2 =
              ((U ∪ C).card + p.natAbs) % 2 by rw [Finset.card_union_of_disjoint hUC]; omega)]
        rw [hexp]
        congr 1
        congr 1
        rw [Finset.card_union_of_disjoint hAC, Forms.shuffle_union_right U hAC,
          Forms.shuffle_union_right A hUC, Forms.shuffle_comm hUA,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_pow, ← pow_mul,
          Nat.mul_add, pow_add, pow_add]
        ring
      · rw [if_neg fun h => hUA (Finset.disjoint_union_right.1 h).1,
          if_neg fun h => hUA (Finset.disjoint_union_right.1 h).1.symm]
    · rw [if_neg hUC, if_neg fun h => hUC (Finset.disjoint_union_right.1 h).2, Forms.mul_zero]
  · rw [if_neg hAC, Forms.mul_zero]
    by_cases hUC : Disjoint U C
    · rw [if_pos hUC, Forms.mul_single, if_neg fun h => hAC (Finset.disjoint_union_right.1 h).2]
    · rw [if_neg hUC, Forms.mul_zero]

end BorelSpace

end MatrixFactorization
