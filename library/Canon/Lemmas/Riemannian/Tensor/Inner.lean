/-
The inner product of tensor components and the inequalities that hold for a semidefinite metric.
-/
import Canon.Lemmas.Riemannian.Tensor.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order

/-!
# Inner products of tensors

`TensorCalc.inner G T S` is the full contraction of `T` and `S` by `G`, slot by slot.  If `G` is
the evaluation at a point of an inverse metric, that is a real matrix of the form `Bᵀ B`, then
`inner G T T` is the sum of the squares of the components of `T` in the frame `B`, so
`TensorCalc.tensorNorm G T = √(inner G T T)` is a seminorm, multiplicative on products, invariant
under reordering, and bounded under contraction.

* `TensorCalc.derivation_inner`: the derivative of an inner product, when the derivative of `G` is
  given by an endomorphism in each of its indices.
* `TensorCalc.abs_inner_le`: the inequality of Cauchy and Schwarz.
* `TensorCalc.tensorNorm_contr_le`: contraction multiplies the norm by at most the dimension.
-/

namespace TensorCalc

open Finset Function

variable {ι : Type*}

theorem sum_cons [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {β : Type*} [AddCommMonoid β]
    (F : (Option κ → ι) → β) : ∑ J, F J = ∑ a, ∑ I, F (cons a I) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv
    { toFun := fun p : ι × (κ → ι) => cons p.1 p.2
      invFun := fun J => (J none, fun s => J (some s))
      left_inv := fun _ => rfl
      right_inv := cons_eta } _ _ fun _ => rfl).symm

theorem sum_update_swap [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ] {β : Type*}
    [AddCommMonoid β] (s : κ) (F : (κ → ι) → ι → β) :
    ∑ I, ∑ c, F (update I s c) (I s) = ∑ I, ∑ c, F I c := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Involutive.toPerm
    (fun p : (κ → ι) × ι => (update p.1 s p.2, p.1 s))
    fun p => Prod.ext (by simp) (by simp)) _ _ fun _ => rfl

section Ring

variable [Fintype ι] {A : Type*} [CommRing A]

/-- The inner product of tensors: the full contraction slot by slot with `G`. -/
def inner {κ : Type*} [Fintype κ] [DecidableEq κ] (G : ι → ι → A) (T S : (κ → ι) → A) : A :=
  ∑ I, ∑ J, (∏ s, G (I s) (J s)) * (T I * S J)

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
  {G : ι → ι → A}

theorem inner_comm (hG : ∀ a b, G a b = G b a) (T S : (κ → ι) → A) :
    inner G T S = inner G S T := by
  rw [inner, sum_comm]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
  rw [prod_congr rfl fun s _ => hG (J s) (I s), mul_comm (T J)]

theorem inner_add_left (T T' S : (κ → ι) → A) :
    inner G (T + T') S = inner G T S + inner G T' S := by
  simp only [inner, Pi.add_apply, add_mul, mul_add, sum_add_distrib]

theorem inner_add_right (T S S' : (κ → ι) → A) :
    inner G T (S + S') = inner G T S + inner G T S' := by
  simp only [inner, Pi.add_apply, mul_add, sum_add_distrib]

theorem inner_sum_left {σ : Type*} (u : Finset σ) (T : σ → (κ → ι) → A) (S : (κ → ι) → A) :
    inner G (∑ i ∈ u, T i) S = ∑ i ∈ u, inner G (T i) S := by
  simp only [inner, Finset.sum_apply, sum_mul, mul_sum]
  rw [sum_comm (s := u)]
  exact sum_congr rfl fun I _ => sum_comm

/-- A tensor paired with a sum over the outer slot. -/
theorem inner_cons (T S : (Option κ → ι) → A) :
    inner G T S = ∑ a, ∑ b, G a b * inner G (fun I => T (cons a I)) (fun I => S (cons b I)) := by
  simp only [inner, mul_sum]
  rw [sum_cons]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (γ := ι)]
  refine sum_congr rfl fun I _ => ?_
  rw [sum_cons]
  refine sum_congr rfl fun b _ => sum_congr rfl fun J _ => ?_
  rw [Fintype.prod_option]
  simp only [cons_none, cons_some]
  ring

theorem inner_reindex (e : κ ≃ κ') (T S : (κ → ι) → A) :
    inner G (reindex e T) (reindex e S) = inner G T S := by
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ι)) _ _ fun I => ?_
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ι)) _ _ fun J => ?_
  simp only [reindex, Equiv.arrowCongr_apply, Equiv.coe_refl, Equiv.symm_symm, comp_def, id_eq]
  rw [← e.prod_comp]
  rfl

theorem map_inner {B : Type*} [CommRing B] {F : Type*} [FunLike F A B] [RingHomClass F A B]
    (φ : F) (T S : (κ → ι) → A) :
    φ (inner G T S) = inner (fun a b => φ (G a b)) (fun I => φ (T I)) (fun I => φ (S I)) := by
  simp only [inner, map_sum, map_mul, map_prod]

variable [Algebra ℝ A]

theorem inner_smul_left (c : ℝ) (T S : (κ → ι) → A) :
    inner G (c • T) S = c • inner G T S := by
  simp only [inner, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, ← smul_sum]

/-- The derivative of an inner product, when `G` varies by an endomorphism in each index. -/
theorem derivation_inner (D : Derivation ℝ A A) (M : ι → ι → A)
    (hD : ∀ a b, D (G a b) = ∑ c, (M c a * G c b + M c b * G a c))
    (T S : (κ → ι) → A) :
    D (inner G T S) = inner G ((fun I => D (T I)) + ∑ s, slotMul M s T) S +
      inner G T ((fun J => D (S J)) + ∑ s, slotMul M s S) := by
  have hdiv : ∀ (s : κ) (I J : κ → ι) (c : ι),
      (∏ u, G (update I s c u) (J u)) = G c (J s) * ∏ u ∈ univ.erase s, G (I u) (J u) := by
    intro s I J c
    rw [← mul_prod_erase univ _ (mem_univ s), update_self]
    refine congrArg _ (prod_congr rfl fun u hu => ?_)
    rw [update_of_ne (ne_of_mem_erase hu)]
  have hdiv' : ∀ (s : κ) (I J : κ → ι) (c : ι),
      (∏ u, G (I u) (update J s c u)) = G (I s) c * ∏ u ∈ univ.erase s, G (I u) (J u) := by
    intro s I J c
    rw [← mul_prod_erase univ _ (mem_univ s), update_self]
    refine congrArg _ (prod_congr rfl fun u hu => ?_)
    rw [update_of_ne (ne_of_mem_erase hu)]
  have hA : ∀ s, inner G (slotMul M s T) S = ∑ I, ∑ J,
      (∑ c, M c (I s) * G c (J s) * ∏ u ∈ univ.erase s, G (I u) (J u)) * (T I * S J) := fun s => by
    calc inner G (slotMul M s T) S
        = ∑ I, ∑ c, ∑ J, (∏ u, G (I u) (J u)) * (M (I s) c * T (update I s c) * S J) := by
          simp only [inner, slotMul, sum_mul, mul_sum]
          exact sum_congr rfl fun I _ => sum_comm
      _ = ∑ I, ∑ c, ∑ J, (∏ u, G (update I s c u) (J u)) * (M c (I s) * T I * S J) := by
          rw [← sum_update_swap s]
          simp only [update_self, update_idem, update_eq_self]
      _ = _ := by
          refine sum_congr rfl fun I _ => ?_
          rw [sum_comm]
          simp only [hdiv, sum_mul]
          exact sum_congr rfl fun J _ => sum_congr rfl fun c _ => by ring
  have hB : ∀ s, inner G T (slotMul M s S) = ∑ I, ∑ J,
      (∑ c, M c (J s) * G (I s) c * ∏ u ∈ univ.erase s, G (I u) (J u)) * (T I * S J) := fun s => by
    refine sum_congr rfl fun I _ => ?_
    calc ∑ J, (∏ u, G (I u) (J u)) * (T I * slotMul M s S J)
        = ∑ J, ∑ c, (∏ u, G (I u) (J u)) * (T I * (M (J s) c * S (update J s c))) := by
          simp only [slotMul, mul_sum]
      _ = ∑ J, ∑ c, (∏ u, G (I u) (update J s c u)) * (T I * (M c (J s) * S J)) := by
          rw [← sum_update_swap s]
          simp only [update_self, update_idem, update_eq_self]
      _ = _ := by
          simp only [hdiv', sum_mul]
          exact sum_congr rfl fun J _ => sum_congr rfl fun c _ => by ring
  have hL : inner G (∑ s, slotMul M s T) S + inner G T (∑ s, slotMul M s S) =
      ∑ I, ∑ J, D (∏ s, G (I s) (J s)) * (T I * S J) := by
    have hR : inner G T (∑ s, slotMul M s S) = ∑ s, inner G T (slotMul M s S) := by
      simp only [inner, Finset.sum_apply, mul_sum]
      rw [sum_comm (s := (univ : Finset κ))]
      exact sum_congr rfl fun I _ => sum_comm
    rw [inner_sum_left, hR, ← sum_add_distrib]
    simp only [hA, hB, ← sum_add_distrib, ← add_mul, derivation_prod, hD]
    rw [sum_comm]
    refine sum_congr rfl fun I _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun J _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    exact congrArg (· * _) (sum_congr rfl fun c _ => by ring)
  have hmain : D (inner G T S) = inner G (fun I => D (T I)) S + inner G T (fun J => D (S J)) +
      ∑ I, ∑ J, D (∏ s, G (I s) (J s)) * (T I * S J) := by
    simp only [inner, map_sum, ← sum_add_distrib, Derivation.leibniz, smul_eq_mul]
    exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring
  rw [hmain, inner_add_left, inner_add_right, ← hL]
  ring

end Ring

section Real

variable [Fintype ι] {G : ι → ι → ℝ} {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
  [DecidableEq κ']

/-- A real matrix of the form `Bᵀ B`. -/
def IsGram (G : ι → ι → ℝ) : Prop := ∃ B : ι → ι → ℝ, ∀ a b, G a b = ∑ c, B c a * B c b

/-- A positive semidefinite matrix is of the form `Bᵀ B`. -/
theorem isGram_of_posSemidef [DecidableEq ι] (h : (Matrix.of G).PosSemidef) : IsGram G := by
  open scoped MatrixOrder in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨B, fun a b => ?_⟩
  have := congrFun (congrFun hB a) b
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose] using this

/-- The components of `T` in the frame `B`. -/
def frame (B : ι → ι → ℝ) (T : (κ → ι) → ℝ) (J : κ → ι) : ℝ :=
  ∑ I, (∏ s, B (J s) (I s)) * T I

theorem inner_eq_sum_frame {B : ι → ι → ℝ} (hB : ∀ a b, G a b = ∑ c, B c a * B c b)
    (T S : (κ → ι) → ℝ) : inner G T S = ∑ J, frame B T J * frame B S J := by
  simp only [inner, hB, Fintype.prod_sum, sum_mul, frame, mul_sum, prod_mul_distrib]
  calc ∑ I : κ → ι, ∑ K : κ → ι, ∑ J : κ → ι,
        (∏ s, B (J s) (I s)) * (∏ s, B (J s) (K s)) * (T I * S K)
      = ∑ J : κ → ι, ∑ I : κ → ι, ∑ K : κ → ι,
        (∏ s, B (J s) (I s)) * (∏ s, B (J s) (K s)) * (T I * S K) := by
        exact (sum_congr rfl fun I _ => sum_comm).trans sum_comm
    _ = _ := sum_congr rfl fun J _ => by
        rw [sum_comm]
        exact sum_congr rfl fun I _ => sum_congr rfl fun K _ => by ring

theorem inner_self_nonneg (hG : IsGram G) (T : (κ → ι) → ℝ) : 0 ≤ inner G T T := by
  obtain ⟨B, hB⟩ := hG
  rw [inner_eq_sum_frame hB]
  exact sum_nonneg fun J _ => mul_self_nonneg _

/-- The norm of a tensor for `G`. -/
noncomputable def tensorNorm (G : ι → ι → ℝ) (T : (κ → ι) → ℝ) : ℝ := Real.sqrt (inner G T T)

theorem tensorNorm_nonneg (T : (κ → ι) → ℝ) : 0 ≤ tensorNorm G T := Real.sqrt_nonneg _

theorem sq_tensorNorm (hG : IsGram G) (T : (κ → ι) → ℝ) : tensorNorm G T ^ 2 = inner G T T :=
  Real.sq_sqrt (inner_self_nonneg hG T)

theorem tensorNorm_zero : tensorNorm G (0 : (κ → ι) → ℝ) = 0 := by
  simp [tensorNorm, inner]

/-- The inequality of Cauchy and Schwarz. -/
theorem abs_inner_le (hG : IsGram G) (T S : (κ → ι) → ℝ) :
    |inner G T S| ≤ tensorNorm G T * tensorNorm G S := by
  obtain ⟨B, hB⟩ := hG
  rw [tensorNorm, tensorNorm, ← Real.sqrt_mul (inner_self_nonneg ⟨B, hB⟩ T),
    ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  simp only [inner_eq_sum_frame hB]
  have h := sum_mul_sq_le_sq_mul_sq univ (frame B T) (frame B S)
  simpa only [pow_two] using h

theorem tensorNorm_add_le (hG : IsGram G) (T S : (κ → ι) → ℝ) :
    tensorNorm G (T + S) ≤ tensorNorm G T + tensorNorm G S := by
  have hsymm : ∀ a b, G a b = G b a := fun a b => by
    obtain ⟨B, hB⟩ := hG
    simp only [hB, mul_comm]
  rw [tensorNorm, Real.sqrt_le_left (add_nonneg (tensorNorm_nonneg T) (tensorNorm_nonneg S)),
    add_sq, sq_tensorNorm hG, sq_tensorNorm hG, inner_add_left, inner_add_right, inner_add_right,
    inner_comm hsymm S T]
  linarith [le_of_abs_le (abs_inner_le hG T S)]

theorem tensorNorm_smul (c : ℝ) (T : (κ → ι) → ℝ) :
    tensorNorm G (c • T) = |c| * tensorNorm G T := by
  have h : inner G (c • T) (c • T) = c ^ 2 * inner G T T := by
    simp only [inner, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring
  rw [tensorNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, tensorNorm]

theorem tensorNorm_reindex (e : κ ≃ κ') (T : (κ → ι) → ℝ) :
    tensorNorm G (reindex e T) = tensorNorm G T := congrArg Real.sqrt (inner_reindex e T T)

theorem tensorNorm_prod (hG : IsGram G) (T : (κ → ι) → ℝ) (S : (κ' → ι) → ℝ) :
    tensorNorm G (prod T S) = tensorNorm G T * tensorNorm G S := by
  rw [tensorNorm, tensorNorm, tensorNorm, ← Real.sqrt_mul (inner_self_nonneg hG T)]
  congr 1
  simp only [inner, prod, Fintype.prod_sum_type, sum_mul, mul_sum]
  calc _ = ∑ p : (κ → ι) × (κ' → ι), ∑ q : (κ → ι) × (κ' → ι),
        (∏ s, G (p.1 s) (q.1 s)) * (∏ s, G (p.2 s) (q.2 s)) * (T p.1 * S p.2 * (T q.1 * S q.2)) :=
      Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow κ κ' ι) _ _ fun I =>
        Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow κ κ' ι) _ _ fun J => rfl
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rw [sum_comm]
      refine sum_congr rfl fun K _ => ((sum_congr rfl fun I _ => sum_comm).trans sum_comm).trans ?_
      exact sum_congr rfl fun L _ => sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring

/-- Contraction multiplies the norm by at most the dimension. -/
theorem tensorNorm_contr_le (hG : IsGram G) (T : (Option (Option κ) → ι) → ℝ) :
    tensorNorm G (contr G T) ≤ Fintype.card ι * tensorNorm G T := by
  obtain ⟨B, hB⟩ := id hG
  have hfr : ∀ J : κ → ι, frame B (contr G T) J = ∑ c, frame B T (cons c (cons c J)) := fun J => by
    simp only [frame, contr, hB, mul_sum, sum_mul, sum_cons (κ := Option κ),
      sum_cons (κ := κ), Fintype.prod_option, cons_none, cons_some]
    calc ∑ I, ∑ a, ∑ b, ∑ c, (∏ s, B (J s) (I s)) * (B c a * B c b * T (cons a (cons b I)))
        = ∑ c, ∑ I, ∑ a, ∑ b, (∏ s, B (J s) (I s)) * (B c a * B c b * T (cons a (cons b I))) := by
          exact (sum_congr rfl fun I _ =>
            (sum_congr rfl fun a _ => sum_comm).trans sum_comm).trans sum_comm
      _ = _ := sum_congr rfl fun c _ => by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun b _ => sum_congr rfl fun I _ => by ring
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [tensorNorm, tensorNorm, Real.sqrt_le_left (mul_nonneg hn (Real.sqrt_nonneg _)),
    mul_pow, Real.sq_sqrt (inner_self_nonneg hG T)]
  simp only [inner_eq_sum_frame hB, ← pow_two, hfr]
  have hle : ∀ J : κ → ι, (∑ c, frame B T (cons c (cons c J))) ^ 2 ≤
      Fintype.card ι * ∑ c, ∑ d, frame B T (cons c (cons d J)) ^ 2 := fun J => by
    refine (sq_sum_le_card_mul_sum_sq).trans (mul_le_mul_of_nonneg_left ?_ hn)
    exact sum_le_sum fun c _ => single_le_sum
      (f := fun d => frame B T (cons c (cons d J)) ^ 2) (fun d _ => sq_nonneg _) (mem_univ c)
  refine (sum_le_sum fun J _ => hle J).trans ?_
  have hsum : ∑ J, ∑ c, ∑ d, frame B T (cons c (cons d J)) ^ 2 = ∑ K, frame B T K ^ 2 := by
    rw [sum_cons, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_cons, sum_comm]
  rw [← mul_sum, hsum]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun K _ => sq_nonneg _)
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · simp [h]
  · exact le_self_pow₀ (by exact_mod_cast h) two_ne_zero

end Real

end TensorCalc
