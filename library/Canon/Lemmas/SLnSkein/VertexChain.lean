/-
A strand crossing a row of parallel strands, and the sign coefficients.
-/
import Canon.Lemmas.Garside.Inversion
import Canon.Lemmas.SLnSkein.RTensor

/-!
# A strand crossing a row of parallel strands

The weight of a strand that crosses a row of parallel strands from below to above
(`SLnSkein.chainUp`) or from above to below (`SLnSkein.chainDown`), as a sum over the letters
between the crossings. A strand that keeps its letter keeps the letters of the row, and the
letters on the two sides have the same sum. On vectors with the eigenvalue `-v⁻² q⁻¹` for every
crossing of neighbours, such as the sign coefficients, a crossing strand multiplies by powers of
this eigenvalue.

## Main results

* `SLnSkein.chainUp_self`, `SLnSkein.chainDown_self`: the weights that keep the moving letter.
* `SLnSkein.IsEigenWord.sum_chainUp`, `SLnSkein.IsEigenWord.sum_chainDown`: eigen vectors.
* `SLnSkein.isEigenWord_signCoeff`: the sign coefficients are such a vector.
* `SLnSkein.signCoeff_cons_eq`: moving the last letter to the front gives the weight of a turn.
-/

open HeckeAlgebraB.TensorRep (posL posR)
open QuantumGroup (inversions)
open QuantumGroup.FRT (signCoeff)

noncomputable section

namespace SLnSkein

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Every permutation is the product of a word of least length in the adjacent transpositions. -/
theorem exists_adjPerm_eq (σ : Equiv.Perm (Fin n)) :
    ∃ L : List (Fin (n - 1)), adjPerm L = σ ∧ L.length = inversions σ := by
  cases n with
  | zero => exact ⟨[], Subsingleton.elim _ _, by simp [inversions]⟩
  | succ m =>
    obtain ⟨L, hL, hred⟩ := Garside.Perm.exists_isReduced σ
    refine ⟨L, ?_, ?_⟩
    · rw [← hL]
      rfl
    · rw [← hred, hL]
      rfl

/-- The weight of a strand with the letters `a` at the lower left and `d` at the upper right end
that crosses `k` parallel strands with the letters `f` on the left and `g` on the right. -/
def chainUp (v : Rˣ) : (k : ℕ) → (Fin k → Fin n) → Fin n → Fin n → (Fin k → Fin n) → R
  | 0, _, a, d, _ => if a = d then 1 else 0
  | k + 1, f, a, d, g =>
    ∑ c, chainUp v k (Fin.tail f) a c (Fin.tail g) * rPos v (f 0) c d (g 0)

/-- The weight of a strand with the letters `a` at the upper left and `d` at the lower right end
that crosses `k` parallel strands with the letters `f` on the left and `g` on the right. -/
def chainDown (v : Rˣ) : (k : ℕ) → Fin n → (Fin k → Fin n) → (Fin k → Fin n) → Fin n → R
  | 0, a, _, _, d => if a = d then 1 else 0
  | k + 1, a, f, g, d =>
    ∑ c, rPos v a (f 0) (g 0) c * chainDown v k c (Fin.tail f) (Fin.tail g) d

/-- What a crossing keeps, when it does not vanish. -/
theorem of_rPos_ne_zero {v : Rˣ} {a b c d : Fin n} (h : rPos v a b c d ≠ 0) :
    (c = b ∧ d = a) ∨ (c = a ∧ d = b ∧ b < a) := by
  by_contra hcon
  rw [not_or] at hcon
  apply h
  rw [rPos, if_neg hcon.1, zero_add]
  by_cases h2 : c = a ∧ d = b
  · rw [if_pos h2, posStay, if_neg fun hlt => hcon.2 ⟨h2.1, h2.2, hlt⟩, mul_zero]
  · rw [if_neg h2]

/-- A strand moving up does not decrease its letter, and keeps the sum of the letters. -/
theorem of_chainUp_ne_zero (v : Rˣ) : ∀ (k : ℕ) (f : Fin k → Fin n) (a d : Fin n)
    (g : Fin k → Fin n), chainUp v k f a d g ≠ 0 →
      a ≤ d ∧ (∑ i, (f i).val) + a.val = d.val + ∑ i, (g i).val
  | 0, f, a, d, g, h => by
    simp only [chainUp, ne_eq, ite_eq_right_iff, not_forall] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | k + 1, f, a, d, g, h => by
    simp only [chainUp] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := of_chainUp_ne_zero v k _ a c _ (left_ne_zero_of_mul hc)
    simp only [Fin.tail] at h2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rcases of_rPos_ne_zero (right_ne_zero_of_mul hc) with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · rw [e1, e2]
      exact ⟨h1, by omega⟩
    · rw [e1, e2]
      exact ⟨h1.trans e3.le, by omega⟩

/-- A strand moving down does not increase its letter, and keeps the sum of the letters. -/
theorem of_chainDown_ne_zero (v : Rˣ) : ∀ (k : ℕ) (a : Fin n) (f g : Fin k → Fin n) (d : Fin n),
    chainDown v k a f g d ≠ 0 →
      d ≤ a ∧ a.val + (∑ i, (f i).val) = (∑ i, (g i).val) + d.val
  | 0, a, f, g, d, h => by
    simp only [chainDown, ne_eq, ite_eq_right_iff, not_forall] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | k + 1, a, f, g, d, h => by
    simp only [chainDown] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := of_chainDown_ne_zero v k c _ _ d (right_ne_zero_of_mul hc)
    simp only [Fin.tail] at h2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rcases of_rPos_ne_zero (left_ne_zero_of_mul hc) with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · subst e2
      rw [e1]
      exact ⟨h1, by omega⟩
    · subst e2
      rw [e1]
      exact ⟨h1.trans e3.le, by omega⟩

/-- A strand moving up with its letter keeps the letters of the row. -/
theorem chainUp_self (v : Rˣ) : ∀ (k : ℕ) (f : Fin k → Fin n) (a : Fin n) (g : Fin k → Fin n),
    chainUp v k f a a g = if g = f then ∏ i, posSwap v (f i) a else 0
  | 0, f, a, g => by
    rw [if_pos (funext fun i => i.elim0)]
    simp [chainUp]
  | k + 1, f, a, g => by
    have h : ∀ c, chainUp v k (Fin.tail f) a c (Fin.tail g) * rPos v (f 0) c a (g 0) =
        if c = a ∧ g 0 = f 0 then
          chainUp v k (Fin.tail f) a a (Fin.tail g) * posSwap v (f 0) a else 0 := by
      intro c
      by_cases hc : c = a ∧ g 0 = f 0
      · obtain ⟨rfl, e⟩ := hc
        rw [if_pos ⟨rfl, e⟩, e, rPos, if_pos ⟨rfl, rfl⟩]
        by_cases h2 : c = f 0 ∧ f 0 = c
        · simp [posStay, h2.1]
        · rw [if_neg h2, add_zero]
      · rw [if_neg hc]
        by_contra hne
        have h1 := (of_chainUp_ne_zero v k _ a c _ (left_ne_zero_of_mul hne)).1
        rcases of_rPos_ne_zero (right_ne_zero_of_mul hne) with ⟨e1, e2⟩ | ⟨e1, -, e3⟩
        · exact hc ⟨e1.symm, e2⟩
        · exact absurd (e1 ▸ h1) (not_le.2 e3)
    simp only [chainUp, h, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [chainUp_self v k]
    by_cases hg : g = f
    · subst hg
      rw [if_pos rfl, if_pos rfl, if_pos rfl, Fin.prod_univ_succ, mul_comm]
      rfl
    · rw [if_neg hg]
      split_ifs with h1 h2
      · exact absurd (by rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail f, h1, h2]) hg
      · rw [zero_mul]
      · rfl

/-- A strand moving down with its letter keeps the letters of the row. -/
theorem chainDown_self (v : Rˣ) : ∀ (k : ℕ) (a : Fin n) (f g : Fin k → Fin n),
    chainDown v k a f g a = if g = f then ∏ i, posSwap v a (f i) else 0
  | 0, a, f, g => by
    rw [if_pos (funext fun i => i.elim0)]
    simp [chainDown]
  | k + 1, a, f, g => by
    have h : ∀ c, rPos v a (f 0) (g 0) c * chainDown v k c (Fin.tail f) (Fin.tail g) a =
        if c = a ∧ g 0 = f 0 then
          posSwap v a (f 0) * chainDown v k a (Fin.tail f) (Fin.tail g) a else 0 := by
      intro c
      by_cases hc : c = a ∧ g 0 = f 0
      · obtain ⟨rfl, e⟩ := hc
        rw [if_pos ⟨rfl, e⟩, e, rPos, if_pos ⟨rfl, rfl⟩]
        by_cases h2 : f 0 = c ∧ c = f 0
        · simp [posStay, h2.1]
        · rw [if_neg h2, add_zero]
      · rw [if_neg hc]
        by_contra hne
        have h1 := (of_chainDown_ne_zero v k c _ _ a (right_ne_zero_of_mul hne)).1
        rcases of_rPos_ne_zero (left_ne_zero_of_mul hne) with ⟨e1, e2⟩ | ⟨-, e2, e3⟩
        · exact hc ⟨e2, e1⟩
        · exact absurd (e2 ▸ h1) (not_le.2 e3)
    simp only [chainDown, h, ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [chainDown_self v k]
    by_cases hg : g = f
    · subst hg
      rw [if_pos rfl, if_pos rfl, if_pos rfl, Fin.prod_univ_succ]
      rfl
    · rw [if_neg hg]
      split_ifs with h1 h2
      · exact absurd (by rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail f, h1, h2]) hg
      · rw [mul_zero]
      · rfl

/-- A strand that crosses all the letters once gets the weight `q ^ (1 - n/n) = 1`. -/
theorem prod_posSwap (v : Rˣ) (a : Fin n) :
    (∏ i, posSwap v i a = 1) ∧ ∏ i, posSwap v a i = 1 := by
  have h : ((v⁻¹ ^ 2 : Rˣ) : R) ^ n * (qParam n v : R) = 1 := by
    rw [qParam, ← Units.val_pow_eq_pow_val, ← pow_mul, inv_pow, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  constructor <;>
  · simp only [posSwap, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_eq, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    exact h

/-- A vector on words on which the crossing of two neighbours acts by `-v⁻² q⁻¹`. -/
def IsEigenWord (v : Rˣ) {k : ℕ} (φ : (Fin k → Fin n) → R) : Prop :=
  ∀ i j : Fin k, j.val = i.val + 1 → ∀ w : Fin k → Fin n,
    posSwap v (w i) (w j) * φ (w ∘ Equiv.swap i j) + posStay v (w i) (w j) * φ w =
      -(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) * φ w

/-- The rest of an eigen vector after a first letter is an eigen vector. -/
theorem IsEigenWord.cons {v : Rˣ} {k : ℕ} {φ : (Fin (k + 1) → Fin n) → R}
    (hφ : IsEigenWord v φ) (a : Fin n) : IsEigenWord v fun w => φ (Fin.cons a w) := by
  intro i j hij w
  have h := hφ i.succ j.succ (by simp [hij]) (Fin.cons a w)
  have e : (Fin.cons a w : Fin (k + 1) → Fin n) ∘ Equiv.swap i.succ j.succ =
      Fin.cons a (w ∘ Equiv.swap i j) := by
    funext p
    refine Fin.cases ?_ (fun p => ?_) p
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm
        (Fin.succ_ne_zero j).symm]
      simp
    · simp only [Function.comp_apply, Fin.cons_succ]
      rw [(Fin.succ_injective k).swap_apply, Fin.cons_succ]
  simpa [e] using h

/-- The first crossing acts on an eigen vector by the eigenvalue. -/
theorem IsEigenWord.sum_rPos {v : Rˣ} {k : ℕ} {φ : (Fin (k + 2) → Fin n) → R}
    (hφ : IsEigenWord v φ) (r : Fin k → Fin n) (e f : Fin n) :
    ∑ c, ∑ d, φ (Fin.cons c (Fin.cons d r)) * rPos v c d e f =
      -(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) * φ (Fin.cons e (Fin.cons f r)) := by
  have h : ∀ c d, φ (Fin.cons c (Fin.cons d r)) * rPos v c d e f =
      rPos v e f c d * φ (Fin.cons c (Fin.cons d r)) := fun c d => by
    rw [rPos_comm, mul_comm]
  have hw := hφ 0 1 rfl (Fin.cons e (Fin.cons f r))
  have hswap : (Fin.cons e (Fin.cons f r) : Fin (k + 2) → Fin n) ∘ Equiv.swap 0 1 =
      Fin.cons f (Fin.cons e r) := by
    funext p
    refine Fin.cases ?_ (fun p => Fin.cases ?_ (fun p => ?_) p) p
    · simp
    · simp
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (by simp [Fin.ext_iff])]
      simp
  rw [hswap] at hw
  simp only [Fin.cons_zero, Fin.cons_one] at hw
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => h c d, sum_rPos_mul, hw]

/-- A sum over words is a sum over the first letter and the rest. -/
theorem sum_cons {k : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (k + 1) → Fin n) → M) :
    ∑ f, F f = ∑ a, ∑ r : Fin k → Fin n, F (Fin.cons a r) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Fin.consEquiv fun _ => Fin n) F).symm

/-- A strand that moves up through the letters of an eigen vector. -/
theorem IsEigenWord.sum_chainUp {v : Rˣ} : ∀ {k : ℕ} {φ : (Fin (k + 1) → Fin n) → R},
    IsEigenWord v φ → ∀ (d : Fin n) (g : Fin k → Fin n),
      ∑ f, ∑ a, φ (Fin.snoc f a) * chainUp v k f a d g =
        (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k * φ (Fin.cons d g)
  | 0, φ, _, d, g => by
    simp only [chainUp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Fintype.sum_unique, pow_zero, one_mul]
    congr 1
    funext p
    fin_cases p
    rfl
  | k + 1, φ, hφ, d, g => by
    have ih := fun (c₀ : Fin n) (c : Fin n) =>
      IsEigenWord.sum_chainUp (k := k) (hφ.cons c₀) c (Fin.tail g)
    rw [sum_cons]
    have hstep : ∀ c₀ : Fin n, ∑ r : Fin k → Fin n, ∑ a,
        φ (Fin.snoc (Fin.cons c₀ r) a) * chainUp v (k + 1) (Fin.cons c₀ r) a d g =
        ∑ c, (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k *
          (φ (Fin.cons c₀ (Fin.cons c (Fin.tail g))) * rPos v c₀ c d (g 0)) := by
      intro c₀
      simp only [chainUp, Fin.tail_cons, Fin.cons_zero, ← Fin.cons_snoc_eq_snoc_cons,
        Finset.mul_sum, ← mul_assoc, ← ih]
      rw [Finset.sum_comm_cycle]
      exact Finset.sum_congr rfl fun c _ => by simp only [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun c₀ _ => hstep c₀]
    simp only [← Finset.mul_sum]
    rw [hφ.sum_rPos, Fin.cons_self_tail, ← mul_assoc, ← pow_succ]

/-- A strand that moves down through the letters of an eigen vector. -/
theorem IsEigenWord.sum_chainDown {v : Rˣ} : ∀ {k : ℕ} {φ : (Fin (k + 1) → Fin n) → R},
    IsEigenWord v φ → ∀ (g : Fin k → Fin n) (d : Fin n),
      ∑ a, ∑ f, φ (Fin.cons a f) * chainDown v k a f g d =
        (-(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R))) ^ k * φ (Fin.snoc g d)
  | 0, φ, _, g, d => by
    simp only [chainDown, mul_ite, mul_one, mul_zero, Fintype.sum_unique, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, pow_zero, one_mul]
    congr 1
    funext p
    fin_cases p
    rfl
  | k + 1, φ, hφ, g, d => by
    have hstep : ∀ c : Fin n, ∀ r : Fin k → Fin n, ∑ a, ∑ b,
        φ (Fin.cons a (Fin.cons b r)) * rPos v a b (g 0) c =
          -(↑(v⁻¹ ^ 2) * (↑(qParam n v)⁻¹ : R)) * φ (Fin.cons (g 0) (Fin.cons c r)) :=
      fun c r => hφ.sum_rPos r (g 0) c
    have ih := IsEigenWord.sum_chainDown (k := k) (hφ.cons (g 0)) (Fin.tail g) d
    rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail] at ih
    rw [pow_succ', mul_assoc, ← ih]
    simp only [Finset.mul_sum, ← mul_assoc, ← hstep, chainDown, sum_cons, Fin.tail_cons,
      Fin.cons_zero, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm_cycle, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]

/-- **The sign coefficients are an eigen vector.** -/
theorem isEigenWord_signCoeff (v : Rˣ) :
    IsEigenWord v (signCoeff (qParam n v) : (Fin n → Fin n) → R) := by
  intro i j hij w
  have hq : (qParam n v : R) * ↑(qParam n v)⁻¹ = 1 := Units.mul_inv _
  have h := congrArg (fun x => x w)
    (QuantumGroup.FRT.op_signVec (qParam n v) (u := i) (v := j) hij)
  have h2 := posOp_apply v i j (QuantumGroup.FRT.signVec (qParam n v) n) w
  rw [posOp, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul, h, Finsupp.neg_apply] at h2
  simp only [QuantumGroup.FRT.signVec_apply] at h2
  linear_combination -h2

/-- Moving the last letter to the front trades the inversions with it. -/
theorem inversions_cons_add {m : ℕ} (d : Fin (m + 1)) (g : Fin m → Fin (m + 1)) :
    inversions (Fin.cons d g : Fin (m + 1) → Fin (m + 1)) + (∑ i, if d < g i then 1 else 0) =
      inversions (Fin.snoc g d : Fin (m + 1) → Fin (m + 1)) + ∑ i, if g i < d then 1 else 0 := by
  classical
  have hcons : inversions (Fin.cons d g : Fin (m + 1) → Fin (m + 1)) =
      (∑ i, if g i < d then 1 else 0) + ∑ a, ∑ b, if a < b ∧ g b < g a then 1 else 0 := by
    simp only [inversions, Finset.card_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_succ, -Finset.sum_boole]
  have hsnoc : inversions (Fin.snoc g d : Fin (m + 1) → Fin (m + 1)) =
      (∑ a, ∑ b, if a < b ∧ g b < g a then 1 else 0) + ∑ i, if d < g i then 1 else 0 := by
    simp only [inversions, Finset.card_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_castSucc, Finset.sum_add_distrib, not_lt.2 (Fin.le_last _),
      -Finset.sum_boole]
  rw [hcons, hsnoc]
  ring

/-- **Moving the last letter to the front** multiplies a sign coefficient by the weight of a
turn. -/
theorem signCoeff_cons_eq {m : ℕ} (v : Rˣ) (d : Fin (m + 1)) (g : Fin m → Fin (m + 1)) :
    signCoeff (qParam (m + 1) v) (Fin.cons d g : Fin (m + 1) → Fin (m + 1)) =
      (loopWeight v d : R) *
        signCoeff (qParam (m + 1) v) (Fin.snoc g d : Fin (m + 1) → Fin (m + 1)) := by
  classical
  by_cases hinj : Function.Injective (Fin.cons d g : Fin (m + 1) → Fin (m + 1))
  · obtain ⟨hd, hg⟩ := Fin.cons_injective_iff.1 hinj
    have hinj' : Function.Injective (Fin.snoc g d : Fin (m + 1) → Fin (m + 1)) :=
      Fin.snoc_injective_iff.2 ⟨hg, hd⟩
    rw [QuantumGroup.FRT.signCoeff_of_injective _ hinj,
      QuantumGroup.FRT.signCoeff_of_injective _ hinj']
    let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    have h1 : (∑ i, if g i < d then 1 else 0) = d.val := by
      have h := e.sum_comp fun x => if x < d then 1 else 0
      rw [Fin.sum_univ_succ] at h
      simpa [e, Finset.sum_boole, Finset.filter_gt_eq_Iio] using h
    have h2 : (∑ i, if d < g i then 1 else 0) = m - d.val := by
      have h := e.sum_comp fun x => if d < x then 1 else 0
      rw [Fin.sum_univ_succ] at h
      simpa [e, Finset.sum_boole, Finset.filter_lt_eq_Ioi] using h
    have hI := inversions_cons_add d g
    rw [h1, h2] at hI
    have hd' := d.isLt
    have hq : (-(↑(qParam (m + 1) v)⁻¹ : R)) = ((-qParam (m + 1) v)⁻¹ : Rˣ) := by
      rw [inv_neg]; rfl
    rw [hq, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, loopWeight]
    refine congrArg Units.val ?_
    rw [← zpow_natCast, ← zpow_natCast, inv_zpow', inv_zpow', ← zpow_add]
    congr 1
    push_cast
    omega
  · have hinj' : ¬Function.Injective (Fin.snoc g d : Fin (m + 1) → Fin (m + 1)) := by
      rw [Fin.snoc_injective_iff]
      rw [Fin.cons_injective_iff] at hinj
      exact fun h => hinj ⟨h.2, h.1⟩
    rw [QuantumGroup.FRT.signCoeff_of_not_injective _ hinj,
      QuantumGroup.FRT.signCoeff_of_not_injective _ hinj', mul_zero]

end SLnSkein
