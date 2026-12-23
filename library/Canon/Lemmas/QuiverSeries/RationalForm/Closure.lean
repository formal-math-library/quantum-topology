import Canon.Lemmas.QuiverSeries.RationalForm.QuiverForm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# Families and sequences in quiver form

Quiver form survives handing a part of one class to another with the coefficient of a Pochhammer
symbol and multiplication by Pochhammer symbols. A family of two classes, such as the coefficients
`c j k / ((q²; q²)_k (q²; q²)_{j-k})` of the webs of a tangle, gives a sequence in quiver form
when it is summed over `k`.
-/

open Finset

namespace QuiverSeries

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ] {q a : K}

/-- Part of the class `s` is handed to the class `t`, weighted by a monomial and by the
coefficient of a q-Pochhammer symbol: the result is in quiver form. -/
theorem IsQuiverFamily.transfer (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    {F : (σ → ℕ) → K} (hF : IsQuiverFamily q a F) (s t : σ) {μ : (Option σ → ℕ) → K}
    (hμ : IsQuadMonomial q a μ) :
    IsQuiverFamily q a fun g => ∑ u ∈ range (g t + 1),
      μ (moveOut t g u) * (F (classSum (mergeInto s) (moveOut t g u)) *
        pochCoeff (q ^ 2) (u + moveOut t g u (some s)) u) := by
  have h := ((hF.split hq hq0 ha s).monomial_mul hq0 ha hμ).push (mergeInto t)
  simp only [sum_classFiber_mergeInto] at h
  exact h

/-- Quiver families survive multiplication by `(X; q²)_n`, for `n` the total of a class and `X` a
constant monomial times an even power of `q` with linear exponent. -/
theorem IsQuiverFamily.mul_qPochhammer (hq : ∀ n, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    {F : (σ → ℕ) → K} (hF : IsQuiverFamily q a F) (s₀ : σ) {L : (σ → ℕ) → ℤ} (hL : IsLinForm L)
    (e A c : ℤ) :
    IsQuiverFamily q a fun g =>
      F g * Ring.qPochhammer ((-1) ^ e * a ^ A * q ^ (c + 2 * L g)) (q ^ 2) (g s₀) := by
  have hp : ∀ n, 0 < n → (q ^ 2) ^ n ≠ 1 := fun n hn => by
    rw [← pow_mul]; exact hq _ (by omega)
  have hL' := hL.comp (isLinForm_classSum (mergeInto s₀))
  have hν : IsQuadMonomial q a fun g' : Option σ → ℕ =>
      ((-1) ^ e * a ^ A * q ^ (c + 2 * L (classSum (mergeInto s₀) g'))) ^ (g' none : ℤ) := by
    refine .mk ((IsLinForm.coord none).const_mul e) ((IsLinForm.coord none).const_mul A)
      ((IsQuadExp.lin ((IsLinForm.coord none).const_mul c)).add
        (IsQuadExp.twoMul hL' (IsLinForm.coord none))) fun g' => ?_
    rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    congr 2
    ring
  convert hF.transfer hq hq0 ha s₀ s₀ hν using 1
  funext g
  have hp' := qPochhammer_eq_sum_pochCoeff hp (A := K)
    ((-1) ^ e * a ^ A * q ^ (c + 2 * L g)) (g s₀)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hp'
  rw [hp', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hm : classSum (mergeInto s₀) (moveOut s₀ g u) = g := funext fun s => by
    have := mem_range.1 hu
    rw [classSum_mergeInto]
    by_cases hs : s = s₀
    · subst hs; simp [moveOut]; omega
    · simp [moveOut, hs]
  have hn : u + moveOut s₀ g u (some s₀) = g s₀ := by
    have := mem_range.1 hu
    simp [moveOut]; omega
  rw [hm, hn, show moveOut s₀ g u none = u from rfl, zpow_natCast]
  ring

/-- The rescaled and normalised family of a tangle: `c j k / ((q²; q²)_k (q²; q²)_{j-k})`, as a
function of the pair `k`, `j - k`. -/
noncomputable def tangleFamily (q : K) (c : ℕ → ℕ → K) (g : Fin 2 → ℕ) : K :=
  c (g 0 + g 1) (g 0) / (qPochhammerSelf (q ^ 2) (g 0) * qPochhammerSelf (q ^ 2) (g 1))

/-- A sequence in quiver form: its value at `r` is a quiver sum over the vectors of total `r`. -/
def IsQuiverSeq (q a : K) (P : ℕ → K) : Prop :=
  IsQuiverFamily q a fun g : Fin 1 → ℕ => P (g 0)

/-- A tangle family in quiver form, summed over `k`, is a sequence in quiver form. -/
theorem IsQuiverFamily.collapse {N : (Fin 2 → ℕ) → K} (hN : IsQuiverFamily q a N) :
    IsQuiverSeq q a fun r => ∑ k ∈ range (r + 1), N ![k, r - k] := by
  have h := hN.push fun _ => (0 : Fin 1)
  unfold IsQuiverSeq
  convert h using 1
  funext g
  have hsum : ∀ g' : Fin 2 → ℕ, classSum (fun _ => (0 : Fin 1)) g' 0 = g' 0 + g' 1 := fun g' => by
    simp [classSum, Fin.sum_univ_two]
  symm
  refine Finset.sum_nbij' (fun g' => g' 0) (fun k => ![k, g 0 - k]) (fun g' hg' => ?_)
    (fun k hk => ?_) (fun g' hg' => ?_) (fun k _ => rfl) (fun g' hg' => ?_)
  · have := congrFun (mem_classFiber.1 hg') 0
    rw [hsum] at this
    simp only [mem_range]; omega
  · refine mem_classFiber.2 (funext fun i => ?_)
    have := mem_range.1 hk
    rw [Fin.fin_one_eq_zero i, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  all_goals
    have := congrFun (mem_classFiber.1 hg') 0
    rw [hsum] at this
    have e : ![g' 0, g 0 - g' 0] = g' := funext fun i => by
      fin_cases i
      · rfl
      · simp; omega
  · exact e
  · rw [e]

/-- The trivial tangle, with coefficient one on `X[j, 0]`, is in quiver form. -/
theorem isQuiverFamily_trivial :
    IsQuiverFamily q a (tangleFamily q fun _ k => if k = 0 then 1 else 0) := by
  refine IsQuiverFamily.of_fintype (ι := Fin 1) (fun _ => (1 : Fin 2)) (μ := fun _ => 1) .one
    fun g => ?_
  simp only [tangleFamily]
  have hcs : ∀ d : Fin 1 → ℕ, classSum (fun _ => (1 : Fin 2)) d = ![0, d 0] := fun d =>
    funext fun i => by fin_cases i <;> simp [classSum]
  by_cases h0 : g 0 = 0
  · have hfib : classFiber (fun _ : Fin 1 => (1 : Fin 2)) g = {fun _ => g 1} := by
      ext d
      rw [mem_classFiber, mem_singleton, hcs]
      constructor
      · intro h
        funext i
        rw [Fin.fin_one_eq_zero i, ← h]
        simp
      · rintro rfl
        funext i
        fin_cases i
        · simpa using h0.symm
        · rfl
    simp [hfib, h0, quiverWeight]
  · have hfib : classFiber (fun _ : Fin 1 => (1 : Fin 2)) g = ∅ := by
      ext d
      simp only [mem_classFiber, hcs, notMem_empty, iff_false]
      intro h
      exact h0 (by rw [← h]; rfl)
    simp [hfib, h0]

end QuiverSeries
