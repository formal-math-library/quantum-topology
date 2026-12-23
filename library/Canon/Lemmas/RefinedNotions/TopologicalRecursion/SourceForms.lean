/-
The forms of the topological recursion and the factor in the recursion kernel.
-/
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.Scaling

/-!
# The recursion of Borot and Eynard with a free factor in its kernel

Borot and Eynard give the recursion kernel the factor `-1/2`.  With another factor `c` the recursion
gives `(-2c)^(2h-2+n)` times the forms, so that the factor `1/2` gives `(-1)^n` times them.

## Main definition

* `RefinedNotions.TopologicalRecursion.IsRecursive`: a family of forms that obeys this recursion.

## Main results

* `RefinedNotions.TopologicalRecursion.IsRecursive.eq_form`: the forms for the factor `-1/2` of the
  page.
* `RefinedNotions.TopologicalRecursion.IsRecursive.eq_neg_one_pow_smul`: those for the factor `1/2`.
-/

noncomputable section

open Filter TopologicalRecursion EynardOrantin EynardOrantin.SpectralCurve
open Supplements Supplements.RamifiedRoot
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {d : ℕ}

/-- The terms in the brackets of the recursion for `ω^h_(n+1)`, at two conjugate points `q`, `q'`
and the other points `p`: `ω^(h-1)_(n+2)(q, q', p)` and the products of `ω^k(q, p_J)` and
`ω^(h-k)(q', p_K)` without a factor `ω^0_1`, where `J` and `K` split the points `p`. -/
def recursionTerms (ω : (h n : ℕ) → (Fin n → X) → ℂ) (h : ℕ) {n : ℕ} (p : Fin n → X) (q q' : X) :
    ℂ :=
  (if h = 0 then 0 else ω (h - 1) (n + 2) (Fin.cons q (Fin.cons q' p))) +
    ∑ k : Fin (h + 1), ∑ J : Finset (Fin n),
      if (k.1 = 0 ∧ J.card = 0) ∨ (k.1 = h ∧ J.card = n) then 0 else
        ω k (J.card + 1) (Fin.cons q (J.subtuple p)) *
          ω (h - k) (Jᶜ.card + 1) (Fin.cons q' (Jᶜ.subtuple p))

/-- The family `ω h n` of forms in `n` points obeys the recursion of Borot and Eynard on the curve
of `S` whose kernel has the factor `c`.  It starts with the Bergman kernel `ω^0_2`, and for
`2h - 2 + n > 0` the form `ω^h_n` is the sum over the ramification points of the residues of the
terms in brackets times `c ∫ B / ((v(p) - v(p̄)) du(p))`, where the Bergman kernel `B` is integrated
from the conjugate point `p̄` to `p`.

See more: borot-eynard-all-order-asymptotics p.21
See more: borot-eynard-all-order-asymptotics p.20
Convention: the factor is `-1/2` on p.20. -/
structure IsRecursive (S : SpectralCurve x ℓ A B d) (c : ℂ) (ω : (h n : ℕ) → (Fin n → X) → ℂ) :
    Prop where
  /-- The form `ω^0_2` is the Bergman kernel. -/
  bergman : ∀ p, ω 0 2 p = S.bergman (p 0) (p 1)
  /-- The recursion. -/
  recursion : ∀ h n, 1 < 2 * h + n → ∀ p : Fin (n + 1) → X, (∀ i, p i ∉ S.ramification) →
    ω h (n + 1) p = ∑ a ∈ S.ramification, residue (fun z =>
      c * chartIntegral (S.bergman (p 0)) a (S.conj a z) z /
          (chartIntegral S.dv a (S.conj a z) z * chartCoeff S.du a z) * deriv (S.conj a) z *
        chartCoeff₂ (recursionTerms ω h (Fin.tail p)) a z (S.conj a z)) (extChartAt 𝓘(ℂ) a a)

variable {S : SpectralCurve x ℓ A B d} {c : ℂ} {ω : (h n : ℕ) → (Fin n → X) → ℂ}

/-- The recursion with the factor `c`, if all forms of lower level are multiples of those of `S`. -/
theorem sum_residue_eq {h n : ℕ} (hn : 1 < 2 * h + n)
    (hω : ∀ (k m : ℕ) (P : Fin (m + 1) → X), (∀ i, P i ∉ S.ramification) → 1 ≤ 2 * k + m →
      2 * k + m < 2 * h + n → ω k (m + 1) P = (-2 * c) ^ (2 * k + m - 1) * S.form k (m + 1) P)
    {p : Fin (n + 1) → X} (hp : ∀ i, p i ∉ S.ramification) :
    ∑ a ∈ S.ramification, residue (fun z =>
      c * chartIntegral (S.bergman (p 0)) a (S.conj a z) z /
          (chartIntegral S.dv a (S.conj a z) z * chartCoeff S.du a z) * deriv (S.conj a) z *
        chartCoeff₂ (recursionTerms ω h (Fin.tail p)) a z (S.conj a z)) (extChartAt 𝓘(ℂ) a a) =
      (-2 * c) ^ (2 * h + n - 1) * S.form h (n + 1) p := by
  rw [form.eq_4 _ _ _ _ (fun _ h h' => by omega) (fun _ h h' _ => by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => (residue_congr ?_).trans
    (residue_const_mul (meromorphicAt_recursion S ha hp (h := h)) _)
  have hσ := S.isDeckInvolution_conj a ha
  have hne : Tendsto (S.conj a) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) := by
    have h2 := hσ.2.1.continuousAt.tendsto
    rw [hσ.1] at h2
    exact tendsto_nhdsWithin_iff.2 ⟨h2.mono_left nhdsWithin_le_nhds,
      hσ.eventually_ne.mono fun z hz => hz.2⟩
  have hF := EynardOrantin.eventually_symm_notMem S.ramification.finite_toSet a
  filter_upwards [hF, hne.eventually hF] with z hz hz'
  have hbr : chartCoeff₂ (recursionTerms ω h (Fin.tail p)) a z (S.conj a z) =
      (-2 * c) ^ (2 * h + n - 2) * chartCoeff₂ (bracket S h (Fin.tail p)) a z (S.conj a z) := by
    simp only [chartCoeff₂, chartCoeff]
    rw [← mul_assoc, ← mul_assoc]
    refine congrArg (· * _ * _) ?_
    generalize (extChartAt 𝓘(ℂ) a).symm z = q at hz
    generalize (extChartAt 𝓘(ℂ) a).symm (S.conj a z) = q' at hz'
    rw [RamifiedRoot.bracket, recursionTerms, mul_add, Finset.mul_sum]
    congr 1
    · split_ifs with h0
      · rw [mul_zero]
      · rw [hω (h - 1) (n + 1) _ (Fin.cases hz (Fin.cases hz' fun i => hp _)) (by omega)
          (by omega), show 2 * (h - 1) + (n + 1) - 1 = 2 * h + n - 2 by omega]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs with h0
      · rw [mul_zero]
      · have hk := k.isLt
        have hJ : J.card + Jᶜ.card = n := by simp
        rw [hω k J.card _ (Fin.cases hz fun i => hp _) (by omega) (by omega),
          hω (h - k) Jᶜ.card _ (Fin.cases hz' fun i => hp _) (by omega) (by omega),
          mul_mul_mul_comm, ← pow_add]
        congr 2
        omega
  rw [hbr, SpectralCurve.kernel, show 2 * h + n - 1 = 2 * h + n - 2 + 1 by omega, pow_succ]
  ring

/-- The forms of the recursion whose kernel has the factor `c`. -/
theorem IsRecursive.eq_pow_mul (hω : IsRecursive S c ω) {h n : ℕ} (hn : 1 ≤ 2 * h + n)
    {p : Fin (n + 1) → X} (hp : ∀ i, p i ∉ S.ramification) :
    ω h (n + 1) p = (-2 * c) ^ (2 * h + n - 1) * S.form h (n + 1) p := by
  induction hL : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | _ L ih =>
  subst hL
  by_cases h1 : h = 0 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [form.eq_3, hω.bergman]
    simp
  · rw [hω.recursion h n (by omega) p hp]
    exact sum_residue_eq (by omega) (fun k m P hP h2 h3 => ih _ h3 h2 hP rfl) hp

/-- There are such forms for every factor. -/
theorem isRecursive (S : SpectralCurve x ℓ A B d) (c : ℂ) :
    IsRecursive S c fun h n => (-2 * c) ^ (2 * h + n - 2) • S.form h n where
  bergman p := by simp [form.eq_3]
  recursion h n hn p hp := (sum_residue_eq hn (fun k m P _ _ _ => rfl) hp).symm

/-- With the factor `-1/2` of the page the forms are `S.form`. -/
theorem IsRecursive.eq_form (hω : IsRecursive S (-1 / 2) ω) {h n : ℕ} (hn : 1 ≤ 2 * h + n)
    {p : Fin (n + 1) → X} (hp : ∀ i, p i ∉ S.ramification) :
    ω h (n + 1) p = S.form h (n + 1) p := by
  rw [hω.eq_pow_mul hn hp]
  norm_num

/-- With the factor `1/2` they are `(-1)^n S.form h n`. -/
theorem IsRecursive.eq_neg_one_pow_smul (hω : IsRecursive S (1 / 2) ω) {h n : ℕ}
    (hn : 1 ≤ 2 * h + n) {p : Fin (n + 1) → X} (hp : ∀ i, p i ∉ S.ramification) :
    ω h (n + 1) p = ((-1 : ℂ) ^ (n + 1) • S.form h (n + 1)) p := by
  rw [hω.eq_pow_mul hn hp, Pi.smul_apply, smul_eq_mul, show (-2 * (1 / 2) : ℂ) = -1 by norm_num]
  refine congrArg (· * _) ?_
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * h + n - 1 := ⟨_, rfl⟩
  rw [← hm]
  have h1 : (-1 : ℂ) ^ (m + 2) = (-1) ^ (2 * h + (n + 1)) := by
    rw [show m + 2 = 2 * h + (n + 1) by omega]
  simpa [pow_add, pow_mul] using h1

end RefinedNotions.TopologicalRecursion
