/-
Scaling the second function of a spectral curve.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.Structure
import Canon.Lemmas.RefinedNotions.TopologicalRecursion.GenusZeroScaling
import Canon.Lemmas.StatementNotions.EynardOrantin.Unique

/-!
# Scaling the second function of a spectral curve

Borot and Eynard, p. 23: if `v du` is replaced by `c v du`, then `ω^h_n` is multiplied by
`c ^ (2 - 2 h - n)`.  The number `c = -1` belongs to the functions `m` and `1 / ℓ`, and to the
recursion kernel with the other sign.

## Main results

* `RefinedNotions.TopologicalRecursion.form_smul`: the forms for `c v du`.
* `RefinedNotions.TopologicalRecursion.form_eq_of_inv`: the forms for `m` and `1 / ℓ` are
  `(-1) ^ n ω^h_n`.
-/

noncomputable section

open Filter TopologicalRecursion EynardOrantin EynardOrantin.SpectralCurve
open Supplements Supplements.RamifiedRoot
open scoped Topology Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ x' ℓ' : X → ℂ} {A B : Fin g → ℝ → X} {d d' : ℕ}

/-- The terms of the recursion at a ramification point are meromorphic. -/
theorem meromorphicAt_recursion (S : SpectralCurve x ℓ A B d) {a : X} (ha : a ∈ S.ramification)
    {h n : ℕ} {p : Fin (n + 1) → X} (hp : ∀ i, p i ∉ S.ramification) :
    MeromorphicAt (fun z => S.kernel a (p 0) z * deriv (S.conj a) z *
      chartCoeff₂ (bracket S h (Fin.tail p)) a z (S.conj a z)) (extChartAt 𝓘(ℂ) a a) := by
  have h1 {P : Type _} {s : Set P} {V : Submodule ℂ (P → ℂ)} {c : ℂ} {F : ℂ → P → ℂ}
      (hF : HasExpansion s V c F) {q : P} (hq : q ∈ s) : MeromorphicAt (F · q) c := by
    obtain ⟨m, f, v, hf, -, hr⟩ := hF 0
    obtain ⟨r, hr, h2⟩ := hr q hq
    refine MeromorphicAt.congr (f := fun z => ∑ j, f j z * v j q + (z - c) ^ 0 * r z) ?_
      (h2.mono fun z hz => hz.symm)
    simp only [pow_zero, one_mul]
    exact (MeromorphicAt.fun_sum fun j _ => (hf j).fun_mul (.const _ _)).fun_add hr.meromorphicAt
  exact ((h1 (hasExpansion_kernel ha (0 : Fin (n + 1))) hp).fun_mul
    (S.isDeckInvolution_conj a ha).2.1.deriv.meromorphicAt).fun_mul
      (h1 (hasExpansion_bracket ha fun h' n' _ h2 => exists_form_eq S h2) hp)

/-- If `v` is replaced by `c v`, then `ω^h_n` is multiplied by `c ^ (2 - 2 h - n)`. -/
theorem form_smul {S : SpectralCurve x ℓ A B d} {S' : SpectralCurve x' ℓ' A B d'} {c : ℂ}
    (hc : c ≠ 0) (hdu : S'.du = S.du) (hdv : S'.dv = c • S.dv) {h n : ℕ} (hn : 2 ≤ 2 * h + n)
    {p : Fin n → X} (hp : ∀ i, p i ∉ S.ramification)
    (hp' : 2 * h + n = 2 → Function.Injective p) :
    S'.form h n p = c ^ (2 - 2 * h - n : ℤ) * S.form h n p := by
  have hR : S'.ramification = S.ramification := Finset.ext fun a => by
    rw [S.mem_ramification, S'.mem_ramification]
    show 0 < meromorphicOrderAt (chartCoeff S'.du a) _ ↔
      0 < meromorphicOrderAt (chartCoeff S.du a) _
    rw [hdu]
  have hB : ∀ q r, q ≠ r → S'.bergman q r = S.bergman q r := fun q r h =>
    FurtherTheory.Marking.eq_of_isNormalised S.isNormalised S'.isNormalised h
  induction hL : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | _ L ih =>
  rcases n with _ | n
  · rw [form.eq_1, form.eq_1, mul_zero]
  by_cases h1 : h = 0 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h1
    rw [form.eq_3, form.eq_3, hB _ _ ((hp' rfl).ne zero_ne_one)]
    simp
  rw [form.eq_4 _ _ _ _ (fun _ h h' => by omega) (fun _ h h' _ => h1 ⟨h, by omega⟩),
    form.eq_4 _ _ _ _ (fun _ h h' => by omega) (fun _ h h' _ => h1 ⟨h, by omega⟩), hR,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => (residue_congr ?_).trans
    (residue_const_mul (meromorphicAt_recursion S ha hp (h := h)) _)
  have hσ := S.isDeckInvolution_conj a ha
  have hσ' : IsDeckInvolution (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) (S'.conj a) := by
    rw [← hdu]
    exact S'.isDeckInvolution_conj a (hR ▸ ha)
  have hne : Tendsto (S.conj a) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) (𝓝[≠] (extChartAt 𝓘(ℂ) a a)) := by
    have h2 := hσ.2.1.continuousAt.tendsto
    rw [hσ.1] at h2
    exact tendsto_nhdsWithin_iff.2 ⟨h2.mono_left nhdsWithin_le_nhds,
      hσ.eventually_ne.mono fun z hz => hz.2⟩
  have hF := EynardOrantin.eventually_symm_notMem
    ((Set.finite_range p).union S.ramification.finite_toSet) a
  have hpa : p 0 ≠ a := fun h => hp 0 (h ▸ ha)
  have hlim : Tendsto (fun z => (S.conj a z, z)) (𝓝[≠] (extChartAt 𝓘(ℂ) a a))
      (𝓝 (extChartAt 𝓘(ℂ) a a, extChartAt 𝓘(ℂ) a a)) :=
    (hne.mono_right nhdsWithin_le_nhds).prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have htarget := extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a
  filter_upwards [hF, hne.eventually hF, hσ.eventually_ne, mem_nhdsWithin_of_mem_nhds htarget,
    hne.eventually (mem_nhdsWithin_of_mem_nhds htarget), mem_nhdsWithin_of_mem_nhds
      (hσ.eventually_eq hσ').eventually_nhds,
    hlim.eventually (eventually_chartIntegral_congr hpa fun q hq => hB (p 0) q hq.symm)]
    with z hz hz' hzσ hzt hzt' hσz hk
  have hσz' : S'.conj a =ᶠ[𝓝 z] S.conj a := hσz
  have hsymm : (extChartAt 𝓘(ℂ) a).symm z ≠ (extChartAt 𝓘(ℂ) a).symm (S.conj a z) := fun h =>
    hzσ.1 ((extChartAt 𝓘(ℂ) a).symm.injOn hzt' hzt h.symm)
  have hker : S'.kernel a (p 0) z = c⁻¹ * S.kernel a (p 0) z := by
    have h2 : chartIntegral S'.dv a (S.conj a z) z = c * chartIntegral S.dv a (S.conj a z) z := by
      rw [hdv, chartIntegral, chartIntegral, mul_left_comm]
      refine congrArg _ ((intervalIntegral.integral_congr fun t _ => mul_assoc c _ _).trans
        (intervalIntegral.integral_const_mul c _))
    rw [SpectralCurve.kernel, SpectralCurve.kernel, hσz'.self_of_nhds, hk, hdu, h2]
    field_simp
  have hbr : chartCoeff₂ (bracket S' h (Fin.tail p)) a z (S.conj a z) =
      c ^ (2 - 2 * h - n : ℤ) * chartCoeff₂ (bracket S h (Fin.tail p)) a z (S.conj a z) := by
    have hmem : ∀ {q : X}, q ∉ Set.range p ∪ S.ramification →
        q ∉ S.ramification ∧ ∀ i, q ≠ p i :=
      fun h => ⟨fun h' => h (Or.inr h'), fun i h' => h (Or.inl ⟨i, h'.symm⟩)⟩
    obtain ⟨h2, h3⟩ := hmem hz
    obtain ⟨h2', h3'⟩ := hmem hz'
    simp only [chartCoeff₂, chartCoeff]
    rw [← mul_assoc, ← mul_assoc]
    refine congrArg (· * _ * _) ?_
    generalize (extChartAt 𝓘(ℂ) a).symm z = q at h2 h3 hsymm
    generalize (extChartAt 𝓘(ℂ) a).symm (S.conj a z) = q' at h2' h3' hsymm
    have hsub : ∀ (k : ℕ) (J : Finset (Fin n)) (r : X), r ∉ S.ramification → (∀ i, r ≠ p i) →
        2 * k + (J.card + 1) < L → 2 ≤ 2 * k + (J.card + 1) →
          S'.form k (J.card + 1) (Fin.cons r (J.subtuple (Fin.tail p))) =
            c ^ (2 - 2 * k - (J.card + 1 : ℕ) : ℤ) *
              S.form k (J.card + 1) (Fin.cons r (J.subtuple (Fin.tail p))) :=
      fun k J r hr hr' hL h => ih _ hL h (Fin.cases hr fun i => hp _) (fun h => by
        have : Subsingleton (Fin J.card) := Fin.subsingleton_iff_le_one.2 (by omega)
        exact Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hr' _ hi.symm,
          Function.injective_of_subsingleton _⟩) rfl
    rw [RamifiedRoot.bracket, RamifiedRoot.bracket, mul_add, Finset.mul_sum]
    congr 1
    · split_ifs with h0
      · rw [mul_zero]
      · rw [ih _ (by omega) (by omega) (Fin.cases h2 (Fin.cases h2' fun i => hp _))
          (fun h => ?_) rfl,
          show (2 - 2 * ((h - 1 : ℕ) : ℤ) - (n + 2 : ℕ) : ℤ) = 2 - 2 * h - n by omega]
        obtain rfl : n = 0 := by omega
        have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
        exact Fin.cons_injective_iff.2
          ⟨fun ⟨i, hi⟩ => hsymm (by rw [← hi, Fin.fin_one_eq_zero i]; rfl),
            Function.injective_of_subsingleton _⟩
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs with h0
      · rw [mul_zero]
      · have hk := k.isLt
        have hJ : J.card + Jᶜ.card = n := by simp
        rw [hsub _ _ _ h2 h3 (by omega) (by omega), hsub _ _ _ h2' h3' (by omega) (by omega),
          mul_mul_mul_comm, ← zpow_add₀ hc]
        congr 2
        omega
  refine (congrArg (S'.kernel a (p 0) z * deriv (S'.conj a) z * ·)
    (congrArg (chartCoeff₂ (bracket S' h (Fin.tail p)) a z) hσz'.self_of_nhds)).trans ?_
  rw [hbr, hker, hσz'.deriv_eq,
    show (2 - 2 * h - n : ℤ) = 2 - 2 * h - (n + 1 : ℕ) + 1 by push_cast; ring, zpow_add_one₀ hc]
  field_simp

/-- On the curve with the functions `m` and `1 / ℓ`, where `-v` takes the place of `v`, the recursion
gives the forms `(-1) ^ n ω^h_n`. -/
theorem form_eq_of_inv {S : SpectralCurve x ℓ A B d} {S' : SpectralCurve x ℓ⁻¹ A B d} {h n : ℕ}
    (hn : 2 ≤ 2 * h + n) {p : Fin n → X} (hp : ∀ i, p i ∉ S.ramification)
    (hp' : 2 * h + n = 2 → Function.Injective p) :
    S'.form h n p = (-1) ^ n * S.form h n p := by
  have hdv : S'.dv = (-1 : ℂ) • S.dv := funext fun p =>
    congrFun (logDeriv_inv_eq_neg (ℓ ∘ (extChartAt 𝓘(ℂ) p).symm)) _
  rw [form_smul (S := S) (S' := S') (neg_ne_zero.2 one_ne_zero) rfl hdv hn hp hp',
    show (2 - 2 * h - n : ℤ) = 2 * (1 - h - n) + n by ring, zpow_add₀ (by norm_num), zpow_mul,
    zpow_natCast]
  norm_num

end RefinedNotions.TopologicalRecursion
