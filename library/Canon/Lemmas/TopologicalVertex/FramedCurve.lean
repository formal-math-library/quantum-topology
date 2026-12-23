/-
The mirror curve of the framed vertex with one leg.
-/
import Canon.Lemmas.Homfly.TorusKnot.InsertionBase
import Canon.Lemmas.Homfly.TorusKnot.Recursion
import Canon.Lemmas.Homfly.TorusKnot.IsExpansion

/-!
# The framed curve with one branch point

The curve `x = log s - f log (1 - s)`, `y = log (1 - s)` is the case `λ = 0` of the recursion for
framed products.  For `f ∉ {0, 1}` it has the one ramification point `1 / (1 - f)`, and the
coefficients of its invariants in `ζ = e ^ x` are the expansion coefficients of the framed
products evaluated at `p_k ↦ - 1 / ς(k)`.

## Main definitions

* `TopologicalVertex.framedDx`, `TopologicalVertex.framedDy`,
  `TopologicalVertex.framedBranchPoint`.

## Main results

* `TopologicalVertex.exists_framedDeck`: the conjugation.
* `TopologicalVertex.framedCurveSetting`: the hypotheses of the recursion hold.
* `TopologicalVertex.testInvariant_framedCurve`: the coefficients of the invariants.
-/

noncomputable section

namespace TopologicalVertex

open Filter TopologicalRecursion Homfly.TorusKnot
open scoped Topology

/-- The differential of `x = log s - f log (1 - s)`. -/
def framedDx (f s : ℂ) : ℂ :=
  kern f 0 s / s

/-- The differential of `y = log (1 - s)`. -/
def framedDy (s : ℂ) : ℂ :=
  logDerivV 0 s / s

/-- The ramification point of `x`. -/
def framedBranchPoint (f : ℂ) : ℂ :=
  1 / (1 - f)

variable {f s : ℂ}

/-- The differential of `x` away from `0` and `1`. -/
theorem framedDx_eq (h0 : s ≠ 0) (h1 : s ≠ 1) : framedDx f s = 1 / s + f / (1 - s) := by
  have h : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  rw [framedDx, kern, logDerivV]
  field_simp
  ring

/-- The differential of `y` away from `0`. -/
theorem framedDy_eq (h0 : s ≠ 0) : framedDy s = -1 / (1 - s) := by
  rw [framedDy, logDerivV, zero_mul, zero_div, add_zero]
  field_simp

/-- The denominator vanishes at exactly one point away from `0` and `1`. -/
theorem eq_framedBranchPoint_iff (hf0 : f ≠ 0) (hf1 : f ≠ 1) :
    s = framedBranchPoint f ↔ s ≠ 0 ∧ s ≠ 1 ∧ (0 : ℂ) * s ≠ 1 ∧ kern f 0 s = 0 := by
  have h : (1 : ℂ) - f ≠ 0 := sub_ne_zero.2 (Ne.symm hf1)
  have key : s ≠ 1 → (kern f 0 s = 0 ↔ s = framedBranchPoint f) := fun h1 => by
    have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    rw [kern, logDerivV, zero_mul, zero_div, add_zero, framedBranchPoint, eq_div_iff h,
      ← sub_eq_zero]
    field_simp
    constructor <;> intro e <;> linear_combination -e
  have h1 : framedBranchPoint f ≠ 1 := fun e => hf0 (by
    rw [framedBranchPoint, div_eq_one_iff_eq h] at e
    linear_combination e)
  refine ⟨fun e => ⟨e ▸ one_div_ne_zero h, e ▸ h1, by simp, (key (e ▸ h1)).2 e⟩,
    fun hs => (key hs.2.1).1 hs.2.2.2⟩

/-- The ramification point is not `0`. -/
theorem framedBranchPoint_ne_zero (hf1 : f ≠ 1) : framedBranchPoint f ≠ 0 :=
  one_div_ne_zero (sub_ne_zero.2 (Ne.symm hf1))

/-- The ramification point is not `1`. -/
theorem framedBranchPoint_ne_one (hf0 : f ≠ 0) (hf1 : f ≠ 1) : framedBranchPoint f ≠ 1 :=
  ((eq_framedBranchPoint_iff hf0 hf1).1 rfl).2.1

/-- The differential of `x` is analytic away from `0` and `1`. -/
theorem analyticAt_framedDx (h0 : s ≠ 0) (h1 : s ≠ 1) : AnalyticAt ℂ (framedDx f) s :=
  analyticAt_kern_div h0 h1 (by simp)

/-- The zero of `dx` is simple. -/
theorem deriv_framedDx_branchPoint (hf0 : f ≠ 0) (hf1 : f ≠ 1) :
    deriv (framedDx f) (framedBranchPoint f) = (1 - f) ^ 3 / f := by
  set a := framedBranchPoint f with ha
  have h0 : a ≠ 0 := framedBranchPoint_ne_zero hf1
  have h1 : a ≠ 1 := framedBranchPoint_ne_one hf0 hf1
  have hev : framedDx f =ᶠ[𝓝 a] fun t => t⁻¹ + f * (1 - t)⁻¹ := by
    filter_upwards [eventually_ne_nhds h0, eventually_ne_nhds h1] with t t0 t1
    rw [framedDx_eq t0 t1]
    ring
  have hd : HasDerivAt (fun t : ℂ => t⁻¹ + f * (1 - t)⁻¹)
      (-(a ^ 2)⁻¹ + f * (-(-1) / (1 - a) ^ 2)) a :=
    (hasDerivAt_inv h0).fun_add
      ((((hasDerivAt_id a).const_sub 1).fun_inv (sub_ne_zero.2 (Ne.symm h1))).const_mul f)
  rw [hev.deriv_eq, hd.deriv]
  have h : (1 : ℂ) - f ≠ 0 := sub_ne_zero.2 (Ne.symm hf1)
  have h' : (1 : ℂ) - a = -f / (1 - f) := by
    rw [ha, framedBranchPoint]
    field_simp
    ring
  rw [h', ha, framedBranchPoint]
  field_simp
  ring

/-- **The conjugation at the ramification point.** -/
theorem exists_framedDeck (hf0 : f ≠ 0) (hf1 : f ≠ 1) :
    ∃ σ, IsDeckInvolution (framedDx f) (framedBranchPoint f) σ := by
  refine exists_isDeckInvolution
    (analyticAt_framedDx (framedBranchPoint_ne_zero hf1) (framedBranchPoint_ne_one hf0 hf1))
    ?_ ?_
  · rw [framedDx, ((eq_framedBranchPoint_iff hf0 hf1).1 rfl).2.2.2, zero_div]
  · rw [deriv_framedDx_branchPoint hf0 hf1]
    exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hf1))) hf0

/-- The differential of `y` is analytic away from `0` and `1`. -/
theorem analyticAt_framedDy (h0 : s ≠ 0) (h1 : s ≠ 1) : AnalyticAt ℂ framedDy s := by
  refine AnalyticAt.congr (f := fun t : ℂ => -1 / (1 - t)) ?_ ?_
  · exact analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.2 (Ne.symm h1))
  · filter_upwards [eventually_ne_nhds h0] with t ht
    exact (framedDy_eq ht).symm

/-- **The framed curve satisfies the hypotheses of the recursion.** -/
theorem framedCurveSetting (hf0 : f ≠ 0) (hf1 : f ≠ 1) {σ : ℂ → ℂ → ℂ}
    (hσ : IsDeckInvolution (framedDx f) (framedBranchPoint f) (σ (framedBranchPoint f))) :
    CurveSetting f 0 (framedDx f) framedDy {framedBranchPoint f} σ
      (expansionCoeff f 1 0) (insertionCoeff f 1 0) where
  ne_zero := hf0
  ne_one := zero_ne_one
  nondegenerate := Or.inr hf1
  mem_iff s := by rw [Finset.mem_singleton, eq_framedBranchPoint_iff hf0 hf1]
  deck a ha := by rw [Finset.mem_singleton.1 ha]; exact hσ
  deck_kern a ha := by rw [Finset.mem_singleton.1 ha]; exact hσ
  analyticAt_dy a ha := by
    rw [Finset.mem_singleton.1 ha]
    exact analyticAt_framedDy (framedBranchPoint_ne_zero hf1) (framedBranchPoint_ne_one hf0 hf1)
  dy_ne_zero a ha := by
    rw [Finset.mem_singleton.1 ha, framedDy_eq (framedBranchPoint_ne_zero hf1)]
    exact div_ne_zero (neg_ne_zero.2 one_ne_zero)
      (sub_ne_zero.2 (Ne.symm (framedBranchPoint_ne_one hf0 hf1)))
  logBranch a ha := by
    rw [Finset.mem_singleton.1 ha]
    have h0 := framedBranchPoint_ne_zero hf1
    obtain ⟨L, hL, hL', hv⟩ := exists_valueDiff_eq_sub
      (analyticAt_framedDy h0 (framedBranchPoint_ne_one hf0 hf1))
    refine ⟨L, hL, ?_, ?_⟩
    · filter_upwards [hL', eventually_ne_nhds h0] with t ht t0
      rw [ht, framedDy, mul_div_cancel₀ _ t0]
    · have hpair : Tendsto (fun z => (z, σ (framedBranchPoint f) z))
          (𝓝 (framedBranchPoint f)) (𝓝 (framedBranchPoint f, framedBranchPoint f)) := by
        have hc := hσ.2.1.continuousAt.tendsto
        rw [hσ.1] at hc
        exact tendsto_id.prodMk_nhds hc
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hpair.eventually hv)] with z hz
      rw [hz, framedDx]
  expansion := isExpansion (isInsertionBase hf0) hf0 1 0

/-- **The coefficients of the invariants of the framed curve** at the exponents `m, K` of `ζ` are
up to sign the expansion coefficients at `λ = 0`. -/
theorem testInvariant_framedCurve (hf0 : f ≠ 0) (hf1 : f ≠ 1) {σ : ℂ → ℂ → ℂ}
    (hσ : IsDeckInvolution (framedDx f) (framedBranchPoint f) (σ (framedBranchPoint f)))
    {g n : ℕ} (h : 2 ≤ 2 * g + n) (m : ℕ+) (K : Fin n → ℕ+) :
    testInvariant (framedDx f) framedDy {framedBranchPoint f} σ g (n + 1)
        (coordTests f 0 (Fin.cons m K)) =
      (-1) ^ (n + 1) * expansionCoeff f 1 0 g m (List.ofFn K) :=
  (framedCurveSetting hf0 hf1 hσ).testInvariant_coordTests_eq h m K

end TopologicalVertex
