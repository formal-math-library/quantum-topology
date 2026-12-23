/-
The recursion from the linear and the quadratic loop equation at a ramification point.
-/
import Canon.Lemmas.TopologicalRecursion.Existence
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Loop equations at a ramification point

Let `a` be a simple zero of `dx` with conjugation `σ`.  A differential `w` with `w + σ^* w`
holomorphic at `a` (linear loop equation) and a bracket that is `c (y - y ∘ σ) dx w` up to a
holomorphic quadratic differential vanishing at `a` (quadratic loop equation) give as the residue
of the recursion `- c` times the residue of `w` against the test function.

## Main results

* `TopologicalRecursion.IsDeckInvolution.exists_valueDiff_eq`: `y - y ∘ σ` has a simple zero.
* `TopologicalRecursion.IsDeckInvolution.residue_kernel_mul`: the residue of the recursion.
* `TopologicalRecursion.testInvariant_cons_pointTest_eq`: loop equations determine the invariants.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology

variable {dx dy σ : ℂ → ℂ} {a : ℂ}

/-- The difference of `y` at conjugate points has a simple zero where `dy` does not vanish. -/
theorem IsDeckInvolution.exists_valueDiff_eq (hσ : IsDeckInvolution dx a σ)
    (hdy : AnalyticAt ℂ dy a) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a = 2 * dy a ∧
      ∀ᶠ z in 𝓝 a, valueDiff dy z (σ z) = (z - a) * u z := by
  obtain ⟨hσa, hσan, hσd, -⟩ := hσ
  obtain ⟨G, hG, hG', hGe⟩ := exists_valueDiff_eq_sub hdy
  set D : ℂ → ℂ := fun z => G z - G (σ z) with hDdef
  have hD : AnalyticAt ℂ D a := hG.sub (AnalyticAt.fun_comp (by rwa [hσa]) hσan)
  have hGa : HasDerivAt G (dy a) a := by
    rw [← hG'.self_of_nhds]
    exact hG.differentiableAt.hasDerivAt
  have hDd : HasDerivAt D (dy a - dy a * -1) a :=
    hGa.fun_sub (hGa.comp_of_eq a (hσd ▸ hσan.differentiableAt.hasDerivAt) hσa.symm)
  refine ⟨dslope D a, analyticAt_dslope_self hD, ?_, ?_⟩
  · rw [dslope_same, hDd.deriv]
    ring
  have hlim : Tendsto (fun z => (z, σ z)) (𝓝 a) (𝓝 (a, a)) := by
    have := hσan.continuousAt.tendsto
    rw [hσa] at this
    exact tendsto_id.prodMk_nhds this
  filter_upwards [hlim.eventually hGe] with z hz
  rw [hz, ← smul_eq_mul, sub_smul_dslope]
  simp [hDdef, hσa]

/-- **The residue of the recursion** from the two loop equations at `a`. -/
theorem IsDeckInvolution.residue_kernel_mul (hσ : IsDeckInvolution dx a σ)
    (hdx : AnalyticAt ℂ dx a) (h0 : dx a = 0) (h1 : deriv dx a ≠ 0) (hdy : AnalyticAt ℂ dy a)
    (hy : dy a ≠ 0) {e w B h t : ℂ → ℂ} {c : ℂ} (he : AnalyticAt ℂ e a) (hw : MeromorphicAt w a)
    (hh : AnalyticAt ℂ h a) (hlin : ∀ᶠ z in 𝓝[≠] a, w z + w (σ z) * deriv σ z = h z)
    (ht : AnalyticAt ℂ t a) (ht0 : t a = 0)
    (hquad : ∀ᶠ z in 𝓝[≠] a,
      B z * deriv σ z = c * (valueDiff dy z (σ z) * dx z * w z) + t z) :
    residue (fun z => (e (σ z) - e z) / (2 * (valueDiff dy z (σ z) * dx z)) * deriv σ z * B z) a =
      -c * residue (fun z => e z * w z) a := by
  obtain ⟨u, hu, hua, hue⟩ := hσ.exists_valueDiff_eq hdy
  obtain ⟨hσa, hσan, hσd, -⟩ := hσ
  have heσ : AnalyticAt ℂ (fun z => e (σ z)) a := AnalyticAt.fun_comp (by rwa [hσa]) hσan
  have hu0 : u a ≠ 0 := by simp [hua, hy]
  have hx0 : dslope dx a a ≠ 0 := by rwa [dslope_same]
  set r : ℂ → ℂ := fun z => dslope (fun z => e (σ z) - e z) a z * dslope t a z /
      (2 * (u z * dslope dx a z)) with hrdef
  have hr : AnalyticAt ℂ r a :=
    ((analyticAt_dslope_self (heσ.fun_sub he)).mul (analyticAt_dslope_self ht)).div
      (analyticAt_const.mul (hu.mul (analyticAt_dslope_self hdx)))
      (mul_ne_zero two_ne_zero (mul_ne_zero hu0 hx0))
  have hew : MeromorphicAt (fun z => e z * w z) a := he.meromorphicAt.fun_mul hw
  have heσw : MeromorphicAt (fun z => e (σ z) * w z) a := heσ.meromorphicAt.fun_mul hw
  have hσne : deriv σ a ≠ 0 := by simp [hσd]
  have hcomp : MeromorphicAt (fun z => e (σ z) * w (σ z) * deriv σ z) a := by
    have h := MeromorphicAt.comp_analyticAt (g := σ) (x := a) (by rwa [hσa]) hσan
      (f := fun z => e z * w z)
    exact h.mul hσan.deriv.meromorphicAt
  have key : residue (fun z => e (σ z) * w z) a = -residue (fun z => e z * w z) a := by
    have hz : residue (fun z => e (σ z) * h z) a = 0 :=
      residue_eq_zero_of_analyticAt (heσ.mul hh)
    have hsub : residue (fun z => e (σ z) * w z) a =
        residue (fun z => e (σ z) * h z - e (σ z) * w (σ z) * deriv σ z) a := by
      refine residue_congr ?_
      filter_upwards [hlin] with z hz
      rw [← hz]
      ring
    rw [hsub, residue_sub (heσ.fun_mul hh).meromorphicAt hcomp, hz,
      residue_comp_mul_deriv (f := fun z => e z * w z) hσan hσa hσne hew, zero_sub]
  have hmain : (fun z => (e (σ z) - e z) / (2 * (valueDiff dy z (σ z) * dx z)) * deriv σ z * B z)
      =ᶠ[𝓝[≠] a] fun z => c / 2 * (e (σ z) * w z - e z * w z) + r z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hue, hquad,
      mem_nhdsWithin_of_mem_nhds (hu.continuousAt.eventually_ne hu0),
      mem_nhdsWithin_of_mem_nhds ((analyticAt_dslope_self hdx).continuousAt.eventually_ne hx0),
      self_mem_nhdsWithin] with z hzu hzq hzu0 hzx0 (hza : z ≠ a)
    have hdxz : dx z = (z - a) * dslope dx a z := by
      rw [← smul_eq_mul, sub_smul_dslope, h0, sub_zero]
    have htz : t z = (z - a) * dslope t a z := by
      rw [← smul_eq_mul, sub_smul_dslope, ht0, sub_zero]
    have hez : e (σ z) - e z = (z - a) * dslope (fun z => e (σ z) - e z) a z := by
      rw [← smul_eq_mul, sub_smul_dslope]
      simp [hσa]
    have hne : z - a ≠ 0 := sub_ne_zero.2 hza
    rw [mul_assoc, mul_comm (deriv σ z), hzq, hzu, hdxz, htz, hrdef,
      show e (σ z) * w z - e z * w z = (e (σ z) - e z) * w z by ring, hez]
    field_simp
  rw [residue_congr hmain,
    residue_add ((MeromorphicAt.const (c / 2) a).fun_mul (heσw.fun_sub hew)) hr.meromorphicAt,
    residue_eq_zero_of_analyticAt hr, residue_const_mul (heσw.fun_sub hew), residue_sub heσw hew,
    key]
  ring

/-- **Loop equations determine the invariants**: a function that has poles only at `R`, vanishes
at infinity and satisfies the linear loop equation, together with the bracket the quadratic one,
gives the invariant at a point as `- c` times its value. -/
theorem testInvariant_cons_pointTest_eq {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    (hdx : ∀ a ∈ R, AnalyticAt ℂ dx a) (hdx0 : ∀ a ∈ R, dx a = 0)
    (hdx1 : ∀ a ∈ R, deriv dx a ≠ 0) (hdy : ∀ a ∈ R, AnalyticAt ℂ dy a)
    (hdy0 : ∀ a ∈ R, dy a ≠ 0) (hσ : ∀ a ∈ R, IsDeckInvolution dx a (σ a)) {g n : ℕ}
    (hlevel : 2 ≤ 2 * g + n) (E : Fin n → ℂ → ℂ) {w : ℂ → ℂ} {c : ℂ}
    (hw : ∀ p ∉ R, AnalyticAt ℂ w p) (hwR : ∀ a ∈ R, MeromorphicAt w a)
    (hw0 : Tendsto w (cocompact ℂ) (𝓝 0))
    (hlin : ∀ a ∈ R, ∃ h, AnalyticAt ℂ h a ∧
      ∀ᶠ z in 𝓝[≠] a, w z + w (σ a z) * deriv (σ a) z = h z)
    (hquad : ∀ a ∈ R, ∃ t, AnalyticAt ℂ t a ∧ t a = 0 ∧ ∀ᶠ z in 𝓝[≠] a,
      testBracket (testInvariant dx dy R σ) g E z (σ a z) * deriv (σ a) z =
        c * (valueDiff dy z (σ a z) * dx z * w z) + t z)
    {p : ℂ} (hp : p ∉ R) :
    testInvariant dx dy R σ g (n + 1) (Fin.cons (pointTest p) E) = -c * w p := by
  rw [testInvariant_eq_sum_residue hlevel, eq_sum_residue_div_sub hw hwR hw0 hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨h, hh, hle⟩ := hlin a ha
  obtain ⟨t, ht, ht0, hte⟩ := hquad a ha
  have he : AnalyticAt ℂ (pointTest p) a := analyticAt_pointTest fun e => hp (e ▸ ha)
  have hres := (hσ a ha).residue_kernel_mul (hdx a ha) (hdx0 a ha) (hdx1 a ha) (hdy a ha)
    (hdy0 a ha) he (hwR a ha) hh hle ht ht0 hte
  rw [show (fun z => w z / (p - z)) = fun z => pointTest p z * w z from
    funext fun z => by rw [pointTest, div_eq_inv_mul], ← hres]
  rfl

end TopologicalRecursion
