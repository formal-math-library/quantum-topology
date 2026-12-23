import Canon.Lemmas.Analysis.PoleBound
import Canon.Lemmas.QuantumGroup.GTL.Regular
import Canon.Lemmas.QuantumGroup.QuantumAffine.ContourStep.ExpSeries
import Mathlib.Analysis.Meromorphic.Order

/-!
# Continuation of rational exponentials along segments

A rational function, given by its expansion at infinity, has no pole at a point where it continues
to an analytic function.  If a function `F` is analytic along the segment from `0` to `x` and has
near `0` the expansion `∑ N m x ^ m`, with commuting coefficients, then the rational function with
the expansion `exp (∑ N m x ^ m)` at `0` has the value `exp (F x)` at `x`.

## Main results

* `QuantumGroup.QuantumAffine.ContourStep.notMem_poles_and_value_eq`
* `QuantumGroup.QuantumAffine.ContourStep.one_add_value_inv_eq_exp`
-/

noncomputable section

open Filter Topology Finset Polynomial LinearRecurrence

namespace QuantumGroup.QuantumAffine.ContourStep

/-- **A rational function has no pole where it is analytic.** -/
theorem notMem_poles_and_value_eq {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] {c : ℕ → M}
    (hc : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g c) {f : ℂ → M} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h : RationalSeries.value c =ᶠ[𝓝[≠] z] f) :
    z ∉ RationalSeries.poles c ∧ RationalSeries.value c z = f z := by
  classical
  obtain ⟨P, K, hP, hpoles⟩ := GTL.exists_isAdapted hc
  have hz : z ∉ P := fun hzP => by
    refine hP.notMem_poles (fun l => ?_) (hpoles ▸ mem_coe.2 hzP)
    rcases le_or_gt K l with hl | hl
    · exact GTL.part_eq_zero fun _ => hl
    refine principalPart_eq_zero (N := 0) (M := K) (a := GTL.part c P K z) (p := z)
      ⟨fun w => f w - ∑ q ∈ P.erase z, ∑ l ∈ range K, ((w - q) ^ (l + 1))⁻¹ • GTL.part c P K q l,
        ?_, ?_⟩ l l.zero_le hl
    · refine hf.fun_sub (Finset.analyticAt_fun_sum _ fun q hq => Finset.analyticAt_fun_sum _
        fun l _ => ?_)
      exact (((analyticAt_id.sub analyticAt_const).pow _).inv (pow_ne_zero _
        (sub_ne_zero.2 (ne_of_mem_erase hq).symm))).smul analyticAt_const
    · filter_upwards [h, nhdsNE_le_cofinite z P.finite_toSet.compl_mem_cofinite] with w hw hwP
      rw [← hw, hP.value_eq hwP, GTL.evalSeq_resolvent, ← add_sum_erase P _ hzP]
      simp
  refine ⟨fun hm => hz (mem_coe.1 (hpoles ▸ hm)), ?_⟩
  exact tendsto_nhds_unique ((GTL.analyticAt_value hP hz).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds) ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]

/-- **Continuation along a segment.** -/
theorem one_add_value_inv_eq_exp {N : ℕ → A} (hN : ∀ i j, Commute (N i) (N j))
    (h : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n => expCoeff N (n + 1)) {F : ℂ → A} {x : ℂ}
    (hx : x ≠ 0) (hF : ∀ y ∈ segment ℝ 0 x, AnalyticAt ℂ F y)
    (h0 : ∀ᶠ y in 𝓝 0, HasSum (fun m => y ^ (m + 1) • N (m + 1)) (F y)) :
    x⁻¹ ∉ RationalSeries.poles (fun n => expCoeff N (n + 1)) ∧
      1 + RationalSeries.value (fun n => expCoeff N (n + 1)) x⁻¹ = NormedSpace.exp (F x) := by
  have : CompleteSpace A := FiniteDimensional.complete ℂ A
  set S : ℕ → A := fun n => expCoeff N (n + 1)
  obtain ⟨P, K, hP, -⟩ := GTL.exists_isAdapted h
  set D : ℂ → A := fun y => (1 + RationalSeries.value S y⁻¹) - NormedSpace.exp (F y)
  -- near the origin
  have hD0 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), D y = 0 := by
    obtain ⟨G, -, -, -, hG⟩ := exists_hasSum_exp hN h
    have hbig : ∀ᶠ y in 𝓝[≠] (0 : ℂ), ∀ p ∈ P, ‖p‖ < ‖y⁻¹‖ :=
      (eventually_all_finset P).2 fun p _ =>
        (tendsto_norm_inv_nhdsNE_zero_atTop.eventually_gt_atTop ‖p‖).mono fun y h => h
    filter_upwards [hbig, nhdsWithin_le_nhds h0, nhdsWithin_le_nhds hG] with y hy hF hG
    have h1 := GTL.hasSum_value hP hy
    have h2 := (hasSum_nat_add_iff' 1).2 hG.2
    rw [sum_range_one, pow_zero, one_smul, show expCoeff N 0 = 1 by simp [expCoeff]] at h2
    have h3 := h1.unique (h2.congr_fun fun n => by simp [S])
    rw [hG.1.unique hF] at h3
    simp only [D, h3]
    abel
  -- along the segment
  have hexp : ∀ y ∈ segment ℝ 0 x, AnalyticAt ℂ (fun y => NormedSpace.exp (F y)) y := fun y hy =>
    (NormedSpace.exp_analytic (F y)).comp (hF y hy)
  have hmer : MeromorphicOn D (segment ℝ 0 x) := fun y hy => by
    rcases eq_or_ne y 0 with rfl | hy0
    · exact (MeromorphicAt.const 0 0).congr (hD0.mono fun z hz => hz.symm)
    · exact ((MeromorphicAt.const 1 y).fun_add ((GTL.meromorphicAt_value hP _).comp_analyticAt
        (analyticAt_id.inv hy0))).fun_sub (hexp y hy).meromorphicAt
  have hconn : IsConnected (segment ℝ 0 x) :=
    ⟨⟨0, left_mem_segment ℝ 0 x⟩, (convex_segment 0 x).isPreconnected⟩
  have hDx : ∀ᶠ y in 𝓝[≠] x, D y = 0 := by
    by_contra hne
    have h1 : meromorphicOrderAt D x ≠ ⊤ := fun ht => hne (meromorphicOrderAt_eq_top_iff.1 ht)
    exact (hmer.exists_meromorphicOrderAt_ne_top_iff_forall hconn).1
      ⟨⟨x, right_mem_segment ℝ 0 x⟩, h1⟩ ⟨0, left_mem_segment ℝ 0 x⟩
        (meromorphicOrderAt_eq_top_iff.2 hD0)
  -- at the end
  have hinv : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] x⁻¹) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuousAt_inv₀ (inv_ne_zero hx)).tendsto
      rw [inv_inv] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu h
      exact hu (inv_eq_iff_eq_inv.1 h)
  have hf : AnalyticAt ℂ (fun u : ℂ => NormedSpace.exp (F u⁻¹) - 1) x⁻¹ := by
    refine AnalyticAt.fun_sub (AnalyticAt.comp_of_eq (f := fun u : ℂ => u⁻¹)
      (hexp x (right_mem_segment ℝ 0 x)) (analyticAt_id.inv (inv_ne_zero hx)) (inv_inv x))
      analyticAt_const
  obtain ⟨h1, h2⟩ := notMem_poles_and_value_eq h hf <| (hinv.eventually hDx).mono fun u hu => by
    simp only [D, inv_inv, sub_eq_zero] at hu
    exact eq_sub_of_add_eq' hu
  exact ⟨h1, by rw [h2, inv_inv, add_sub_cancel]⟩

end QuantumGroup.QuantumAffine.ContourStep
