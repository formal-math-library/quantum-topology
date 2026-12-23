/-
Points joined by integral curves of a field on a compact manifold with boundary.
-/
import Canon.Lemmas.Manifold.AmbientFlow
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Reaching along integral curves

On a compact manifold with boundary a smooth field has no flow, but the relation “`y` is reached
from `q` in time `t`”, in either direction and also along the boundary, behaves like one: the
point reached is unique, the relation composes, passes to limits, and its endless limits are
integral curves for all positive times.

## Main definitions and results

* `Manifold.CurveReaches`: the relation.
* `Manifold.CurveReaches.trans`, `Manifold.CurveReaches.eq`, `Manifold.CurveReaches.symm`.
* `Manifold.exists_curveReaches_of_tendsto`, `Manifold.exists_endless_of_tendsto`: limits.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An integral curve of `u` leads from `q` at time `0` to `y` at time `t`, which may be
negative. -/
def CurveReaches (u : ∀ x : M, TangentSpace I x) (q : M) (t : ℝ) (y : M) : Prop :=
  ∃ c : ℝ → M, IsMIntegralCurveOn c u (uIcc 0 t) ∧ c 0 = q ∧ c t = y

variable {u : ∀ x : M, TangentSpace I x} {q y z : M} {s t : ℝ}

/-- A point reached along an integral curve on a larger set. -/
theorem CurveReaches.of_curve {c : ℝ → M} {S : Set ℝ} (hc : IsMIntegralCurveOn c u S)
    (hS : S.OrdConnected) (hs : s ∈ S) (ht : t ∈ S) : CurveReaches u (c s) (t - s) (c t) := by
  refine ⟨fun r => c (r + s), (hc.comp_add s).mono fun r hr => ?_, by simp, by simp⟩
  refine hS.uIcc_subset hs ht ?_
  rcases le_total s t with h | h
  · rw [uIcc_of_le (by linarith)] at hr
    rw [uIcc_of_le h]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [uIcc_of_ge (by linarith)] at hr
    rw [uIcc_of_ge h]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- The path back. -/
theorem CurveReaches.symm (h : CurveReaches u q t y) : CurveReaches u y (-t) q := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  simpa using CurveReaches.of_curve hc ordConnected_uIcc right_mem_uIcc left_mem_uIcc

/-- Reaching along the opposite field is reaching in the opposite time. -/
theorem CurveReaches.neg (h : CurveReaches u q t y) :
    CurveReaches (fun x => -u x) q (-t) y := by
  obtain ⟨c, hc, h0, h1⟩ := h
  have hc' : IsMIntegralCurveOn (c ∘ fun r => r * (-1)) (fun x => -u x)
      {r | r * (-1) ∈ uIcc 0 t} := by
    simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)
  refine ⟨c ∘ fun r => r * (-1), hc'.mono fun r hr => ?_, by simp [h0], by simp [h1]⟩
  show r * (-1) ∈ uIcc 0 t
  rcases le_total 0 t with h | h
  · rw [uIcc_of_ge (neg_nonpos.2 h)] at hr
    rw [uIcc_of_le h]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  · rw [uIcc_of_le (neg_nonneg.2 h)] at hr
    rw [uIcc_of_ge h]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-- Reaching in the opposite time along the opposite field is reaching. -/
theorem curveReaches_neg_iff :
    CurveReaches (fun x => -u x) q (-t) y ↔ CurveReaches u q t y :=
  ⟨fun h => by simpa using h.neg, CurveReaches.neg⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- The point reached in a given time is unique. -/
theorem CurveReaches.eq (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M))
    (h : CurveReaches u q t y) (h' : CurveReaches u q t z) : y = z := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  obtain ⟨c', hc', h0, rfl⟩ := h'
  exact eqOn_uIcc_of_isMIntegralCurveOn hu hc hc' h0.symm right_mem_uIcc

/-- Reaching composes. -/
theorem CurveReaches.trans (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M))
    (h : CurveReaches u q s y) (h' : CurveReaches u y t z) : CurveReaches u q (s + t) z := by
  have : Nonempty M := ⟨q⟩
  obtain ⟨n, e, Φ, he, -, hΦ0, hadd, hfw, hbw⟩ := exists_ambientFlow hu
  obtain ⟨c, hc, rfl, rfl⟩ := h
  obtain ⟨c', hc', h0, rfl⟩ := h'
  have h1 := hfw c s hc
  have h2 : ∀ r ∈ uIcc 0 t, e (c' r) = Φ (r + s) (e (c 0)) := fun r hr => by
    rw [hfw c' t hc' r hr, h0, h1 s right_mem_uIcc, ← hadd]
  let C : ℝ → M := fun r => invFun e (Φ r (e (c 0)))
  have hC : ∀ r ∈ uIcc 0 (s + t), e (C r) = Φ r (e (c 0)) := by
    intro r hr
    refine invFun_eq ?_
    by_cases hrs : r ∈ uIcc 0 s
    · exact ⟨c r, h1 r hrs⟩
    · refine ⟨c' (r - s), ?_⟩
      rw [h2 (r - s) ?_, sub_add_cancel]
      simp only [mem_uIcc] at hr hrs ⊢
      push Not at hrs
      rcases hr with hr | hr
      · exact Or.inl ⟨by linarith [hrs.1 hr.1], by linarith [hr.2]⟩
      · exact Or.inr ⟨by linarith [hr.1], by
          by_contra hlt
          exact absurd (hrs.2 (by linarith)) (by linarith [hr.2])⟩
  refine ⟨C, hbw C _ (e (c 0)) hC, he.injective ((hC 0 left_mem_uIcc).trans (hΦ0 _)),
    he.injective ?_⟩
  rw [hC _ right_mem_uIcc, h2 t right_mem_uIcc, add_comm]

/-- **Limits.**  If starting points and times converge, so do the points reached, to the point
reached from the limit in the limit time. -/
theorem exists_curveReaches_of_tendsto
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)) {ι : Type*}
    {l : Filter ι} [l.NeBot] {q₀ : M} {τ : ℝ} {qs ys : ι → M} {ts : ι → ℝ}
    (h : ∀ᶠ i in l, CurveReaches u (qs i) (ts i) (ys i)) (hq : Tendsto qs l (𝓝 q₀))
    (ht : Tendsto ts l (𝓝 τ)) :
    ∃ y₀, CurveReaches u q₀ τ y₀ ∧ Tendsto ys l (𝓝 y₀) := by
  classical
  let c : ι → ℝ → M := fun i =>
    if hi : CurveReaches u (qs i) (ts i) (ys i) then hi.choose else fun _ => qs i
  have hc : ∀ᶠ i in l, IsMIntegralCurveOn (c i) u (uIcc 0 (ts i)) ∧ c i 0 = qs i ∧
      c i (ts i) = ys i := by
    filter_upwards [h] with i hi
    simp only [c, dif_pos hi]
    exact hi.choose_spec
  obtain ⟨c', hc', hc'0, hlim⟩ := exists_tendsto_isMIntegralCurveOn hu
    (hc.mono fun i hi => hi.1) (hq.congr' (hc.mono fun i hi => hi.2.1.symm)) ht
  exact ⟨c' τ, ⟨c', hc', hc'0, rfl⟩,
    (hlim ts τ (.of_forall fun i => right_mem_uIcc) ht).congr' (hc.mono fun i hi => hi.2.2)⟩

/-- **Endless limits.**  If the starting points converge and the times tend to infinity, an
integral curve for all positive times starts at the limit, and the points reached in a fixed time
converge to its points. -/
theorem exists_endless_of_tendsto
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)) {ι : Type*}
    {l : Filter ι} [l.NeBot] {q₀ : M} {qs ys : ι → M} {ts : ι → ℝ}
    (h : ∀ᶠ i in l, CurveReaches u (qs i) (ts i) (ys i)) (hq : Tendsto qs l (𝓝 q₀))
    (ht : Tendsto ts l atTop) :
    ∃ C : ℝ → M, IsMIntegralCurveOn C u (Ici 0) ∧ C 0 = q₀ ∧ ∀ r, 0 ≤ r → ∀ zs : ι → M,
      (∀ᶠ i in l, CurveReaches u (qs i) r (zs i)) → Tendsto zs l (𝓝 (C r)) := by
  classical
  have : Nonempty M := ⟨q₀⟩
  obtain ⟨n, e, Φ, he, -, hΦ0, -, hfw, hbw⟩ := exists_ambientFlow hu
  have hsub : ∀ r, 0 ≤ r → ∀ᶠ i in l, ∃ z, CurveReaches u (qs i) r z := fun r hr => by
    filter_upwards [h, ht.eventually_ge_atTop r] with i ⟨c, hc, hc0, _⟩ hi
    refine ⟨c r, c, hc.mono ?_, hc0, rfl⟩
    exact uIcc_subset_uIcc_left (uIcc_of_le (hr.trans hi) ▸ ⟨hr, hi⟩)
  have hmem : ∀ r, 0 ≤ r → ∃ z, CurveReaches u q₀ r z := fun r hr => by
    let zs : ι → M := fun i => if hi : ∃ z, CurveReaches u (qs i) r z then hi.choose else q₀
    obtain ⟨z, hz, -⟩ := exists_curveReaches_of_tendsto hu (ys := zs) (ts := fun _ => r)
      ((hsub r hr).mono fun i hi => by simp only [zs, dif_pos hi]; exact hi.choose_spec) hq
      tendsto_const_nhds
    exact ⟨z, hz⟩
  let C : ℝ → M := fun r => invFun e (Φ r (e q₀))
  have hC : ∀ r ∈ Ici (0 : ℝ), e (C r) = Φ r (e q₀) := fun r hr => by
    obtain ⟨z, c, hc, hc0, hcr⟩ := hmem r hr
    exact invFun_eq ⟨z, hcr ▸ hc0 ▸ hfw c r hc r right_mem_uIcc⟩
  have hCc := hbw C _ (e q₀) hC
  have hC0 : C 0 = q₀ := he.injective ((hC 0 self_mem_Ici).trans (hΦ0 _))
  refine ⟨C, hCc, hC0, fun r hr zs hzs => ?_⟩
  obtain ⟨z, hz, hlim⟩ := exists_curveReaches_of_tendsto hu hzs hq tendsto_const_nhds
  have hr' := CurveReaches.of_curve hCc ordConnected_Ici self_mem_Ici (mem_Ici.2 hr)
  rw [hC0, sub_zero] at hr'
  rwa [hr'.eq hu hz]

end Manifold
