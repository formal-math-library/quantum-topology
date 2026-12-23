/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TangencyPoint
import Canon.Lemmas.Skein.Wall.Tangency
import Canon.Lemmas.Skein.Wall.WallChartRescale

/-!
# Tangency events read in a rescaled wall chart

A family of germs of tangles which moves only over the disc of radius `2` of a wall chart `e`
moves only over the unit disc of the wall chart `e₁ = e / 2`.  If the tangencies of its cores
with the wall are finitely many events in the chart `e`, at distinct times, then in the chart
`e₁` the cores are transverse to the wall outside finitely many times, and at each of these
times they have one tangency point (`Skein.KRel.IsWallTangencyPoint`): the coordinates in `e₁`
are half those in `e`, hence so are their derivatives along the cores and in time.

## Main results

* `Skein.KRel.IsWallChart.source_eq_and_apply_eq_smul`: two wall charts whose inverses differ by
  a homothety have the same domain, and one is the multiple of the other.
* `Skein.KRel.exists_isWallChart_forall_isWallTangencyPoint`: the passage to the rescaled chart.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : Set S} {n m : ℕ}

/-- Two wall charts whose inverses differ by the homothety of ratio `r ≠ 0` have the same domain,
and the first is `r` times the second. -/
theorem IsWallChart.source_eq_and_apply_eq_smul {o : Manifold.Orientation I S} {W : Set S}
    {e e₁ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ ψ₁ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    (hψ₁ : IsWallChart o W e₁ ψ₁) {r : ℝ} (hr : r ≠ 0)
    (hsymm : ∀ v, e₁.symm v = e.symm (r • v)) :
    e₁.source = e.source ∧ ∀ x ∈ e.source, e x = r • e₁ x := by
  have htgt : ∀ v, v ∈ e.target := fun v => by
    rw [hψ.isFibreChart.target_eq]
    exact mem_univ v
  have htgt₁ : ∀ v, v ∈ e₁.target := fun v => by
    rw [hψ₁.isFibreChart.target_eq]
    exact mem_univ v
  have h1 : ∀ x ∈ e₁.source, x ∈ e.source ∧ e x = r • e₁ x := by
    intro x hx
    have hx' : e.symm (r • e₁ x) = x := by rw [← hsymm, e₁.left_inv hx]
    have hxe : x ∈ e.source := by
      rw [← hx']
      exact e.map_target (htgt _)
    refine ⟨hxe, ?_⟩
    rw [← hx', e.right_inv (htgt _), hx']
  have h2 : ∀ x ∈ e.source, x ∈ e₁.source := by
    intro x hx
    have hx' : e₁.symm (r⁻¹ • e x) = x := by
      rw [hsymm, smul_smul, mul_inv_cancel₀ hr, one_smul, e.left_inv hx]
    rw [← hx']
    exact e₁.map_target (htgt₁ _)
  exact ⟨Subset.antisymm (fun x hx => (h1 x hx).1) h2, fun x hx => (h1 x (h2 x hx)).2⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A function which agrees near a point with a constant multiple of another one has its first
two derivatives at the point equal to the multiples of those of the other. -/
theorem deriv_eq_mul_of_eventuallyEq {g₁ g : ℝ → ℝ} {c x : ℝ}
    (h : g₁ =ᶠ[𝓝 x] fun t => c * g t) :
    deriv g₁ x = c * deriv g x ∧ deriv (deriv g₁) x = c * deriv (deriv g) x := by
  refine ⟨?_, ?_⟩
  · rw [h.deriv_eq, deriv_const_mul_field]
  · rw [h.deriv.deriv_eq, deriv_const_mul_field', deriv_const_mul_field]

/-- **The tangency events in the rescaled chart.**  From the result of general position of the
shadows to the input of general position of the heights: the family moves only over the unit
disc of the wall chart `e₁` whose unit disc is the disc of radius `2` of `e`, its cores are
transverse to the wall outside the finite set of the times of the events, and every event is a
tangency point in the chart `e₁`. -/
theorem exists_isWallChart_forall_isWallTangencyPoint [T2Space S]
    {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {K : ℝ → Fin n → ℝ × ℝ → S × ℝ} {L : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X K L)
    (hloc : IsLocalTangleFamilyOn (e.symm '' Metric.closedBall 0 2) K L)
    (T : Finset (ℝ × (Fin n ⊕ Fin m) × ℝ))
    (hT : ∀ p ∈ T, IsTangencyEvent e K L p.1 p.2.1 p.2.2 ∧
      deriv (fun s => e (core (K p.1) (L p.1) p.2.1 s).1 1) p.2.2 ≠ 0)
    (hdist : ∀ p ∈ T, ∀ p' ∈ T, p.1 = p'.1 → p = p')
    (hcomplete : ∀ u ∈ Icc (0 : ℝ) 1, ∀ e' ψ', IsWallChart o W e' ψ' →
      ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core (K u) (L u) k s).1 ∈ e'.source →
      e' (core (K u) (L u) k s).1 0 = 0 →
      deriv (fun s' => e' (core (K u) (L u) k s').1 0) s = 0 →
      ∃ p ∈ T, p.1 = u ∧ SameParam p.2.1 k p.2.2 s) :
    ∃ (e₁ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ₁ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (T' : Finset ℝ),
      IsWallChart o W e₁ ψ₁ ∧ IsLocalTangleFamily e₁ K L ∧
      (∀ u ∈ Icc (0 : ℝ) 1, u ∉ T' → IsCoreTransverse o W (K u) (L u)) ∧
      ∀ u₀ ∈ T', ∃ k s₀, IsWallTangencyPoint o W e₁ K L u₀ k s₀ := by
  classical
  obtain ⟨e₁, ψ₁, hψ₁, hsymm⟩ := hψ.exists_rescale (r := 2) two_pos
  obtain ⟨hsrc, hmul⟩ := hψ.source_eq_and_apply_eq_smul hψ₁ two_ne_zero hsymm
  -- the coordinates in `e₁` are half those in `e`
  have hhalf : ∀ x ∈ e.source, ∀ i, e₁ x i = 1 / 2 * e x i := by
    intro x hx i
    rw [hmul x hx, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨e₁, ψ₁, T.image Prod.fst, hψ₁, hloc.mono ?_, fun u hu huT e' ψ' hψ' k s hs hs' h0 hd =>
    ?_, fun u₀ hu₀ => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨(2 : ℝ)⁻¹ • w, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith
    · rw [hsymm, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  · obtain ⟨p, hp, hpu, -⟩ := hcomplete u hu e' ψ' hψ' k s hs hs' h0 hd
    exact huT (Finset.mem_image.2 ⟨p, hp, hpu⟩)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu₀
    obtain ⟨ev, hsh⟩ := hT p hp
    have hu : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ev.mem
    have hs₀ : p.2.2 ∈ coreDom (n := n) (m := m) p.2.1 := interior_subset ev.mem_dom
    have hsrc₀ : (core (K p.1) (L p.1) p.2.1 p.2.2).1 ∈ e.source := ev.tangent.1
    -- near the point the core stays over the domain of the charts, along the core and in time
    have hevs : ∀ᶠ s in 𝓝 p.2.2, (core (K p.1) (L p.1) p.2.1 s).1 ∈ e.source :=
      (continuous_fst.continuousAt.comp
        (hψ.continuousAt_core (hG.isTangleGerm hu) hs₀ hsrc₀)).eventually
        (e.open_source.mem_nhds hsrc₀)
    have hcu : Continuous fun u => core (K u) (L u) p.2.1 p.2.2 :=
      (hG.continuousOn_core p.2.1).comp_continuous (continuous_id.prodMk continuous_const)
        fun u => ⟨mem_univ _, hs₀⟩
    have hevu : ∀ᶠ u in 𝓝 p.1, (core (K u) (L u) p.2.1 p.2.2).1 ∈ e.source :=
      (continuous_fst.comp hcu).continuousAt.eventually (e.open_source.mem_nhds hsrc₀)
    have hs0 := deriv_eq_mul_of_eventuallyEq (g₁ := fun s => e₁ (core (K p.1) (L p.1) p.2.1 s).1 0)
      (g := fun s => e (core (K p.1) (L p.1) p.2.1 s).1 0) (c := 1 / 2)
      (hevs.mono fun s hs => hhalf _ hs 0)
    have hs1 := deriv_eq_mul_of_eventuallyEq (g₁ := fun s => e₁ (core (K p.1) (L p.1) p.2.1 s).1 1)
      (g := fun s => e (core (K p.1) (L p.1) p.2.1 s).1 1) (c := 1 / 2)
      (hevs.mono fun s hs => hhalf _ hs 1)
    have hu0 := deriv_eq_mul_of_eventuallyEq (g₁ := fun u => e₁ (core (K u) (L u) p.2.1 p.2.2).1 0)
      (g := fun u => e (core (K u) (L u) p.2.1 p.2.2).1 0) (c := 1 / 2)
      (hevu.mono fun u hu => hhalf _ hu 0)
    refine ⟨p.2.1, p.2.2, ev.mem, ev.mem_dom, hsrc ▸ hsrc₀, ?_, ?_, ?_, ev.slope, ?_, ?_, ?_⟩
    · rw [hhalf _ hsrc₀, ev.tangent.2.1, mul_zero]
    · rw [hs0.1, ev.tangent.2.2, mul_zero]
    · rw [hs0.2]
      exact mul_ne_zero (by norm_num) ev.deriv2
    · rw [hs1.1]
      exact mul_ne_zero (by norm_num) hsh
    · rw [hu0.1]
      exact mul_ne_zero (by norm_num) ev.speed
    · intro e' ψ' hψ' k' s hs hs' h0 hd
      obtain ⟨p', hp', hpu, hsame⟩ := hcomplete p.1 hu e' ψ' hψ' k' s hs hs' h0 hd
      rw [hdist p' hp' p hp hpu] at hsame
      exact hsame

end Skein.KRel
