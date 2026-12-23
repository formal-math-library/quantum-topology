/-
A section of the fourth power of the tangent lines with simple zeros off given curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Canon.Lemmas.FloerAnalysis.Stab.DiscReplace
import Canon.Lemmas.FloerAnalysis.Stab.Model

/-!
# Moving the zeros of a quartic section off a thin set

A simple zero moves inside a coordinate disc by a translation cut off near the boundary of the
disc.  So a closed connected surface has, for every set with dense complement, a section of
the fourth power of its tangent lines with simple zeros off that set, in number four times the
Euler characteristic with signs.

## Main results

* `FloerAnalysis.IND.exists_section_move`: one zero is moved off the set.
* `FloerAnalysis.IND.exists_quarticSection_off`: the section.
-/

noncomputable section

open Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.IND

open Stab

section Move

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {σ : S → ℂ}
  {Z : Finset S} {sgn : S → ℤ} {C : Set S}

open scoped Classical in
/-- **A simple zero on a set with dense complement moves off it.** -/
theorem exists_section_move (hCd : Dense Cᶜ)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det) {q : S} (hq : q ∈ Z) (hqC : q ∈ C) :
    ∃ (σ' : S → ℂ) (Z' : Finset S) (sgn' : S → ℤ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ' φ) φ.source) ∧
      (∀ p, σ' p = 0 ↔ p ∈ Z') ∧
      (∀ p ∈ Z', (sgn' p = 1 ∨ sgn' p = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => quarticComponent σ' (chartAt ℂ p) ((chartAt ℂ p).symm z)) L
          (chartAt ℂ p p) ∧ 0 < sgn' p * L.det) ∧
      Finset.card {p ∈ Z' | p ∈ C} < Finset.card {p ∈ Z | p ∈ C} := by
  -- a disc about the zero without another one
  set O : Set S := (↑(Z.erase q) : Set S)ᶜ with hO
  obtain ⟨co, hpt, ht, hsrc⟩ := exists_coordinates (s := q) (O := O)
    (Finset.finite_toSet _).isClosed.isOpen_compl (by simp [hO])
  set e := co.coord 0
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := co.coord_mem 0
  have hqe : q ∈ e.source := hpt ▸ co.point_mem 0
  have heq0 : e q = 0 := hpt ▸ co.coord_point 0
  have honly : ∀ x ∈ e.source, x ∈ Z → x = q := fun x hx hxZ => by
    by_contra hne
    exact hsrc hx (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hxZ⟩))
  -- the new place
  have hopen : IsOpen (e.source ∩ e ⁻¹' ball 0 1) := e.isOpen_inter_preimage isOpen_ball
  obtain ⟨p, hpe, hpC⟩ := hCd.inter_open_nonempty _ hopen ⟨q, hqe, by simp [heq0]⟩
  obtain ⟨hps, hp1⟩ := hpe
  set w := e p with hw
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hp1
  set cut : ℂ → ℝ := fun z => max 0 (min 1 (2 - ‖z‖)) with hcut
  have hcut01 : ∀ z, 0 ≤ cut z ∧ cut z ≤ 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcut1 : ∀ z, ‖z‖ ≤ 1 → cut z = 1 := fun z hz => by
    simp only [hcut, min_eq_left (show (1 : ℝ) ≤ 2 - ‖z‖ by linarith), max_eq_right zero_le_one]
  have hcut0 : ∀ z, 2 ≤ ‖z‖ → cut z = 0 := fun z hz => by
    simp only [hcut]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  set ρ : ℂ → ℂ := fun z => z - cut z * w with hρ
  have hρm : ∀ z : ℂ, ‖z‖ < 4 → ‖ρ z‖ < 4 := fun z hz => by
    rcases le_or_gt 2 ‖z‖ with h | h
    · simpa [hρ, hcut0 z h] using hz
    · refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcut01 z).1]
      nlinarith [mul_le_of_le_one_left (norm_nonneg w) (hcut01 z).2]
  have hρ0 : ∀ z, ρ z = 0 ↔ z = w := fun z => by
    refine ⟨fun h => ?_, fun h => by simp [hρ, h, hcut1 w hw1.le]⟩
    have hz : z = cut z * w := sub_eq_zero.1 h
    have hle : ‖z‖ ≤ 1 := by
      rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcut01 z).1]
      exact (mul_le_of_le_one_left (norm_nonneg w) (hcut01 z).2).trans hw1.le
    simpa [hcut1 z hle] using hz
  set g : ℂ → ℂ := fun z => quarticComponent σ e (e.symm z) with hg
  set σ' := discReplace e (fun z => g (ρ z)) σ with hσ'
  have hfar : ∀ x ∈ e.source, 2 < ‖e x‖ → g (ρ (e x)) = quarticComponent σ e x :=
    fun x hx h => by simp [hg, hρ, hcut0 _ h.le, e.left_inv hx]
  have hρt : ∀ x ∈ e.source, ρ (e x) ∈ e.target := fun x hx => by
    have := e.map_source hx
    rw [ht, mem_ball_zero_iff] at this ⊢
    exact hρm _ this
  have hzero' : ∀ x, σ' x = 0 ↔ x ∈ insert p (Z.erase q) := fun x => by
    by_cases hx : x ∈ e.source
    · rw [hσ', discReplace_eq_zero_iff he hx, Finset.mem_insert, Finset.mem_erase]
      have hy := e.map_target (hρt x hx)
      simp only [hg, quarticComponent, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true]
      rw [or_iff_right (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) he
        (mem_chart_source ℂ _) hy), hzero]
      constructor
      · intro h
        left
        have h0 := congrArg e (honly _ hy h)
        rw [e.right_inv (hρt x hx), heq0, hρ0] at h0
        exact e.injOn hx hps h0
      · rintro (rfl | ⟨hne, hxZ⟩)
        · rw [show ρ (e x) = e q from heq0.symm ▸ (hρ0 _).2 rfl, e.left_inv hqe]
          exact hq
        · exact absurd (honly x hx hxZ) hne
    · rw [hσ', discReplace_of_notMem _ σ hx, hzero, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => Or.inr ⟨fun e => hx (e ▸ hqe), h⟩,
        fun h => h.elim (fun e => absurd (e ▸ hps) hx) And.right⟩
  have hpZ : p ∉ Z.erase q := fun h => hsrc hps (Finset.mem_coe.2 h)
  refine ⟨σ', insert p (Z.erase q), Function.update sgn p (sgn q),
    fun φ hφ => continuousOn_discReplace he ht (r := 2) (by norm_num) hfar ?_ hσ hφ, hzero', ?_,
    ?_⟩
  · refine (((hσ e he).comp e.continuousOn_symm fun z hz => e.map_target hz)).comp ?_ fun z hz => ?_
    · exact (continuous_id.sub ((Complex.continuous_ofReal.comp (continuous_const.max
        (continuous_const.min (continuous_const.sub continuous_norm)))).mul
          continuous_const)).continuousOn
    · rw [ht, mem_ball_zero_iff]
      exact hρm z (mem_ball_zero_iff.1 hz)
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [Function.update_self]
      obtain ⟨hs, L, hL, hdet⟩ := hsgn q hq
      refine ⟨hs, ?_⟩
      obtain ⟨L₁, hL₁, hd₁⟩ := exists_hasFDerivAt_change (IsManifold.chart_mem_maximalAtlas _) he
        (mem_chart_source ℂ q) hqe (by simp [quarticComponent, (hzero _).2 hq]) hL hdet
      refine exists_hasFDerivAt_change he (IsManifold.chart_mem_maximalAtlas x) hps
        (mem_chart_source ℂ x) ?_ (L := L₁) ?_ hd₁
      · rw [hσ', quarticComponent_discReplace_self he hps, (hρ0 _).2 rfl]
        have hq0 : e.symm 0 = q := by rw [← heq0, e.left_inv hqe]
        simp [hg, hq0, quarticComponent, (hzero _).2 hq]
      · rw [heq0] at hL₁
        have hcomp : HasFDerivAt (fun z => g (z - w)) L₁ w := by
          rw [hasFDerivAt_comp_sub, sub_self]
          exact hL₁
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [e.open_target.mem_nhds (e.map_source hps),
          isOpen_ball.mem_nhds hp1] with z hz hz1
        rw [hσ', quarticComponent_discReplace_self he (e.map_target hz), e.right_inv hz]
        simp [hρ, hcut1 z (mem_ball_zero_iff.1 hz1).le]
    · obtain ⟨hs, L, hL, hdet⟩ := hsgn x (Finset.mem_of_mem_erase hx)
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hpZ)]
      refine ⟨hs, L, hL.congr_of_eventuallyEq ?_, hdet⟩
      have hxe : x ∉ e.source := fun h => hsrc h (Finset.mem_coe.2 hx)
      have hev := quarticComponent_eventuallyEq (χ := chartAt ℂ x)
        (eventually_discReplace_eq he (h := fun z => g (ρ z)) ht (r := 2) (by norm_num) hfar
          (fun h => absurd h hxe))
      exact ((chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
        |>.eventually (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
  · refine Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
    · rw [Finset.mem_filter, Finset.mem_insert] at hx
      rcases hx.1 with rfl | hx'
      · exact absurd hx.2 hpC
      · exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hx', hx.2⟩
    · have := h (Finset.mem_filter.2 ⟨hq, hqC⟩)
      rw [Finset.mem_filter, Finset.mem_insert] at this
      rcases this.1 with rfl | hqq
      · exact hpC hqC
      · exact (Finset.notMem_erase q Z) hqq

end Move

/-- **A quartic section with simple zeros off a set with dense complement**, on a closed
connected surface: with signs there are four times the Euler characteristic of them. -/
theorem exists_quarticSection_off {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {C : Set S} (hCd : Dense Cᶜ) :
    ∃ (σ : S → ℂ) (Z : Finset S) (sgn : S → ℤ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source) ∧
      (∀ p, σ p = 0 ↔ p ∈ Z) ∧
      (∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sgn q * L.det) ∧
      (∀ q ∈ Z, q ∉ C) ∧
      ∑ q ∈ Z, sgn q = 4 * AlgebraicTopology.eulerCharacteristic S := by
  classical
  have he : CurveFamily.IsCurveFamily (fun k => k.elim0 : Fin 0 → Circle → S) :=
    ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  obtain ⟨σ₀, Z₀, sgn₀, -, hσ₀, hz₀, hs₀, -, -, -, -, -⟩ :=
    RegionIndex.exists_quarticSection he he (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  suffices h : ∀ (n : ℕ) (σ : S → ℂ) (Z : Finset S) (sgn : S → ℤ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source) →
      (∀ p, σ p = 0 ↔ p ∈ Z) →
      (∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sgn q * L.det) →
      Finset.card {q ∈ Z | q ∈ C} = n →
      ∃ (σ' : S → ℂ) (Z' : Finset S) (sgn' : S → ℤ),
        (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
          ContinuousOn (quarticComponent σ' φ) φ.source) ∧
        (∀ p, σ' p = 0 ↔ p ∈ Z') ∧
        (∀ q ∈ Z', (sgn' q = 1 ∨ sgn' q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
          HasFDerivAt (fun z => quarticComponent σ' (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
            (chartAt ℂ q q) ∧ 0 < sgn' q * L.det) ∧
        (∀ q ∈ Z', q ∉ C) ∧ ∑ q ∈ Z', sgn' q = 4 * AlgebraicTopology.eulerCharacteristic S from
    h _ σ₀ Z₀ sgn₀ hσ₀ hz₀ hs₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ Z sgn hσ hz hs hn
    by_cases h : ∃ q ∈ Z, q ∈ C
    · obtain ⟨q, hq, hqC⟩ := h
      obtain ⟨σ', Z', sgn', hσ', hz', hs', hlt⟩ :=
        exists_section_move hCd hσ hz hs hq hqC
      exact ih _ (hn ▸ hlt) σ' Z' sgn' hσ' hz' hs' rfl
    · push Not at h
      exact ⟨σ, Z, sgn, hσ, hz, hs, h, sum_sgn_eq_four_mul_eulerCharacteristic hσ hz hs⟩

end FloerAnalysis.IND

end
