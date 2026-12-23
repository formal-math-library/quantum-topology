/-
Transverse arcs of a continuous flow at a free point of a surface.
-/
import Canon.Lemmas.Topology.LineFactor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transverse arcs of a flow on a surface

At a free point of a continuous flow, the mean over a short time of a coordinate increases
strictly along the flow, so one of its levels is a slice: near the point the flow is the product
of the slice and the line.  If near the point the space is a plane the slice is therefore an arc.
No differentiability is needed.

## Main results

* `Topology.FreeFlow.exists_slice`: the slice as a factor of the plane.
* `Topology.FreeFlow.exists_arc`: the transverse arc.
-/

open Set Filter Metric MeasureTheory

open scoped Topology

noncomputable section

namespace Topology.FreeFlow

variable {M : Type*} [TopologicalSpace M] {g : ℝ → M → M}
  (hg : Continuous fun q : ℝ × M => g q.1 q.2) (hzero : ∀ v, g 0 v = v)
  (hadd : ∀ τ σ v, g τ (g σ v) = g (σ + τ) v)
  {u : M} (hfree : ∀ τ, g τ u = u → τ = 0) (Θ : OpenPartialHomeomorph M ℂ) (hu : u ∈ Θ.source)

include hg hzero hadd hfree hu in
/-- **A clock of the flow.**  Near the point a function of the time and the place increases
strictly with the time and only sees the place reached. -/
theorem exists_clock : ∃ (V : Set M) (η : ℝ) (F : ℝ → V → ℝ), IsOpen V ∧ u ∈ V ∧
    V ⊆ Θ.source ∧ 0 < η ∧ (Continuous fun q : ℝ × V => F q.1 q.2) ∧
    (∀ v : V, StrictMonoOn (fun τ => F τ v) (Icc (-η) η)) ∧
    ∀ (v : V) (σ τ : ℝ) (h : g σ v ∈ V), |σ| ≤ η → |τ| ≤ η → F τ ⟨g σ v, h⟩ = F (σ + τ) v := by
  -- short times
  have hg₀ : (fun q : ℝ × M => g q.1 q.2) ⁻¹' Θ.source ∈ 𝓝 ((0 : ℝ), u) :=
    hg.continuousAt.preimage_mem_nhds (by simpa [hzero] using Θ.open_source.mem_nhds hu)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hg₀
  obtain ⟨δ₀, hδ₀, hA⟩ := Metric.mem_nhds_iff.1 hA
  have hmem : ∀ s : ℝ, |s| < δ₀ → ∀ v ∈ B, g s v ∈ Θ.source := fun s hs v hv =>
    hAB (mk_mem_prod (hA (by simpa using hs)) hv)
  have huB : u ∈ B := mem_of_mem_nhds hB
  set T := δ₀ / 2
  have hT : 0 < T := by positivity
  have hTs : g T u ∈ Θ.source := hmem T
    (by rw [abs_of_pos hT]; linarith [show T = δ₀ / 2 from rfl]) u huB
  set c₀ := Θ (g T u) - Θ u
  have hc₀ : c₀ ≠ 0 := fun h => hT.ne'
    (hfree T (Θ.injOn hTs hu (sub_eq_zero.1 h)))
  set ψ : M → ℝ := fun v => ((starRingEnd ℂ) c₀ * Θ v).re
  have hψ : ContinuousOn ψ Θ.source :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul Θ.continuousOn)
  -- the increment over the short time is positive near the point
  set O := {q : ℝ × M | |q.1| < δ₀ / 4 ∧ q.2 ∈ interior B}
  have hO : IsOpen O := ((isOpen_Iio (a := δ₀ / 4)).preimage
    (continuous_abs.comp continuous_fst)).inter (isOpen_interior.preimage continuous_snd)
  have hshift : ∀ q ∈ O, ∀ s ∈ Icc (0 : ℝ) T, g (q.1 + s) q.2 ∈ Θ.source := fun q hq s hs =>
    hmem _ (abs_lt.2 ⟨by linarith [(abs_lt.1 hq.1).1, hs.1], by
      linarith [(abs_lt.1 hq.1).2, hs.2, show T = δ₀ / 2 from rfl]⟩) _ (interior_subset hq.2)
  have hcψ : ∀ s ∈ Icc (0 : ℝ) T, ContinuousOn (fun q : ℝ × M => ψ (g (q.1 + s) q.2)) O :=
    fun s hs => hψ.comp ((hg.comp ((continuous_fst.add continuous_const).prodMk
      continuous_snd)).continuousOn) fun q hq => hshift q hq s hs
  have hpos₀ : ψ (g ((0 : ℝ) + 0) u) < ψ (g ((0 : ℝ) + T) u) := by
    have : (0 : ℝ) < Complex.normSq c₀ := Complex.normSq_pos.2 hc₀
    simp only [zero_add, hzero, ψ]
    have e : ((starRingEnd ℂ) c₀ * Θ (g T u)).re - ((starRingEnd ℂ) c₀ * Θ u).re =
        Complex.normSq c₀ := by
      simp only [Complex.normSq_apply, c₀, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im]
      ring
    linarith
  have hO₀ : ((0 : ℝ), u) ∈ O := ⟨by simp [hδ₀], mem_interior_iff_mem_nhds.2 hB⟩
  obtain ⟨A', hA', B', hB', hAB'⟩ := mem_nhds_prod_iff.1 (inter_mem (hO.mem_nhds hO₀)
    (((hcψ T (right_mem_Icc.2 hT.le)).continuousAt (hO.mem_nhds hO₀)).sub
      ((hcψ 0 (left_mem_Icc.2 hT.le)).continuousAt (hO.mem_nhds hO₀))
        |>.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.2 hpos₀))))
  obtain ⟨η₀, hη₀, hA'⟩ := Metric.mem_nhds_iff.1 hA'
  set η := η₀ / 4
  have hη : 0 < η := by positivity
  set V := interior B'
  have hV : IsOpen V := isOpen_interior
  have huV : u ∈ V := mem_interior_iff_mem_nhds.2 hB'
  have hin : ∀ τ, |τ| ≤ 2 * η → ∀ v ∈ V, (τ, v) ∈ O ∧
      ψ (g (τ + 0) v) < ψ (g (τ + T) v) := fun τ hτ v hv => by
    have h := hAB' (mk_mem_prod (hA' (show τ ∈ ball (0 : ℝ) η₀ by
      simp only [mem_ball, Real.dist_0_eq_abs]
      linarith [show η = η₀ / 4 from rfl])) (interior_subset hv))
    exact ⟨h.1, sub_pos.1 h.2⟩
  -- the mean
  set K := Icc (-(2 * η)) (T + 2 * η)
  have hKs : ∀ s ∈ K, ∀ v ∈ V, g s v ∈ Θ.source := fun s hs v hv => by
    rcases le_or_gt s (2 * η) with h | h
    · simpa using hshift _ (hin s (abs_le.2 ⟨hs.1, h⟩) v hv).1 0 (left_mem_Icc.2 hT.le)
    · rcases le_or_gt s T with h' | h'
      · simpa using hshift _ (hin 0 (by simp [hη.le]) v hv).1 s ⟨by linarith, h'⟩
      · simpa using hshift _ (hin (s - T) (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩) v hv).1 T
          (right_mem_Icc.2 hT.le)
  have hKle : -(2 * η) ≤ T + 2 * η := by linarith
  set f : V → ℝ → ℝ := fun v s => ψ (g (projIcc _ _ hKle s) v)
  have hf : Continuous (Function.uncurry f) :=
    hψ.comp_continuous (f := fun q : V × ℝ => g (projIcc _ _ hKle q.2) q.1)
      (hg.comp (f := fun q : V × ℝ => ((projIcc _ _ hKle q.2 : ℝ), (q.1 : M))) (by fun_prop))
      fun q => hKs _ (projIcc _ _ hKle q.2).2 _ q.1.2
  have hfs : ∀ v, Continuous (f v) := fun v => hf.comp (Continuous.prodMk_right v)
  have hfeq : ∀ (v : V), ∀ s ∈ K, f v s = ψ (g s v) := fun v s hs => by
    simp [f, projIcc_of_mem hKle hs]
  set F : ℝ → V → ℝ := fun τ v => ∫ s in (0 : ℝ)..T, f v (s + τ)
  have hF : Continuous fun q : ℝ × V => F q.1 q.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × V) s => f q.2 (s + q.1))
      (hf.comp (f := fun p : (ℝ × V) × ℝ => (p.1.2, p.2 + p.1.1)) (by fun_prop)) 0 T
  have hmono : ∀ v : V, StrictMonoOn (fun τ => F τ v) (Icc (-η) η) := by
    intro v τ hτ τ' hτ' hlt
    have hint : ∀ a b, IntervalIntegrable (f v) volume a b := fun a b =>
      (hfs v).intervalIntegrable a b
    simp only [F, intervalIntegral.integral_comp_add_right]
    rw [← sub_pos, intervalIntegral.integral_interval_sub_interval_comm' (hint _ _) (hint _ _)
      (hint _ _)]
    have hcomp : ∫ s in T + τ..T + τ', f v s = ∫ s in 0 + τ..0 + τ', f v (s + T) := by
      rw [intervalIntegral.integral_comp_add_right]
      ring_nf
    have hintT : IntervalIntegrable (fun s => f v (s + T)) volume (0 + τ) (0 + τ') :=
      ((hfs v).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    rw [hcomp, ← intervalIntegral.integral_sub hintT (hint _ _)]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hintT.sub (hint _ _))
      (fun s hs => sub_pos.2 ?_) (by linarith)
    obtain ⟨h₁, h₂⟩ := hs
    rw [hfeq v s ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩,
      hfeq v (s + T) ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩]
    simpa using (hin s (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ'.2]⟩) v v.2).2
  have hshiftF : ∀ (v : V) (σ τ : ℝ) (h : g σ v ∈ V), |σ| ≤ η → |τ| ≤ η →
      F τ ⟨g σ v, h⟩ = F (σ + τ) v := by
    intro v σ τ h hσ hτ
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hT.le] at hs
    obtain ⟨a₁, a₂⟩ := abs_le.1 hσ
    obtain ⟨b₁, b₂⟩ := abs_le.1 hτ
    rw [hfeq _ (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      hfeq _ (s + (σ + τ)) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    show ψ (g (s + τ) (g σ v)) = _
    rw [hadd]
    ring_nf
  exact ⟨V, η, F, hV, huV,
    fun v hv => hzero v ▸ hKs 0 ⟨by linarith, by linarith⟩ v hv, hη, hF, hmono, hshiftF⟩

/-- A clock is read at the level of the point exactly once, at a time continuous in the place. -/
theorem exists_time {V : Set M} (hV : IsOpen V) {η : ℝ} (hη : 0 < η)
    {F : ℝ → V → ℝ} (hF : Continuous fun q : ℝ × V => F q.1 q.2)
    (hmono : ∀ v : V, StrictMonoOn (fun τ => F τ v) (Icc (-η) η)) {u : M} (huV : u ∈ V) :
    ∃ (V₁ : Set M) (h : V₁ ⊆ V) (σ : V₁ → ℝ), IsOpen V₁ ∧ u ∈ V₁ ∧ Continuous σ ∧
      (∀ v, σ v ∈ Ioo (-η) η ∧ F (σ v) ⟨v, h v.2⟩ = F 0 ⟨u, huV⟩) ∧
      ∀ (v : V₁) τ, |τ| ≤ η → F τ ⟨v, h v.2⟩ = F 0 ⟨u, huV⟩ → σ v = τ := by
  set c := F 0 ⟨u, huV⟩
  have hmI : ∀ {a : ℝ}, |a| ≤ η → a ∈ Icc (-η) η := fun h => abs_le.1 h
  obtain ⟨V₁, hV₁, huV₁, hV₁V, hsign⟩ : ∃ V₁ : Set M, IsOpen V₁ ∧ u ∈ V₁ ∧ ∃ h : V₁ ⊆ V,
      ∀ v (hv : v ∈ V₁), F (-η) ⟨v, h hv⟩ < c ∧ c < F η ⟨v, h hv⟩ := by
    set O' : Set V := {v | F (-η) v < c ∧ c < F η v}
    have hO' : IsOpen O' :=
      (isOpen_lt (hF.comp (Continuous.prodMk_right _)) continuous_const).inter
        (isOpen_lt continuous_const (hF.comp (Continuous.prodMk_right _)))
    refine ⟨Subtype.val '' O', hV.isOpenEmbedding_subtypeVal.isOpenMap _ hO', ⟨⟨u, huV⟩,
      ⟨hmono _ (left_mem_Icc.2 (by linarith)) (hmI (by simp [hη.le])) (by linarith),
        hmono _ (hmI (by simp [hη.le])) (right_mem_Icc.2 (by linarith)) hη⟩, rfl⟩,
      Subtype.coe_image_subset _ _, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  have hex : ∀ v : V₁, ∃ σ ∈ Ioo (-η) η, F σ ⟨v, hV₁V v.2⟩ = c := fun v => by
    obtain ⟨σ, hσ, he⟩ := intermediate_value_Ioo (by linarith)
      (hF.comp (Continuous.prodMk_left (⟨v, hV₁V v.2⟩ : V))).continuousOn (hsign v v.2)
    exact ⟨σ, hσ, he⟩
  choose σ hσ hσc using hex
  have huniq : ∀ (v : V₁) τ, |τ| ≤ η → F τ ⟨v, hV₁V v.2⟩ = c → σ v = τ := fun v τ hτ he =>
    (hmono _).injOn (Ioo_subset_Icc_self (hσ v)) (hmI hτ) ((hσc v).trans he.symm)
  have hσc' : Continuous σ := by
    have hFv : ∀ τ, Continuous fun v : V₁ => F τ ⟨v, hV₁V v.2⟩ := fun τ =>
      hF.comp (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))
    refine continuous_iff_continuousAt.2 fun v => Metric.tendsto_nhds.2 fun r hr => ?_
    obtain ⟨l, hl₁, hl₂, hl₃⟩ : ∃ l, -η ≤ l ∧ l < σ v ∧ σ v - r < l :=
      ⟨max ((-η + σ v) / 2) (σ v - r / 2), le_max_of_le_left (by linarith [(hσ v).1]),
        max_lt (by linarith [(hσ v).1]) (by linarith), lt_max_of_lt_right (by linarith)⟩
    obtain ⟨m, hm₁, hm₂, hm₃⟩ : ∃ m, m ≤ η ∧ σ v < m ∧ m < σ v + r :=
      ⟨min ((η + σ v) / 2) (σ v + r / 2), min_le_of_left_le (by linarith [(hσ v).2]),
        lt_min (by linarith [(hσ v).2]) (by linarith), min_lt_of_right_lt (by linarith)⟩
    have hlI : l ∈ Icc (-η) η := ⟨hl₁, by linarith⟩
    have hmI' : m ∈ Icc (-η) η := ⟨by linarith, hm₁⟩
    filter_upwards [((isOpen_Iio.preimage (hFv l)).inter (isOpen_Ioi.preimage (hFv m))).mem_nhds
      (show v ∈ (fun w : V₁ => F l ⟨w, hV₁V w.2⟩) ⁻¹' Iio c ∩
        (fun w : V₁ => F m ⟨w, hV₁V w.2⟩) ⁻¹' Ioi c from
      ⟨(hmono _ hlI (Ioo_subset_Icc_self (hσ v)) hl₂).trans_eq (hσc v),
        (hσc v).symm.trans_lt (hmono _ (Ioo_subset_Icc_self (hσ v)) hmI' hm₂)⟩)] with w hw
    have h₁ := ((hmono _).lt_iff_lt hlI (Ioo_subset_Icc_self (hσ w))).1
      (lt_of_lt_of_eq hw.1 (hσc w).symm)
    have h₂ := ((hmono _).lt_iff_lt (Ioo_subset_Icc_self (hσ w)) hmI').1
      (lt_of_eq_of_lt (hσc w) hw.2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨V₁, hV₁V, σ, hV₁, huV₁, hσc', fun v => ⟨hσ v, hσc v⟩, huniq⟩

include hg hzero hadd hfree hu in
/-- **A slice of the flow.**  Near the point the space is the product of a set and the line. -/
theorem exists_slice : ∃ (S : Set M) (p : S) (e : OpenPartialHomeomorph (S × ℝ) ℂ) (U : Set S)
    (δ : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < δ ∧ p.1 = u ∧ U ×ˢ Ioo (-δ) δ ⊆ e.source ∧
      (∀ q ∈ e.source, g q.2 q.1.1 ∈ Θ.source ∧ e q = Θ (g q.2 q.1.1)) ∧
      ∀ W ∈ 𝓝 p, ∀ᶠ w in 𝓝 u, ∃ s ∈ W, ∃ τ, g τ w = s.1 := by
  classical
  obtain ⟨V, η, F, hV, huV, hVsrc, hη, hF, hmono, hshiftF⟩ :=
    exists_clock hg hzero hadd hfree Θ hu
  obtain ⟨V₁, hV₁V, σ, hV₁, huV₁, hσc', hσspec, huniq⟩ := exists_time hV hη hF hmono huV
  have hσ := fun v => (hσspec v).1
  have hσc := fun v => (hσspec v).2
  set c := F 0 ⟨u, huV⟩
  -- the slice
  set S : Set M := {v | ∃ h : v ∈ V₁, F 0 ⟨v, hV₁V h⟩ = c}
  have hr : ∀ (v : V₁), g (σ v) v ∈ V₁ → g (σ v) v ∈ S := fun v h => ⟨h, by
    rw [hshiftF ⟨v, hV₁V v.2⟩ (σ v) 0 (hV₁V h) (abs_le.2 (Ioo_subset_Icc_self (hσ v)))
      (by simp [hη.le]), add_zero]
    exact hσc v⟩
  have hσu : σ ⟨u, huV₁⟩ = 0 := huniq _ 0 (by simp [hη.le]) rfl
  have hcr : Continuous fun v : V₁ => g (σ v) v :=
    hg.comp (hσc'.prodMk continuous_subtype_val)
  set V₂ : Set M := Subtype.val '' {v : V₁ | g (σ v) v ∈ V₁}
  have hV₂ : IsOpen V₂ := hV₁.isOpenEmbedding_subtypeVal.isOpenMap _ (hV₁.preimage hcr)
  have huV₂ : u ∈ V₂ := ⟨⟨u, huV₁⟩, by simp [hσu, hzero, huV₁], rfl⟩
  have hV₂₁ : V₂ ⊆ V₁ := Subtype.coe_image_subset _ _
  have hsrc₂ : V₂ ⊆ Θ.source := fun v hv => hVsrc (hV₁V (hV₂₁ hv))
  have hkey : ∀ v (hv : v ∈ V₂), g (σ ⟨v, hV₂₁ hv⟩) v ∈ V₁ := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  let p : S := ⟨u, huV₁, rfl⟩
  let inv : ℂ → S × ℝ := fun z => if h : Θ.symm z ∈ V₂ then
    (⟨_, hr ⟨_, hV₂₁ h⟩ (hkey _ h)⟩, -σ ⟨_, hV₂₁ h⟩) else (p, 0)
  have hflow : ∀ (s : S) τ, |τ| < η → ∀ h : g τ s.1 ∈ V₁, σ ⟨g τ s.1, h⟩ = -τ :=
    fun s τ hτ h => huniq ⟨_, h⟩ (-τ) (by simpa using hτ.le) (by
      rw [hshiftF ⟨s, hV₁V s.2.1⟩ τ (-τ) (hV₁V h) hτ.le (by simpa using hτ.le), add_neg_cancel]
      exact s.2.2)
  let e : OpenPartialHomeomorph (S × ℝ) ℂ :=
    { toFun := fun q => Θ (g q.2 q.1.1)
      invFun := inv
      source := {q | |q.2| < η ∧ g q.2 q.1.1 ∈ V₂}
      target := Θ '' V₂
      map_source' := fun q hq => mem_image_of_mem _ hq.2
      map_target' := by
        rintro _ ⟨v, hv, rfl⟩
        have he := Θ.left_inv (hsrc₂ hv)
        have hv' : Θ.symm (Θ v) ∈ V₂ := he.symm ▸ hv
        simp only [inv, dif_pos hv', mem_ofPred_eq, abs_neg, hadd, add_neg_cancel, hzero]
        exact ⟨abs_lt.2 (hσ _), hv'⟩
      left_inv' := by
        rintro ⟨s, τ⟩ ⟨hτ, hq⟩
        have he := Θ.left_inv (hsrc₂ hq)
        have hv' : Θ.symm (Θ (g τ s.1)) ∈ V₂ := he.symm ▸ hq
        have hσ' : σ ⟨Θ.symm (Θ (g τ s.1)), hV₂₁ hv'⟩ = -τ := by
          simp only [he]
          exact hflow s τ hτ _
        simp only [inv, dif_pos hv', hσ', neg_neg, Prod.mk.injEq, and_true]
        exact Subtype.ext (by simp [he, hadd, hzero])
      right_inv' := by
        rintro _ ⟨v, hv, rfl⟩
        have he := Θ.left_inv (hsrc₂ hv)
        have hv' : Θ.symm (Θ v) ∈ V₂ := he.symm ▸ hv
        simp only [inv, dif_pos hv', hadd, add_neg_cancel, hzero, he]
      open_source := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
        (hV₂.preimage (hg.comp (continuous_snd.prodMk
          (continuous_subtype_val.comp continuous_fst))))
      open_target := Θ.isOpen_image_of_subset_source hV₂ hsrc₂
      continuousOn_toFun := Θ.continuousOn.comp
        (hg.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).continuousOn
        fun q hq => hsrc₂ hq.2
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hmem' : ∀ z : ↥(Θ '' V₂), Θ.symm z.1 ∈ V₂ := by
          rintro ⟨_, v, hv, rfl⟩
          exact (Θ.left_inv (hsrc₂ hv)).symm ▸ hv
        have hm : Continuous fun z : ↥(Θ '' V₂) => (⟨Θ.symm z.1, hV₂₁ (hmem' z)⟩ : V₁) :=
          (Θ.continuousOn_symm.comp_continuous continuous_subtype_val fun z =>
            image_subset_iff.2 (fun v hv => Θ.map_source (hsrc₂ hv)) z.2).subtype_mk _
        refine ((Continuous.subtype_mk (p := fun v => v ∈ S) (hcr.comp hm)
          fun z => hr _ (hkey _ (hmem' z))).prodMk (hσc'.comp hm).neg).congr fun z => ?_
        simp only [domRestrict_apply, inv, dif_pos (hmem' z)]
        rfl }
  have hpe : (p, (0 : ℝ)) ∈ e.source := ⟨by simpa using hη, by simpa [p, hzero] using huV₂⟩
  obtain ⟨A₂, hA₂, B₂, hB₂, hsub⟩ := mem_nhds_prod_iff.1 (e.open_source.mem_nhds hpe)
  obtain ⟨δ, hδ, hB₂'⟩ := Metric.mem_nhds_iff.1 hB₂
  refine ⟨S, p, e, interior A₂, δ, isOpen_interior, mem_interior_iff_mem_nhds.2 hA₂, hδ, rfl,
    fun q hq => hsub ⟨interior_subset hq.1, hB₂' (by
      rw [Real.ball_eq_Ioo]
      simpa using hq.2)⟩, fun q hq => ⟨hsrc₂ hq.2, rfl⟩, fun W hW => ?_⟩
  have he0 : e (p, 0) = Θ u := congrArg Θ (hzero u)
  have hsymm' : ∀ z, e.symm z = inv z := fun z => rfl
  have hc' : ContinuousAt (fun z => (e.symm z).1) (Θ u) :=
    continuous_fst.continuousAt.comp (he0 ▸ e.continuousAt_symm (e.map_source hpe))
  have hsymm : (e.symm (Θ u)).1 = p := by rw [← he0, e.left_inv hpe]
  filter_upwards [hV₂.mem_nhds huV₂, (Θ.continuousAt hu).preimage_mem_nhds
    (hc'.preimage_mem_nhds (by rwa [hsymm]))] with w hw hw'
  refine ⟨_, hw', σ ⟨w, hV₂₁ hw⟩, ?_⟩
  have hv' : Θ.symm (Θ w) ∈ V₂ := (Θ.left_inv (hsrc₂ hw)).symm ▸ hw
  simp only [hsymm', inv, dif_pos hv', Θ.left_inv (hsrc₂ hw)]

include hg hzero hadd hfree hu in
/-- **The transverse arc**: small times do not repeat it and its short pieces meet the orbits
of all nearby points. -/
theorem exists_arc [T2Space M] : ∃ (γ : ℝ → M) (a b η : ℝ), a < 0 ∧ 0 < b ∧ 0 < η ∧
    ContinuousOn γ (Icc a b) ∧ γ 0 = u ∧
    (∀ r ∈ Icc a b, ∀ r' ∈ Icc a b, ∀ τ, |τ| < η → g τ (γ r) = γ r' → r = r') ∧
    ∀ ε > 0, ∀ᶠ w in 𝓝 u, ∃ r, |r| ≤ ε ∧ ∃ τ, g τ w = γ r := by
  obtain ⟨S, p, e, U, δ, hU, hpU, hδ, hp, hUe, he, hcov⟩ := exists_slice hg hzero hadd hfree Θ hu
  obtain ⟨γ, a, b, ha, hb, hγ, hinj, hmaps, h0, hnhds⟩ :=
    LineFactor.exists_arc_mem_nhds e hUe hδ hU hpU
  refine ⟨fun r => (γ r).1, a, b, δ, ha, hb, hδ, continuous_subtype_val.comp_continuousOn hγ,
    by simp [h0, hp], fun r hr r' hr' τ hτ h => ?_, fun ε hε => ?_⟩
  · have h₁ : (γ r, τ) ∈ e.source := hUe ⟨hmaps hr, abs_lt.1 hτ⟩
    have h₂ : (γ r', (0 : ℝ)) ∈ e.source := hUe ⟨hmaps hr', by linarith, hδ⟩
    exact hinj hr hr' (congrArg Prod.fst (e.injOn h₁ h₂ (by
      rw [(he _ h₁).2, (he _ h₂).2, hzero, h])))
  · set a' := max a (-ε)
    set b' := min b ε
    have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hopen := LineFactor.isOpen_image_Ioo e hUe hδ (hγ.mono hsub) (hinj.mono hsub)
      (hmaps.mono hsub subset_rfl)
    filter_upwards [hcov _ (hopen.mem_nhds ⟨0, ⟨max_lt ha (neg_neg_of_pos hε), lt_min hb hε⟩,
      h0⟩)] with w ⟨s, ⟨r, hr, hs⟩, τ, hτ⟩
    exact ⟨r, abs_le.2 ⟨(le_max_right _ _).trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩, τ,
      by rw [hτ, hs]⟩

end Topology.FreeFlow
