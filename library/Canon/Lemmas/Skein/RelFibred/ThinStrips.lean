/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelFibred.ThinClean
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.Fibred.StandardGerm
import Canon.Lemmas.Analysis.StadiumStrip

/-!
# The thin germ of a standard crossing lies on the two strips

Let a collared parametrised relative framed link be a standard crossing over the square of half
side `14/5` of a fibre chart: two of its bands are there the upper and the lower strip of the
standard crossing, and no other part of a centre line lies over the open square of half side
`27/10`.  Then for all small widths the thin germ of the link is, near every parameter of a
centre line of the thin germ whose point lies over the open square of half side `53/20`, one of
the two strips composed with an immersion of the plane of parameters whose lengthwise velocity
is nearly parallel to the strip.  The way back of a rectangle runs beside the centre line of
the rectangle, inside the same strip; its slope against the centre line is small for small
widths.

## Main results

* `Skein.RelFibred.exists_strip_of_periodic`, `Skein.RelFibred.exists_strip_of_stadium`: a
  closed band, and the stadium loop of a rectangle, which lie lengthwise on a strip of a chart.
* `Skein.RelFibred.exists_forall_strip_thinGerm_of_crossing`: the local form of the thin germ of
  a standard crossing over the square.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- **A closed band on a strip.**  If a closed band is, lengthwise and up to a change of
parameters, a strip of a chart on the window `[-14/5, 14/5]`, then near every parameter of its
centre line inside the window it is the strip composed with an affine immersion. -/
theorem exists_strip_of_periodic {β : ℝ × ℝ → W} (hper : ∀ σ t, β (σ + 1, t) = β (σ, t))
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ c ε : ℝ} (hc : c ≠ 0) (hε : |ε| = 1)
    (hS : ∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
      β (t₀ + c * x, ε * r) = ψ (S (x, r)))
    {σ t : ℝ} (ht : |t| < 14 / 5) {z : ℤ} (hz : t₀ + c * t = σ + z) :
    ∃ G : ℝ × ℝ → ℝ × ℝ, (∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), β r = ψ (S (G r))) ∧
      DifferentiableAt ℝ G (σ, 0) ∧ Function.Injective (fderiv ℝ G (σ, 0)) ∧
      |(fderiv ℝ G (σ, 0) (1, 0)).2| < 4 * |(fderiv ℝ G (σ, 0) (1, 0)).1| := by
  have hεε : ε * ε = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hε with h | h <;> rw [h] <;> norm_num
  have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε
  have hG : HasFDerivAt (fun r : ℝ × ℝ => ((r.1 - (t₀ - z)) / c, ε * r.2))
      ((c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (σ, 0) := by
    have h1 : HasFDerivAt (fun r : ℝ × ℝ => (r.1 - (t₀ - z)) / c)
        (c⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (σ, 0) := by
      simp only [div_eq_inv_mul]
      exact (hasFDerivAt_fst.sub_const _).const_mul c⁻¹
    exact h1.prodMk (hasFDerivAt_snd.const_mul ε)
  have hval : ∀ v : ℝ × ℝ, fderiv ℝ (fun r : ℝ × ℝ => ((r.1 - (t₀ - z)) / c, ε * r.2)) (σ, 0) v =
      (v.1 / c, ε * v.2) := by
    intro v
    rw [hG.fderiv]
    simp [div_eq_inv_mul]
  refine ⟨fun r => ((r.1 - (t₀ - z)) / c, ε * r.2), ?_, hG.differentiableAt,
    fun v v' hvv => ?_, ?_⟩
  · have hopen : IsOpen {r : ℝ × ℝ | |(r.1 - (t₀ - z)) / c| < 14 / 5 ∧ |r.2| < 1} :=
      (isOpen_lt (f := fun r : ℝ × ℝ => |(r.1 - (t₀ - z)) / c|) (by fun_prop)
        continuous_const).inter
        (isOpen_lt (f := fun r : ℝ × ℝ => |r.2|) (by fun_prop) continuous_const)
    have hmem : ((σ, 0) : ℝ × ℝ) ∈
        {r : ℝ × ℝ | |(r.1 - (t₀ - z)) / c| < 14 / 5 ∧ |r.2| < 1} := by
      refine ⟨?_, by simp⟩
      have : (σ - (t₀ - z)) / c = t := by
        rw [div_eq_iff hc]
        linarith
      simpa [this] using ht
    filter_upwards [hopen.mem_nhds hmem] with r hr
    have h1 := hS ((r.1 - (t₀ - z)) / c) ⟨(abs_lt.1 hr.1).1.le, (abs_lt.1 hr.1).2.le⟩ (ε * r.2)
      (by
        have : |ε * r.2| < 1 := by rw [abs_mul, hε, one_mul]; exact hr.2
        exact ⟨(abs_lt.1 this).1.le, (abs_lt.1 this).2.le⟩)
    have e1 : t₀ + c * ((r.1 - (t₀ - z)) / c) = r.1 + z := by
      field_simp
      ring
    have e2 : ε * (ε * r.2) = r.2 := by rw [← mul_assoc, hεε, one_mul]
    rw [e1, e2] at h1
    have hp : Function.Periodic (fun σ' => β (σ', r.2)) 1 := fun σ' => hper σ' r.2
    have h2 := hp.int_mul z r.1
    simp only [mul_one] at h2
    rw [← h1, h2]
  · rw [hval, hval, Prod.mk.injEq] at hvv
    refine Prod.ext ?_ (mul_left_cancel₀ hε0 hvv.2)
    have := hvv.1
    field_simp at this
    exact this
  · rw [hval]
    simp only [mul_zero, abs_zero]
    have : (0 : ℝ) < |1 / c| := abs_pos.2 (one_div_ne_zero hc)
    linarith

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] in
/-- **A thin rectangle on a strip.**  If a rectangle is, lengthwise and up to a change of
parameters, a strip of a chart on the window `[-14/5, 14/5]`, then near every parameter of the
centre line of its stadium loop whose point lies inside the window, the loop band is the strip
composed with an immersion; the lengthwise velocity of the immersion is nearly parallel to the
strip if the stadium is thin and the parameter lies on the axis or over its middle part. -/
theorem exists_strip_of_stadium {α : ℝ × ℝ → W}
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ c ε : ℝ} (hc : c ≠ 0) (hε : |ε| = 1)
    (hS : ∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
      α (t₀ + c * x, ε * r) = ψ (S (x, r)))
    {δ w : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hw : 0 < w) (hw' : w ≤ δ / 4) {σ : ℝ}
    (ht : |(Real.stadiumLam δ σ - t₀) / c| < 14 / 5)
    (hwc : 16 / (3 * δ ^ 2) * w * |c| < 4)
    (hσ : 0 ≤ Real.sin (2 * Real.pi * σ) ∨ Real.stadiumLam δ σ ∈ Icc δ (1 - δ)) :
    ∃ G : ℝ × ℝ → ℝ × ℝ,
      (∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), α (Real.stadium δ w r) = ψ (S (G r))) ∧
      DifferentiableAt ℝ G (σ, 0) ∧ Function.Injective (fderiv ℝ G (σ, 0)) ∧
      |(fderiv ℝ G (σ, 0) (1, 0)).2| < 4 * |(fderiv ℝ G (σ, 0) (1, 0)).1| := by
  have hεε : ε * ε = 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 hε with h | h <;> rw [h] <;> norm_num
  have hcd := Real.contDiff_stadium hδ hδ' hw
  refine ⟨fun r => (((Real.stadium δ w r).1 - t₀) / c, ε * (Real.stadium δ w r).2), ?_,
    Real.stadium_strip_kinematics hδ hδ' hw hc hε hwc hσ⟩
  have hopen : IsOpen {r : ℝ × ℝ | |((Real.stadium δ w r).1 - t₀) / c| < 14 / 5} :=
    isOpen_lt (f := fun r : ℝ × ℝ => |((Real.stadium δ w r).1 - t₀) / c|)
      (((hcd.continuous.fst.sub continuous_const).div_const c).abs) continuous_const
  have hmem : ((σ, 0) : ℝ × ℝ) ∈
      {r : ℝ × ℝ | |((Real.stadium δ w r).1 - t₀) / c| < 14 / 5} := by
    simpa [Real.stadium_apply_zero] using ht
  filter_upwards [hopen.mem_nhds hmem] with r hr
  obtain ⟨-, hr2⟩ := Real.stadium_mem hδ hδ' hw hw' r
  have hr2' : |ε * (Real.stadium δ w r).2| ≤ 1 := by
    rw [abs_mul, hε, one_mul, abs_le]
    constructor <;> linarith [hr2.1, hr2.2]
  have h1 := hS (((Real.stadium δ w r).1 - t₀) / c) ⟨(abs_lt.1 hr).1.le, (abs_lt.1 hr).2.le⟩
    (ε * (Real.stadium δ w r).2) (abs_le.1 hr2')
  have e1 : t₀ + c * (((Real.stadium δ w r).1 - t₀) / c) = (Real.stadium δ w r).1 := by
    field_simp
    ring
  have e2 : ε * (ε * (Real.stadium δ w r).2) = (Real.stadium δ w r).2 := by
    rw [← mul_assoc, hεε, one_mul]
  rw [e1, e2] at h1
  exact h1

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The thin germ of a standard crossing lies on the two strips.**  Let a collared
parametrised relative framed link be a standard crossing over the square of half side `14/5` of
a fibre chart.  Then for all small widths `w`, near every parameter of a centre line of the
thin germ whose point lies over the open square of half side `53/20`, the thin germ is the
upper or the lower strip of the standard crossing composed with an immersion of the plane of
parameters, whose lengthwise velocity has slope less than `4` against the strip. -/
theorem exists_forall_strip_thinGerm_of_crossing [T2Space W] [T2Space F]
    (hps : IsSectioned I (𝓡∂ 2) p s) (hψ : IsFibreChart o p e ψ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {δ₀ : ℝ} (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (hzone : Disjoint (zone χ δ₀) (e.symm '' {v | |v 0| ≤ 14 / 5 ∧ |v 1| ≤ 14 / 5}))
    {x₁ x₂ : Fin (n + m)} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ window (relPer n m) x₁ ∧
        relGerm b a x₁ (t₁ + c₁ * x, e₁ * r) = ψ (overStrip (x, r)))
    (hunder : ∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * x ∈ window (relPer n m) x₂ ∧
        relGerm b a x₂ (t₂ + c₂ * x, e₂ * r) = ψ (underStrip (x, r)))
    (hcore : ∀ x, ∀ σ ∈ window (relPer n m) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
      |q 1| < 27 / 10 → relGerm b a x (σ, 0) = ψ q →
      (∃ t : ℝ, |t| ≤ 14 / 5 ∧ SameParam (relPer n m) x x₁ σ (t₁ + c₁ * t) ∧
          q = overStrip (t, 0)) ∨
        ∃ t : ℝ, |t| ≤ 14 / 5 ∧ SameParam (relPer n m) x x₂ σ (t₂ + c₂ * t) ∧
          q = underStrip (t, 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ w ∈ Ioc 0 w₀, w ≤ δ / 4 → ∀ x σ,
      p (thinGerm δ w b a x (σ, 0)) ∈ e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20} →
      ∃ (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (G : ℝ × ℝ → ℝ × ℝ),
        (S = overStrip ∨ S = underStrip) ∧
        (∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), thinGerm δ w b a x r = ψ (S (G r))) ∧
        DifferentiableAt ℝ G (σ, 0) ∧ Function.Injective (fderiv ℝ G (σ, 0)) ∧
        |(fderiv ℝ G (σ, 0) (1, 0)).2| < 4 * |(fderiv ℝ G (σ, 0) (1, 0)).1| := by
  have hδ' : δ < 1 / 2 := lt_of_le_of_lt hδ₀ hcol.2.1
  have hsm := h.2.2.1
  have hbd := h.2.2.2.2.2.2.1
  have hc01 : ∀ i : Fin 2, Continuous fun v : EuclideanSpace ℝ (Fin 2) => |v i| := fun i =>
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hosq : ∀ ρ : ℝ, IsOpen {v : EuclideanSpace ℝ (Fin 2) | |v 0| < ρ ∧ |v 1| < ρ} := fun ρ =>
    (isOpen_lt (hc01 0) continuous_const).inter (isOpen_lt (hc01 1) continuous_const)
  set Qc : Set F := e.symm '' {v | |v 0| ≤ 53 / 20 ∧ |v 1| ≤ 53 / 20} with hQc
  set U : Set F := e.symm '' {v | |v 0| < 27 / 10 ∧ |v 1| < 27 / 10} with hU
  have hQcc : IsClosed Qc := (hψ.isCompact_symm_image (isCompact_plane_closedBox _)).isClosed
  have hUo : IsOpen U := e.isOpen_image_symm_of_subset_target (hosq _) fun v _ => by
    rw [hψ.target_eq]
    exact mem_univ v
  have hQU : Qc ⊆ U := image_mono fun v hv =>
    ⟨lt_of_le_of_lt hv.1 (by norm_num), lt_of_le_of_lt hv.2 (by norm_num)⟩
  have hQQ : e.symm '' {v | |v 0| < 53 / 20 ∧ |v 1| < 53 / 20} ⊆ Qc :=
    image_mono fun v hv => ⟨hv.1.le, hv.2.le⟩
  have hQZ : Qc ⊆ e.symm '' {v | |v 0| ≤ 14 / 5 ∧ |v 1| ≤ 14 / 5} :=
    image_mono fun v hv => ⟨hv.1.trans (by norm_num), hv.2.trans (by norm_num)⟩
  set R : Set (ℝ × ℝ) := Icc (δ / 4) (1 - δ / 4) ×ˢ Icc (-1 : ℝ) 1 with hR
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRsub : R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl
  have hcont : ∀ j, ContinuousOn (fun q => p (a j q)) R := fun j =>
    hps.contMDiff_proj.continuous.comp_continuousOn ((hsm j).continuousOn.mono hRsub)
  have hint : ∀ j, ∀ q ∈ R, I.IsInteriorPoint (a j q) := by
    intro j q hq
    have h1 := hbd j q (hRsub hq)
    have hnb : a j q ∉ regionBoundary I univ := fun hmem =>
      (h1.2.1 hmem).elim (fun e0 => by have := hq.1.1; linarith)
        (fun e1 => by have := hq.1.2; linarith)
    exact (mem_diff_regionBoundary_iff.1 ⟨h1.1, hnb⟩).2
  -- a point of a thin rectangle over the square `53/20` has its centre point over `27/10`
  have htube : ∀ j, ∃ η : ℝ, 0 < η ∧ ∀ q ∈ R, |q.2| ≤ η → p (a j q) ∈ Qc →
      p (a j (q.1, 0)) ∈ U := by
    intro j
    have hcont0 : ContinuousOn (fun q : ℝ × ℝ => p (a j (q.1, 0))) R :=
      (hcont j).comp (f := fun q : ℝ × ℝ => ((q.1, 0) : ℝ × ℝ)) (by fun_prop)
        fun q hq => ⟨hq.1, by simp⟩
    set A : Set (ℝ × ℝ) := (R ∩ (fun q => p (a j q)) ⁻¹' Qc) ∩
      (R ∩ (fun q : ℝ × ℝ => p (a j (q.1, 0))) ⁻¹' Uᶜ) with hAdef
    have hA : IsCompact A :=
      hRc.of_isClosed_subset
        (((hcont j).preimage_isClosed_of_isClosed hRc.isClosed hQcc).inter
          (hcont0.preimage_isClosed_of_isClosed hRc.isClosed hUo.isClosed_compl))
        fun q hq => hq.1.1
    rcases A.eq_empty_or_nonempty with hem | hne
    · refine ⟨1, one_pos, fun q hq _ hqQ => ?_⟩
      by_contra hqU
      have hqA : q ∈ A := ⟨⟨hq, hqQ⟩, hq, hqU⟩
      rw [hem] at hqA
      exact hqA
    · obtain ⟨q₀, hq₀, hmin⟩ := hA.exists_isMinOn hne continuous_snd.abs.continuousOn
      have hpos : 0 < |q₀.2| := by
        refine abs_pos.2 fun h0 => ?_
        have e0 : q₀ = (q₀.1, 0) := Prod.ext rfl h0
        have h1 : p (a j q₀) ∈ Qc := hq₀.1.2
        have h2 : p (a j (q₀.1, 0)) ∉ U := hq₀.2.2
        rw [← e0] at h2
        exact h2 (hQU h1)
      refine ⟨|q₀.2| / 2, half_pos hpos, fun q hq hle hqQ => ?_⟩
      by_contra hqU
      have hqA : q ∈ A := ⟨⟨hq, hqQ⟩, hq, hqU⟩
      have := isMinOn_iff.1 hmin q hqA
      linarith
  choose η hη htube2 using htube
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ j, η₀ ≤ η j / 2 := by
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · exact ⟨1, one_pos, fun j => (hm.false j).elim⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j => η j / 2
      exact ⟨η j₀ / 2, half_pos (hη j₀), hj₀⟩
  have hden : 0 < 8 * (|c₁| + |c₂| + 1) := by positivity
  refine ⟨min η₀ (3 * δ ^ 2 / (8 * (|c₁| + |c₂| + 1))), lt_min hη₀ (by positivity),
    fun w hw hwδ x σ hQ => ?_⟩
  have hwη : ∀ j, 2 * w ≤ η j := fun j => by
    have h1 := hη₀le j
    have h2 := hw.2.trans (min_le_left _ _)
    linarith
  have hwc : ∀ c : ℝ, |c| ≤ |c₁| + |c₂| → 16 / (3 * δ ^ 2) * w * |c| < 4 := by
    intro c hc
    have h1 : w * (8 * (|c₁| + |c₂| + 1)) ≤ 3 * δ ^ 2 :=
      (le_div_iff₀ hden).1 (hw.2.trans (min_le_right _ _))
    have hδ2 : 0 < 3 * δ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hδ2]
    nlinarith [hw.1, mul_le_mul_of_nonneg_left hc hw.1.le]
  induction x using Fin.addCases with
  | left i =>
    have hg := isBandGerm_thinGerm h hδ hδ' hw.1 hwδ
    have hi := hg.2.2.2.2 (Fin.castAdd m i) σ
    simp only [thinGerm_castAdd] at hQ hi ⊢
    obtain ⟨q, hq⟩ := hψ.mem_range _ hi (hψ.mem_symm_image_iff.1 hQ).1
    have hqq := (hψ.mem_symm_image_iff.1 hQ).2
    rw [← hq, hψ.chart_proj] at hqq
    have h0 : |q 0| < 53 / 20 := by simpa using hqq.1
    have h1 : |q 1| < 53 / 20 := by simpa using hqq.2
    have hwin : σ ∈ window (relPer n m) (Fin.castAdd m i) := by
      rw [window_eq_univ (relPer_castAdd i)]
      exact mem_univ σ
    have key : ∀ (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (x₀ : Fin (n + m)) (t₀ c ε t : ℝ),
        c ≠ 0 → |ε| = 1 →
        (∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
          relGerm b a x₀ (t₀ + c * x, ε * r) = ψ (S (x, r))) →
        |t| < 14 / 5 → SameParam (relPer n m) (Fin.castAdd m i) x₀ σ (t₀ + c * t) →
        ∃ G : ℝ × ℝ → ℝ × ℝ, (∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), b i r = ψ (S (G r))) ∧
          DifferentiableAt ℝ G (σ, 0) ∧ Function.Injective (fderiv ℝ G (σ, 0)) ∧
          |(fderiv ℝ G (σ, 0) (1, 0)).2| < 4 * |(fderiv ℝ G (σ, 0) (1, 0)).1| := by
      intro S x₀ t₀ c ε t hc hε hS ht hsame
      obtain ⟨hx, hpar⟩ := hsame
      obtain ⟨z, hz⟩ : ∃ z : ℤ, t₀ + c * t = σ + z := by
        rcases hpar with hpar | ⟨-, z, hz⟩
        · exact ⟨0, by simp [hpar]⟩
        · exact ⟨z, hz⟩
      have hS' : ∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
          b i (t₀ + c * x, ε * r) = ψ (S (x, r)) := by
        intro x hx' r hr
        have := hS x hx' r hr
        rwa [← hx, relGerm_castAdd] at this
      exact exists_strip_of_periodic (fun σ' t' => h.1.2.1 i σ' t') hc hε hS' ht hz
    rcases hcore (Fin.castAdd m i) σ hwin q (h0.trans (by norm_num)) (h1.trans (by norm_num))
      (by rw [relGerm_castAdd]; exact hq.symm) with ⟨t, -, hsame, hqt⟩ | ⟨t, -, hsame, hqt⟩
    · have ht : |t| < 14 / 5 := by
        have : q 0 = t := by rw [hqt]; simp [overStrip]
        rw [← this]
        exact h0.trans (by norm_num)
      obtain ⟨G, hG⟩ := key overStrip x₁ t₁ c₁ e₁ t hc₁ he₁
        (fun x hx r hr => (hover x hx r hr).2) ht hsame
      exact ⟨overStrip, G, Or.inl rfl, hG⟩
    · have ht : |t| < 14 / 5 := by
        have : q 1 = t := by rw [hqt]; simp [underStrip]
        rw [← this]
        exact h1.trans (by norm_num)
      obtain ⟨G, hG⟩ := key underStrip x₂ t₂ c₂ e₂ t hc₂ he₂
        (fun x hx r hr => (hunder x hx r hr).2) ht hsame
      exact ⟨underStrip, G, Or.inr rfl, hG⟩
  | right j =>
    simp only [thinGerm_natAdd] at hQ ⊢
    obtain ⟨hst1, hst2⟩ := Real.stadium_mem hδ hδ' hw.1 hwδ (σ, 0)
    have hw1 : 2 * w ≤ 1 := by linarith
    have hrR : Real.stadium δ w (σ, 0) ∈ R :=
      ⟨hst1, ⟨by linarith [hst2.1], by linarith [hst2.2]⟩⟩
    have hqR : ((Real.stadium δ w (σ, 0)).1, (0 : ℝ)) ∈ R := ⟨hst1, by simp⟩
    have hQc' : p (a j (Real.stadium δ w (σ, 0))) ∈ Qc := hQQ hQ
    have hpU : p (a j ((Real.stadium δ w (σ, 0)).1, 0)) ∈ U :=
      htube2 j _ hrR (abs_le.2 ⟨by linarith [hst2.1, hwη j], by linarith [hst2.2, hwη j]⟩) hQc'
    obtain ⟨q, hq⟩ := hψ.mem_range _ (hint j _ hqR) (hψ.mem_symm_image_iff.1 hpU).1
    have hqq := (hψ.mem_symm_image_iff.1 hpU).2
    rw [← hq, hψ.chart_proj] at hqq
    have h0 : |q 0| < 27 / 10 := by simpa using hqq.1
    have h1 : |q 1| < 27 / 10 := by simpa using hqq.2
    have hlam : (Real.stadium δ w (σ, 0)).1 = Real.stadiumLam δ σ := by
      rw [Real.stadium_apply_zero]
    have hhei : (Real.stadium δ w (σ, 0)).2 = Real.stadiumHeight w σ := by
      rw [Real.stadium_apply_zero]
    rw [hlam] at hq hqR hst1
    rw [hhei] at hst2
    have hwin : Real.stadiumLam δ σ ∈ window (relPer n m) (Fin.natAdd n j) :=
      Icc_subset_window _ _ (hRsub hqR).1
    -- the parameter lies over the middle part of the axis: the collars are off the square
    have hl : Real.stadiumLam δ σ ∈ Icc δ (1 - δ) := by
      obtain ⟨i, i', hii⟩ := hcol.2.2 j
      have hh1 : Real.stadiumHeight w σ ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hst2.1], by linarith [hst2.2]⟩
      have hmemZ : p (a j (Real.stadium δ w (σ, 0))) ∈
          e.symm '' {v | |v 0| ≤ 14 / 5 ∧ |v 1| ≤ 14 / 5} := hQZ hQc'
      rw [Real.stadium_apply_zero] at hmemZ
      by_contra hnot
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hlt
      · have e1 := (hii (Real.stadiumLam δ σ) ⟨by linarith [hst1.1], by linarith⟩
          (Real.stadiumHeight w σ) hh1).1
        rw [e1, proj_collarBand hps.proj_section] at hmemZ
        refine disjoint_left.1 hzone (mem_iUnion.2 ⟨i, _, ⟨?_, ?_⟩, rfl⟩) hmemZ
        · rw [halfPoint_val_zero, max_eq_left (by linarith [hst1.1])]
          linarith
        · rw [halfPoint_val_one, abs_neg]
          exact abs_le.2 hh1
      · have e1 := (hii (1 - Real.stadiumLam δ σ) ⟨by linarith [hst1.2], by linarith⟩
          (Real.stadiumHeight w σ) hh1).2
        rw [sub_sub_cancel] at e1
        rw [e1, proj_collarBand hps.proj_section] at hmemZ
        refine disjoint_left.1 hzone (mem_iUnion.2 ⟨i', _, ⟨?_, ?_⟩, rfl⟩) hmemZ
        · rw [halfPoint_val_zero, max_eq_left (by linarith [hst1.2])]
          linarith
        · rw [halfPoint_val_one]
          exact abs_le.2 hh1
    have key : ∀ (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (x₀ : Fin (n + m)) (t₀ c ε t : ℝ),
        c ≠ 0 → |ε| = 1 → |c| ≤ |c₁| + |c₂| →
        (∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
          relGerm b a x₀ (t₀ + c * x, ε * r) = ψ (S (x, r))) →
        |t| < 14 / 5 →
        SameParam (relPer n m) (Fin.natAdd n j) x₀ (Real.stadiumLam δ σ) (t₀ + c * t) →
        ∃ G : ℝ × ℝ → ℝ × ℝ,
          (∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), a j (Real.stadium δ w r) = ψ (S (G r))) ∧
          DifferentiableAt ℝ G (σ, 0) ∧ Function.Injective (fderiv ℝ G (σ, 0)) ∧
          |(fderiv ℝ G (σ, 0) (1, 0)).2| < 4 * |(fderiv ℝ G (σ, 0) (1, 0)).1| := by
      intro S x₀ t₀ c ε t hc hε hcc hS ht hsame
      obtain ⟨hx, hpar⟩ := hsame
      have hz : t₀ + c * t = Real.stadiumLam δ σ := by
        rcases hpar with hpar | ⟨hper, -⟩
        · exact hpar
        · rw [relPer_natAdd] at hper
          exact absurd hper (by simp)
      have hS' : ∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
          a j (t₀ + c * x, ε * r) = ψ (S (x, r)) := by
        intro x hx' r hr
        have := hS x hx' r hr
        rwa [← hx, relGerm_natAdd] at this
      have ht' : |(Real.stadiumLam δ σ - t₀) / c| < 14 / 5 := by
        have : (Real.stadiumLam δ σ - t₀) / c = t := by
          rw [div_eq_iff hc]
          linarith
        rwa [this]
      exact exists_strip_of_stadium hc hε hS' hδ hδ' hw.1 hwδ ht' (hwc c hcc) (Or.inr hl)
    rcases hcore (Fin.natAdd n j) (Real.stadiumLam δ σ) hwin q h0 h1
      (by rw [relGerm_natAdd]; exact hq.symm) with ⟨t, -, hsame, hqt⟩ | ⟨t, -, hsame, hqt⟩
    · have ht : |t| < 14 / 5 := by
        have : q 0 = t := by rw [hqt]; simp [overStrip]
        rw [← this]
        exact h0.trans (by norm_num)
      obtain ⟨G, hG⟩ := key overStrip x₁ t₁ c₁ e₁ t hc₁ he₁
        (le_add_of_nonneg_right (abs_nonneg c₂)) (fun x hx r hr => (hover x hx r hr).2) ht hsame
      exact ⟨overStrip, G, Or.inl rfl, hG⟩
    · have ht : |t| < 14 / 5 := by
        have : q 1 = t := by rw [hqt]; simp [underStrip]
        rw [← this]
        exact h1.trans (by norm_num)
      obtain ⟨G, hG⟩ := key underStrip x₂ t₂ c₂ e₂ t hc₂ he₂
        (le_add_of_nonneg_left (abs_nonneg c₁)) (fun x hx r hr => (hunder x hx r hr).2) ht hsame
      exact ⟨underStrip, G, Or.inr rfl, hG⟩

end Skein.RelFibred
