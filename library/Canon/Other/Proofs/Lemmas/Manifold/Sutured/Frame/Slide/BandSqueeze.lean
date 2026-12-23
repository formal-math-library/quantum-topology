import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BandFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Squeezing the bands of the cores

On a band of each core the height is regular, and independent of the core on its edge. The bands
are squeezed towards the edge by a diffeomorphism that keeps the sets of the piece and the signs
of the cores, after which the discs are transversal to the levels of the height wherever they
reach a band.

Route: the field that lowers the height at a rate proportional to it near the bands fixes the
edge, and its flow multiplies the height by a small factor there; near the mouths the discs are
transversal to the edge and the core.

## Main results

* `Canon.Sutured.Frame.exists_bandSqueeze`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {O : Set N} {P : Piece N}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- Along a curve a function that the field keeps near its zeros keeps its sign. -/
private theorem sign_eq_of_curve {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {Y : (y : N) → TangentSpace (𝓡 3) y} {U : Set N} (hU : IsOpen U)
    (hfU : ∀ y ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (Y y) = (0 : ℝ)) (hzero : ∀ y, f y = 0 → y ∈ U)
    {γ : ℝ → N} (hγ : IsMIntegralCurve γ Y) (t : ℝ) :
    (0 < f (γ t) ↔ 0 < f (γ 0)) ∧ (f (γ t) = 0 ↔ f (γ 0) = 0) := by
  have hc : Continuous (f ∘ γ) :=
    hf.continuous.comp (continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt)
  have hkeep : ∀ a b, f (γ a) = 0 → f (γ b) = 0 := fun a b ha => by
    have := map_curve_eq_add_smul hγ hf.continuous hU
      (fun y hy => ⟨(hf y).mdifferentiableAt (by simp), hfU y hy⟩) (t₀ := a) (a := min a b)
      (b := max a b) ⟨min_le_left _ _, le_max_left _ _⟩
      (fun s _ hs => hzero _ (by simpa [ha] using hs)) b ⟨min_le_right _ _, le_max_right _ _⟩
    simpa [ha] using this
  by_cases h0 : f (γ 0) = 0
  · simp [h0, hkeep 0 t h0]
  · have hne : ∀ s, f (γ s) ≠ 0 := fun s hs => h0 (hkeep s 0 hs)
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, iff_of_false (hne t) h0⟩ <;> by_contra h'
    · obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, not_lt.1 h'⟩ ⟨t, h.le⟩
      exact hne s hs
    · obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.1 h'⟩ ⟨0, h.le⟩
      exact hne s hs

omit [SigmaCompactSpace N] in
/-- Where a field is the multiple by minus the height of one that raises the height at unit speed
and keeps the core, its flow multiplies the height and keeps the core. -/
private theorem eventually_squeezed {h k : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {X Y : (y : N) → TangentSpace (𝓡 3) y}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle (𝓡 3) N)))
    {C : Set N} (hC : IsCompact C) (hX0 : ∀ y ∉ C, X y = 0) {η : ℝ}
    (hflow : ∀ Ψ : ℝ → N → N, (∀ x, Ψ 0 x = x) →
      (∀ x, IsMIntegralCurve (fun t => Ψ t x) X) → (Continuous fun p : ℝ × N => Ψ p.1 p.2) →
      ∀ x, h x ∈ Icc 0 η → 0 ≤ k x → ∀ t, h x + t ∈ Icc 0 η →
        0 ≤ k (Ψ t x) ∧ h (Ψ t x) = h x + t ∧ ∀ᶠ p in 𝓝 (t, x),
          h (Ψ p.1 p.2) = h p.2 + p.1 ∧ (k x = 0 → k (Ψ p.1 p.2) = k p.2))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)))
    {Φ : ℝ → N → N} (h0 : ∀ x, Φ 0 x = x) (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x) Y)
    {T : ℝ} (hT : 0 ≤ T)
    (hYX : ∀ x, h x ∈ Icc 0 η → 0 ≤ k x → ∀ᶠ z in 𝓝 x, Y z = (-h z) • X z) {x : N}
    (hxI : h x ∈ Icc 0 η) (hxk : k x = 0) :
    ∀ᶠ y in 𝓝 x, h (Φ T y) = Real.exp (-T) * h y ∧ k (Φ T y) = k y := by
  obtain ⟨Ψ, hΨ0, -, hΨint, -⟩ := exists_flow_of_eq_zero hX hC hX0
  have hΨc := (contMDiff_flow_of_eq_zero hX hΨ0 hΨint hC hX0).continuous
  let ρ : ℝ × N → ℝ := fun p => h p.2 * (Real.exp (-p.1) - 1)
  have hρ : Continuous fun p : ℝ × N => (ρ p, p.2) :=
    ((hh.continuous.comp continuous_snd).mul
      (((Real.continuous_exp.comp continuous_fst.neg)).sub continuous_const)).prodMk continuous_snd
  let good : ℝ × N → Prop := fun p =>
    h (Ψ (ρ p) p.2) = h p.2 + ρ p ∧ k (Ψ (ρ p) p.2) = k p.2 ∧
      Y (Ψ (ρ p) p.2) = (-h (Ψ (ρ p) p.2)) • X (Ψ (ρ p) p.2)
  have hgood : ∀ τ ∈ Icc 0 T, ∀ᶠ p in 𝓝 (τ, x), good p := fun τ hτ => by
    have hτ' : h x + ρ (τ, x) ∈ Icc 0 η := by
      rw [show h x + ρ (τ, x) = h x * Real.exp (-τ) by simp [ρ]; ring]
      exact ⟨mul_nonneg hxI.1 (Real.exp_pos _).le,
        (mul_le_of_le_one_right hxI.1 (Real.exp_le_one_iff.2 (by linarith [hτ.1]))).trans hxI.2⟩
    obtain ⟨hk0, hh0, hev⟩ := hflow Ψ hΨ0 hΨint hΨc x hxI hxk.ge (ρ (τ, x)) hτ'
    exact (((hρ.tendsto (τ, x)).eventually hev).and (((hΨc.comp hρ).tendsto (τ, x)).eventually
      (hYX _ (hh0.symm ▸ hτ') hk0))).mono fun p hp => ⟨hp.1.1, hp.1.2 hxk, hp.2⟩
  have hS : IsOpen {τ : ℝ | ∀ᶠ p in 𝓝 (τ, x), good p} :=
    isOpen_setOfPred_eventually_nhds.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ τ ∈ Icc (-δ) (T + δ), ∀ᶠ p in 𝓝 (τ, x), good p := by
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.isOpen_iff.1 hS 0 (hgood 0 ⟨le_rfl, hT⟩)
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.isOpen_iff.1 hS T (hgood T ⟨hT, le_rfl⟩)
    refine ⟨min δ₁ δ₂ / 2, by positivity, fun τ hτ => ?_⟩
    have h3 := min_le_left δ₁ δ₂
    have h4 := min_le_right δ₁ δ₂
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · exact h₁ (show dist τ 0 < δ₁ by
        rw [Real.dist_eq, sub_zero, abs_of_neg hneg]; linarith [hτ.1])
    · exact hgood 0 ⟨le_rfl, hT⟩
    · rcases le_or_gt τ T with hle | hgt
      · exact hgood τ ⟨hpos.le, hle⟩
      · exact h₂ (show dist τ T < δ₂ by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]; linarith [hτ.2])
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun y τ => good (τ, y)) (x₀ := x) fun τ hτ =>
      (continuous_swap.tendsto (x, τ)).eventually (hδS τ hτ)] with y hy
  set c : ℝ → N := fun τ => Ψ (ρ (τ, y)) y with hcdef
  have hc : IsMIntegralCurveOn c Y (Ioo (-δ) (T + δ)) := by
    intro τ hτ
    obtain ⟨hht, -, hYt⟩ := hy τ (Ioo_subset_Icc_self hτ)
    have hd : HasDerivAt (fun τ => ρ (τ, y)) (-h (c τ)) τ := by
      refine ((((hasDerivAt_neg τ).exp).sub_const 1).const_mul (h y)).congr_deriv ?_
      rw [show h (c τ) = h y + ρ (τ, y) from hht]
      simp only [ρ]
      ring
    have hcomp := ((hΨint y _).comp τ hd.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt
      (s := Ioo (-δ) (T + δ))
    refine hcomp.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    show ((1 : ℝ) • (-h (c τ))) • X (c τ) = (1 : ℝ) • Y (c τ)
    rw [one_smul, one_smul]
    exact hYt.symm
  have heq : Φ T y = c T :=
    isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) ⟨by linarith, by linarith⟩
      (hY.of_le (by simp)) ((hint y).isMIntegralCurveOn _) hc (by simp [c, ρ, h0, hΨ0])
      ⟨by linarith, by linarith⟩
  obtain ⟨hhT, hkT, -⟩ := hy T ⟨by linarith, by linarith⟩
  rw [heq]
  refine ⟨hhT.trans ?_, hkT⟩
  simp only [ρ]
  ring

/-- **The squeeze.** A diffeomorphism that keeps the sets of the piece and the signs of the cores,
after which the height is still independent of each core on the edge of its band and is
independent there of the core and the discs. -/
theorem exists_bandSqueeze (F : Frame O P) (η : Fin F.card → ℝ)
    (hdh : ∀ i x, P.height x ∈ Icc 0 (η i) → 0 ≤ F.core i x →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x ≠ 0)
    (hhk : ∀ i x, P.height x ∈ Icc 0 (η i) → F.core i x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i y)) x)) :
    ∃ e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Piece.HasSameSets P (P.comap e) ∧
      (∀ i x, (0 ≤ F.core i (e x) ↔ 0 ≤ F.core i x) ∧ (F.core i (e x) = 0 ↔ F.core i x = 0)) ∧
      ∀ i x, P.height x ∈ Icc 0 (η i) → F.core i x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F.core i (e y))) x) ∧
        (F.disc (e x) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, F.core i (e y), (F.disc (e y)).im)) x)) := by
  classical
  have hh := P.isCompactSide.contMDiff
  have hk : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.core i) := fun i =>
    (F.isStage i).isCompactSide.contMDiff
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  set B : Fin F.card → Set N := fun i => {x | P.height x ∈ Icc 0 (η i) ∧ 0 ≤ F.core i x}
  have hBc : ∀ i, IsCompact (B i) := fun i => P.isCompact_side.of_isClosed_subset
    ((isClosed_Icc.preimage hh.continuous).inter (isClosed_le continuous_const (hk i).continuous))
    fun x hx => hx.1.1
  have hone : ∀ i, ∀ x ∈ B i, ∀ j, j ≠ i → F.core j x < 0 := fun i x hx j hj =>
    not_le.1 fun h => (F.disjoint hj).le_bot ⟨h, hx.2⟩
  -- a field along each band
  have hfield := fun i => exists_bandField (q := F.core i) hh (hk i) (hk i) (hBc i) (Z := ∅)
    isClosed_empty (hdh i) (hhk i) (fun _ h => h.elim) (fun _ h => h.elim) fun _ h => h.elim
  choose X C V W hX hC hX0 hV hBV hXh hW hBW hXk hflow using hfield
  set U : Fin F.card → Set N := fun i =>
    V i ∩ (W i ∪ {x | F.core i x ≠ 0}) ∩ ⋂ j, {x | j = i ∨ F.core j x < 0}
  have hU : ∀ i, IsOpen (U i) := fun i => ((hV i).inter ((hW i).union
    (isOpen_ne_fun (hk i).continuous continuous_const))).inter (isOpen_iInter_of_finite fun j => by
      rcases eq_or_ne j i with h | h
      · simp [h]
      · simpa [h] using isOpen_lt (hk j).continuous continuous_const)
  have hBU : ∀ i, B i ⊆ U i := fun i x hx => ⟨⟨hBV i x hx.1 hx.2, (em (F.core i x = 0)).imp
      (fun h => hBW i x hx.1 h) id⟩,
    mem_iInter.2 fun j => (em (j = i)).imp id fun h => hone i x hx j h⟩
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hχ := fun i => exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (hU i).isClosed_compl (hBc i).isClosed (disjoint_left.2 fun x hx hxB => hx (hBU i hxB))
  choose χ hχ0 hχ1 hχI using hχ
  have hsupp : ∀ i y, y ∉ U i → ∀ᶠ z in 𝓝 y, χ i z = 0 := fun i y hy =>
    (hχ0 i).filter_mono (nhds_le_nhdsSet hy)
  set Y : (y : N) → TangentSpace (𝓡 3) y := fun y => ∑ i, (-P.height y * χ i y) • X i y
  have hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N) :=
    ContMDiff.sum_section fun i _ => (hh.neg.mul (χ i).contMDiff).smul_section (hX i)
  have hY0 : ∀ y ∉ ⋃ i, C i, Y y = 0 := fun y hy => Finset.sum_eq_zero fun i _ => by
    rw [hX0 i y fun h => hy (mem_iUnion.2 ⟨i, h⟩)]
    exact smul_zero _
  have hCc : IsCompact (⋃ i, C i) := isCompact_iUnion hC
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hCc hY0
  have hΦ := contMDiff_flow_of_eq_zero hY h0 hint hCc hY0
  have hYf : ∀ (f : N → ℝ) y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (Y y) =
      (∑ i, (-P.height y * χ i y) *
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (X i y)) : ℝ) := fun f y => by
    refine (map_sum (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y) _ _).trans ?_
    exact Finset.sum_congr rfl fun i _ => map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y) _ _
  have hYh : ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y (Y y) =
      ((-∑ i, χ i y) * P.height y : ℝ) := fun y => by
    rw [hYf, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hy : y ∈ U i
    · refine (congrArg (-P.height y * χ i y * ·) (hXh i y hy.1.1 :
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y (X i y)) = 1)).trans ?_
      ring
    · rw [(hsupp i y hy).self_of_nhds, zero_mul, neg_zero]
      exact mul_eq_zero_of_left (mul_zero (-P.height y)) _
  have hYk : ∀ i y, F.core i y = 0 →
      ∀ᶠ z in 𝓝 y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) z (Y z) = (0 : ℝ) := fun i y hy => by
    have hterm : ∀ j, ∀ᶠ z in 𝓝 y,
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) z (X j z)) = 0 ∨ χ j z = 0 := fun j => by
      by_cases hyU : y ∈ U j
      · obtain rfl : i = j := ((mem_iInter.1 hyU.2 i).resolve_right fun h => h.ne hy)
        filter_upwards [(hW i).mem_nhds (hyU.1.2.resolve_right fun h => h hy)] with z hz
        exact .inl (hXk i z hz)
      · exact (hsupp j y hyU).mono fun z hz => .inr hz
    filter_upwards [eventually_all.2 hterm] with z hz
    rw [hYf]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hz j with h | h
    · exact mul_eq_zero_of_right _ h
    · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ h) _
  have hline : ∀ x, Continuous fun t => Φ t x := fun x =>
    hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  have hheight : ∀ t x, (0 < P.height (Φ t x) ↔ 0 < P.height x) ∧
      (P.height (Φ t x) = 0 ↔ P.height x = 0) := fun t x => by
    have := sign_eq_of_hasDerivAt_mul (u := fun s => P.height (Φ s x))
      (a := fun s => -∑ i, χ i (Φ s x))
      (continuous_finsetSum _ fun i _ => (χ i).contMDiff.continuous.comp (hline x)).neg
      (fun s => hasDerivAt_map_curve (hint x) ((hh _).mdifferentiableAt (by simp)) (hYh _)) t
    simpa only [h0] using this
  have hcore : ∀ i t x, (0 < F.core i (Φ t x) ↔ 0 < F.core i x) ∧
      (F.core i (Φ t x) = 0 ↔ F.core i x = 0) := fun i t x => by
    have := sign_eq_of_curve (hk i)
      (isOpen_setOfPred_eventually_nhds
        (p := fun z => mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) z (Y z) = (0 : ℝ)))
      (fun y hy => hy.self_of_nhds) (hYk i) (hint x) t
    simpa only [h0] using this
  have hfix : ∀ t x, P.height x = 0 → Φ t x = x := fun t x hx =>
    congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hY.of_le (by simp))
      (hint x) (isMIntegralCurve_const (Finset.sum_eq_zero fun i _ => by simp [hx]))
      (h0 x)) t
  -- how near to the edge the discs are transversal
  have hsmall : ∀ i, ∃ ε > 0, ∀ x ∈ B i, P.height x ≤ ε → F.core i x = 0 → F.disc x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, F.core i y, (F.disc y).im)) x) := fun i => by
    set G := fun y => (P.height y, F.core i y, (F.disc y).im)
    set bad := (B i ∩ {x | F.core i x = 0 ∧ F.disc x = 1}) \
      {x | ∀ᶠ y in 𝓝 x, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) G y)}
    have hbad : IsCompact bad := ((hBc i).inter_right
      ((isClosed_eq (hk i).continuous continuous_const).inter
        (isClosed_eq F.contMDiff.continuous continuous_const))).diff
      isOpen_setOfPred_eventually_nhds
    obtain ⟨ε, hε, hεbad⟩ := hbad.exists_forall_le' hh.continuous.continuousOn
      (a := (0 : ℝ)) fun x hx => hx.1.1.1.1.lt_of_ne' fun h0 => hx.2 <|
        eventually_surjective_mfderiv (hh.prodMk_space ((hk i).prodMk_space hψ))
          (F.transverse_mouth i x ⟨⟨h0.ge, fun j => (em (j = i)).elim (fun h => h ▸ hx.1.2.1.le)
            fun h => (hone i x hx.1.1 j h).le⟩, hx.1.2.2⟩ h0 hx.1.2.1)
    refine ⟨ε / 2, half_pos hε, fun x hx hxε hxk hxd => ?_⟩
    by_contra hn
    linarith [hεbad x ⟨⟨hx, hxk, hxd⟩, fun h => hn h.self_of_nhds⟩]
  choose ε hε0 hεsurj using hsmall
  obtain ⟨T, hT0, hTε⟩ : ∃ T ≥ (0 : ℝ), ∀ i, Real.exp (-T) * η i ≤ ε i := by
    refine ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun i => ?_)).exists
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (η i)).eventually
      (eventually_le_nhds (by simpa using hε0 i))
  let e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := Φ T
      invFun := Φ (-T)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hΦ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΦ.comp (contMDiff_const.prodMk contMDiff_id) }
  -- near a band the height is multiplied and the core kept
  have hnear : ∀ i, ∀ x ∈ B i, F.core i x = 0 → ∀ᶠ y in 𝓝 x,
      P.height (e y) = Real.exp (-T) * P.height y ∧ F.core i (e y) = F.core i y := by
    intro i x hx hxk
    refine eventually_squeezed hh (hX i) (hC i) (hX0 i) (η := η i)
      (fun Ψ h1 h2 h3 y hy hy0 t ht => ?_) hY h0 hint hT0
      (fun z hz hz0 => ?_) hx.1 hxk
    · obtain ⟨ha, hb, -, -, hev⟩ := hflow i Ψ h1 h2 h3 y hy hy0 t ht
      exact ⟨ha, hb, hev.mono fun p hp => ⟨hp.1, hp.2.1⟩⟩
    · filter_upwards [(hχ1 i).filter_mono (nhds_le_nhdsSet (show z ∈ B i from ⟨hz, hz0⟩)),
        eventually_all.2 fun j => eventually_imp_distrib_left.2 fun (hj : j ≠ i) =>
          hsupp j _ fun h => ((mem_iInter.1 h.2 i).resolve_left hj.symm).not_ge hz0] with w h1 h2
      rw [show Y w = ∑ j, (-P.height w * χ j w) • X j w from rfl,
        Finset.sum_eq_single i (fun j _ hj => by simp [h2 j hj]) (by simp)]
      simp [h1]
  refine ⟨e, ⟨?_, ?_, ?_, ?_⟩, fun i x => ⟨?_, (hcore i T x).2⟩, fun i x hxI hxk => ?_⟩
  · exact Set.ext fun x => show 0 ≤ P.height (e x) ↔ 0 ≤ P.height x by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, @eq_comm _ (0 : ℝ)]
      exact or_congr (hheight T x).1 (hheight T x).2
  · exact Set.ext fun x => show P.height (e x) = 0 ∧ 0 ≤ P.sign (e x) ↔ _ from
      ⟨fun h => by rw [show e x = x from hfix T x ((hheight T x).2.1 h.1)] at h; exact h,
        fun h => by rwa [show e x = x from hfix T x h.1]⟩
  · exact Set.ext fun x => show P.height (e x) = 0 ∧ P.sign (e x) ≤ 0 ↔ _ from
      ⟨fun h => by rw [show e x = x from hfix T x ((hheight T x).2.1 h.1)] at h; exact h,
        fun h => by rwa [show e x = x from hfix T x h.1]⟩
  · exact Set.ext fun x => show e x ∈ P.filled ↔ x ∈ P.filled from
      ⟨fun h => by
        rwa [show e x = x from hfix T x ((hheight T x).2.1 (P.filled_subset h).1)] at h,
        fun h => by rwa [show e x = x from hfix T x (P.filled_subset h).1]⟩
  · show 0 ≤ F.core i (Φ T x) ↔ _
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, @eq_comm _ (0 : ℝ), (hcore i T x).1,
      (hcore i T x).2]
  · have hev := hnear i x ⟨hxI, hxk.ge⟩ hxk
    have hek : (fun y => F.core i (e y)) =ᶠ[𝓝 x] F.core i := hev.mono fun y hy => hy.2
    refine ⟨?_, fun hxd => ?_⟩
    · have heq : (fun y => (P.height y, F.core i (e y))) =ᶠ[𝓝 x]
          fun y => (P.height y, F.core i y) := hev.mono fun y hy => by simp [hy.2]
      rw [heq.mfderiv_eq]
      exact hhk i x hxI hxk
    · obtain ⟨hhe, hke⟩ := hev.self_of_nhds
      have hmemI : P.height (e x) ∈ Icc 0 (ε i) := by
        rw [hhe]
        exact ⟨mul_nonneg (Real.exp_pos _).le hxI.1,
          (mul_le_mul_of_nonneg_left hxI.2 (Real.exp_pos _).le).trans (hTε i)⟩
      have hle : P.height (e x) ≤ η i := by
        rw [hhe]
        exact (mul_le_of_le_one_left hxI.1 (Real.exp_le_one_iff.2 (by linarith))).trans hxI.2
      have hs := surjective_mfderiv_comp_diffeo
        (hh.prodMk_space ((hk i).prodMk_space hψ)) e
        (hεsurj i (e x) ⟨⟨hmemI.1, hle⟩, (hke.trans hxk).ge⟩ hmemI.2 (hke.trans hxk) hxd)
      let A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
        (Real.exp T • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      have hA : Surjective A := fun v => ⟨(Real.exp (-T) * v.1, v.2), Prod.ext (by
        show Real.exp T • (Real.exp (-T) * v.1) = v.1
        rw [smul_eq_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]) rfl⟩
      have hcomp : (fun y => (P.height y, F.core i (e y), (F.disc (e y)).im)) =ᶠ[𝓝 x]
          A ∘ (fun y => (P.height y, F.core i y, (F.disc y).im)) ∘ e := hev.mono fun y hy => by
        refine Prod.ext ?_ rfl
        show P.height y = Real.exp T • P.height (e y)
        rw [hy.1, smul_eq_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [hcomp.mfderiv_eq, (A.hasFDerivAt.hasMFDerivAt.comp x
        ((((hh.prodMk_space ((hk i).prodMk_space hψ)).comp e.contMDiff) x).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv]
      exact hA.comp hs

end Canon.Sutured.Frame

end
