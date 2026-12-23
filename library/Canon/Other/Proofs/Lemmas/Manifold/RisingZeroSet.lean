import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.RisingField

/-!
# Smoothing the zero set of a rising function

Let `g` be continuous and `H` smooth, and let `D`, the part of the zero set of `g` where `H` is
non-negative, be compact. If `g` rises at each point of `D` along some vector, tangent to the
level of `H` where `H` vanishes, then `D` slides along the flow of such a field onto the part
`H ≥ 0` of the regular zero set of a smooth function, level zero of `H` staying at level zero.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

/-- Near a compact set a flow keeps, for a uniform short time, to any open set around it. -/
theorem IsCompact.exists_time_forall_mem {M : Type*} [TopologicalSpace M] {C U : Set M}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) {Φ : ℝ → M → M} (h0 : ∀ x, Φ 0 x = x)
    (hc : ∀ x ∈ C, ∀ᶠ q in 𝓝 ((0 : ℝ), x), ContinuousAt (fun p : ℝ × M => Φ p.1 p.2) q) :
    ∃ τ > 0, ∃ V, IsOpen V ∧ C ⊆ V ∧
      ∀ t, |t| ≤ τ → ∀ y ∈ V, Φ t y ∈ U ∧ ContinuousAt (fun p : ℝ × M => Φ p.1 p.2) (t, y) := by
  have hloc : ∀ x ∈ C, ∃ τ > 0, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ t, |t| ≤ τ → ∀ y ∈ V, Φ t y ∈ U ∧ ContinuousAt (fun p : ℝ × M => Φ p.1 p.2) (t, y) := by
    intro x hx
    have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), x), Φ q.1 q.2 ∈ U :=
      (hc x hx).self_of_nhds.preimage_mem_nhds (hU.mem_nhds (by simpa [h0] using hCU hx))
    have h2 := h1.and (hc x hx)
    rw [nhds_prod_eq, eventually_prod_iff] at h2
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := h2
    obtain ⟨τ, hτ, hτa⟩ := Metric.eventually_nhds_iff.1 hpa
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hpb
    exact ⟨τ / 2, half_pos hτ, V, hVo, hxV, fun t ht y hy =>
      hab (hτa (by rw [Real.dist_eq, sub_zero]; linarith)) (hV hy)⟩
  choose! τ hτ V hVo hxV hV using hloc
  obtain ⟨s, hsC, hs⟩ := hC.elim_nhds_subcover V fun x hx => (hVo x hx).mem_nhds (hxV x hx)
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, ∅, isOpen_empty, subset_rfl, fun _ _ y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨i₀, hi₀, -⟩ := mem_iUnion₂.1 (hs hx₀)
  refine ⟨s.inf' ⟨i₀, hi₀⟩ τ, (Finset.lt_inf'_iff _).2 fun i hi => hτ i (hsC i hi),
    ⋃ i ∈ s, V i, isOpen_biUnion fun i hi => hVo i (hsC i hi), hs, fun t ht y hy => ?_⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
  exact hV i (hsC i hi) t (ht.trans (Finset.inf'_le _ hi)) y hyi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A compact piece `D` of a zero set of a rising continuous function slides onto a piece of the
regular zero set of a smooth function. The slide is injective at time one, keeps level zero of
`H` inside `O`, and the new piece has at each point a vector along which the smooth function
increases, tangent to the level of `H` on level zero. -/
theorem exists_smooth_zeroSet {O : Set M} (hO : IsOpen O) {g H : M → ℝ} (hg : ContinuousOn g O)
    (hH : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H O) {D : Set M} (hD : IsCompact D)
    (hDeq : D = {x ∈ O | g x = 0 ∧ 0 ≤ H x})
    (hreg : ∀ x ∈ D, H x = 0 → ∃ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x w ≠ (0 : ℝ))
    (hrise : ∀ x ∈ D, ∃ v : E, RisesAlong g x v ∧
      (H x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x v = (0 : ℝ))) :
    ∃ (N : Set M) (G : M → ℝ) (Γ : ℝ → M → M), IsOpen N ∧ N ⊆ O ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G N ∧
      ContinuousOn (fun p : ℝ × M => Γ p.1 p.2) (Icc 0 1 ×ˢ D) ∧ (∀ x, Γ 0 x = x) ∧
      InjOn (Γ 1) D ∧ Γ 1 '' D = {x ∈ N | G x = 0 ∧ 0 ≤ H x} ∧
      (∀ x ∈ D, (H (Γ 1 x) = 0 ↔ H x = 0)) ∧
      (∀ x ∈ D, H x = 0 → ∀ t ∈ Icc (0 : ℝ) 1, Γ t x ∈ O ∧ H (Γ t x) = 0) ∧
      ∀ x ∈ N, G x = 0 → 0 ≤ H x → ∃ w : E,
        (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G x w ∧
          (H x = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H x w = (0 : ℝ)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hDO : D ⊆ O := fun x hx => (hDeq.subset hx).1
  have hmemD : ∀ x, x ∈ D ↔ x ∈ O ∧ g x = 0 ∧ 0 ≤ H x := fun x => by rw [hDeq]; rfl
  obtain ⟨X, hX, ⟨K, hK, hK0⟩, hXD, Q, hQ, hQO, hQD, hQX⟩ :=
    exists_field_risesAlong hO hH hD hDO hreg hrise
  obtain ⟨Φ, h0, hadd, hint, hsm⟩ := exists_flow_of_eq_zero hX hK hK0
  have hctX : ∀ x : M, ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E) y x y (X y)) x :=
    fun x => (continuousOn_coord_field hX).continuousAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
  set R : Set M := {y | RisesAlong (E := E) g y (X y)}
  have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun y hy => RisesAlong.eventually hy (hctX y)
  obtain ⟨C, hC, hDC, hCR⟩ :=
    exists_compact_between hD (hR.inter hO) fun x hx => ⟨hXD x hx, hDO hx⟩
  obtain ⟨N₁, hN₁, hCN₁, -, happ⟩ := exists_contMDiffOn_near_risesAlong hX hO hg hC
    (fun x hx => (hCR hx).2) fun x hx => (hCR hx).1
  have hcont : ∀ x : M, ∀ᶠ q in 𝓝 ((0 : ℝ), x),
      ContinuousAt (fun p : ℝ × M => Φ p.1 p.2) q :=
    fun x => (hsm x).mono fun q hq => hq.continuousAt
  -- short times keep to the compact set
  obtain ⟨τa, hτa, Va, hVa, hDVa, hVaC⟩ :=
    IsCompact.exists_time_forall_mem hD (isOpen_interior (s := C)) hDC h0 fun x _ => hcont x
  have hHdiff : ∀ y ∈ O, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H y := fun y hy =>
    (hH.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
  -- near the rim the level of `H` is kept, elsewhere it stays positive
  have hDS : IsCompact (D ∩ {x | H x ≤ 0}) := by
    have : IsClosed (D ∩ H ⁻¹' Iic 0) :=
      (hH.continuousOn.mono hDO).preimage_isClosed_of_isClosed hD.isClosed isClosed_Iic
    exact hD.of_isClosed_subset this inter_subset_left
  have hDS0 : ∀ x ∈ D ∩ {x | H x ≤ 0}, H x = 0 := fun x hx =>
    le_antisymm hx.2 ((hmemD x).1 hx.1).2.2
  obtain ⟨τb, hτb, Vb, hVb, hDVb, hVbQ⟩ := IsCompact.exists_time_forall_mem hDS hQ
    (fun x hx => hQD x hx.1 (hDS0 x hx)) h0 fun x _ => hcont x
  have hDP : IsCompact (D \ Vb) := hD.diff hVb
  have hpos : IsOpen (O ∩ H ⁻¹' Ioi 0) := hH.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨τc, hτc, Vc, hVc, hDVc, hVcP⟩ := IsCompact.exists_time_forall_mem hDP hpos
    (fun x hx => ⟨hDO hx.1, show 0 < H x from lt_of_not_ge fun h => hx.2 (hDVb ⟨hx.1, h⟩)⟩)
    h0 fun x _ => hcont x
  set τ := min τa (min τb τc) / 3
  have hτ : 0 < τ := by positivity
  have hτle : 3 * τ ≤ τa ∧ 3 * τ ≤ τb ∧ 3 * τ ≤ τc := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [τ] <;>
      linarith [min_le_left τa (min τb τc), min_le_right τa (min τb τc), min_le_left τb τc,
        min_le_right τb τc]
  -- facts along the curves through points of `V`
  set V := Va ∩ (Vb ∪ Vc)
  have hDV : D ⊆ V := fun x hx =>
    ⟨hDVa hx, (em (x ∈ Vb)).imp id fun h => hDVc ⟨hx, h⟩⟩
  have hV : IsOpen V := hVa.inter (hVb.union hVc)
  have hcurveC : ∀ y ∈ V, ∀ t, |t| ≤ 2 * τ → Φ t y ∈ C := fun y hy t ht =>
    interior_subset (hVaC t (by linarith [hτle.1]) y hy.1).1
  have hcurvecont : ∀ y ∈ V, ContinuousOn (fun t => Φ t y) (Icc (-(2 * τ)) (2 * τ)) :=
    fun y _ => (hint y).continuous.continuousOn
  have hsign : ∀ y ∈ V, ∀ t, |t| ≤ 2 * τ →
      (0 ≤ H y ↔ 0 ≤ H (Φ t y)) ∧ (H y = 0 ↔ H (Φ t y) = 0) ∧
        (H y = 0 → Φ t y ∈ Q) := by
    intro y hy t ht
    rcases hy.2 with hyb | hyc
    · have hQs : ∀ s, |s| ≤ 2 * τ → Φ s y ∈ Q := fun s hs =>
        (hVbQ s (by linarith [hτle.2.1]) y hyb).1
      have hderiv : ∀ s ∈ Icc (-(2 * τ)) (2 * τ),
          HasDerivWithinAt (fun s => H (Φ s y)) 0 (Icc (-(2 * τ)) (2 * τ)) s := fun s hs => by
        have hq := hQs s (abs_le.2 hs)
        have h1 := ((hHdiff _ (hQO hq)).hasMFDerivAt.comp s (hint y s)).hasFDerivAt
        let L : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (Φ s y)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ s y)))
        have h2 : L 1 = 0 :=
          (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H (Φ s y)) (one_smul ℝ (X (Φ s y)))).trans
            (hQX _ hq)
        have h3 : HasDerivAt (fun s => H (Φ s y)) 0 s := by
          have h4 : HasFDerivAt (fun s => H (Φ s y)) L s := h1
          simpa [h2] using h4.hasDerivAt
        exact h3.hasDerivWithinAt
      have hconst : H (Φ t y) = H y := by
        have h := constant_of_has_deriv_right_zero (f := fun s => H (Φ s y))
          (a := -(2 * τ)) (b := 2 * τ) (fun s hs => (hderiv s hs).continuousWithinAt)
          fun s hs => (hderiv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE_of_mem hs)
        have e1 := h t (abs_le.1 ht)
        have e0 := h 0 (abs_le.1 (by simpa using (by linarith : (0 : ℝ) ≤ 2 * τ)))
        simp only [h0] at e0
        exact e1.trans e0.symm
      exact ⟨by rw [hconst], by rw [hconst], fun _ => hQs t ht⟩
    · have h1 := (hVcP t (by linarith [hτle.2.2]) y hyc).1.2
      have h2 := (hVcP 0 (by simpa using hτc.le) y hyc).1.2
      rw [h0] at h2
      simp only [mem_preimage, mem_Ioi] at h1 h2
      exact ⟨iff_of_true h2.le h1.le, iff_of_false h2.ne' h1.ne', fun h => absurd h h2.ne'⟩
  have hmono : ∀ y ∈ V, StrictMonoOn (fun t => g (Φ t y)) (Icc (-(2 * τ)) (2 * τ)) := by
    intro y hy
    refine strictMonoOn_of_risesWithinAt
      (hg.comp (hcurvecont y hy) fun t ht => (hCR (hcurveC y hy t (abs_le.2 ht))).2) fun t ht => ?_
    exact ((hCR (hcurveC y hy t (abs_le.2 ht))).1.comp_isMIntegralCurve hX (hint y)).mono
      (subset_univ _)
  have hΦjoint : ∀ y ∈ V, ∀ t, |t| ≤ 2 * τ →
      ContinuousAt (fun p : ℝ × M => Φ p.1 p.2) (t, y) := fun y hy t ht =>
    (hVaC t (by linarith [hτle.1]) y hy.1).2
  have htime : ∀ y ∈ V, ∀ t, |t| ≤ 2 * τ → ContinuousAt (fun z => g (Φ t z)) y :=
    fun y hy t ht => ((hg.continuousAt (hO.mem_nhds (hCR (hcurveC y hy t ht)).2)).comp
      (ContinuousAt.comp (g := fun p : ℝ × M => Φ p.1 p.2) (f := fun z => (t, z))
        (hΦjoint y hy t ht) (by fun_prop)))
  have hτabs : |τ| ≤ 2 * τ ∧ |-τ| ≤ 2 * τ := by
    constructor <;> simp [abs_of_pos hτ] <;> linarith
  -- around `D` the ends of the curves have strict signs
  have hDsign : ∀ x ∈ D, g (Φ (-τ) x) < 0 ∧ 0 < g (Φ τ x) := fun x hx => by
    have hm := hmono x (hDV hx)
    have hg0 : g x = 0 := ((hmemD x).1 hx).2.1
    have e1 := hm (a := -τ) ⟨by linarith, by linarith⟩ (b := 0) ⟨by linarith, by linarith⟩
      (by linarith)
    have e2 := hm (a := 0) ⟨by linarith, by linarith⟩ (b := τ) ⟨by linarith, by linarith⟩ hτ
    simp only [h0, hg0] at e1 e2
    exact ⟨e1, e2⟩
  set W : Set M := {y ∈ V | g (Φ (-τ) y) < 0 ∧ 0 < g (Φ τ y)}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [hV.mem_nhds hy.1,
      (htime y hy.1 (-τ) hτabs.2).eventually_lt_const hy.2.1,
      (htime y hy.1 τ hτabs.1).eventually_const_lt hy.2.2] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨C₀, hC₀, hDC₀, hC₀W⟩ := exists_compact_between hD hW fun x hx => ⟨hDV hx, hDsign x hx⟩
  obtain ⟨τ₁, hτ₁, V₁, -, hDV₁, hV₁⟩ :=
    IsCompact.exists_time_forall_mem hD (isOpen_interior (s := C₀)) hDC₀ h0 fun x _ => hcont x
  set σ := min τ τ₁
  have hσ : 0 < σ := lt_min hτ hτ₁
  have hστ : σ ≤ τ := min_le_left _ _
  have hDσ : ∀ x ∈ D, g (Φ (-σ) x) < 0 ∧ 0 < g (Φ σ x) := fun x hx => by
    have hm := hmono x (hDV hx)
    have hg0 : g x = 0 := ((hmemD x).1 hx).2.1
    have e1 := hm (a := -σ) ⟨by linarith, by linarith⟩ (b := 0) ⟨by linarith, by linarith⟩
      (by linarith)
    have e2 := hm (a := 0) ⟨by linarith, by linarith⟩ (b := σ) ⟨by linarith, by linarith⟩ hσ
    simp only [h0, hg0] at e1 e2
    exact ⟨e1, e2⟩
  obtain ⟨m, hm, hmD⟩ : ∃ m > 0, ∀ x ∈ D, g (Φ (-σ) x) ≤ -m ∧ m ≤ g (Φ σ x) := by
    have hDc : ContinuousOn (fun y => min (-g (Φ (-σ) y)) (g (Φ σ y))) D := fun y hy =>
      ContinuousAt.continuousWithinAt
        ((htime y (hDV hy) (-σ) (by rw [abs_neg, abs_of_pos hσ]; linarith)).neg.min
          (htime y (hDV hy) σ (by rw [abs_of_pos hσ]; linarith)))
    obtain ⟨m, hm, h⟩ := hD.exists_forall_le' hDc (a := 0) fun x hx =>
      lt_min (neg_pos.2 (hDσ x hx).1) (hDσ x hx).2
    refine ⟨m, hm, fun x hx => ?_⟩
    obtain ⟨e1, e2⟩ := le_min_iff.1 (h x hx)
    exact ⟨by linarith, e2⟩
  obtain ⟨G, hG, hGC⟩ := happ (m / 2) (half_pos hm)
  have hGon : ∀ y ∈ C, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G y := fun y hy =>
    hG.contMDiffAt (hN₁.mem_nhds (hCN₁ hy))
  have hGmono : ∀ y ∈ V, StrictMonoOn (fun t => G (Φ t y)) (Icc (-(2 * τ)) (2 * τ)) := by
    intro y hy
    have hd : ∀ t ∈ Icc (-(2 * τ)) (2 * τ), HasDerivAt (fun t => G (Φ t y))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G (Φ t y) (X (Φ t y))) t := fun t ht => by
      have h1 := (((hGon _ (hcurveC y hy t (abs_le.2 ht))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp t (hint y t)).hasFDerivAt
      let L : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G (Φ t y)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ t y)))
      have h2 : L 1 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G (Φ t y) (X (Φ t y)) :=
        congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) G (Φ t y)) (one_smul ℝ (X (Φ t y)))
      have h4 : HasFDerivAt (fun t => G (Φ t y)) L t := h1
      exact h4.hasDerivAt.congr_deriv h2
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact (hGC _ (hcurveC y hy t (abs_le.2 (Ioo_subset_Icc_self ht)))).2
  have hnear : ∀ y ∈ V, ∀ t, |t| ≤ 2 * τ → |G (Φ t y) - g (Φ t y)| ≤ m / 2 := fun y hy t ht =>
    (hGC _ (hcurveC y hy t ht)).1
  have hσabs : |σ| ≤ 2 * τ ∧ |-σ| ≤ 2 * τ := by
    constructor <;> simp [abs_of_pos hσ] <;> linarith
  -- the time at which the curve through a point of `D` meets the new zero set
  have hex : ∀ x ∈ D, ∃ t ∈ Icc (-σ) σ, G (Φ t x) = 0 := fun x hx => by
    have hIVT := intermediate_value_Icc (by linarith : -σ ≤ σ)
      (f := fun t => G (Φ t x)) (fun t ht => by
        have : |t| ≤ 2 * τ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (ContinuousAt.comp (g := G) (f := fun t => Φ t x)
          (hGon _ (hcurveC x (hDV hx) t this)).continuousAt
          (hint x).continuous.continuousAt).continuousWithinAt)
    refine hIVT ⟨?_, ?_⟩
    · have := abs_le.1 (hnear x (hDV hx) (-σ) hσabs.2)
      show G (Φ (-σ) x) ≤ 0
      linarith [(hmD x hx).1, this.2]
    · have := abs_le.1 (hnear x (hDV hx) σ hσabs.1)
      show 0 ≤ G (Φ σ x)
      linarith [(hmD x hx).2, this.1]
  choose! T hT hT0 using hex
  have hTabs : ∀ x ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, |s * T x| ≤ σ := fun x hx s hs => by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 (abs_le.2 (hT x hx)) (abs_nonneg _) zero_le_one).trans (one_mul σ).le
  have huniq : ∀ x ∈ D, ∀ t ∈ Icc (-(2 * τ)) (2 * τ), G (Φ t x) = 0 → t = T x :=
    fun x hx t ht h => (hGmono x (hDV hx)).injOn ht
      ⟨by linarith [(hT x hx).1], by linarith [(hT x hx).2]⟩ (h.trans (hT0 x hx).symm)
  have hTc : ContinuousOn T D := by
    intro x hx
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · by_cases hbσ : b < -σ
      · filter_upwards [self_mem_nhdsWithin] with y hy using hbσ.trans_le (hT y hy).1
      have hbI : b ∈ Icc (-(2 * τ)) (2 * τ) := ⟨by linarith, by linarith [(hT x hx).2]⟩
      have hneg : G (Φ b x) < 0 := (hT0 x hx) ▸
        hGmono x (hDV hx) hbI ⟨by linarith [(hT x hx).1], by linarith [(hT x hx).2]⟩ hb
      have hcb : ContinuousAt (fun z => G (Φ b z)) x :=
        ((hGon _ (hcurveC x (hDV hx) b (abs_le.2 hbI))).continuousAt).comp
          (ContinuousAt.comp (g := fun p : ℝ × M => Φ p.1 p.2) (f := fun z => (b, z))
            (hΦjoint x (hDV hx) b (abs_le.2 hbI)) (by fun_prop))
      filter_upwards [(hcb.eventually_lt_const hneg).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hyD
      by_contra hle
      push Not at hle
      have := (hGmono y (hDV hyD)).monotoneOn
        ⟨by linarith [(hT y hyD).1], by linarith [(hT y hyD).2]⟩ hbI hle
      simp only [hT0 y hyD] at this
      linarith
    · by_cases hbσ : σ < b
      · filter_upwards [self_mem_nhdsWithin] with y hy using (hT y hy).2.trans_lt hbσ
      have hbI : b ∈ Icc (-(2 * τ)) (2 * τ) := ⟨by linarith [(hT x hx).1], by linarith⟩
      have hpos' : 0 < G (Φ b x) := (hT0 x hx) ▸
        hGmono x (hDV hx) ⟨by linarith [(hT x hx).1], by linarith [(hT x hx).2]⟩ hbI hb
      have hcb : ContinuousAt (fun z => G (Φ b z)) x :=
        ((hGon _ (hcurveC x (hDV hx) b (abs_le.2 hbI))).continuousAt).comp
          (ContinuousAt.comp (g := fun p : ℝ × M => Φ p.1 p.2) (f := fun z => (b, z))
            (hΦjoint x (hDV hx) b (abs_le.2 hbI)) (by fun_prop))
      filter_upwards [(hcb.eventually_const_lt hpos').filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hyD
      by_contra hle
      push Not at hle
      have := (hGmono y (hDV hyD)).monotoneOn hbI
        ⟨by linarith [(hT y hyD).1], by linarith [(hT y hyD).2]⟩ hle
      simp only [hT0 y hyD] at this
      linarith
  have hNO : interior C₀ ⊆ O := fun y hy => by
    have := (hCR (hcurveC y (hC₀W (interior_subset hy)).1 0 (by simpa using hτ.le))).2
    rwa [h0] at this
  have hNN₁ : interior C₀ ⊆ N₁ := fun y hy => by
    have := hCN₁ (hcurveC y (hC₀W (interior_subset hy)).1 0 (by simpa using hτ.le))
    rwa [h0] at this
  refine ⟨interior C₀, G, fun s x => Φ (s * T x) x, isOpen_interior, hNO, hG.mono hNN₁,
    ?_, fun x => by simp [h0], ?_, ?_, fun x hx => ?_, fun x hx hx0 s hs => ?_,
    fun x hx _ _ => ?_⟩
  · intro p hp
    have h2 : ContinuousWithinAt (fun p : ℝ × M => (p.1 * T p.2, p.2)) (Icc 0 1 ×ˢ D) p :=
      (continuousWithinAt_fst.mul ((hTc p.2 hp.2).comp continuousWithinAt_snd
        fun q hq => hq.2)).prodMk continuousWithinAt_snd
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun q : ℝ × M => (q.1 * T q.2, q.2)) (g := fun q : ℝ × M => Φ q.1 q.2)
      (hΦjoint p.2 (hDV hp.2) (p.1 * T p.2) ((hTabs p.2 hp.2 p.1 hp.1).trans (by linarith))) h2
  · intro x hx x' hx' he
    simp only [one_mul] at he
    have hxx : Φ (-T x' + T x) x = x' := by
      rw [hadd, he, ← hadd, neg_add_cancel, h0]
    have hsI : -T x' + T x ∈ Icc (-(2 * τ)) (2 * τ) := by
      constructor <;> linarith [(hT x hx).1, (hT x hx).2, (hT x' hx').1, (hT x' hx').2]
    have : -T x' + T x = 0 := (hmono x (hDV hx)).injOn hsI ⟨by linarith, by linarith⟩
      (by simp [hxx, h0, ((hmemD x).1 hx).2.1, ((hmemD x').1 hx').2.1])
    rw [this, h0] at hxx
    exact hxx
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(hV₁ _ ((hTabs x hx 1 (by simp)).trans (min_le_right _ _)) x (hDV₁ hx)).1,
        by simpa using hT0 x hx, ?_⟩
      exact ((hsign x (hDV hx) _ ((hTabs x hx 1 (by simp)).trans (by linarith))).1).1
        ((hmemD x).1 hx).2.2
    · rintro ⟨hz, hGz, hHz⟩
      have hzW := hC₀W (interior_subset hz)
      obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by linarith : -τ ≤ τ)
        (f := fun t => g (Φ t z))
        ((hg.comp (hcurvecont z hzW.1) fun s hs => (hCR (hcurveC z hzW.1 s (abs_le.2 hs))).2).mono
          (Icc_subset_Icc (by linarith) (by linarith))) ⟨hzW.2.1.le, hzW.2.2.le⟩
      have ht2 : |t| ≤ 2 * τ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hxD : Φ t z ∈ D := (hmemD _).2 ⟨(hCR (hcurveC z hzW.1 t ht2)).2, hgt,
        (hsign z hzW.1 t ht2).1.1 hHz⟩
      have hback : Φ (-t) (Φ t z) = z := by rw [← hadd, neg_add_cancel, h0]
      have hTt : -t = T (Φ t z) := huniq _ hxD (-t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by rw [hback]; exact hGz)
      refine ⟨Φ t z, hxD, ?_⟩
      simp only [one_mul, ← hTt, hback]
  · exact ((hsign x (hDV hx) _ ((hTabs x hx 1 (by simp)).trans (by linarith))).2.1).symm
  · have hσ' := (hTabs x hx s hs).trans (show σ ≤ 2 * τ by linarith)
    exact ⟨hQO ((hsign x (hDV hx) _ hσ').2.2 hx0), ((hsign x (hDV hx) _ hσ').2.1).1 hx0⟩
  · have hxC : x ∈ C := by
      have := hcurveC x (hC₀W (interior_subset hx)).1 0 (by simpa using hτ.le)
      rwa [h0] at this
    refine ⟨X x, (hGC x hxC).2, fun hx0 => ?_⟩
    have := (hsign x (hC₀W (interior_subset hx)).1 0 (by simpa using hτ.le)).2.2 hx0
    rw [h0] at this
    exact hQX x this

end Canon
