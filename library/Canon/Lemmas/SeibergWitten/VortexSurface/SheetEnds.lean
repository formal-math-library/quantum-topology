/-
The ends of a wide strip from sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.InnerSheets
import Canon.Lemmas.SeibergWitten.VortexSurface.WideEnds

/-!
# The ends of a wide strip, from sheets

Behind the edges of a wide strip a holomorphic curve consists of sheets. If the norms of functions
and of their normal fields agree there up to a factor, the strip has ends in the sense of
`SeibergWitten.VortexSurface.WideCurve.HasEnds`.

## Main result

* `SeibergWitten.VortexSurface.EdgeSheets.IsAtlas.hasEnds`
-/

open Complex Manifold MeasureTheory
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K K₁ Λ η r ℓ k : ℝ} {p p' q : Fin g → Bool → ℝ}
  {π₀ : ℝ × Y → ℂ} {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {X : EdgeSheets Y g}
  {Q : WideCurve Y g}

/-- The norms of values of smooth functions, from charts over their supports. -/
private theorem EdgeSheets.IsAtlas.curveIntegral_value_le
    (hS : IsCurveSetting he u Q.v Q.Ω Q.σ Q.P Q.B Q.d Q.foot Q.R)
    (h : X.IsAtlas he u Q.v Q.Ω Q.σ Q.P Q.B Q.d Q.foot K r ℓ Q.Z p q π₀ L₀ L₀' Q.S Q.m Q.c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' Q.π Q.L Q.L') (hℓ : ℓ ≤ 1 / 2) (hr : 0 < r)
    (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) {U : Fin g → Bool → Set ℂ}
    {A A' C : Fin g → Bool → ℂ → ℂ →L[ℝ] ℂ}
    (hX : ∀ i s, IsCurveChart he u Q.v Q.σ Q.P Q.B Q.d Q.foot K₁ (U i s) (X.point i s)
      (X.field i s) (X.value i s) (A i s) (A' i s) (C i s)) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (⋃ s, sheetPart r ℓ q i s ∩ U i s) fun z => a z i) :
    curveIntegral e Q.σ Q.foot (fun t y => ‖Q.L' (t, y) (a (Q.π (t, y)))‖ ^ 2) ≤
      K₁ * ∫ z, ‖a z‖ ^ 2 := by
  -- the components near each edge
  obtain ⟨f, hf⟩ : ∃ f : Fin g × Bool → ℂ → ℂ,
    ∀ x, f x = (sheetPart r ℓ q x.1 x.2).indicator fun z => a z x.1 := ⟨_, fun _ => rfl⟩
  have hft (x : Fin g × Bool) : tsupport (f x) ⊆ sheetPart r ℓ q x.1 x.2 ∩ U x.1 x.2 := by
    intro z hz
    rw [hf] at hz
    obtain ⟨s, h1, h2⟩ := mem_iUnion.1 ((ha x.1).tsupport_subset
      (closure_mono (support_indicator.trans_subset inter_subset_right) hz))
    obtain ⟨z', h3, h4⟩ := mem_closure_iff.1 (closure_mono support_indicator_subset hz) _
      (isOpen_sheetPart r ℓ q x.1 s) h1
    obtain rfl := eq_of_mem_sheetPart hℓ h3 h4
    exact ⟨h1, h2⟩
  have hfU (x : Fin g × Bool) : IsPlaneTest (U x.1 x.2) (f x) := by
    refine ⟨contMDiff_iff_contDiff.1 (contMDiff_of_tsupport fun z hz => ?_),
      (ha x.1).hasCompactSupport.mono ?_, (hft x).trans inter_subset_right⟩
    · refine ((ha x.1).contDiff.contDiffAt.congr_of_eventuallyEq ?_).contMDiffAt
      filter_upwards [(isOpen_sheetPart r ℓ q x.1 x.2).mem_nhds (hft x hz).1] with z' hz'
      rw [hf, indicator_of_mem hz']
    · rw [hf]
      exact support_indicator.trans_subset inter_subset_right
  choose w h1 _ h3 h4 using fun x : Fin g × Bool => (hX x.1 x.2).exists_conormal _ (hfU x)
  have h5 (x : Fin g × Bool) :
      curveIntegral e Q.σ Q.foot (fun t y => ‖w x t y‖ ^ 2) ≤ K₁ * ∫ z, ‖f x z‖ ^ 2 := by
    refine ((hX x.1 x.2).curveIntegral_le (w x) (h1 x).1.continuous _
      (hfU x).hasCompactSupport (hfU x).tsupport_subset (fun t y h5 h6 => by_contra fun h7 =>
        h6 (h4 x t y h5 h7)) _ (.inr (h3 x))).1.trans_eq ?_
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hz ((hfU x).tsupport_subset h), norm_zero,
        zero_pow two_ne_zero]]
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  rw [curveIntegral_eq_sum hn hn1 hS.contMDiff hS.dotProduct_self hS.isNormalSection
    hS.isRetraction hS.exists_norm_le hS.exists_norm_pathDerivs_le
    (f := fun x t y => ‖w x t y‖ ^ 2) (fun x => (h1 x).1.continuous.norm.pow 2)
    (fun x => (h1 x).2.1.mono fun p hp hp' => hp (by simp [hp'])) (fun x t y => sq_nonneg _)
    (fun x => ?_) fun t y h0 => ?_]
  · refine (Finset.sum_le_sum fun x _ => h5 x).trans_eq ?_
    have h6 (x : Fin g × Bool) : Integrable fun z => ‖f x z‖ ^ 2 :=
      ((hfU x).contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
        ((hfU x).hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun x _ => h6 x]
    refine congrArg (K₁ * ·) (integral_congr_ae (.of_forall fun z => ?_))
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h7 : ∃ s, z ∈ sheetPart r ℓ q i s
    · obtain ⟨s, hs⟩ := h7
      rw [Finset.sum_eq_single s (fun s' _ hs' => ?_) (by simp), hf, indicator_of_mem hs]
      rw [hf, indicator_of_notMem fun h8 => hs' (eq_of_mem_sheetPart hℓ h8 hs), norm_zero,
        zero_pow two_ne_zero]
    · have h8 : a z i = 0 := by_contra fun h8 => h7 (by
        obtain ⟨s, h9, -⟩ := mem_iUnion.1 ((ha i).tsupport_subset (subset_tsupport _ h8))
        exact ⟨s, h9⟩)
      rw [h8, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_eq_zero fun s _ => by
        rw [hf, indicator_of_notMem fun h9 => h7 ⟨s, h9⟩, norm_zero, zero_pow two_ne_zero]
  · refine (closure_minimal (t := X.point x.1 x.2 '' tsupport (f x)) (fun p hp => ?_)
      ((hfU x).hasCompactSupport.isCompact.image_of_continuousOn ((h.continuousOn x.1 x.2).1.mono
        ((hft x).trans inter_subset_left))).isClosed).trans ?_
    · exact by_contra fun h6 => hp.2 (by simp [h4 x p.1 p.2 hp.1 h6])
    · rintro _ ⟨z, hz, rfl⟩
      exact interior_subset (h.mem_interior x.1 x.2 z (hft x hz).1).1
  · by_cases h6 : ∃ j s, ∃ z ∈ sheetPart r ℓ q j s, X.point j s z = (t, y)
    · obtain ⟨j, s, z, hz, h7⟩ := h6
      obtain ⟨h8, h9⟩ := hj.sheet j s z hz
      have h10 (x : Fin g × Bool) (h11 : (t, y) ∈ X.point x.1 x.2 '' tsupport (f x)) :
          x = (j, s) ∧ z ∈ tsupport (f x) := by
        obtain ⟨z', hz', h11⟩ := h11
        obtain ⟨h12, h13, rfl⟩ := h.eq_of_eq _ _ _ _ z' z (hft x hz').1 hz (h11.trans h7.symm)
        exact ⟨Prod.ext h12 h13, hz'⟩
      rw [h7] at h8 h9
      rw [Finset.sum_eq_single (j, s) (fun x _ hx => by
        rw [h4 x t y h0 fun h11 => hx (h10 x h11).1, norm_zero, zero_pow two_ne_zero]) (by simp),
        h8, (h9 _).2]
      have h11 : a z j = f (j, s) z := by rw [hf, indicator_of_mem hz]
      rw [h11]
      by_cases h12 : z ∈ tsupport (f (j, s))
      · rw [← h3 (j, s) z (hft _ h12).2, h7]
      · rw [h4 (j, s) t y h0 fun h13 => h12 (h10 _ h13).2, image_eq_zero_of_notMem_tsupport h12,
          map_zero]
    · have h7 (x : Fin g × Bool) : w x t y = 0 := h4 x t y h0 fun ⟨z, hz, h8⟩ =>
        h6 ⟨x.1, x.2, z, (hft x hz).1, h8⟩
      have h8 : Q.L' (t, y) (a (Q.π (t, y))) = 0 := by
        obtain h9 | ⟨j, s, z, hz, -, h9⟩ | ⟨-, -, -, h9⟩ := hj.cases (t, y)
        · have h10 : a (Q.π (t, y)) = 0 := PiLp.ext fun i => by
            by_contra h11
            obtain ⟨s, h12, -⟩ := mem_iUnion.1 ((ha i).tsupport_subset (subset_tsupport _ h11))
            rw [(hj.page _ h9).1] at h12
            obtain ⟨j, h13⟩ := h.exists_point i s t y h0 h12 h9
            refine h6 ⟨j, s, _, ?_, h13⟩
            have h14 := hq j
            cases s <;> simp only [sheetPart, mem_ofPred_eq, if_true, Bool.false_eq_true,
              if_false] at h12 ⊢
            · exact ⟨by linarith [h9.1], h12.2⟩
            · exact ⟨h12.1, by linarith [h9.2]⟩
          rw [h10, map_zero]
        · exact absurd ⟨j, s, z, hz, h9⟩ h6
        · rw [h9]
          rfl
      simp [h7, h8]

/-- **Sheets with isometric ends** have ends in the sense of `WideCurve.HasEnds`. Behind the numbers
`q i`, up to `r`, the function `b` is one near the sheets. The zeros where `ψ` is not zero are
between the numbers `q i` and `p' i` on the sheets. -/
theorem EdgeSheets.IsAtlas.hasEnds (hS : IsCurveSetting he u Q.v Q.Ω Q.σ Q.P Q.B Q.d Q.foot Q.R)
    (h : X.IsAtlas he u Q.v Q.Ω Q.σ Q.P Q.B Q.d Q.foot K r ℓ Q.Z p q π₀ L₀ L₀' Q.S Q.m Q.c)
    (hj : X.IsJoined r ℓ q π₀ L₀ L₀' Q.π Q.L Q.L') (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hr : 0 < r)
    (hZ : IsClosed Q.Z)
    (hq : ∀ i, q i false + r ≤ p' i false ∧ p' i false ≤ 0 ∧ 1 ≤ p' i true ∧
      p' i true + r ≤ q i true) (hk : 0 < k)
    (ht : ∀ i s, ∀ z ∈ sheetPart r ℓ q i s, (X.point i s z).1 = k * z.im)
    -- the walls
    (hw : ∀ i x t, (x ∈ Icc (q i false) (p' i false) →
        Q.m i (x, t) = Q.m i (x, 0) ∧ r⁻¹ ≤ Q.m i (x, t) ∧ Q.c i (x, t) = 0) ∧
      (x ∈ Icc (p' i true) (q i true) →
        Q.m i (x, t) = Q.m i (x, 0) ∧ r⁻¹ ≤ -Q.m i (x, t) ∧ Q.c i (x, t) = 0))
    -- the charts
    (hX : ∀ i s, ∃ (U : Set ℂ) (A A' C : ℂ → ℂ →L[ℝ] ℂ),
      sheetPart r ℓ q i s \ {z | z.re ∈ Ioo (p' i false) (p' i true)} ⊆ interior U ∧
      IsCurveChart he u Q.v Q.σ Q.P Q.B Q.d Q.foot Λ U (X.point i s) (X.field i s) (X.value i s)
        A A' C)
    -- the functions
    {b ψ : ℝ → Y → ℝ} (hb : HasBoundedDerivs e b) (hb1 : ∀ t y, b t y ∈ Icc (0 : ℝ) 1)
    (hbX : ∀ i s, ∀ z ∈ sheetPart r ℓ q i s, z.re ∉ Icc (q i false + r) (q i true - r) →
      ∀ t y, ‖Q.σ t y‖ < Q.d → Q.foot (t, y) = X.point i s z → b t y = 1)
    (hψ : HasBoundedDerivs e ψ) (hψw : ∀ t y, ψ t y ∈ Icc (0 : ℝ) 1 ∧ (ψ t y ≠ 0 → 3 ≤ Q.w t y))
    (hψX : ∀ t y, Q.σ t y = 0 → ψ t y ≠ 0 → ∃ i s, ∃ z ∈ sheetPart r ℓ q i s,
      z.re ∈ Icc (q i false + r) (p' i false - r) ∪ Icc (p' i true + r) (q i true - r) ∧
        X.point i s z = (t, y))
    -- the estimate
    (hΛ : 0 < Λ) (hK₁ : Λ ^ 2 ≤ K₁) {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}
    (hV : ∀ ε > 0, ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair),
      ρ₀ ≤ ρ → Start δ ρ A φ → IsTestField univ V → pathMean e (fun t y => b t y • V t y) ≤
        K₁ * (r * pathMean e (fun t y => b t y • pathHessian he u (-1) A φ V t y) +
          η * pathMean e fun t y => ψ t y • V t y) +
            ε * (pathMean e V + pathMean e (pathHessian he u (-1) A φ V))) :
    Q.HasEnds he u K₁ η Λ r p' q b ψ Start := by
  have hq' (i : Fin g) : q i false ≤ 0 ∧ 1 ≤ q i true := by
    have := hq i
    constructor <;> linarith
  refine ⟨fun {j s} hs t => (hw j s t).1 hs, fun {j s} hs t => (hw j s t).2 hs, hb, hb1,
    fun {t y} ht hbt {c} hc => ?_, ?_, fun {c} hc hcs hcX => ?_, fun {ε} hε => hV ε hε⟩
  · obtain h1 | ⟨i, s, z, hz, -, h1⟩ | ⟨-, -, -, h1⟩ := hj.cases (Q.foot (t, y))
    · have h2 : c = 0 := PiLp.ext fun i => hc i (by
        have := hq i
        rw [(hj.page _ h1).1]
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      rw [h2, map_zero]
    · obtain ⟨h2, h3⟩ := hj.sheet i s z hz
      rw [h1] at h2 h3
      rw [(h3 c).2, hc i (by_contra fun h4 => hbt (hbX i s z hz (h2 ▸ h4) t y ht h1.symm)),
        map_zero]
    · rw [h1]
      rfl
  · refine h.isInner hS hj hℓ.2 hr hq' hk ht (fun i => ⟨?_, fun z hz => ?_⟩) (fun i s => ?_) hψ hψw
      fun t y h0 h1 => ?_
    · exact (isClosed_Icc.union isClosed_Icc).preimage continuous_re
    · have h1 := hq i
      rcases hz with h2 | h2
      · exact ⟨false, by linarith [h2.1], by linarith [h2.2, hℓ.1]⟩
      · exact ⟨true, by linarith [h2.1, hℓ.1], by linarith [h2.2]⟩
    · obtain ⟨U, A, A', C, h1, h2⟩ := hX i s
      refine ⟨U, A, A', C, fun z hz => h1 ⟨hz.2, fun h3 => ?_⟩, h2⟩
      rcases hz.1 with h4 | h4
      · linarith [h4.2, h3.1]
      · linarith [h4.1, h3.2]
    · obtain ⟨i, s, z, h2, h3, h4⟩ := hψX t y h0 h1
      exact ⟨i, s, z, ⟨h3, h2⟩, h4⟩
  · choose U A A' C hU hX using hX
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_div_iff₀ hΛ).2 (by rwa [← sq]))
      (integral_nonneg fun z => sq_nonneg _))
    obtain h0 | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin g)
    · exact h.curveIntegral_value_le hS hj hℓ.2 hr hq' hX fun i => h0.elim i
    have hK : 0 ≤ K := by
      have h1 := hq' i
      obtain ⟨x, hx, hx'⟩ := exists_between (show q i false - r < q i false by linarith)
      have h2 := ((h.norm_sub_le i false x ⟨hx, hx'.trans_le (h1.1.trans hℓ.1.le)⟩ fun h2 =>
        (hx'.trans_le h1.1).not_ge h2.1).2 (EuclideanSpace.single i 1)).1
      simpa using (norm_nonneg _).trans h2
    obtain ⟨_, _, h1⟩ := h.exists_isWideLift hS hj hK hℓ hr hq' hZ
    obtain ⟨K', h2⟩ := h1.exists_isStripLift
    obtain ⟨W, hW⟩ : ∃ W : Fin g → Set ℂ, ∀ i, W i = stripPart r Q.Z q i ∩
      ⋃ s, sheetPart r ℓ q i s ∩ interior (U i s) := ⟨_, fun _ => rfl⟩
    have h3 (i : Fin g) : IsOpen (W i) :=
      hW i ▸ (hZ.isOpen_compl.inter (isOpen_Ioo.preimage continuous_re)).inter
        (isOpen_iUnion fun s => (isOpen_sheetPart r ℓ q i s).inter isOpen_interior)
    have h4 (j : Fin g) : tsupport (fun z => c z j) ⊆ W j := fun z hz => by
      obtain ⟨h4, h5⟩ := hcX j hz
      have h6 := hq j
      refine hW j ▸ ⟨h4, mem_iUnion.2 ?_⟩
      rcases not_and_or.1 h5 with h7 | h7
      · have h8 : z ∈ sheetPart r ℓ q j false := ⟨h4.2.1, by linarith [hℓ.1]⟩
        exact ⟨false, h8, hU j false ⟨h8, fun h9 => by linarith [h9.1]⟩⟩
      · have h8 : z ∈ sheetPart r ℓ q j true := ⟨by linarith [hℓ.1], h4.2.2⟩
        exact ⟨true, h8, hU j true ⟨h8, fun h9 => by linarith [h9.2]⟩⟩
    obtain ⟨a, k1, -, k2, -, k3⟩ := (h2.congr hS.isRetraction (W₁ := W)
      (fun i => hW i ▸ inter_subset_left) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
        fun _ _ _ => ⟨rfl, rfl, rfl⟩).exists_tendsto hS h3 hc hcs h4
    refine le_of_tendsto_of_tendsto' k3 (k2.const_mul Λ) fun n =>
      h.curveIntegral_value_le hS hj hℓ.2 hr hq' hX fun i => ⟨(k1 n i).contDiff,
        (k1 n i).hasCompactSupport, (k1 n i).tsupport_subset.trans ?_⟩
    exact hW i ▸ inter_subset_right.trans
      (iUnion_mono fun s => inter_subset_inter_right _ interior_subset)

end SeibergWitten.VortexSurface
