/-
The motion of one embedded square of space that stays upright while the height changes.
-/
import Canon.Lemmas.RibbonGraph.Surface.SquareMotion

/-!
# Squares kept upright along a changing height

Let the height on an open set of space change smoothly with a time `σ`, always without critical
points. An embedded square that climbs at the times `0` and `1` need not climb at the times between.
But it can be contracted into itself, turned about its centre while the height changes, so that it
goes on climbing, turned back, and expanded again. All this happens in a given open set around the
square. For the height on an embedded cube that is squeezed and tilted this is
`RibbonGraphB.exists_squareMotion`.

## Main results

* `Links5.SurfaceSkein.exists_uprightMotion`.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Quaternion Topology

noncomputable section

namespace Links5.SurfaceSkein

/-- The derivatives of the members of a smooth family of functions on an open set depend
continuously on the member, the point and the direction. -/
theorem continuousOn_fderiv_family {f : ℝ → ℝ × ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2) (univ ×ˢ O)) :
    ContinuousOn (fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => fderiv ℝ (f z.1.1) z.1.2 z.2)
      ((univ ×ˢ O) ×ˢ univ) := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ O) := isOpen_univ.prod hO
  have hslice : ∀ z ∈ (univ : Set ℝ) ×ˢ O, ∀ v, fderiv ℝ (f z.1) z.2 v =
      fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2) z (0, v) := fun z hz v => by
    have h : HasFDerivAt (f z.1) ((fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2) z).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) z.2 :=
      HasFDerivAt.comp (f := fun y : ℝ × ℝ × ℝ => (z.1, y)) z.2
        ((hf.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    rw [h.fderiv]
    rfl
  refine ContinuousOn.congr ?_ fun z hz => hslice z.1 hz.1 z.2
  exact ((hf.continuousOn_fderiv_of_isOpen hopen (by simp)).comp continuousOn_fst
    fun z hz => hz.1).clm_apply (continuousOn_const.prodMk continuousOn_snd)

/-- The image of a vector under a turn depends continuously on the turn and the vector. -/
theorem continuous_quatTurn {α : Type*} [TopologicalSpace α] {f : α → ℍ[ℝ]} {w : α → ℝ × ℝ × ℝ}
    (hf : Continuous f) (hw : Continuous w) (hne : ∀ x, f x ≠ 0) :
    Continuous fun x => quatTurn (f x) (w x) :=
  continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatTurn z.1 z.2)
      (f := fun x => (f x, w x)) (contDiffAt_quatTurn (p := (_, _)) (hne x)).continuousAt
      (hf.prodMk hw).continuousAt

/-- The derivative of a function along a contracted and turned square. -/
theorem fderiv_turned_square {φ : ℝ × ℝ × ℝ → ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (G : ℍ[ℝ]) (m : ℝ) (p₀ : ℝ × ℝ × ℝ) {g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hφ : DifferentiableAt ℝ φ (p₀ + quatTurn G (κ (squareContract m q) - p₀)))
    (hg : DifferentiableAt ℝ g q)
    (heq : ∀ p ∈ unitSquare, g p = φ (p₀ + quatTurn G (κ (squareContract m p) - p₀))) :
    fderiv ℝ g q (0, 1) = (1 - m) * fderiv ℝ φ (p₀ + quatTurn G (κ (squareContract m q) - p₀))
      (quatTurn G (fderiv ℝ κ (squareContract m q) (0, 1))) := by
  have hc : HasFDerivAt (squareContract m) ((1 - m) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (((hasFDerivAt_id q).sub_const _).const_smul (1 - m)).const_add _
  have hF : HasFDerivAt (fun p => p₀ + quatTurn G (κ (squareContract m p) - p₀))
      ((quatTurnCLM G).comp ((fderiv ℝ κ (squareContract m q)).comp
        ((1 - m) • ContinuousLinearMap.id ℝ (ℝ × ℝ)))) q :=
    ((quatTurnCLM G).hasFDerivAt.comp q ((((hκ.differentiable (by simp)) _).hasFDerivAt.comp q
      hc).sub_const p₀)).const_add p₀
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have hcomp := (hφ.hasFDerivAt.comp q hF).hasFDerivWithinAt.congr heq (heq q hq)
  rw [hu.eq hg.hasFDerivAt.hasFDerivWithinAt hcomp]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    quatTurnCLM_apply, map_smul, smul_eq_mul]

/-- **A square kept upright along a changing height.** Let `f σ` be a smooth family of functions
without critical points on an open set `O` of space that contains an embedded square, and let `f 0`
and `f 1` increase along the second direction of the square. Then there is a family of maps of
space, supported in `O` and trivial at the times `0` and `1`, that moves the square to squares along
whose second directions the functions increase. -/
theorem exists_uprightMotion {f : ℝ → ℝ × ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2) (univ ×ˢ O))
    (hcrit : ∀ σ, ∀ x ∈ O, fderiv ℝ (f σ) x ≠ 0) {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : ContDiff ℝ ∞ κ)
    (himm : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q)) (hinj : InjOn κ unitSquare)
    (hsub : κ '' unitSquare ⊆ O)
    (hstart : ∀ q ∈ unitSquare, 0 < fderiv ℝ (f 0) (κ q) (fderiv ℝ κ q (0, 1)))
    (hfinish : ∀ q ∈ unitSquare, 0 < fderiv ℝ (f 1) (κ q) (fderiv ℝ κ q (0, 1))) :
    ∃ (h : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun w : ℝ × ℝ × ℝ × ℝ => h w.1 w.2) ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ t, ∀ x ∉ K, h t x = x) ∧ h 0 = id ∧ h 1 = id ∧ (∀ t, Function.Injective (h t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (h t) x (1, 0, 0)) (fderiv ℝ (h t) x (0, 1, 0))
        (fderiv ℝ (h t) x (0, 0, 1))) ∧
      ∀ t, ∀ q ∈ unitSquare,
        0 < fderiv ℝ (fun p => f (turnTime (moveTime t)) (h t (κ p))) q (0, 1) := by
  have hcont := continuousOn_fderiv_family hO hf
  have hopen : IsOpen (((univ : Set ℝ) ×ˢ O) ×ˢ (univ : Set (ℝ × ℝ × ℝ))) :=
    (isOpen_univ.prod hO).prod isOpen_univ
  have hfd : ∀ σ, ∀ x ∈ O, DifferentiableAt ℝ (f σ) x := fun σ x hx => by
    have h1 : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2) (σ, x) :=
      (hf.contDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hx⟩)).differentiableAt (by simp)
    exact DifferentiableAt.comp (f := fun y : ℝ × ℝ × ℝ => (σ, y)) x h1
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) σ x).differentiableAt
  set qc : ℝ × ℝ := ((1 : ℝ) / 2, (1 : ℝ) / 2) with hqc
  have hqcm : qc ∈ unitSquare := by refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [hqc]
  set p₀ := κ qc with hp₀
  set v := fderiv ℝ κ qc (0, 1) with hv
  have hv0 : v ≠ 0 := fun e => by
    simpa using himm qc hqcm (e.trans (map_zero (fderiv ℝ κ qc)).symm)
  have hp₀O : p₀ ∈ O := hsub ⟨qc, hqcm, rfl⟩
  -- the covectors at the centre
  set n : ℝ → ℝ × ℝ × ℝ := fun σ => (fderiv ℝ (f σ) p₀ (1, 0, 0), fderiv ℝ (f σ) p₀ (0, 1, 0),
    fderiv ℝ (f σ) p₀ (0, 0, 1)) with hn
  have hpn : ∀ σ w, pairing (n σ) w = fderiv ℝ (f σ) p₀ w := fun σ w => by
    conv_rhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      w.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + w.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, pairing, hn]
    ring
  have hnc : Continuous n := by
    have h : ∀ w, Continuous fun σ => fderiv ℝ (f σ) p₀ w := fun w =>
      hcont.comp_continuous (f := fun σ => ((σ, p₀), w)) (by fun_prop)
        fun σ => ⟨⟨mem_univ _, hp₀O⟩, mem_univ _⟩
    exact (h _).prodMk ((h _).prodMk (h _))
  have hnne : ∀ σ, n σ ≠ 0 := fun σ e => hcrit σ p₀ hp₀O <| ContinuousLinearMap.ext fun w => by
    rw [← hpn, e]
    simp [pairing]
  obtain ⟨H, hH, hne, h0, h1, h2, hconst, hup⟩ :=
    exists_turn_keeping hv0 hnc.continuousOn (fun σ _ => hnne σ)
      (by rw [hpn]; exact hstart qc hqcm) (by rw [hpn]; exact hfinish qc hqcm)
  simp only [hpn] at hup
  -- the supports
  obtain ⟨S, K, hS, hKc, hKO, hκK, hSfix, hS0, hSdiff, hSκ⟩ :=
    exists_squareShrink hκ himm hinj hO hsub
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hp₀O)
  -- how far the square is shrunk
  have hev : ∀ᶠ q in 𝓝 qc, (∀ τ ∈ Icc (0 : ℝ) 1,
      0 < fderiv ℝ (f (turnTime τ)) (p₀ + quatTurn (H (0, τ)) (κ q - p₀))
        (quatTurn (H (0, τ)) (fderiv ℝ κ q (0, 1)))) ∧
      pairing (κ q - p₀) (κ q - p₀) < ρ ^ 2 / 4 := by
    refine Filter.Eventually.and ?_ ?_
    · refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
      have hH' : Continuous fun z : (ℝ × ℝ) × ℝ => H (0, z.2) :=
        hH.continuous.comp (continuous_const.prodMk continuous_snd)
      have hc : Continuous fun z : (ℝ × ℝ) × ℝ =>
          (((turnTime z.2, p₀ + quatTurn (H (0, z.2)) (κ z.1 - p₀)),
            quatTurn (H (0, z.2)) (fderiv ℝ κ z.1 (0, 1))) : (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) :=
        ((contDiff_turnTime.continuous.comp continuous_snd).prodMk
          (continuous_const.add (continuous_quatTurn hH'
            ((hκ.continuous.comp continuous_fst).sub continuous_const) fun _ => hne _))).prodMk
          (continuous_quatTurn hH' (((hκ.continuous_fderiv (by simp)).comp
            continuous_fst).clm_apply continuous_const) fun _ => hne _)
      have h00 : p₀ + quatTurn (H (0, τ)) (κ qc - p₀) = p₀ := by
        rw [← hp₀, sub_self, ← quatTurnCLM_apply, map_zero, add_zero]
      have hmem : (((turnTime τ, p₀ + quatTurn (H (0, τ)) (κ qc - p₀)),
          quatTurn (H (0, τ)) (fderiv ℝ κ qc (0, 1))) : (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) ∈
          ((univ : Set ℝ) ×ˢ O) ×ˢ (univ : Set (ℝ × ℝ × ℝ)) := by
        rw [h00]
        exact ⟨⟨mem_univ _, hp₀O⟩, mem_univ _⟩
      refine ((hcont.continuousAt (hopen.mem_nhds hmem)).comp (f := fun z : (ℝ × ℝ) × ℝ =>
          (((turnTime z.2, p₀ + quatTurn (H (0, z.2)) (κ z.1 - p₀)),
            quatTurn (H (0, z.2)) (fderiv ℝ κ z.1 (0, 1))) : (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ))
        (x := (qc, τ)) hc.continuousAt).eventually_const_lt ?_
      show 0 < fderiv ℝ (f (turnTime τ)) (p₀ + quatTurn (H (0, τ)) (κ qc - p₀))
        (quatTurn (H (0, τ)) (fderiv ℝ κ qc (0, 1)))
      rw [h00]
      exact hup τ
    · have hc : Continuous fun q => pairing (κ q - p₀) (κ q - p₀) := by
        have := hκ.continuous
        unfold pairing
        fun_prop
      refine (hc.tendsto qc).eventually_lt_const ?_
      simp [hp₀, pairing]
      positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set m₀ : ℝ := min (1 / 2) r with hm₀
  have hm0 : 0 < m₀ := lt_min (by norm_num) hr
  have hμ : 1 - m₀ ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left (1 / 2 : ℝ) r], by linarith⟩
  have hsmall : ∀ q ∈ unitSquare, dist (squareContract (1 - m₀) q) qc < r := fun q hq => by
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
    rw [dist_eq_norm, squareContract, hqc, add_sub_cancel_left, norm_smul, sub_sub_cancel,
      Real.norm_eq_abs, abs_of_pos hm0]
    have hn : ‖q - ((1 : ℝ) / 2, (1 : ℝ) / 2)‖ ≤ 1 / 2 := by
      refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs, abs_le] <;>
        constructor <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> linarith
    nlinarith [min_le_right (1 / 2 : ℝ) r]
  -- the motion
  set β : ℝ → ℝ := fun p => Real.smoothTransition ((ρ ^ 2 - p) / (ρ ^ 2 - ρ ^ 2 / 4)) with hβ
  have hβc : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  set F : ℝ → ℝ → ℍ[ℝ] := fun t p => H (4 * t - 2, moveTime t * β p) with hF
  set h : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x =>
    radialTurn (F t) p₀ (S ((1 - m₀) * shrinkTime t) x) with hh
  have hμs : ∀ t, (1 - m₀) * shrinkTime t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg hμ.1 (shrinkTime_mem t).1,
      lt_of_le_of_lt (mul_le_of_le_one_right hμ.1 (shrinkTime_mem t).2) hμ.2⟩
  have hsm : ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ × ℝ => h w.1 w.2 :=
    contDiff_radialTurn (P := ℝ × ℝ × ℝ × ℝ) (F := fun w => F w.1)
      (hH.comp (((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).sub contDiff_const).prodMk
        ((contDiff_moveTime.comp (contDiff_fst.comp contDiff_fst)).mul (hβc.comp contDiff_snd))))
      (fun _ _ => hne _) p₀
      (hS.comp ((contDiff_const.mul (contDiff_shrinkTime.comp contDiff_fst)).prodMk contDiff_snd))
  have hfix : ∀ t, ∀ x ∉ K ∪ Metric.closedBall p₀ ρ, h t x = x := fun t x hx => by
    simp only [mem_union, not_or] at hx
    simp only [hh, hSfix _ x hx.1]
    refine radialTurn_eq_self (h0 _ _ ?_)
    rw [hβ]
    simp only
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (sq_le_pairing_sub hρ hx.2)) (by nlinarith)), mul_zero]
  have hend : ∀ t, shrinkTime t = 0 → (∀ p, F t p = 1) → h t = id := fun t hs h1' => by
    funext x
    simp only [hh, hs, mul_zero, hS0, id_eq]
    exact radialTurn_eq_self (h1' _)
  have hinjh : ∀ t, Function.Injective (h t) := fun t =>
    (radialTurn_injective fun _ => hne _).comp (hSdiff _ (hμs t)).1
  have hKO' : K ∪ Metric.closedBall p₀ ρ ⊆ O := union_subset hKO hρO
  refine ⟨h, K ∪ Metric.closedBall p₀ ρ, hsm, hKc.union (isCompact_closedBall _ _), hKO', hfix,
    hend 0 (by simp [shrinkTime]) fun p => ?_, hend 1 ?_ fun p => ?_, hinjh, fun t x => ?_,
    fun t q hq => ?_⟩
  · exact h0 _ _ (by simp [moveTime, Real.smoothTransition.zero_of_nonpos])
  · rw [shrinkTime, Real.smoothTransition.one_of_one_le (x := 4 * 1 - 3) (by norm_num), sub_self,
      mul_zero]
  · exact h2 _ _ (by norm_num)
  · have hdet := det3_fderiv_radialTurn_pos (c := p₀)
      (F := fun s p => H (4 * t - 2, s * (moveTime t * β p)))
      (hH.comp (contDiff_const.prodMk
        (contDiff_fst.mul (contDiff_const.mul (hβc.comp contDiff_snd)))))
      (fun _ _ => hne _) (fun p => h0 _ _ (by simp)) (S ((1 - m₀) * shrinkTime t) x) 1
    simp only [one_mul] at hdet
    have hC : DifferentiableAt ℝ (radialTurn (F t) p₀) (S ((1 - m₀) * shrinkTime t) x) :=
      ((contDiff_radialTurn (P := ℝ × ℝ × ℝ) (F := fun _ => F t)
        (hH.comp (contDiff_const.prodMk (contDiff_const.mul (hβc.comp contDiff_snd))))
        (fun _ _ => hne _) p₀ contDiff_id).differentiable (by simp)).differentiableAt
    have hP : DifferentiableAt ℝ (S ((1 - m₀) * shrinkTime t)) x :=
      ((hS.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
    rw [show h t = radialTurn (F t) p₀ ∘ S ((1 - m₀) * shrinkTime t) from rfl, fderiv_comp x hC hP]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos hdet ((hSdiff _ (hμs t)).2 x)
  set m := (1 - m₀) * shrinkTime t with hm
  have hshrink : 1 / 4 ≤ t → t ≤ 3 / 4 → ∀ p ∈ unitSquare,
      dist (squareContract m p) qc < r := fun h4 h34 p hp => by
    rw [hm, shrinkTime, Real.smoothTransition.one_of_one_le (x := 4 * t) (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one, mul_one]
    exact hsmall p hp
  have hplateau : 1 / 4 ≤ t → t ≤ 3 / 4 → ∀ p ∈ unitSquare,
      β (pairing (κ (squareContract m p) - p₀) (κ (squareContract m p) - p₀)) = 1 :=
    fun h4 h34 p hp => Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by nlinarith)]
      linarith [(hball (hshrink h4 h34 p hp)).2])
  -- the square stays in the open set
  have hstay : ∀ p ∈ unitSquare, h t (κ p) ∈ O := fun p hp => by
    by_contra hout
    have hout' := fun hK => hout (hKO' hK)
    rw [hinjh t (hfix t _ hout')] at hout
    exact hout (hsub ⟨p, hp, rfl⟩)
  -- where the turn takes one value the moved square is turned rigidly
  have key : ∀ G,
      (∀ p ∈ unitSquare,
        F t (pairing (κ (squareContract m p) - p₀) (κ (squareContract m p) - p₀)) = G) →
      0 < fderiv ℝ (f (turnTime (moveTime t))) (p₀ + quatTurn G (κ (squareContract m q) - p₀))
        (quatTurn G (fderiv ℝ κ (squareContract m q) (0, 1))) →
      0 < fderiv ℝ (fun p => f (turnTime (moveTime t)) (h t (κ p))) q (0, 1) := by
    intro G hG hpos
    have hval : ∀ p ∈ unitSquare, h t (κ p) = p₀ + quatTurn G (κ (squareContract m p) - p₀) :=
      fun p hp => by
        simp only [hh]
        rw [hSκ _ (hμs t) p hp, radialTurn, hG p hp]
    have hd : DifferentiableAt ℝ (fun p => f (turnTime (moveTime t)) (h t (κ p))) q :=
      (hfd _ _ (hstay q hq)).comp (f := fun p => h t (κ p)) q
        (((hsm.comp (contDiff_const.prodMk hκ)).differentiable (by simp)) q)
    rw [fderiv_turned_square (φ := f (turnTime (moveTime t))) hκ G m p₀ hq
      (hfd _ _ (hval q hq ▸ hstay q hq)) hd fun p hp => by rw [hval p hp]]
    exact mul_pos (sub_pos.2 (hμs t).2) hpos
  have hq' : squareContract m q ∈ unitSquare :=
    squareContract_mem ⟨(hμs t).1, (hμs t).2.le⟩ hq
  rcases le_or_gt t (1 / 4) with h4 | h4
  · -- shrinking at the start
    have hτ : moveTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    refine key 1 (fun p _ => h0 _ _ (by rw [hτ, zero_mul])) ?_
    rw [hτ, turnTime_zero, quatTurn_one, quatTurn_one, add_sub_cancel]
    exact hstart _ hq'
  rcases le_or_gt t (1 / 2) with h2' | h2'
  · -- the height changes, and the square is turned
    refine key (H (0, moveTime t)) (fun p hp => ?_) ?_
    · simp only [hF]
      rw [hplateau h4.le (by linarith) p hp, mul_one]
      exact hconst _ _ (by linarith)
    · exact (hball (hshrink h4.le (by linarith) q hq)).1 _ (moveTime_mem t)
  · -- undoing the turn and the shrinking
    have hτ : moveTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    refine key 1 (fun p hp => ?_) ?_
    · simp only [hF]
      rcases le_or_gt t (3 / 4) with h34 | h34
      · rw [hplateau (by linarith) h34 p hp, hτ, mul_one]
        exact h1 _ _ le_rfl
      · exact h2 _ _ (by linarith)
    · rw [hτ, turnTime_one, quatTurn_one, quatTurn_one, add_sub_cancel]
      exact hfinish _ hq'

end Links5.SurfaceSkein

end
