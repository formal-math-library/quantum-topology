/-
The index of a singular point of a line field is determined by the pairs.
-/
import Canon.Lemmas.HandleCalculus.LineField.AnnulusPower
import Canon.Lemmas.HandleCalculus.LineField.Transition
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Uniqueness of indices

Two positive adapted charts at an interior point differ, near it, by a map that keeps the plane of
the sheet; along the sheet the new normal coordinate is the old one to the power `±1`, the sign by
which the plane turns, times an exponential.  So the winding of the product of the normal
coordinates is read alike in both charts and on all small circles.

## Main results

* `Geometry.SimplicialComplex.GleamIndex.index_eq`: a point has one index.
* `Geometry.SimplicialComplex.RegionLineField.index_unique`: so the index of a line field of a
  region is no choice.
-/

noncomputable section

namespace Geometry.SimplicialComplex.GleamIndex

open Set Metric Filter Topology HandleCalculus.LineField
open scoped Real unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {W X : Set E}
  {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {P : (Fin k → ℝ) → ℝ → Sym2 E} {x : Fin k → ℝ}

/-- The point of the plane of the sheet in a chart. -/
def planePoint (u : ℂ) : Fin 4 → ℝ :=
  sheetCoord.symm (u, 0)

/-- The points of the plane have normal coordinate zero. -/
theorem normalCoord_planePoint (u : ℂ) : normalCoord (planePoint u) = 0 := by
  rw [← sheetCoord_snd, planePoint, LinearEquiv.apply_symm_apply]

/-- A point without normal coordinate is a point of the plane. -/
theorem eq_planePoint {q : Fin 4 → ℝ} (h : normalCoord q = 0) :
    q = planePoint (sheetCoord q).1 := by
  apply sheetCoord.injective
  rw [planePoint, LinearEquiv.apply_symm_apply]
  exact Prod.ext rfl h

/-- The plane point in coordinates. -/
theorem planePoint_eq (u : ℂ) : planePoint u = ![u.re, u.im, 0, 0] := rfl

omit [NormedSpace ℝ E] in
/-- Where one point of a compact set lies over its value, nearby values come from nearby points. -/
theorem exists_open_preimage_subset (hC : IsCompact C) (hf : ContinuousOn f C)
    (honly : ∀ y ∈ C, f y = f x → y = x) {V : Set (Fin k → ℝ)} (hV : V ∈ 𝓝[C] x) :
    ∃ O, IsOpen O ∧ f x ∈ O ∧ ∀ y ∈ C, f y ∈ O → y ∈ V := by
  obtain ⟨U, hU, hxU, hUV⟩ := mem_nhdsWithin.1 hV
  refine ⟨(f '' (C \ U))ᶜ, ((hC.diff hU).image_of_continuousOn
    (hf.mono sdiff_subset)).isClosed.isOpen_compl, ?_, fun y hy hyO => ?_⟩
  · rintro ⟨y, hy, e⟩
    exact hy.2 (honly y hy.1 e ▸ hxU)
  · exact by_contra fun hyV => hyO ⟨y, ⟨hy, fun hyU => hyV (hUV ⟨hyU, hy⟩)⟩, rfl⟩

/-- Short pushes over a compact part off the boundary are near the sheet, off the polyhedron, and
are locally two points continuous in the point and the length together. -/
theorem exists_joint_pushes {A : Set (Fin k → ℝ)} (hA : IsCompact A) (hAC : A ⊆ C)
    (hAB : ∀ y ∈ A, y ∉ B) (hP : ∀ y ∈ A, IsPushOffAt W X C B f P y) {O : Set E} (hO : IsOpen O)
    (hAO : MapsTo f A O) :
    ∃ ε > (0 : ℝ), (∀ y ∈ A, ∀ s ∈ Ioc (0 : ℝ) ε, ∀ e ∈ P y s, e ∈ O ∩ W ∧ e ∉ X) ∧
      ∀ y ∈ A, ∃ N ∈ 𝓝[A] y, ∃ α β : (Fin k → ℝ) × ℝ → E,
        ContinuousOn α (N ×ˢ Ioc 0 ε) ∧ ContinuousOn β (N ×ˢ Ioc 0 ε) ∧
          ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε, P z s = s(α (z, s), β (z, s)) := by
  refine hA.induction_on (p := fun t => ∃ ε > (0 : ℝ),
    (∀ y ∈ t, ∀ s ∈ Ioc (0 : ℝ) ε, ∀ e ∈ P y s, e ∈ O ∩ W ∧ e ∉ X) ∧
      ∀ y ∈ t, ∃ N ∈ 𝓝[A] y, ∃ α β : (Fin k → ℝ) × ℝ → E,
        ContinuousOn α (N ×ˢ Ioc 0 ε) ∧ ContinuousOn β (N ×ˢ Ioc 0 ε) ∧
          ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε, P z s = s(α (z, s), β (z, s)))
    ⟨1, one_pos, by simp, by simp⟩ ?_ ?_ fun z hz => ?_
  · rintro s t hst ⟨ε, hε, h1, h2⟩
    exact ⟨ε, hε, fun y hy => h1 y (hst hy), fun y hy => h2 y (hst hy)⟩
  · rintro s t ⟨ε₁, hε₁, a1, a2⟩ ⟨ε₂, hε₂, b1, b2⟩
    have hl : Ioc (0 : ℝ) (min ε₁ ε₂) ⊆ Ioc 0 ε₁ := Ioc_subset_Ioc_right (min_le_left _ _)
    have hr : Ioc (0 : ℝ) (min ε₁ ε₂) ⊆ Ioc 0 ε₂ := Ioc_subset_Ioc_right (min_le_right _ _)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy s hs => ?_, fun y hy => ?_⟩
    · rcases hy with hy | hy
      exacts [a1 y hy s (hl hs), b1 y hy s (hr hs)]
    · rcases hy with hy | hy
      · obtain ⟨N, hN, α, β, hα, hβ, hP⟩ := a2 y hy
        exact ⟨N, hN, α, β, hα.mono (prod_mono_right hl), hβ.mono (prod_mono_right hl),
          fun z hz s hs => hP z hz s (hl hs)⟩
      · obtain ⟨N, hN, α, β, hα, hβ, hP⟩ := b2 y hy
        exact ⟨N, hN, α, β, hα.mono (prod_mono_right hr), hβ.mono (prod_mono_right hr),
          fun z hz s hs => hP z hz s (hr hs)⟩
  obtain ⟨g, N, ε, a, b, ⟨hg, hgW, -, -, -, hN, -, -, -⟩, -, hε, hab, hab0, hrest⟩ := hP z hz
  have hzN : z ∈ N := mem_of_mem_nhdsWithin (hAC hz) hN
  have hcube : ∀ w ∈ N ×ˢ Icc 0 ε,
      a w.1 w.2 ∈ Icc (-1) 1 ∧ b w.1 w.2 ∈ Icc (-1) 1 := fun w hw => by
    rcases hw.2.1.eq_or_lt with h | h
    · exact h ▸ ⟨(hab0 w.1 hw.1).1, (hab0 w.1 hw.1).2.1⟩
    · exact ⟨(hrest w.1 hw.1 w.2 ⟨h, hw.2.2⟩).1, (hrest w.1 hw.1 w.2 ⟨h, hw.2.2⟩).2.1⟩
  have hga : ContinuousOn (fun w : (Fin k → ℝ) × ℝ => g (a w.1 w.2)) (N ×ˢ Icc 0 ε) :=
    hg.continuousOn.comp (continuous_fst.comp_continuousOn hab) fun w hw => (hcube w hw).1
  have hgb : ContinuousOn (fun w : (Fin k → ℝ) × ℝ => g (b w.1 w.2)) (N ×ˢ Icc 0 ε) :=
    hg.continuousOn.comp (continuous_snd.comp_continuousOn hab) fun w hw => (hcube w hw).2
  have hmem : (z, (0 : ℝ)) ∈ N ×ˢ Icc 0 ε := ⟨hzN, le_rfl, hε.le⟩
  have hev : ∀ᶠ w in 𝓝[N] z ×ˢ 𝓝[Icc 0 ε] (0 : ℝ),
      g (a w.1 w.2) ∈ O ∧ g (b w.1 w.2) ∈ O := by
    rw [← nhdsWithin_prod_eq]
    exact ((hga _ hmem).eventually (hO.mem_nhds
        (show g (a z 0) ∈ O by rw [(hab0 z hzN).2.2.1]; exact hAO hz))).and
      ((hgb _ hmem).eventually (hO.mem_nhds
        (show g (b z 0) ∈ O by rw [(hab0 z hzN).2.2.2]; exact hAO hz)))
  obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hev
  have hle : 𝓝[A] z ≤ 𝓝[N] z := (nhdsWithin_mono z hAC).trans (nhdsWithin_le_iff.2 hN)
  obtain ⟨U, hU, hzU, hUN⟩ := mem_nhdsWithin.1 (inter_mem (hle self_mem_nhdsWithin) (hle hpa))
  have hIcc : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 ε] (0 : ℝ) := nhdsWithin_le_iff.2
    (mem_of_superset (Ioc_mem_nhdsGT hε) Ioc_subset_Icc_self)
  obtain ⟨η, hη : 0 < η, hηsub⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.1 (inter_mem (hIcc hpb) (Ioc_mem_nhdsGT hε))
  refine ⟨U ∩ A, inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)) self_mem_nhdsWithin,
    η, hη, fun y hy s hs e he => ?_, fun y hy => ⟨U ∩ A,
    inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hy.1)) self_mem_nhdsWithin,
    fun w => g (a w.1 w.2), fun w => g (b w.1 w.2), ?_, ?_,
    fun w hw s hs => (hrest w (hUN hw).1 s (hηsub hs).2).2.2.1⟩⟩
  · obtain ⟨hyN, hya⟩ := hUN hy
    obtain ⟨h1, h2, hPy, -, -, -, hoff⟩ := hrest y hyN s (hηsub hs).2
    obtain ⟨hXa, hXb, -⟩ := hoff (hAB y hy.2)
    rw [hPy, Sym2.mem_iff] at he
    rcases he with rfl | rfl
    · exact ⟨⟨(hp hya (hηsub hs).1).1, hgW (mem_image_of_mem g h1)⟩, hXa⟩
    · exact ⟨⟨(hp hya (hηsub hs).1).2, hgW (mem_image_of_mem g h2)⟩, hXb⟩
  · exact hga.mono fun w hw => ⟨(hUN hw.1).1, Ioc_subset_Icc_self (hηsub hw.2).2⟩
  · exact hgb.mono fun w hw => ⟨(hUN hw.1).1, Ioc_subset_Icc_self (hηsub hw.2).2⟩

/-- A curve whose direction has the continuous argument `θ` turns by the change of `θ`. -/
theorem logChange_im_of_arg {w : I → ℂ} (hw : Continuous w) (h0 : ∀ t, w t ≠ 0) {θ : I → ℝ}
    (hθ : Continuous θ) (he : ∀ t, w t = (‖w t‖ : ℝ) * Complex.exp ((θ t : ℝ) * Complex.I)) :
    (Complex.logChange w).im = θ 1 - θ 0 := by
  rw [Complex.logChange_eq (ℓ := fun t => (Real.log ‖w t‖ : ℂ) + (θ t : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp (hw.norm.log fun t => norm_ne_zero_iff.2 (h0 t))).add
      ((Complex.continuous_ofReal.comp hθ).mul continuous_const)) fun t => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 t)), ← he t]]
  simp

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {ω : K.Orientation 4}
  {g g' : (Fin 4 → ℝ) → E} {N N' : Set (Fin k → ℝ)} {r r' : ℝ}

/-- The coordinates in the chart `g'` of the point with coordinates `p` in the chart `g`. -/
def transition (g g' : (Fin 4 → ℝ) → E) (p : ℂ × ℂ) : ℂ × ℂ :=
  sheetCoord (Function.invFunOn g' (Icc (-1) 1) (g (sheetCoord.symm p)))

/-- **Two charts at an interior point.**  Near the point the transition keeps the plane, on which
it turns by `m * 2 π i`, and its normal coordinate is the old one to the power `m`, times an
exponential; here `m` is `1` or `-1`. -/
theorem exists_transition (hC : IsCompact C) (hf : ContinuousOn f C)
    (honly : ∀ y ∈ C, f y = f x → y = x)
    (hg : IsAdaptedChart K.space X C f x g N) (hpos : ω.IsPositiveCube g)
    (hg' : IsAdaptedChart K.space X C f x g' N') (hpos' : ω.IsPositiveCube g')
    (hr : 0 < r) (hdisc : ∀ q ∈ closedBall (0 : ℂ) r, ∃ y ∈ N, f y = g ![q.re, q.im, 0, 0])
    (hr' : 0 < r')
    (hdisc' : ∀ q ∈ closedBall (0 : ℂ) r', ∃ y ∈ N', f y = g' ![q.re, q.im, 0, 0]) :
    ∃ (δ : ℝ) (m : ℤ) (l : ℂ × ℂ → ℂ), 0 < δ ∧ m ≠ 0 ∧
      ContinuousOn l (ball (0 : ℂ) δ ×ˢ (ball 0 δ \ {0})) ∧
      (∀ p ∈ ball (0 : ℂ) δ ×ˢ (ball 0 δ \ {0}),
        (transition g g' p).2 = p.2 ^ m * Complex.exp (l p)) ∧
      ContinuousOn (fun u => (transition g g' (u, 0)).1) (ball 0 δ) ∧
      InjOn (fun u => (transition g g' (u, 0)).1) (ball 0 δ) ∧
      (transition g g' ((0 : ℂ), (0 : ℂ))).1 = 0 ∧
      (∀ u ∈ ball (0 : ℂ) δ,
        g' (planePoint (transition g g' (u, 0)).1) = g (planePoint u)) ∧
      Complex.HasTurning (fun u => (transition g g' (u, 0)).1) 0 (m * (2 * π * Complex.I)) := by
  classical
  obtain ⟨hgE, hgW, -, hg0, hNC, hN, -, hNp, -⟩ := hg
  obtain ⟨hgE', -, hgn', hg0', hN'C, hN', -, hN'p, -⟩ := hg'
  set H := transition g g' with hHdef
  obtain ⟨O, hO, hxO, hON⟩ := exists_open_preimage_subset hC hf honly (inter_mem hN hN')
  have hcube0 : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)
  have hz0 : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := mem_of_mem_nhds hcube0
  have hgc : ContinuousAt g 0 := hgE.continuousOn.continuousAt hcube0
  -- conditions near the point
  have ev1 : ∀ᶠ q in 𝓝 (0 : Fin 4 → ℝ), q ∈ interior (Icc (-1 : Fin 4 → ℝ) 1) ∧
      g q ∈ g' '' Icc (-1) 1 ∧ g q ∈ O ∧ ‖(sheetCoord q).1‖ < r := by
    refine (eventually_mem_nhds_iff.2 hcube0 |>.mono fun q hq => mem_interior_iff_mem_nhds.2 hq).and
      ((?_ : ∀ᶠ q in 𝓝 (0 : Fin 4 → ℝ), g q ∈ g' '' Icc (-1) 1).and
        ((Filter.Eventually.and (hgc.preimage_mem_nhds (hO.mem_nhds (hg0.symm ▸ hxO))) ?_)))
    · have h : ContinuousWithinAt g (Icc (-1) 1) 0 := hgE.continuousOn 0 hz0
      have := h.tendsto_nhdsWithin (t := K.space) fun q hq => hgW (mem_image_of_mem g hq)
      rw [hg0, nhdsWithin_eq_nhds.2 hcube0] at this
      exact this hgn'
    · exact ((continuous_fst.comp sheetCoord.toLinearMap.continuous_of_finiteDimensional).norm
        ).tendsto' 0 0 (by simp) |>.eventually (Iio_mem_nhds hr)
  have hec : Continuous sheetCoord.symm :=
    sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional
  have hec' : Continuous sheetCoord := sheetCoord.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.1
    ((hec.tendsto' 0 0 (map_zero _)).eventually ev1)
  have hHc : ContinuousOn H (ball 0 δ₀) := hec'.comp_continuousOn
    ((hgE'.continuousOn_invFunOn isCompact_Icc).comp (hgE.continuousOn.comp hec.continuousOn
      fun p hp => interior_subset (hball₀ p hp).1) fun p hp => (hball₀ p hp).2.1)
  have hgH : ∀ p ∈ ball (0 : ℂ × ℂ) δ₀, g' (sheetCoord.symm (H p)) = g (sheetCoord.symm p) :=
    fun p hp => by
      rw [hHdef, transition, LinearEquiv.symm_apply_apply]
      exact Function.invFunOn_eq (hball₀ p hp).2.1
  have hH0 : H 0 = 0 := by
    rw [hHdef, transition, map_zero, hg0, ← hg0', hgE'.1.leftInvOn_invFunOn hz0, map_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((hHc.continuousAt (ball_mem_nhds _ hδ₀)).fst.norm).eventually
      (Iio_mem_nhds (show ‖(H 0).1‖ < r' by simpa [hH0] using hr'))).and
        (ball_mem_nhds (0 : ℂ × ℂ) hδ₀))
  have hin : ∀ {p : ℂ × ℂ}, p.1 ∈ ball (0 : ℂ) δ → p.2 ∈ ball (0 : ℂ) δ →
      p ∈ ball (0 : ℂ × ℂ) δ := fun {p} h1 h2 => by
    rw [mem_ball_zero_iff] at h1 h2 ⊢
    exact max_lt h1 h2
  have hin₀ : ∀ {p : ℂ × ℂ}, p.1 ∈ ball (0 : ℂ) δ → p.2 ∈ ball (0 : ℂ) δ →
      p ∈ ball (0 : ℂ × ℂ) δ₀ := fun h1 h2 => (hball _ (hin h1 h2)).2
  have h0δ : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
  -- the plane goes to the plane
  have hplane : ∀ u ∈ ball (0 : ℂ) δ, (H (u, 0)).2 = 0 := fun u hu => by
    obtain ⟨-, -, hgO, hur⟩ := hball₀ _ (hin₀ (p := (u, 0)) hu h0δ)
    rw [LinearEquiv.apply_symm_apply] at hur
    obtain ⟨y, hy, hfy⟩ := hdisc u (mem_closedBall_zero_iff.2 hur.le)
    have hfy' : f y = g (sheetCoord.symm (u, 0)) := hfy
    obtain ⟨q, hq, hq0, hqy⟩ := hN'p y (hON y (hNC hy) (hfy'.symm ▸ hgO)).2
    rw [hHdef, transition, ← hfy', ← hqy, hgE'.1.leftInvOn_invFunOn hq, sheetCoord_snd, hq0]
  have hplane' : ∀ u ∈ ball (0 : ℂ) δ,
      g' (planePoint (H (u, 0)).1) = g (planePoint u) := fun u hu => by
    have e : planePoint (H (u, 0)).1 = sheetCoord.symm (H (u, 0)) :=
      congrArg sheetCoord.symm (Prod.ext rfl (hplane u hu).symm)
    rw [e]
    exact hgH _ (hin₀ (p := (u, 0)) hu h0δ)
  -- off the plane the new normal coordinate has no zero
  have hne : ∀ p ∈ ball (0 : ℂ) δ ×ˢ (ball (0 : ℂ) δ \ {0}), (H p).2 ≠ 0 := fun p hp h0 => by
    have hpm := hin hp.1 hp.2.1
    obtain ⟨hpi, -, hgO, -⟩ := hball₀ p (hball p hpm).2
    obtain ⟨y, hy, hfy⟩ := hdisc' (H p).1 (mem_closedBall_zero_iff.2 (hball p hpm).1.le)
    have hfy' : f y = g (sheetCoord.symm p) := by
      rw [hfy, ← planePoint_eq, planePoint, ← h0]
      exact hgH p (hball p hpm).2
    obtain ⟨q, hq, hq0, hqy⟩ := hNp y (hON y (hN'C hy) (hfy'.symm ▸ hgO)).1
    rw [hgE.1 hq (interior_subset hpi) (hqy.trans hfy'), ← sheetCoord_snd,
      LinearEquiv.apply_symm_apply] at hq0
    exact hp.2.2 hq0
  obtain ⟨m, l, hl, hlm⟩ := Complex.exists_zpow_mul_exp (convex_ball (0 : ℂ) δ) hδ
    (F := fun p => (H p).2)
    (continuous_snd.comp_continuousOn (hHc.mono fun p hp => hin₀ hp.1 hp.2.1)) hne
  set τ : ℂ → ℂ := fun u => (H (u, 0)).1
  have hτc : ContinuousOn τ (ball 0 δ) := continuous_fst.comp_continuousOn
    (hHc.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => hin₀ hu h0δ)
  have hτi : InjOn τ (ball 0 δ) := fun u hu v hv e => by
    have := hgE.1 (interior_subset (hball₀ _ (hin₀ (p := (u, 0)) hu h0δ)).1)
      (interior_subset (hball₀ _ (hin₀ (p := (v, 0)) hv h0δ)).1)
      ((hplane' u hu).symm.trans ((congrArg (fun w => g' (planePoint w)) e).trans (hplane' v hv)))
    exact congrArg Prod.fst (sheetCoord.symm.injective this)
  -- a piece of the plane on which the transition is affine
  let U : Set (Fin 4 → ℝ) := sheetCoord ⁻¹' (ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ)
  have hU : IsOpen U := (isOpen_ball.prod isOpen_ball).preimage hec'
  have hUp : ∀ q ∈ U, q ∈ interior (Icc (-1 : Fin 4 → ℝ) 1) ∧ g q ∈ g' '' Icc (-1) 1 :=
    fun q hq => by
      obtain ⟨h1, h2, -⟩ := hball₀ (sheetCoord q) (hin₀ hq.1 hq.2)
      rw [LinearEquiv.symm_apply_apply] at h1 h2
      exact ⟨h1, h2⟩
  obtain ⟨n, cs, A, hcs⟩ := exists_pieces hgE hgE'
  obtain ⟨hcov, hval⟩ :=
    hcs U hU (fun q hq => interior_subset (hUp q hq).1) fun q hq => (hUp q hq).2
  have hpp : Continuous planePoint := hec.comp (continuous_id.prodMk continuous_const)
  have hδ2 : ball (0 : ℂ) (δ / 2) ⊆ ball 0 δ := ball_subset_ball (by linarith)
  have hmemU : ∀ {u : ℂ}, u ∈ ball (0 : ℂ) δ → planePoint u ∈ U := fun {u} hu => by
    simpa [U, planePoint] using And.intro hu h0δ
  obtain ⟨i, -, hint⟩ := Complex.exists_interior_inter_nonempty
    (Q := fun i => {u : ℂ | ∀ lf ∈ cs i, 0 ≤ lf (planePoint u)})
    (fun i => by
      simp only [ofPred_forall]
      exact isClosed_biInter fun lf _ =>
        isClosed_le continuous_const (lf.continuous_of_finiteDimensional.comp hpp))
    Finset.univ (isOpen_ball (x := (0 : ℂ)) (ε := δ / 2)) (nonempty_ball.2 (half_pos hδ))
    fun u hu => (hcov _ (hmemU (hδ2 hu))).imp fun i hi => ⟨Finset.mem_univ i, hi⟩
  obtain ⟨u₀, hu₀⟩ := hint
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 isOpen_interior u₀ hu₀
  let a : ℂ →ᵃ[ℝ] ℂ := ((LinearMap.fst ℝ ℂ ℂ).comp sheetCoord.toLinearMap).toAffineMap.comp
    ((A i).comp (sheetCoord.symm.toLinearMap.comp (LinearMap.inl ℝ ℂ ℂ)).toAffineMap)
  have hu₀ρ : ∀ u ∈ ball u₀ ρ, u ∈ ball (0 : ℂ) (δ / 2) ∧ τ u = a u := fun u hu => by
    obtain ⟨h1, h2⟩ := interior_subset (hρsub hu)
    refine ⟨h1, ?_⟩
    have h3 := hval i _ (hmemU (hδ2 h1)) h2
    simp only [planePoint] at h3
    simp [τ, hHdef, transition, h3, a]
  have ha : LinearMap.det a.linear ≠ 0 := fun hdet => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
    obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, t • v + u₀ ∈ ball u₀ ρ ∧ t ≠ 0 := by
      have hc : Continuous fun t : ℝ => t • v + u₀ := by fun_prop
      exact ((((hc.tendsto' 0 u₀ (by simp)).eventually (ball_mem_nhds u₀ hρ)).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] (0 : ℝ))).exists
    have he : τ (t • v + u₀) = τ u₀ := by
      rw [(hu₀ρ _ ht).2, (hu₀ρ _ (mem_ball_self hρ)).2, ← vadd_eq_add, a.map_vadd, map_smul,
        LinearMap.mem_ker.1 hv, smul_zero, zero_vadd]
    simpa [smul_eq_zero, ht0, hv0] using
      hτi (hδ2 (hu₀ρ _ ht).1) (hδ2 (hu₀ρ _ (mem_ball_self hρ)).1) he
  let U' : Set (Fin 4 → ℝ) := sheetCoord ⁻¹' (ball u₀ ρ ×ˢ ball (0 : ℂ) δ)
  have hU'U : U' ⊆ U := fun q hq => ⟨hδ2 (hu₀ρ _ hq.1).1, hq.2⟩
  obtain ⟨r₁, hr₁, l₁, hl₁, hlm₁⟩ := exists_normalCoord_transition hpos hpos'
    ((isOpen_ball.prod isOpen_ball).preimage hec' : IsOpen U')
    (fun q hq => interior_subset (hUp q (hU'U hq)).1) (fun q hq => (hUp q (hU'U hq)).2) a ha
    (fun q hq hq0 => by
      have hu : (sheetCoord q).1 ∈ ball u₀ ρ := hq.1
      rw [congrArg g (eq_planePoint hq0)]
      exact Prod.ext (hu₀ρ _ hu).2 (hplane _ (hδ2 (hu₀ρ _ hu).1)))
    (P := closedBall u₀ (ρ / 2)) (isCompact_closedBall _ _) (convex_closedBall _ _)
    ((nonempty_ball.2 (half_pos hρ)).mono ball_subset_interior_closedBall)
    fun u hu => by
      simpa [U'] using And.intro (closedBall_subset_ball (half_lt_self hρ) hu) h0δ
  -- the two exponents agree
  set s := min δ r₁ / 2
  have hs : 0 < s := half_pos (lt_min hδ hr₁)
  have hsn : ∀ t, Complex.smallCircle 0 s t ∈ ball (0 : ℂ) δ \ {0} ∧
      Complex.smallCircle 0 s t ∈ ball (0 : ℂ) r₁ \ {0} := fun t => by
    have hn := Complex.norm_smallCircle_sub (0 : ℂ) hs.le t
    rw [sub_zero] at hn
    have hlt : s < min δ r₁ := half_lt_self (lt_min hδ hr₁)
    have h0 : Complex.smallCircle 0 s t ≠ 0 := norm_pos_iff.1 (hn.symm ▸ hs)
    exact ⟨⟨by simpa [hn] using hlt.trans_le (min_le_left _ _), h0⟩,
      by simpa [hn] using hlt.trans_le (min_le_right _ _), h0⟩
  have hγ : Continuous fun t => (u₀, Complex.smallCircle 0 s t) :=
    continuous_const.prodMk (Complex.continuous_smallCircle.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have e1 := Complex.logChange_zpow_mul_exp (S := ball (0 : ℂ) δ ×ˢ (ball (0 : ℂ) δ \ {0}))
    (fun p hp => hp.2.2) hl hlm hγ
    fun t => ⟨hδ2 (hu₀ρ _ (mem_ball_self hρ)).1, (hsn t).1⟩
  have e2 := Complex.logChange_zpow_mul_exp
    (S := closedBall u₀ (ρ / 2) ×ˢ (ball (0 : ℂ) r₁ \ {0})) (fun p hp => hp.2.2) hl₁
    (F := fun p => (H p).2) (fun p hp => (hlm₁ p hp).2) hγ
    fun t => ⟨mem_closedBall_self (half_pos hρ).le, (hsn t).2⟩
  have hone : Complex.logChange (fun t => Complex.smallCircle 0 s t) = 2 * π * Complex.I := by
    rw [show (fun t => Complex.smallCircle 0 s t) =
        fun t : I => (s : ℂ) * Complex.exp (2 * π * Complex.I * t) from
        funext fun t => by simp [Complex.smallCircle],
      Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hs.ne') (by fun_prop)
        fun _ => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
  simp only [hone, Complex.smallCircle_zero_eq_one, sub_self, add_zero] at e1 e2
  have hm : m = if 0 < LinearMap.det a.linear then 1 else -1 := by
    exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero (e1.symm.trans e2)
  obtain ⟨d, hd⟩ := Complex.exists_hasTurning (half_pos hδ)
    (hτc.mono (closedBall_subset_ball (half_lt_self hδ)))
    (hτi.mono (closedBall_subset_ball (half_lt_self hδ)))
  have htaff : Complex.HasTurning τ u₀
      (Real.sign (LinearMap.det a.linear) * (2 * π * Complex.I)) :=
    (Complex.hasTurning_affine a.linear (a 0) u₀ ha).congr (by
      filter_upwards [ball_mem_nhds u₀ hρ] with u hu
      rw [(hu₀ρ u hu).2, congrFun a.decomp u, Pi.add_apply, add_comm])
  have hsign : (m : ℂ) * (2 * π * Complex.I) = d := by
    rw [(hd u₀ (by simpa using (hu₀ρ _ (mem_ball_self hρ)).1)).unique htaff, hm]
    rcases lt_or_gt_of_ne ha with h | h
    · simp [not_lt.2 h.le, Real.sign_of_neg h]
    · simp [h, Real.sign_of_pos h]
  refine ⟨δ, m, l, hδ, by rw [hm]; split_ifs <;> decide, hl, hlm, hτc, hτi,
    congrArg Prod.fst hH0, hplane', ?_⟩
  rw [hsign]
  exact hd 0 (by simpa using half_pos hδ)

/-- **One index.**  The pairs round an interior point that is the only point over its image in a
compact surface in `X` determine the index there. -/
theorem index_eq (hC : IsCompact C) (hf : ContinuousOn f C) (honly : ∀ y ∈ C, f y = f x → y = x)
    (hX : MapsTo f C X) {S : Finset (Fin k → ℝ)}
    (hP : ∀ y ∈ C, y ∉ S → IsPushOffAt K.space X C B f P y) {c c' : ℝ}
    (h : HasIndexAt ω X C B f P S x c) (h' : HasIndexAt ω X C B f P S x c') : c = c' := by
  classical
  obtain ⟨g, N, r, hg, hpos, hr, hfree, hdisc, hev⟩ := h
  obtain ⟨g', N', r', hg', hpos', hr', -, hdisc', hev'⟩ := h'
  obtain ⟨δ, m, l, hδ, hm, hl, hlm, hτc, hτi, hτ0, hτp, hturn⟩ :=
    exists_transition hC hf honly hg hpos hg' hpos' hr.1 hdisc hr'.1 hdisc'
  obtain ⟨hgE, hgW, hgn, hg0, hNC, hN, hinjN, -, -⟩ := hg
  obtain ⟨hgE', hgW', hgn', hg0', hN'C, hN', hinjN', -, -⟩ := hg'
  have hcube0 : Icc (-1 : Fin 4 → ℝ) 1 ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)
  have hz0 : (0 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := mem_of_mem_nhds hcube0
  set ψ := Function.invFunOn g (Icc (-1) 1)
  set ψ' := Function.invFunOn g' (Icc (-1) 1)
  obtain ⟨O₁, hO₁, hxO₁, hON⟩ := exists_open_preimage_subset hC hf honly (inter_mem hN hN')
  -- an open set in whose part of the manifold both charts read small coordinates
  have hsmall : ∀ {g : (Fin 4 → ℝ) → E}, IsPLEmbeddingOn (Icc (-1) 1) g → g 0 = f x →
      g '' Icc (-1) 1 ∈ 𝓝[K.space] f x → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ e in 𝓝[K.space] f x,
        e ∈ g '' Icc (-1) 1 ∧
          ‖sheetCoord (Function.invFunOn g (Icc (-1) 1) e)‖ < ε := fun {g} hgE hg0 hgn {ε} hε => by
    refine (eventually_mem_set.2 hgn).and ?_
    have hc := (sheetCoord.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn
      (hgE.continuousOn_invFunOn isCompact_Icc)).norm (f x) ⟨0, hz0, hg0⟩
    refine (hc.eventually (Iio_mem_nhds ?_)).filter_mono (nhdsWithin_le_iff.2 hgn)
    rw [← hg0]
    simpa [hgE.1.leftInvOn_invFunOn hz0] using hε
  obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.1
    ((hsmall hgE hg0 hgn hδ).and (hsmall hgE' hg0' hgn' hr'.1))
  -- the outer radius in the new chart
  have hpp : Continuous planePoint :=
    sheetCoord.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.prodMk continuous_const)
  have hpp0 : planePoint 0 = 0 := map_zero sheetCoord.symm
  have hev0 : ∀ᶠ w in 𝓝 (0 : ℂ), planePoint w ∈ interior (Icc (-1 : Fin 4 → ℝ) 1) ∧
      g' (planePoint w) ∈ O ∩ O₁ ∧ ‖w‖ < r' := by
    refine ((hpp.tendsto' 0 0 hpp0).eventually
      (isOpen_interior.mem_nhds (zero_mem_interior_cube 4))).and (.and ?_ ?_)
    · exact (((hgE'.continuousOn.continuousAt hcube0).tendsto).comp (hpp.tendsto' 0 0 hpp0)
        ).eventually ((hO.inter hO₁).mem_nhds (hg0'.symm ▸ ⟨hxO, hxO₁⟩))
    · exact (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually (Iio_mem_nhds hr'.1)
  obtain ⟨R₀, hR₀, hR₀sub⟩ := Metric.eventually_nhds_iff_ball.1 hev0
  set R := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hR' : ∀ w : ℂ, ‖w‖ ≤ R → planePoint w ∈ interior (Icc (-1 : Fin 4 → ℝ) 1) ∧
      g' (planePoint w) ∈ O ∩ O₁ ∧ ‖w‖ < r' := fun w hw =>
    hR₀sub w (mem_ball_zero_iff.2 (hw.trans_lt (half_lt_self hR₀)))
  -- a circle in the old chart inside it
  set τ : ℂ → ℂ := fun u => (transition g g' (u, 0)).1
  have evu : ∀ᶠ u in 𝓝 (0 : ℂ), ‖τ u‖ < R ∧ u ∈ ball (0 : ℂ) δ ∧ ‖u‖ < r :=
    (((hτc.continuousAt (ball_mem_nhds 0 hδ)).norm).eventually
      (Iio_mem_nhds (show ‖τ 0‖ < R by simpa [τ, hτ0] using hR))).and
      (.and (ball_mem_nhds 0 hδ)
        ((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually (Iio_mem_nhds hr.1)))
  obtain ⟨σ₀, hσ₀, hσsub⟩ := Metric.eventually_nhds_iff_ball.1 evu
  obtain ⟨sr, hσt, hσ⟩ := (hturn.and (Ioo_mem_nhdsGT (lt_min hσ₀ hr.1))).exists
  set u : I → ℂ := Complex.smallCircle 0 sr
  have hun : ∀ t, ‖u t‖ = sr := fun t => by
    simpa [u] using Complex.norm_smallCircle_sub (0 : ℂ) hσ.1.le t
  have huc : Continuous u := Complex.continuous_smallCircle.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hu : ∀ t, ‖τ (u t)‖ < R ∧ u t ∈ ball (0 : ℂ) δ := fun t =>
    have h := hσsub (u t) (mem_ball_zero_iff.2 ((hun t).trans_lt (hσ.2.trans_le (min_le_left _ _))))
    ⟨h.1, h.2.1⟩
  set v : I → ℂ := fun t => τ (u t)
  have hvc : Continuous v := hτc.comp_continuous huc fun t => (hu t).2
  have hv0 : ∀ t, v t ≠ 0 := fun t h0 => by
    have h := hτi (hu t).2 (mem_ball_self hδ) (h0.trans hτ0.symm)
    simpa [h, hσ.1.ne] using hun t
  have hv01 : v 0 = v 1 := congrArg τ (Complex.smallCircle_zero_eq_one 0 sr)
  have hσturn : Complex.logChange v = m * (2 * π * Complex.I) := by
    simpa [v, u, τ, hτ0] using hσt
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hvc.norm.continuousOn
  set δ₁ := ‖v t₀‖
  have hδ₁ : 0 < δ₁ := norm_pos_iff.2 (hv0 t₀)
  have hδR : δ₁ ≤ R := (hu t₀).1.le
  set An := Complex.closedAnnulus δ₁ R
  have hvA : ∀ t, v t ∈ An := fun t => ⟨ht₀ (mem_univ t), (hu t).1.le⟩
  have hAn : IsCompact An := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun w hw => mem_closedBall_zero_iff.2 hw.2
  -- the surface over the annulus
  set A := C ∩ f ⁻¹' ((fun w => g' (planePoint w)) '' An)
  have hgp : ContinuousOn (fun w => g' (planePoint w)) An :=
    hgE'.continuousOn.comp hpp.continuousOn fun w hw => interior_subset (hR' w hw.2).1
  have hA : IsCompact A := hC.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hC.isClosed (hAn.image_of_continuousOn hgp).isClosed)
    inter_subset_left
  have hAin : ∀ y ∈ A, f y ∈ O ∧ y ∈ N ∧ y ∈ N' ∧ y ∉ B ∧ y ∉ S := fun y ⟨hyC, w, hw, e⟩ => by
    have hy : f y ∈ O ∩ O₁ := (show g' (planePoint w) = f y from e) ▸ (hR' w hw.2).2.1
    obtain ⟨hyN, hyN'⟩ := hON y hyC hy.2
    refine ⟨hy.1, hyN, hyN', (hfree y hyN).1, fun hyS => ?_⟩
    obtain rfl := (hfree y hyN).2 hyS
    have hq : planePoint w = 0 :=
      hgE'.1 (interior_subset (hR' w hw.2).1) hz0 (e.trans hg0'.symm)
    have hw0 : w = 0 :=
      congrArg Prod.fst (sheetCoord.symm.injective (hq.trans (map_zero sheetCoord.symm).symm))
    linarith [hw.1, show ‖w‖ = 0 by rw [hw0, norm_zero]]
  have hinjA : InjOn f A := hinjN.mono fun y hy => (hAin y hy).2.1
  set Z : ℂ → Fin k → ℝ := fun w => Function.invFunOn f A (g' (planePoint w))
  have hfA : MapsTo (fun w => g' (planePoint w)) An (f '' A) := fun w hw => by
    obtain ⟨y, hy, e⟩ := hdisc' w (mem_closedBall_zero_iff.2 (hR' w hw.2).2.2.le)
    exact ⟨y, ⟨hN'C hy, w, hw, e.symm⟩, e⟩
  have hZA : MapsTo Z An A := fun w hw => Function.invFunOn_mem (hfA hw)
  have hfZ : ∀ w ∈ An, f (Z w) = g' (planePoint w) := fun w hw => Function.invFunOn_eq (hfA hw)
  have hinv : ContinuousOn (Function.invFunOn f A) (f '' A) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨f '' (A ∩ t),
      ((hA.inter_right ht).image_of_continuousOn
        (hf.mono (inter_subset_left.trans inter_subset_left))).isClosed, ?_⟩
    ext e
    constructor
    · rintro ⟨he, p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp, by simpa [hinjA.leftInvOn_invFunOn hp] using he⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hpt⟩, rfl⟩, -⟩
      exact ⟨by simpa [hinjA.leftInvOn_invFunOn hp] using hpt, p, hp, rfl⟩
  have hZc : ContinuousOn Z An := hinv.comp hgp hfA
  let Q : Sym2 E → ℂ := Sym2.lift
    ⟨fun e e' => normalCoord (ψ' e) * normalCoord (ψ' e'), fun _ _ => mul_comm _ _⟩
  obtain ⟨ε, hε, hmem', hloc'⟩ := exists_joint_pushes hA inter_subset_left
    (fun y hy => (hAin y hy).2.2.2.1) (fun y hy => hP y hy.1 (hAin y hy).2.2.2.2) hO
    fun y hy => (hAin y hy).1
  obtain ⟨s, hsε, ⟨y, a, b, θ, ha, hb, hθ, hθc, hyab⟩,
      ⟨y', a', b', θ', ha', hb', hθ', hθc', hyab'⟩⟩ :=
    (Filter.Eventually.and (Ioc_mem_nhdsGT hε)
      ((hev sr ⟨hσ.1, (hσ.2.trans_le (min_le_right _ _)).le⟩).and
        (hev' R ⟨hR, by
          simpa [abs_of_pos hR] using (hR' (R : ℂ) (by simp [abs_of_pos hR])).2.2.le⟩))).exists
  have hmem : ∀ y ∈ A, ∀ e ∈ P y s, e ∈ O ∩ K.space ∧ e ∉ X := fun y hy => hmem' y hy s hsε
  have hloc : ∀ y ∈ A, ∃ N ∈ 𝓝[A] y, ∃ α β : (Fin k → ℝ) → E,
      ContinuousOn α N ∧ ContinuousOn β N ∧ ∀ z ∈ N, P z s = s(α z, β z) := fun y hy => by
    obtain ⟨M, hM, α, β, hα, hβ, hPab⟩ := hloc' y hy
    exact ⟨M, hM, fun z => α (z, s), fun z => β (z, s),
      hα.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, hsε⟩,
      hβ.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, hsε⟩,
      fun z hz => hPab z hz s hsε⟩
  have hψ'c : ContinuousOn (fun e => normalCoord (ψ' e)) (g' '' Icc (-1) 1) :=
    continuous_normalCoord.comp_continuousOn (hgE'.continuousOn_invFunOn isCompact_Icc)
  have hne : ∀ {e : E}, e ∈ O ∩ K.space → e ∉ X → normalCoord (ψ' e) ≠ 0 :=
    fun {e} he heX h0 => by
      obtain ⟨-, hei, hsm⟩ := hOsub he
      obtain ⟨y, hy, e'⟩ := hdisc' (sheetCoord (ψ' e)).1
        (mem_closedBall_zero_iff.2 ((norm_fst_le _).trans hsm.le))
      rw [← planePoint_eq, ← eq_planePoint h0, Function.invFunOn_eq hei] at e'
      exact heX (e' ▸ hX (hN'C hy))
  let G : ℂ → ℂ := fun w => Q (P (Z w) s)
  have hG : ContinuousOn G An := fun w hw => by
    obtain ⟨M, hM, α, β, hα, hβ, hPab⟩ := hloc (Z w) (hZA hw)
    obtain ⟨V, hV, hwV, hVM⟩ := mem_nhdsWithin.1
      (((hZc w hw).tendsto_nhdsWithin hZA) hM)
    have hG' : ContinuousOn (fun w => normalCoord (ψ' (α (Z w))) * normalCoord (ψ' (β (Z w))))
        (V ∩ An) := by
      refine ((hψ'c.comp (hα.comp (hZc.mono inter_subset_right) fun z hz => hVM hz)
        fun z hz => ?_).mul
          (hψ'c.comp (hβ.comp (hZc.mono inter_subset_right) fun z hz => hVM hz) fun z hz => ?_))
      all_goals
        refine (hOsub (hmem _ (hZA hz.2) _ ?_).1).2.1
        rw [hPab _ (hVM hz)]
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    refine ((hG' w ⟨hwV, hw⟩).congr (fun z hz => ?_) ?_).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hwV)) self_mem_nhdsWithin)
    · simp [G, Q, hPab _ (hVM hz)]
    · simp [G, Q, hPab _ (hVM ⟨hwV, hw⟩)]
  have hG0 : ∀ w ∈ An, G w ≠ 0 := fun w hw => by
    obtain ⟨M, hM, α, β, -, -, hPab⟩ := hloc (Z w) (hZA hw)
    have hP' := hPab _ (mem_of_mem_nhdsWithin (hZA hw) hM)
    have hα := hmem _ (hZA hw) (α (Z w)) (hP' ▸ Sym2.mem_mk_left _ _)
    have hβ := hmem _ (hZA hw) (β (Z w)) (hP' ▸ Sym2.mem_mk_right _ _)
    simpa [G, Q, hP'] using And.intro (hne hα.1 hα.2) (hne hβ.1 hβ.2)
  obtain ⟨j, L, hL, hGL⟩ := Complex.exists_zpow_mul_exp_annulus hδ₁ hδR hG hG0
  -- the circle of the new chart
  let u' : I → ℂ := Complex.smallCircle 0 R
  have hu'c : Continuous u' := Complex.continuous_smallCircle.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hu'A : ∀ t, u' t ∈ An := fun t => by
    have hn := Complex.norm_smallCircle_sub (0 : ℂ) hR.le t
    rw [sub_zero] at hn
    exact ⟨hn.symm ▸ hδR, hn.le⟩
  have hcirc : ∀ (ρ : ℝ) (t : I), planePoint (Complex.smallCircle 0 ρ t) =
      ![ρ * Real.cos (2 * π * t), ρ * Real.sin (2 * π * t), 0, 0] := fun ρ t => by
    rw [planePoint_eq]
    congr 1 <;> simp [Complex.smallCircle, Complex.exp_re, Complex.exp_im]
  have hone : Complex.logChange u' = 2 * π * Complex.I := by
    rw [show u' = fun t : I => (R : ℂ) * Complex.exp (2 * π * Complex.I * t) from
        funext fun t => by simp [u', Complex.smallCircle],
      Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hR.ne') (by fun_prop)
        fun _ => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
  have e' : Complex.logChange (fun t => G (u' t)) = j * (2 * π * Complex.I) := by
    rw [Complex.logChange_zpow_mul_exp_annulus hδ₁ hL hGL hu'c hu'A, hone,
      show u' 0 = u' 1 from Complex.smallCircle_zero_eq_one 0 R, sub_self, add_zero]
  have hc' : 4 * π * c' = j * (2 * π) := by
    have hG' : ∀ t : I, G (u' t) = normalCoord (a' t) * normalCoord (b' t) := fun t => by
      obtain ⟨hy, hfy, hat, hbt, hPy, -⟩ := hyab' t t.2
      have hyZ : y' t = Z (u' t) := hinjN' hy (hAin _ (hZA (hu'A t))).2.2.1
        (hfy.trans ((congrArg g' (hcirc R t)).symm.trans (hfZ _ (hu'A t)).symm))
      simp [G, Q, ψ', ← hyZ, hPy, hgE'.1.leftInvOn_invFunOn hat, hgE'.1.leftInvOn_invFunOn hbt]
    have h1 := logChange_im_of_arg (w := fun t => G (u' t))
      (hG.comp_continuous hu'c hu'A) (fun t => hG0 _ (hu'A t))
      (θ := fun t : I => θ' t) (hθ'.comp_continuous continuous_subtype_val fun t => t.2)
      fun t => by rw [hG' t]; exact (hyab' t t.2).2.2.2.2.2.2
    rw [e'] at h1
    simp at h1
    linarith
  -- the image of the circle of the old chart
  have hyZ : ∀ t : I, y t = Z (v t) := fun t => by
    obtain ⟨hy, hfy, -⟩ := hyab t t.2
    exact hinjN hy (hAin _ (hZA (hvA t))).2.1 (hfy.trans ((congrArg g (hcirc sr t)).symm.trans
      ((hτp _ (hu t).2).symm.trans (hfZ _ (hvA t)).symm)))
  have key : ∀ (p : ℝ → Fin 4 → ℝ), ContinuousOn p (Icc 0 1) →
      (∀ t : I, p t ∈ Icc (-1) 1 ∧ g (p t) ∈ P (Z (v t)) s ∧ normalCoord (p t) ≠ 0) →
      Continuous (fun t : I => normalCoord (ψ' (g (p t)))) ∧
      (∀ t : I, normalCoord (ψ' (g (p t))) ≠ 0) ∧
      Complex.logChange (fun t : I => normalCoord (ψ' (g (p t)))) =
        m * Complex.logChange (fun t : I => normalCoord (p t)) +
          (l (sheetCoord (ψ (g (p (1 : I))))) - l (sheetCoord (ψ (g (p (0 : I)))))) := by
    intro p hp hpt
    have hpc : Continuous fun t : I => p t :=
      hp.comp_continuous continuous_subtype_val fun t => t.2
    have hgpc : Continuous fun t : I => g (p t) :=
      hgE.continuousOn.comp_continuous hpc fun t => (hpt t).1
    have hm' : ∀ t : I, g (p t) ∈ O ∩ K.space ∧ g (p t) ∉ X := fun t =>
      hmem _ (hZA (hvA t)) _ (hpt t).2.1
    refine ⟨hψ'c.comp_continuous hgpc fun t => (hOsub (hm' t).1).2.1,
      fun t => hne (hm' t).1 (hm' t).2, ?_⟩
    have hinvp : ∀ t : I, ψ (g (p t)) = p t := fun t => hgE.1.leftInvOn_invFunOn (hpt t).1
    have hS : ∀ t : I, sheetCoord (p t) ∈ ball (0 : ℂ) δ ×ˢ (ball (0 : ℂ) δ \ {0}) := fun t => by
      have := (hOsub (hm' t).1).1.2
      rw [show Function.invFunOn g (Icc (-1) 1) (g (p t)) = p t from hinvp t] at this
      exact ⟨mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt this),
        mem_ball_zero_iff.2 ((norm_snd_le _).trans_lt this), (hpt t).2.2⟩
    have := Complex.logChange_zpow_mul_exp (fun q hq => hq.2.2) hl hlm
      (γ := fun t : I => sheetCoord (p t))
      (sheetCoord.toLinearMap.continuous_of_finiteDimensional.comp hpc) hS
    simp only [hinvp]
    simpa [transition, ψ'] using this
  have hab : ∀ t : I, (a t ∈ Icc (-1) 1 ∧ g (a t) ∈ P (Z (v t)) s ∧ normalCoord (a t) ≠ 0) ∧
      (b t ∈ Icc (-1) 1 ∧ g (b t) ∈ P (Z (v t)) s ∧ normalCoord (b t) ≠ 0) := fun t => by
    obtain ⟨-, -, h1, h2, h3, h4, -⟩ := hyab t t.2
    rw [← hyZ t, h3]
    exact ⟨⟨h1, Sym2.mem_mk_left _ _, left_ne_zero_of_mul h4⟩,
      ⟨h2, Sym2.mem_mk_right _ _, right_ne_zero_of_mul h4⟩⟩
  obtain ⟨hac, ha0, hae⟩ := key a ha fun t => (hab t).1
  obtain ⟨hbc, hb0, hbe⟩ := key b hb fun t => (hab t).2
  have hGv : ∀ t : I,
      G (v t) = normalCoord (ψ' (g (a t))) * normalCoord (ψ' (g (b t))) := fun t => by
    obtain ⟨-, -, -, -, h3, -⟩ := hyab t t.2
    simp [G, Q, ← hyZ t, h3]
  -- the pair at the two ends is the same
  have hends : l (sheetCoord (ψ (g (a (1 : I))))) + l (sheetCoord (ψ (g (b (1 : I))))) =
      l (sheetCoord (ψ (g (a (0 : I))))) + l (sheetCoord (ψ (g (b (0 : I))))) := by
    have hy01 : y (1 : I) = y (0 : I) := by rw [hyZ, hyZ, hv01]
    have h3 := (hyab (1 : I) (1 : I).2).2.2.2.2.1
    rw [hy01, (hyab (0 : I) (0 : I).2).2.2.2.2.1] at h3
    rcases Sym2.eq_iff.1 h3 with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exact add_comm _ _
  have hprod := Complex.logChange_zpow_mul_exp_annulus hδ₁ hL hGL hvc hvA
  simp only [hGv] at hprod
  rw [Complex.logChange_mul hac ha0 hbc hb0, hae, hbe, hσturn, hv01, sub_self, add_zero] at hprod
  have hna : Continuous fun t : I => normalCoord (a t) :=
    continuous_normalCoord.comp (ha.comp_continuous continuous_subtype_val fun t => t.2)
  have hnb : Continuous fun t : I => normalCoord (b t) :=
    continuous_normalCoord.comp (hb.comp_continuous continuous_subtype_val fun t => t.2)
  have hsum : Complex.logChange (fun t : I => normalCoord (a t)) +
      Complex.logChange (fun t : I => normalCoord (b t)) = j * (2 * π * Complex.I) := by
    apply mul_left_cancel₀ (Int.cast_ne_zero.2 hm : (m : ℂ) ≠ 0)
    linear_combination hprod - hends
  have h1 := logChange_im_of_arg (w := fun t : I => normalCoord (a t) * normalCoord (b t))
    (hna.mul hnb) (fun t => mul_ne_zero (hab t).1.2.2 (hab t).2.2.2)
    (θ := fun t : I => θ t) (hθ.comp_continuous continuous_subtype_val fun t => t.2)
    fun t => (hyab t t.2).2.2.2.2.2.2
  rw [Complex.logChange_mul hna (fun t => (hab t).1.2.2) hnb (fun t => (hab t).2.2.2), hsum] at h1
  simp at h1
  exact mul_left_cancel₀ (mul_ne_zero (four_ne_zero' ℝ) Real.pi_ne_zero) (by linarith)

end Geometry.SimplicialComplex.GleamIndex

namespace Geometry.SimplicialComplex

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x : E}

/-- **The index is no choice.**  For a line field of a region only the recorded number is an index
of the pairs at a singular point. -/
theorem RegionLineField.index_unique (L : RegionLineField ω X (regionAt X x))
    {y : Fin L.ambientDim → ℝ} (hy : y ∈ L.singular) {c : ℝ}
    (h : HasIndexAt ω X L.surface.space (L.surface.boundary 2).space L.map L.pair L.singular y c) :
    c = L.index y := by
  obtain ⟨hfin, T, hT, hTs, haff⟩ := L.map_isPL
  have hcont : ContinuousOn L.map L.surface.space := continuousOn_iff_continuous_domRestrict.2
    (continuous_of_forall_faces_exists_affineMap T hT hTs (fun z : L.surface.space => L.map z) haff)
  have hdisc : regionAt X x ⊆ discPoints X := connectedComponentIn_subset _ _
  have hyI := L.singular_interior (Finset.mem_coe.2 hy)
  refine GleamIndex.index_eq (isCompact_space_of_finite_faces hfin) hcont (fun z hz e => ?_)
    (fun z hz => ?_) L.isPushOffAt h (L.hasIndexAt y hy)
  · by_cases hzB : z ∈ (L.surface.boundary 2).space
    · exact absurd (hdisc (L.map_interior.mapsTo hyI)) (e ▸ (L.map_boundary hzB).2)
    · exact L.map_interior.injOn ⟨hz, hzB⟩ hyI e
  · by_cases hzB : z ∈ (L.surface.boundary 2).space
    · exact (L.map_boundary hzB).1
    · exact (hdisc (L.map_interior.mapsTo ⟨hz, hzB⟩)).1

end Geometry.SimplicialComplex

end
