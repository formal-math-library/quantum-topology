import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgePlace
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.OutwardMap

/-!
# A disc filling a rounded rectangle between two walls

The image of the rounded rectangle of an edge under the chart of the walls bounds a disc whose
interior has positive level. Outside the inner cylinders the two side arcs are straightened in
their shells, as the charts do not wind, so the loop bounds there the slice of its strip; the
outward map moves a disc of the pushed in loop to positive level.

## Main results

* `Canon.Smoothing.exists_edgeFill`
-/

noncomputable section

open Set Function Filter Metric Topology

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A disc is extended by a homotopy of its rim. -/
theorem exists_disc_extend {X : Type*} [TopologicalSpace X] {S : Set X} {G : ℂ → X}
    (hG : ContinuousOn G (closedBall 0 1)) (hGS : MapsTo G (closedBall 0 1) S) {h : ℝ × ℂ → X}
    (hh : ContinuousOn h (Icc 0 1 ×ˢ sphere 0 1)) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, h (0, z) = G z)
    (hS : ∀ u ∈ Ico (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, h (u, z) ∈ S) :
    ∃ F : ℂ → X, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, F z = h (1, z)) ∧ MapsTo F (ball 0 1) S := by
  classical
  let F : ℂ → X := fun w =>
    if ‖w‖ ≤ 1 / 2 then G (2 * w) else h (2 * ‖w‖ - 1, ‖w‖⁻¹ • w)
  have hdir : ∀ w : ℂ, w ≠ 0 → ‖w‖⁻¹ • w ∈ sphere (0 : ℂ) 1 := fun w hw =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw)
  have hin : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → 2 * w ∈ closedBall (0 : ℂ) 1 := fun w hw => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_two]; linarith
  have hagree : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → F w = h (2 * ‖w‖ - 1, ‖w‖⁻¹ • w) := fun w hw => by
    by_cases hle : ‖w‖ ≤ 1 / 2
    · have he : ‖w‖ = 1 / 2 := le_antisymm hle hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; norm_num)
      have h2 : ‖w‖⁻¹ • w = 2 * w := by
        rw [he, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num, Complex.real_smul, Complex.ofReal_ofNat]
      simp only [F, if_pos hle]
      rw [h2, show 2 * ‖w‖ - 1 = (0 : ℝ) by linarith, h0 _ (h2 ▸ hdir w hw0)]
    · simp only [F, if_neg hle]
  have hout : MapsTo (fun w : ℂ => (2 * ‖w‖ - 1, ‖w‖⁻¹ • w))
      (closedBall 0 1 ∩ {w | 1 / 2 ≤ ‖w‖}) (Icc 0 1 ×ˢ sphere 0 1) := fun w hw => by
    have h1 := mem_closedBall_zero_iff.1 hw.1
    have h2 : 1 / 2 ≤ ‖w‖ := hw.2
    exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩,
      hdir w (norm_pos_iff.1 (by linarith))⟩
  refine ⟨F, ?_, fun z hz => ?_, fun w hw => ?_⟩
  · have hsplit : closedBall (0 : ℂ) 1 =
        closedBall 0 (1 / 2) ∪ closedBall 0 1 ∩ {w | 1 / 2 ≤ ‖w‖} := by
      ext w
      simp only [mem_union, mem_inter_iff, mem_closedBall_zero_iff, mem_ofPred_eq]
      rcases le_total ‖w‖ (1 / 2) with h | h
      · exact ⟨fun _ => Or.inl h, fun _ => by linarith⟩
      · exact ⟨fun h' => Or.inr ⟨h', h⟩, fun h' => h'.elim (fun h'' => by linarith) And.left⟩
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    · exact (hG.comp (continuous_const.mul continuous_id).continuousOn fun w hw =>
        hin w (mem_closedBall_zero_iff.1 hw)).congr fun w hw =>
          if_pos (mem_closedBall_zero_iff.1 hw)
    · refine (hh.comp ?_ hout).congr fun w hw => hagree w hw.2
      exact ((continuous_const.mul continuous_norm).sub continuous_const).continuousOn.prodMk
        ((continuous_norm.continuousOn.inv₀ fun w hw => by
          have h2 : 1 / 2 ≤ ‖w‖ := hw.2
          linarith).smul continuousOn_id)
  · have h1 := mem_sphere_zero_iff_norm.1 hz
    rw [hagree z (by rw [h1]; norm_num), h1, inv_one, one_smul]
    norm_num
  · have h1 := mem_ball_zero_iff.1 hw
    by_cases hle : ‖w‖ ≤ 1 / 2
    · simp only [F, if_pos hle]
      exact hGS (hin w hle)
    · simp only [F, if_neg hle]
      exact hS _ ⟨by linarith, by linarith⟩ _ (hdir w (norm_pos_iff.1 (by linarith)))

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

/-- The image of a straight segment of the round wall is straightened in the shell. -/
theorem CellWall.exists_straightening {e : E3 → N} (W : CellWall e) (z : Circle) :
    ∃ Γ : ℝ × ℝ → E3, Continuous Γ ∧ (∀ t, Γ (0, t) = W.chart (shellPoint t (3 / 2) z)) ∧
      (∀ t, Γ (1, t) = shellPoint t (3 / 2) z) ∧
      (∀ u t, 11 / 5 ≤ |t| → Γ (u, t) = shellPoint t (3 / 2) z) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Γ (u, t) ∈ shellCylinder := by
  obtain ⟨ψ, hψc, hψ0, hψ⟩ := W.winding z
  set q : ℝ → E3 := fun t => W.chart (shellPoint t (3 / 2) z) with hq
  have hb : ∀ t, shellPoint t (3 / 2) z ∈ wallBand W.width := fun t =>
    roundWall_subset_wallBand W.width_pos (cylinderRadius_shellPoint (by norm_num) _ _)
  have hqc : Continuous q :=
    (continuousOn_iff_continuous_domRestrict.2 W.isOpenEmbedding_chart.continuous).comp_continuous
      (continuous_shellPoint.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
      hb
  have hqs : ∀ t, q t ∈ shellCylinder := fun t => W.mapsTo_chart (hb t)
  refine ⟨fun p => shellPoint ((1 - p.1) * q p.2 0 + p.1 * p.2)
      ((1 - p.1) * cylinderRadius (q p.2) + p.1 * (3 / 2))
      (z * Circle.exp ((1 - p.1) * ψ p.2)), ?_, fun t => ?_, fun t => ?_, fun u t ht => ?_,
    fun u hu t => ?_⟩
  · refine continuous_shellPoint.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
    · exact ((continuous_const.sub continuous_fst).mul
        ((PiLp.continuous_apply 2 _ 0).comp (hqc.comp continuous_snd))).add
        (continuous_fst.mul continuous_snd)
    · exact ((continuous_const.sub continuous_fst).mul
        (continuous_cylinderRadius.comp (hqc.comp continuous_snd))).add
        (continuous_fst.mul continuous_const)
    · exact continuous_const.mul (Circle.exp.continuous.comp
        ((continuous_const.sub continuous_fst).mul (hψc.comp continuous_snd)))
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [← hψ t]
    exact shellPoint_coords (pos_of_mem_shellCylinder (hqs t))
  · simp
  · have he : q t = shellPoint t (3 / 2) z :=
      W.chart_end _ (hb t) (by rw [shellPoint_apply_zero]; exact ht)
    simp only [he, shellPoint_apply_zero, cylinderRadius_shellPoint (show (0 : ℝ) ≤ 3 / 2 by
      norm_num), hψ0 t ht, mul_zero, Circle.exp_zero, mul_one]
    congr 1 <;> ring
  · obtain ⟨h1, h2⟩ := mem_shellCylinder_of_convexComb (hqs t) (by norm_num : (1 : ℝ) < 3 / 2 ∧ _)
      hu
    exact shellPoint_mem _ h1 h2

/-- The point of height `t` at distance `s` along an edge from its cell. -/
def edgeLine (j : Fin 2) (t s : ℝ) : E3 :=
  edgeTurn j !₂[t, s, 0]

/-- A side of an edge is a segment of the round wall. -/
theorem edgeLine_eq_shellPoint (j : Fin 2) {s : ℝ} (hs : |s| = 3 / 2) (t : ℝ) :
    edgeLine j t s = shellPoint t (3 / 2) (shellAngle (edgeLine j 0 s)) := by
  have h12 : edgeLine j t s 1 = edgeLine j 0 s 1 ∧ edgeLine j t s 2 = edgeLine j 0 s 2 := by
    fin_cases j <;> simp [edgeLine, edgeTurn]
  have hr : cylinderRadius (edgeLine j t s) = 3 / 2 := by
    have h := norm_sq_fin_two (Cone.planeProj (edgeLine j t s)) j
    obtain ⟨h1, h2⟩ := planeProj_edgeTurn j (!₂[t, s, 0] : E3)
    rw [edgeLine] at h ⊢
    rw [h1, h2, ← cylinderRadius_eq] at h
    simp at h
    rw [← sq_abs s, hs] at h
    nlinarith [cylinderRadius_nonneg (edgeTurn j (!₂[t, s, 0] : E3))]
  conv_lhs => rw [← shellPoint_coords (x := edgeLine j t s) (by rw [hr]; norm_num)]
  rw [hr, show shellAngle (edgeLine j t s) = shellAngle (edgeLine j 0 s) by
    rw [shellAngle, shellAngle, h12.1, h12.2]]
  congr 1
  rw [edgeLine, edgeTurn_zero_apply]
  simp

theorem edgePlace_line (k : Fin 2 → ℤ) (j : Fin 2) (t s : ℝ) :
    edgePlace k j !₂[t, s, 0] = edgeLine j t s + cellVec gridCentre k ∧
      edgePlace k j !₂[t, s + 5, 0] =
        edgeLine j t s + cellVec gridCentre (k + Pi.single j 1) := by
  refine ⟨rfl, ?_⟩
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [edgePlace, edgeLine, edgeTurn, cellVec, gridCentre_apply, Cone.join_apply,
      Equiv.swap_apply_def] <;> ring

/-- Away from the ends the rounded rectangle of the middle slice consists of two segments of the
walls. -/
theorem eq_line_of_edgeLevel_eq_zero {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b)
    (hb' : b ≤ 1 / 2) {x : E3} (hx : x ∈ edgeDomain a b) (h2 : x 2 = 0)
    (h0 : edgeLevel a b x = 0) (ht : |x 0| ≤ 3) :
    x = !₂[x 0, 3 / 2, 0] ∨ x = !₂[x 0, 7 / 2, 0] := by
  have hmid : x 1 ∉ Icc (2 : ℝ) 3 := fun h => by
    linarith [edgeLevel_eq_one ha ha' hb hb' ht h]
  rw [edgeLevel, endTerm, ramp_of_nonpos (by linarith), sub_zero] at h0
  have hsq : ∀ c : E2, c 1 = 0 → ‖Cone.planeProj x - c‖ = |x 1 - c 0| := fun c hc => by
    refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
    rw [norm_planeProj_sub, sq_abs, h2, hc]; ring
  have hA : ‖Cone.planeProj x - 0‖ = x 1 := by
    rw [hsq 0 rfl, PiLp.zero_apply, sub_zero, abs_of_pos hx.1]
  have hB : ‖Cone.planeProj x - farCentre‖ = 5 - x 1 := by
    rw [hsq farCentre (by simp [farCentre]), show farCentre 0 = (5 : ℝ) by simp [farCentre],
      abs_sub_comm, abs_of_pos (by linarith [hx.2.1])]
  have key : ∀ {η r : ℝ}, 0 < η → wallTerm η r = 1 → r = 3 / 2 := fun {η r} hη h => by
    rw [wallTerm, ramp_eq_one_iff, sub_eq_self, div_eq_zero_iff, or_iff_left hη.ne',
      sub_eq_zero] at h
    exact h
  rw [wallTermAbout, wallTermAbout, hA, hB] at h0
  rcases lt_or_gt_of_ne (show x 1 ≠ 5 / 2 from fun h => hmid (by rw [h]; norm_num)) with h | h
  · rw [wallTerm_of_le hb (by linarith), sub_zero, sub_eq_zero] at h0
    have h1 := key ha h0.symm
    left; ext i; fin_cases i <;> simp [h1, h2]
  · rw [wallTerm_of_le ha (by linarith), sub_zero, sub_eq_zero] at h0
    have h1 := key hb h0.symm
    right; ext i; fin_cases i <;> simp [h2]
    linarith

/-- The rounded rectangle of an edge, seen through the chart of the walls, bounds a disc with
positive level inside. -/
theorem exists_edgeFill {e : (Fin 2 → ℤ) → E3 → N} (W : ∀ k, CellWall (e k)) (k : Fin 2 → ℤ)
    (j : Fin 2) :
    ∃ F : ℂ → E3, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, F z = gridChart gridCentre W (edgePlace k j
        (collarPoint (W k).width (W (k + Pi.single j 1)).width (z, 0)))) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < gridLevel gridCentre W (F z)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ∀ l, 1 < cylinderRadius (F z - cellVec gridCentre l) := by
  set l' := k + Pi.single j 1
  set a := (W k).width
  set b := (W l').width
  have ha : 0 < a := (W k).width_pos
  have hb : 0 < b := (W l').width_pos
  have ha' : a ≤ 1 / 2 := by linarith [(W k).width_le]
  have hb' : b ≤ 1 / 2 := by linarith [(W l').width_le]
  have hgc := gridCentre_pairwise
  set U := {x : E3 | ∀ l, 1 < cylinderRadius (x - cellVec gridCentre l)} with hU
  -- the loop of level `r`
  set L : ℝ × ℂ → E3 := fun p =>
    gridChart gridCentre W (edgePlace k j (collarPoint a b (p.2, p.1))) with hL
  have hdom : ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, (z, r) ∈ collarDomain := by
    intro r hr z hz
    rw [collarDomain, mem_prod, mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hz]
    exact ⟨by norm_num, hr⟩
  have hLc : ContinuousOn L (Ioo (-1 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := fun p hp => by
    have hp' := hdom p.1 hp.1 p.2 hp.2
    obtain ⟨hband, -, -, -⟩ := collarPoint_spec ha ha' hb hb' hp'
    exact ((continuousAt_gridChart hgc W (edgePlace_mem_of_mem_edgeBand W k j hband).1).comp
      (f := fun p : ℝ × ℂ => edgePlace k j (collarPoint a b (p.2, p.1)))
      ((edgePlaceDiffeomorph k j).continuous.continuousAt.comp
        (((continuousOn_collarPoint ha ha' hb hb').continuousAt
          (isOpen_collarDomain.mem_nhds hp')).comp (f := fun p : ℝ × ℂ => (p.2, p.1))
          continuous_swap.continuousAt))).continuousWithinAt
  have hLU : ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1,
      L (r, z) ∈ U ∧ gridLevel gridCentre W (L (r, z)) = r ∧
        gridTerm gridCentre W (L (r, z)) + endTerm (L (r, z)) = 1 - r ∧
          0 ≤ gridTerm gridCentre W (L (r, z)) := fun r hr z hz => by
    obtain ⟨hband, hlev, -, -⟩ := collarPoint_spec ha ha' hb hb' (hdom r hr z hz)
    obtain ⟨hg, h1⟩ := edgePlace_mem_of_mem_edgeBand W k j hband
    have h := gridLevel_gridChart hgc W hg
    rw [roundLevel_edgePlace W k j hband.1.1 hband.1.2.1 hband.1.2.2.1, hlev] at h
    refine ⟨one_lt_cylinderRadius_gridChart hgc W hg h1, h, ?_, ?_⟩
    · rw [gridLevel] at h; linarith
    · rw [hL, gridTerm_gridChart hgc W hg]; exact roundTerm_nonneg hgc W _
  have hzero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  -- the rounded rectangle before the chart, and the slice of the strip inside it
  set x : ℂ → E3 := fun z => collarPoint a b (z, 0)
  have hxc : ContinuousOn x (sphere 0 1) := (continuousOn_collarPoint ha ha' hb hb').comp
    (continuous_id.prodMk continuous_const).continuousOn fun z hz => hdom 0 hzero z hz
  have hxb : ∀ z ∈ sphere (0 : ℂ) 1, x z ∈ edgeBand a b ∧ x z 2 = 0 ∧
      edgeLevel a b (x z) = 0 := fun z hz => by
    obtain ⟨hband, hlev, h4, -⟩ := collarPoint_spec ha ha' hb hb' (hdom 0 hzero z hz)
    refine ⟨hband, ?_, hlev⟩
    rw [mem_sphere_zero_iff_norm.1 hz] at h4
    show collarPoint a b (z, 0) 2 = 0
    linarith
  let cone : ℝ × ℂ → E3 := fun p => edgePlace k j (edgeMiddle 0 + p.1 • edgeRadial (x p.2))
  have hconeU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, cone (u, z) ∈ U :=
    fun u hu z hz l => by
      obtain ⟨hband, h2, -⟩ := hxb z hz
      have h := segment_subset_edgeDomain ha ha' hb hb' hband.1 hu
      rw [h2] at h
      exact one_lt_cylinderRadius_edgePlace W k j h l
  have hconec : ContinuousOn cone (Icc 0 1 ×ˢ sphere 0 1) := by
    have hrad : Continuous edgeRadial :=
      continuous_id.sub ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop))
    exact (edgePlaceDiffeomorph k j).continuous.comp_continuousOn
      (continuousOn_const.add (continuousOn_fst.smul
        (hrad.comp_continuousOn (hxc.comp continuousOn_snd fun p hp => hp.2))))
  obtain ⟨G₁, hG₁, hG₁s, hG₁U⟩ := exists_disc_extend (S := U) (G := fun _ => cone (0, 1))
    continuousOn_const (fun w _ => hconeU 0 (by norm_num) 1 (by simp)) hconec
    (fun z _ => by simp [cone]) fun u hu z hz => hconeU u (Ico_subset_Icc_self hu) z hz
  have hG₁S : MapsTo G₁ (closedBall 0 1) U := fun w hw => by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hw) with h | h
    · exact hG₁U (mem_ball_zero_iff.2 h)
    · rw [hG₁s w (mem_sphere_zero_iff_norm.2 h)]
      exact hconeU 1 (by norm_num) w (mem_sphere_zero_iff_norm.2 h)
  -- straightening of the two side arcs
  obtain ⟨Γ, hΓc, hΓ0, hΓ1, hΓe, hΓs⟩ :=
    (W k).exists_straightening (shellAngle (edgeLine j 0 (3 / 2)))
  obtain ⟨Γ', hΓc', hΓ0', hΓ1', hΓe', hΓs'⟩ :=
    (W l').exists_straightening (shellAngle (edgeLine j 0 (-(3 / 2))))
  let cut : ℝ → ℝ := fun s => max 0 (min 1 (3 - s))
  let H : ℝ × ℂ → E3 := fun p => edgePlace k j (x p.2) +
    cut (x p.2 1) • (Γ (1 - p.1, x p.2 0) -
      shellPoint (x p.2 0) (3 / 2) (shellAngle (edgeLine j 0 (3 / 2)))) +
    (1 - cut (x p.2 1)) • (Γ' (1 - p.1, x p.2 0) -
      shellPoint (x p.2 0) (3 / 2) (shellAngle (edgeLine j 0 (-(3 / 2)))))
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ sphere 0 1) := by
    have hx' : ContinuousOn (fun p : ℝ × ℂ => x p.2) (Icc 0 1 ×ˢ sphere 0 1) :=
      hxc.comp continuousOn_snd fun p hp => hp.2
    have hx0 := (PiLp.continuous_apply 2 _ (0 : Fin 3)).comp_continuousOn hx'
    have hcut := (show Continuous cut from continuous_const.max
      (continuous_const.min (continuous_const.sub continuous_id))).comp_continuousOn
        ((PiLp.continuous_apply 2 _ (1 : Fin 3)).comp_continuousOn hx')
    have harg := ((continuousOn_const (c := (1 : ℝ))).sub
      (continuousOn_fst (α := ℝ) (β := ℂ))).prodMk hx0
    have hline : ∀ z : Circle, ContinuousOn (fun p : ℝ × ℂ => shellPoint (x p.2 0) (3 / 2) z)
        (Icc 0 1 ×ˢ sphere 0 1) := fun z => continuous_shellPoint.comp_continuousOn
      (hx0.prodMk (continuousOn_const.prodMk continuousOn_const))
    exact (((edgePlaceDiffeomorph k j).continuous.comp_continuousOn hx').add
      (hcut.smul ((hΓc.comp_continuousOn harg).sub (hline _)))).add
      ((continuousOn_const.sub hcut).smul ((hΓc'.comp_continuousOn harg).sub (hline _)))
  have hcase : ∀ z ∈ sphere (0 : ℂ) 1,
      (11 / 5 ≤ |x z 0| ∧ ∀ u, H (u, z) = edgePlace k j (x z)) ∨
      (edgePlace k j (x z) =
          shellPoint (x z 0) (3 / 2) (shellAngle (edgeLine j 0 (3 / 2))) + cellVec gridCentre k ∧
        ∀ u, H (u, z) = Γ (1 - u, x z 0) + cellVec gridCentre k) ∨
      (edgePlace k j (x z) =
          shellPoint (x z 0) (3 / 2) (shellAngle (edgeLine j 0 (-(3 / 2)))) +
            cellVec gridCentre l' ∧
        ∀ u, H (u, z) = Γ' (1 - u, x z 0) + cellVec gridCentre l') := fun z hz => by
    rcases le_or_gt (11 / 5) |x z 0| with ht | ht
    · refine .inl ⟨ht, fun u => ?_⟩
      simp only [H, hΓe _ _ ht, hΓe' _ _ ht, sub_self, smul_zero, add_zero]
    obtain ⟨hband, h2, h0⟩ := hxb z hz
    obtain ⟨p1, p2⟩ := edgePlace_line k j (x z 0) (3 / 2)
    obtain ⟨q1, q2⟩ := edgePlace_line k j (x z 0) (-(3 / 2))
    rcases eq_line_of_edgeLevel_eq_zero ha ha' hb hb' hband.1 h2 h0 (by linarith) with h | h
    · have hline : edgePlace k j (x z) =
          shellPoint (x z 0) (3 / 2) (shellAngle (edgeLine j 0 (3 / 2))) +
            cellVec gridCentre k := by
        rw [h, p1, edgeLine_eq_shellPoint j (by norm_num) (x z 0)]
        simp
      refine .inr (.inl ⟨hline, fun u => ?_⟩)
      have h1 : x z 1 = 3 / 2 := by rw [h]; simp
      simp only [H, hline, h1, cut, show min (1 : ℝ) (3 - 3 / 2) = 1 by norm_num,
        max_eq_right zero_le_one, sub_self, zero_smul, one_smul, add_zero]
      abel
    · have hline : edgePlace k j (x z) =
          shellPoint (x z 0) (3 / 2) (shellAngle (edgeLine j 0 (-(3 / 2)))) +
            cellVec gridCentre l' := by
        rw [show (7 : ℝ) / 2 = -(3 / 2) + 5 by norm_num] at h
        rw [h, q2, edgeLine_eq_shellPoint j (by norm_num) (x z 0)]
        simp [l']
      refine .inr (.inr ⟨hline, fun u => ?_⟩)
      have h1 : x z 1 = 7 / 2 := by rw [h]; simp
      simp only [H, hline, h1, cut, show min (1 : ℝ) (3 - 7 / 2) = -(1 / 2) by norm_num,
        max_eq_left (show -(1 / 2 : ℝ) ≤ 0 by norm_num), sub_zero, zero_smul, one_smul, add_zero]
      abel
  have hH0 : ∀ z ∈ sphere (0 : ℂ) 1, H (0, z) = G₁ z := fun z hz => by
    have hc1 : cone (1, z) = edgePlace k j (x z) := by
      obtain ⟨-, h2, -⟩ := hxb z hz
      simp [cone, edgeRadial, h2]
    rw [hG₁s z hz, hc1]
    rcases hcase z hz with ⟨-, h⟩ | ⟨hl, h⟩ | ⟨hl, h⟩ <;> rw [h 0]
    · rw [sub_zero, hΓ1, hl]
    · rw [sub_zero, hΓ1', hl]
  have hHU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, H (u, z) ∈ U := by
    intro u hu z hz l
    have key : ∀ (i : Fin 2 → ℤ) (y : E3), y ∈ shellCylinder →
        1 < cylinderRadius (y + cellVec gridCentre i - cellVec gridCentre l) := fun i y hy => by
      rcases eq_or_ne i l with rfl | hne
      · rw [add_sub_cancel_right]; exact hy.1
      · by_contra hle
        exact hne (eq_of_near hgc (x := y + cellVec gridCentre i)
          (by rw [add_sub_cancel_right]; linarith [hy.2]) (by linarith [not_lt.1 hle]))
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rcases hcase z hz with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h u]
    · exact (edgePlace_mem_of_mem_edgeBand W k j (hxb z hz).1).2 l
    · exact key k _ (hΓs _ hu' _)
    · exact key l' _ (hΓs' _ hu' _)
  have hH1 : ∀ z ∈ sphere (0 : ℂ) 1, H (1, z) = L (0, z) := fun z hz => by
    have hband : ∀ (i : Fin 2 → ℤ) (c : Circle), edgePlace k j (x z) =
        shellPoint (x z 0) (3 / 2) c + cellVec gridCentre i →
        L (0, z) = (W i).chart (shellPoint (x z 0) (3 / 2) c) + cellVec gridCentre i :=
      fun i c hl => by
        show gridChart gridCentre W (edgePlace k j (x z)) = _
        rw [gridChart_band hgc W (i := i) (by
          rw [hl, add_sub_cancel_right]
          exact roundWall_subset_wallBand (W i).width_pos
            (cylinderRadius_shellPoint (by norm_num) _ _)), hl, add_sub_cancel_right]
    rcases hcase z hz with ⟨ht, h⟩ | ⟨hl, h⟩ | ⟨hl, h⟩ <;> rw [h 1]
    · exact (gridChart_end hgc W (by rwa [edgePlace_apply_zero])).symm
    · rw [sub_self, hΓ0, hband k _ hl]
    · rw [sub_self, hΓ0', hband l' _ hl]
  obtain ⟨G₂, hG₂, hG₂s, hG₂U⟩ := exists_disc_extend hG₁ hG₁S hHc hH0
    fun u hu z hz => hHU u (Ico_subset_Icc_self hu) z hz
  have hG₂S : MapsTo G₂ (closedBall 0 1) U := fun w hw => by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hw) with h | h
    · exact hG₂U (mem_ball_zero_iff.2 h)
    · rw [hG₂s w (mem_sphere_zero_iff_norm.2 h)]
      exact hHU 1 (by norm_num) w (mem_sphere_zero_iff_norm.2 h)
  -- the collar up to the level `r₀`, the outward map, and the collar back
  obtain ⟨c₁, hc₁, hc₁', P, hPc, hPpos, hPfix⟩ := exists_outwardMap hgc W
  set r₀ := 1 - c₁
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, u * r₀ ∈ Ioo (-1 : ℝ) 1 ∧ 0 ≤ u * r₀ := fun u hu => by
    have h0 : 0 ≤ u * r₀ := mul_nonneg hu.1 (by linarith)
    have h1 : u * r₀ ≤ r₀ := mul_le_of_le_one_left (by linarith) hu.2
    exact ⟨⟨by linarith, by linarith⟩, h0⟩
  have hup : ContinuousOn (fun p : ℝ × ℂ => L (p.1 * r₀, p.2)) (Icc 0 1 ×ˢ sphere 0 1) :=
    hLc.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd).continuousOn
      fun p hp => ⟨(hr p.1 hp.1).1, hp.2⟩
  obtain ⟨G₃, hG₃, hG₃s, hG₃U⟩ := exists_disc_extend hG₂ hG₂S hup
    (fun z hz => by
      show L (0 * r₀, z) = G₂ z
      rw [zero_mul, hG₂s z hz, hH1 z hz])
    fun u hu z hz => (hLU _ (hr u (Ico_subset_Icc_self hu)).1 z hz).1
  have hG₃S : MapsTo G₃ (closedBall 0 1) U := fun w hw => by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hw) with h | h
    · exact hG₃U (mem_ball_zero_iff.2 h)
    · rw [hG₃s w (mem_sphere_zero_iff_norm.2 h)]
      exact (hLU _ (hr 1 (by norm_num)).1 w (mem_sphere_zero_iff_norm.2 h)).1
  obtain ⟨F, hF, hFs, hFS⟩ := exists_disc_extend (S := {y | 0 < gridLevel gridCentre W y})
    (G := P ∘ G₃) (hPc.comp hG₃ hG₃S) (fun w hw => hPpos _ (hG₃S hw))
    (h := fun p : ℝ × ℂ => L ((1 - p.1) * r₀, p.2))
    (hLc.comp (((continuous_const.sub continuous_fst).mul continuous_const).prodMk
      continuous_snd).continuousOn fun p hp =>
        ⟨(hr (1 - p.1) ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩).1, hp.2⟩)
    (fun z hz => by
      obtain ⟨-, -, hsum, hnn⟩ := hLU _ (hr 1 (by norm_num)).1 z hz
      have he : 0 ≤ endTerm (L (1 * r₀, z)) := ramp_nonneg _
      show L ((1 - 0) * r₀, z) = P (G₃ z)
      rw [hG₃s z hz, hPfix _ (by linarith) (by linarith), sub_zero])
    fun u hu z hz => by
      have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      show 0 < gridLevel gridCentre W (L ((1 - u) * r₀, z))
      rw [(hLU _ (hr _ hu').1 z hz).2.1]
      exact mul_pos (by linarith [hu.2]) (by linarith)
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, F z = L (0, z) := fun z hz => by
    rw [hFs z hz, sub_self, zero_mul]
  refine ⟨F, hF, hrim, hFS, fun z hz l => ?_⟩
  have hpos : 0 ≤ gridLevel gridCentre W (F z) := by
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h | h
    · exact (hFS (mem_ball_zero_iff.2 h)).le
    · have hz' := mem_sphere_zero_iff_norm.2 h
      rw [hrim z hz', (hLU 0 hzero z hz').2.1]
  by_contra hle
  rw [gridLevel, gridTerm_of_near hgc W (i := l) (by linarith [not_lt.1 hle]),
    (W l).term_inner _ (by linarith [not_lt.1 hle, (W l).margin_pos])] at hpos
  linarith [show 0 ≤ endTerm (F z) from ramp_nonneg _]

end Canon.Smoothing

end
