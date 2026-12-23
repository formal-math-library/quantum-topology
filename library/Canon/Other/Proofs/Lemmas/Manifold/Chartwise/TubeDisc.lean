import Canon.Other.Proofs.Lemmas.Knot.Satellite.DiscCrossing
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.DiscChart
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.TubeEssential

/-!
# Spheres below height one bound balls

The disc of a tube whose rim turns round the axis is thickened in a chart to a tube disc: each of
its levels separates the ends of the tube, as a path in the thin cylinder from one end to the
other meets a disc with such a rim. So spheres below height one bound balls there.

## Main results

* `Canon.GraphThickening.exists_tubeDisc`
* `Canon.GraphThickening.spheresBoundBalls`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.GraphThickening

variable {N : Type*} [TopologicalSpace N]

/-- The coordinates of the plane. -/
private abbrev planeCoords : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- If the direction round the axis is essential along the rim of a level disc of a function and
has no zero below the level `ε`, it is essential along the rim at that level. -/
private theorem not_nullhomotopic_innerRim {O : Set N} {G H : N → ℝ}
    (hH : ContinuousOn H O)
    {φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N} (hφ : Continuous φ)
    (hrange : range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y})
    (hrim : ∀ p, H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    {ε : ℝ} (hε : 0 < ε) {j : ℂ → N} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hjr : range j = {y | y ∈ O ∧ G y = 0 ∧ 0 < H y}) (hjε : ∀ z, H (j z) = ε ↔ ‖z‖ = 1)
    (hjin : ∀ z, ε < H (j z) ↔ ‖z‖ < 1)
    (hej : ∀ z, ‖z‖ ≤ 1 → (z, 0) ∈ e.source ∧ e (z, 0) = j z) {ang : N → Circle} {V : Set N}
    (hang : ∀ y ∈ V, ContinuousAt ang y)
    (hrimV : ∀ p, H (φ p) = 0 → φ p ∈ V) (hjV : ∀ z, 1 ≤ ‖z‖ → j z ∈ V)
    {R R' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)}
    (hR : ∀ z, R z = ang (φ ⟨z, sphere_subset_closedBall z.2⟩))
    (hR' : ∀ z, R' z = ang (j (planeCoords.symm z.1))) (hess : ¬ R.Nullhomotopic) :
    ¬ R'.Nullhomotopic := by
  classical
  intro hnull
  obtain ⟨Fd, hFd⟩ := exists_disc_of_homotopic_refl
    (homotopic_refl_of_rim_nullhomotopic hnull (γ := rimLoop.map R'.continuous) fun _ => rfl)
  have hFd' : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Fd ⟨z, sphere_subset_closedBall z.2⟩ = R' z := fun z => by
    obtain ⟨θ, rfl⟩ := exists_rimLoop_eq z
    exact hFd θ
  have hHφ : Continuous fun p => H (φ p) :=
    hH.comp_continuous hφ fun p => (hrange.subset (mem_range_self p)).1
  have hup : ∀ p, ε ≤ H (φ p) → ∃ z, ‖z‖ ≤ 1 ∧ j z = φ p := fun p hp => by
    obtain ⟨h1, h2, -⟩ := hrange.subset (mem_range_self p)
    obtain ⟨z, hz⟩ := hjr.superset ⟨h1, h2, hε.trans_le hp⟩
    rcases hp.eq_or_lt with h | h
    · exact ⟨z, ((hjε z).1 (hz ▸ h.symm)).le, hz⟩
    · exact ⟨z, ((hjin z).1 (hz ▸ h)).le, hz⟩
  have hdown : ∀ p, H (φ p) ≤ ε → φ p ∈ V := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hrange.subset (mem_range_self p)
    rcases h3.eq_or_lt with h | h
    · exact hrimV p h.symm
    · obtain ⟨z, hz⟩ := hjr.superset ⟨h1, h2, h⟩
      exact hz ▸ hjV z (not_lt.1 fun h' => (((hjin z).2 h').trans_le (hz ▸ hp)).false)
  have hinv : ∀ z, ‖z‖ ≤ 1 → j z ∈ e.target ∧ e.symm (j z) = (z, 0) := fun z hz => by
    rw [← (hej z hz).2]
    exact ⟨e.map_source (hej z hz).1, e.left_inv (hej z hz).1⟩
  let g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle := fun p =>
    if h : planeCoords (e.symm (φ p)).1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then
      Fd ⟨_, h⟩ else 1
  have hin : ∀ p, ε ≤ H (φ p) → φ p ∈ e.target ∧
      planeCoords (e.symm (φ p)).1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p hp => by
    obtain ⟨z, hz, hzp⟩ := hup p hp
    rw [← hzp, (hinv z hz).2]
    exact ⟨(hinv z hz).1, by simpa using hz⟩
  have hgc : ContinuousOn g {p | ε ≤ H (φ p)} := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (Fd.continuous.comp (Continuous.subtype_mk (planeCoords.continuous.comp
      (continuous_fst.comp (e.continuousOn_symm.comp_continuous
        (hφ.comp continuous_subtype_val) fun p => (hin p.1 p.2).1)))
      fun p => (hin p.1 p.2).2)).congr fun p => ?_
    rw [Set.domRestrict_apply]
    simp only [g, dif_pos (hin p.1 p.2).2]
    rfl
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle := fun p =>
    if ε ≤ H (φ p) then g p else ang (φ p)
  have hfc : Continuous f := by
    refine continuous_if (fun p hp => ?_) ?_ ?_
    · have h0 : ε = H (φ p) := frontier_le_subset_eq continuous_const hHφ hp
      obtain ⟨z, hz, hzp⟩ := hup p h0.le
      have hz1 : ‖z‖ = 1 := (hjε z).1 (by rw [hzp]; exact h0.symm)
      have hzs : planeCoords z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simpa using hz1
      have he1 : planeCoords (e.symm (φ p)).1 = planeCoords z := by rw [← hzp, (hinv z hz).2]
      simp only [g, dif_pos (hin p h0.le).2, he1]
      rw [show (⟨planeCoords z, _⟩ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        ⟨(⟨_, hzs⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), sphere_subset_closedBall hzs⟩
        from rfl, hFd', hR', LinearIsometryEquiv.symm_apply_apply, hzp]
    · rw [(isClosed_le continuous_const hHφ).closure_eq]
      exact hgc
    · refine fun p hp => ContinuousAt.continuousWithinAt ?_
      have hp' : H (φ p) ≤ ε :=
        closure_minimal (fun q hq => le_of_lt (not_le.1 hq)) (isClosed_le hHφ continuous_const) hp
      exact (hang _ (hdown p hp')).comp hφ.continuousAt
  refine hess (nullhomotopic_of_disc ⟨f, hfc⟩ fun z => ?_)
  have h0 : H (φ ⟨z, sphere_subset_closedBall z.2⟩) = 0 :=
    (hrim _).2 (mem_sphere_zero_iff_norm.1 z.2)
  change R z = f _
  simp only [f, h0, if_neg (not_le.2 hε), hR]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Coordinates of the cylinder: the radius two to just beyond one, and a scaling of the line. -/
private theorem exists_cylinderScale {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) :
    ∃ Ψ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), Ψ.source = ball 0 2 ×ˢ Ioo (-1) 1 ∧
      ContDiffOn ℝ ∞ Ψ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
      ∀ p ∈ Ψ.source, ∃ k : ℝ, 0 ≤ k ∧ Ψ p = ((k : ℂ) * p.1, a * p.2) ∧ k * ‖p.1‖ < 1 + a ∧
        (1 ≤ ‖p.1‖ → 1 ≤ k * ‖p.1‖) := by
  set b : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 (1 + a)
  let s : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
    (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')).prodCongr
      (Homeomorph.smulOfNeZero a ha.ne')
  let Ψ₀ := s.toOpenPartialHomeomorph.trans (b.prod (OpenPartialHomeomorph.refl ℝ))
  have hs0 : Ψ₀.source = univ := by
    simp [Ψ₀, b, OpenPartialHomeomorph.univBall_source]
  refine ⟨Ψ₀.restrOpen (ball 0 2 ×ˢ Ioo (-1) 1) (isOpen_ball.prod isOpen_Ioo), by simp [hs0],
    ?_, ?_, fun p hp => ?_⟩
  · have hb : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
    change ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => (b (a⁻¹ • q.1), a • q.2)) _
    exact ((hb.comp (contDiff_fst.const_smul a⁻¹)).prodMk (contDiff_snd.const_smul a)).contDiffOn
  · have hb : ContDiffOn ℝ ∞ b.symm (ball 0 (1 + a)) :=
      OpenPartialHomeomorph.contDiffOn_univBall_symm
    change ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => ((a⁻¹)⁻¹ • b.symm q.1, a⁻¹ • q.2)) _
    refine ((hb.comp contDiff_fst.contDiffOn fun q hq => ?_).const_smul _).prodMk
      (contDiff_snd.const_smul _).contDiffOn
    have := hq.1.1.1
    rwa [OpenPartialHomeomorph.univBall_target _ (by linarith)] at this
  · set x := a⁻¹ * ‖p.1‖
    have hx : 0 ≤ x := mul_nonneg (inv_nonneg.2 ha.le) (norm_nonneg _)
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
    have hsq := Real.sq_sqrt hpos.le
    have hsq0 := Real.sqrt_pos.2 hpos
    refine ⟨(1 + a) * ((√(1 + x ^ 2))⁻¹ * a⁻¹), by positivity, Prod.ext ?_ rfl, ?_, fun h1 => ?_⟩
    · change b (a⁻¹ • p.1) = _
      simp only [b, OpenPartialHomeomorph.univBall, dif_pos (show (0 : ℝ) < 1 + a by linarith)]
      simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.trans',
        OpenPartialHomeomorph.univUnitBall, abs_of_pos ha, Complex.real_smul, x]
      ring
    · rw [mul_assoc, mul_assoc]
      refine mul_lt_of_lt_one_right (by linarith) ?_
      rw [inv_mul_lt_iff₀ hsq0, mul_one]
      exact Real.lt_sqrt_of_sq_lt (by linarith)
    · have hx1 : a⁻¹ ≤ x := le_mul_of_one_le_right (inv_nonneg.2 ha.le) h1
      rw [mul_assoc, mul_assoc, ← div_eq_inv_mul, mul_div_assoc', le_div_iff₀ hsq0, one_mul,
        Real.sqrt_le_left (by positivity)]
      have hax : 1 ≤ a * x := by
        rwa [← inv_le_iff_one_le_mul₀' ha]
      nlinarith [mul_le_mul_of_nonneg_left hax hx]

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- Every tube has tube discs at every height below one. -/
theorem exists_tubeDisc (T : GraphThickening N) (i : Fin T.edgeCount) {c : ℝ} (hc : c < 1) :
    ∃ ι δ, T.IsTubeDisc i c ι δ := by
  suffices h : ∀ c, 1 / 2 ≤ c → c < 1 → ∃ ι δ, T.IsTubeDisc i c ι δ by
    obtain ⟨ι, δ, hι⟩ := h (max c (1 / 2)) (le_max_right _ _) (max_lt hc (by norm_num))
    exact ⟨ι, δ, hι.smooth, hι.smooth_symm, hι.source_eq, hι.target_subset,
      fun p hp h1 => (le_max_left _ _).trans_lt (hι.lt_height p hp h1), hι.pos, hι.lt_half,
      fun a ha W hW hWs => hι.separates a ha W hW fun y hy =>
        ⟨(hWs hy).1, (show T.height y < c from (hWs hy).2).trans_le (le_max_left _ _)⟩⟩
  intro c hc0 hc1
  obtain ⟨O, G, H, φ, R, hO, hOT, hG, hH, hφ, hφi, hφr, hrim, hdG, hind, hdH, hR, hess⟩ :=
    T.exists_tubeLevelDisc i (by linarith : (0 : ℝ) ≤ c) hc1
  set coords := T.tubeCoords i
  have hsrc : coords.source = (T.tube i).target := T.tubeCoords_source i
  set V : Set N := (T.tube i).target ∩ T.height ⁻¹' Ioi c
  have hVo : IsOpen V := (T.tube i).open_target.inter (isOpen_Ioi.preimage T.height.continuous)
  let ang : N → Circle := fun y => circleDir (coords y).1
  have hang : ∀ y ∈ V, ContinuousAt ang y := fun y hy => by
    refine ContinuousAt.comp (g := circleDir) (continuousAt_circleDir fun h0 => ?_)
      (continuousAt_fst.comp (coords.continuousAt (hsrc.symm ▸ hy.1)))
    have h1 := T.norm_tubeCoords hy.1
    rw [h0, norm_zero] at h1
    linarith [show c < T.height y from hy.2]
  have hrimV : ∀ y ∈ range φ, H y = 0 → y ∈ V := by
    rintro _ ⟨p, rfl⟩ hp
    exact ⟨hOT (hφr.subset (mem_range_self p)).1,
      (hR ⟨p, mem_sphere_zero_iff_norm.2 ((hrim p).1 hp)⟩).1⟩
  obtain ⟨ε₀, hε₀, hdisc⟩ :=
    Chartwise.exists_discChart hO hG hH hφ hφi hφr hrim hdG hind hdH hVo hrimV
  obtain ⟨j, e, hj, hjr, hjε, hjin, hjV, -, hej, heO, -, hes, hes'⟩ :=
    hdisc (ε₀ / 2) (by linarith) (by linarith)
  have hrimc : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      j (planeCoords.symm z.1) :=
    hj.continuous.comp (planeCoords.symm.continuous.comp continuous_subtype_val)
  have hz1 : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖planeCoords.symm z.1‖ = 1 :=
    fun z => by rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 z.2]
  let R' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun z => ang (j (planeCoords.symm z.1)), continuous_iff_continuousAt.2 fun z =>
      (hang _ (hjV _ (hz1 z).ge)).comp (f := fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        j (planeCoords.symm z.1)) hrimc.continuousAt⟩
  have hess' : ¬ R'.Nullhomotopic := not_nullhomotopic_innerRim hH.continuousOn hφ hφr hrim
    (by linarith : (0 : ℝ) < ε₀ / 2) hjr hjε hjin hej hang
    (fun p hp => hrimV _ (mem_range_self p) hp) hjV (fun z => (hR z).2) (fun _ => rfl) hess
  -- a box round the disc, high round the rim
  set U : Set (ℂ × ℝ) := e.source ∩ e ⁻¹' V
  have hUo : IsOpen U := e.isOpen_inter_preimage hVo
  obtain ⟨η₁, hη₁, hη₁s⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open e.open_source
      fun p hp => by
        rw [show p = (p.1, 0) from Prod.ext rfl hp.2]
        exact (hej _ (mem_closedBall_zero_iff.1 hp.1)).1
  obtain ⟨η₂, hη₂, hη₂U⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℝ)))).exists_cthickening_subset_open hUo fun p hp => by
      have h := mem_sphere_zero_iff_norm.1 hp.1
      rw [show p = (p.1, 0) from Prod.ext rfl hp.2]
      exact ⟨(hej _ h.le).1, by rw [mem_preimage, (hej _ h.le).2]; exact hjV _ h.ge⟩
  obtain ⟨a, ha, ha1, ha2, ha3⟩ : ∃ a > 0, a ≤ 1 / 2 ∧ a ≤ η₁ ∧ a ≤ η₂ :=
    ⟨min (1 / 2) (min η₁ η₂), lt_min (by norm_num) (lt_min hη₁ hη₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set B : Set (ℂ × ℝ) := closedBall 0 (1 + a) ×ˢ Icc (-a) a
  have hnear : ∀ p ∈ B, ∀ q : ℂ, ‖p.1 - q‖ ≤ a → dist p (q, 0) ≤ a := fun p hp q hq => by
    rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, sub_zero]
    exact max_le hq (abs_le.2 hp.2)
  have hshrink : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ 1 + a →
      ‖z / ‖z‖‖ = 1 ∧ ‖z - z / ‖z‖‖ ≤ a := fun z h1 h2 => by
    have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖z‖ ≠ 0)
    refine ⟨by simp [norm_ne_zero_iff.1 (by linarith : ‖z‖ ≠ 0)], ?_⟩
    rw [show z - z / ‖z‖ = z * (1 - (‖z‖ : ℂ)⁻¹) by ring, norm_mul,
      show (1 : ℂ) - (‖z‖ : ℂ)⁻¹ = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h1)), mul_sub, mul_one,
      mul_inv_cancel₀ (by linarith)]
    linarith
  have hBs : B ⊆ e.source := fun p hp => hη₁s <| by
    have hp1 := mem_closedBall_zero_iff.1 hp.1
    rcases le_total ‖p.1‖ 1 with h | h
    · exact mem_cthickening_of_dist_le p (p.1, 0) η₁ _ ⟨mem_closedBall_zero_iff.2 h, rfl⟩
        ((hnear p hp _ (by simpa using ha.le)).trans ha2)
    · obtain ⟨h1, h2⟩ := hshrink _ h hp1
      exact mem_cthickening_of_dist_le p (p.1 / ‖p.1‖, 0) η₁ _
        ⟨mem_closedBall_zero_iff.2 h1.le, rfl⟩ ((hnear p hp _ h2).trans ha2)
  have hBV : ∀ p ∈ B, 1 ≤ ‖p.1‖ → e p ∈ V := fun p hp h => by
    obtain ⟨h1, h2⟩ := hshrink _ h (mem_closedBall_zero_iff.1 hp.1)
    exact (hη₂U (mem_cthickening_of_dist_le p (p.1 / ‖p.1‖, 0) η₂ _
      ⟨mem_sphere_zero_iff_norm.2 h1, rfl⟩ ((hnear p hp _ h2).trans ha3))).2
  -- the progress on the box
  have hBT : ∀ p ∈ B, e p ∈ (T.tube i).target := fun p hp => hOT (heO (e.map_source (hBs hp)))
  have hBk : IsCompact B := (isCompact_closedBall _ _).prod isCompact_Icc
  have hprog : ContinuousOn (fun p => T.progress i (e p)) B :=
    (T.continuousOn_progress i).comp (e.continuousOn.mono hBs)
      fun p hp => Or.inl (T.target_subset_star i (hBT p hp)).1
  have hBne : B.Nonempty :=
    ⟨(0, 0), mem_closedBall_self (by linarith), by linarith, ha.le⟩
  obtain ⟨p₁, hp₁, hmin⟩ := hBk.exists_isMinOn hBne hprog
  obtain ⟨p₂, hp₂, hmax⟩ := hBk.exists_isMaxOn hBne hprog
  set m := min (T.progress i (e p₁)) (1 - T.progress i (e p₂))
  have hm : 0 < m :=
    lt_min (T.progress_mem_Ioo (hBT p₁ hp₁)).1 (by linarith [(T.progress_mem_Ioo (hBT p₂ hp₂)).2])
  have hmB : ∀ p ∈ B, T.progress i (e p) ∈ Ioo (m / 2) (1 - m / 2) := fun p hp => by
    have h1 : T.progress i (e p₁) ≤ T.progress i (e p) := hmin hp
    have h2 : T.progress i (e p) ≤ T.progress i (e p₂) := hmax hp
    constructor <;> linarith [min_le_left (T.progress i (e p₁)) (1 - T.progress i (e p₂)),
      min_le_right (T.progress i (e p₁)) (1 - T.progress i (e p₂))]
  -- the tube disc
  obtain ⟨Ψ, hΨs, hΨ, hΨ', hΨp⟩ := exists_cylinderScale ha ha1
  have hΨB : ∀ p ∈ Ψ.source, Ψ p ∈ B ∧ (1 ≤ ‖p.1‖ → 1 ≤ ‖(Ψ p).1‖) := fun p hp => by
    obtain ⟨k, hk, hkp, hk1, hk2⟩ := hΨp p hp
    have hp2 : p.2 ∈ Ioo (-1 : ℝ) 1 := (hΨs.subset hp).2
    have hn : ‖(Ψ p).1‖ = k * ‖p.1‖ := by
      simp [hkp, Complex.norm_real, abs_of_nonneg hk]
    refine ⟨⟨mem_closedBall_zero_iff.2 (hn ▸ hk1.le), ?_⟩, hn ▸ hk2⟩
    rw [hkp]
    constructor <;> nlinarith [hp2.1, hp2.2]
  refine ⟨Ψ.trans e, m / 2, (hes.comp (hΨ.contMDiffOn.mono inter_subset_left)
      fun p hp => hp.2).congr fun p _ => rfl,
    (hΨ'.contMDiffOn.comp (hes'.mono inter_subset_left) fun y hy => hy.2).congr fun p _ => rfl,
    subset_antisymm (fun p hp => hΨs.subset hp.1)
      fun p hp => ⟨hΨs.superset hp, hBs (hΨB p (hΨs.superset hp)).1⟩,
    fun y hy => hOT (heO hy.1), fun p hp h1 => ?_, half_pos hm,
    by linarith [(hmB (0, 0) ⟨mem_closedBall_self (by linarith), by linarith, ha.le⟩).1,
      (hmB (0, 0) ⟨mem_closedBall_self (by linarith), by linarith, ha.le⟩).2], ?_⟩
  · exact (hBV _ (hΨB p hp.1).1 ((hΨB p hp.1).2 h1)).2
  intro b hb W hW hWs hWD x hx hxm y hy
  by_contra! hym
  -- a path in the thin cylinder off the disc
  set D : Set N := (Ψ.trans e) '' closedBall 0 1 ×ˢ {b}
  have hDs : closedBall (0 : ℂ) 1 ×ˢ {b} ⊆ Ψ.source := fun p hp => by
    obtain ⟨h1, h2 : p.2 = b⟩ := hp
    rw [hΨs]
    exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h1).trans_lt one_lt_two), h2 ▸ hb⟩
  have hDc : IsClosed D :=
    (((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
    ((Ψ.trans e).continuousOn.mono fun p hp => ⟨hDs hp, hBs (hΨB p (hDs hp)).1⟩)).isClosed
  set A : Set N := ((T.tube i).target ∩ T.height ⁻¹' Iio c) \ D
  have hAo : IsOpen A :=
    ((T.tube i).open_target.inter (isOpen_Iio.preimage T.height.continuous)).sdiff hDc
  have hWA : W ⊆ A := fun z hz => ⟨hWs hz, fun h => disjoint_left.1 hWD hz h⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hcomp : IsPathConnected (connectedComponentIn A x) :=
    hAo.connectedComponentIn.isConnected_iff_isPathConnected.1
      ⟨⟨x, mem_connectedComponentIn (hWA hx)⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hcomp.joinedIn x (mem_connectedComponentIn (hWA hx)) y
    (hW.subset_connectedComponentIn hx hWA hy)
  have hγA : ∀ t, γ.extend t ∈ A := fun t => by
    obtain ⟨t', ht'⟩ := γ.extend_range.subset (mem_range_self t)
    exact ht' ▸ connectedComponentIn_subset A x (hγ t')
  -- the disc and its rim in the coordinates
  let d : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℂ × ℝ := fun z =>
    (planeCoords.symm z.1, b)
  have hd : ∀ z, d z ∈ closedBall (0 : ℂ) 1 ×ˢ {b} := fun z =>
    ⟨mem_closedBall_zero_iff.2 (by
      rw [LinearIsometryEquiv.norm_map]; exact mem_closedBall_zero_iff.1 z.2), rfl⟩
  have hdT : ∀ z, e (Ψ (d z)) ∈ (T.tube i).target := fun z => hBT _ (hΨB _ (hDs (hd z))).1
  let Dm : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ℂ × ℝ) :=
    ⟨fun z => coords (e (Ψ (d z))),
      coords.continuousOn.comp_continuous (e.continuousOn.comp_continuous
        (Ψ.continuousOn.comp_continuous (by fun_prop) fun z => hDs (hd z))
        fun z => hBs (hΨB _ (hDs (hd z))).1) fun z => hsrc.symm ▸ hdT z⟩
  have hrimB : ∀ (u : I) (z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      ((1 - (u : ℝ)) • Ψ (d ⟨z, sphere_subset_closedBall z.2⟩) +
        (u : ℝ) • ((planeCoords.symm z.1, 0) : ℂ × ℝ)) ∈ B ∧
      1 ≤ ‖((1 - (u : ℝ)) • Ψ (d ⟨z, sphere_subset_closedBall z.2⟩) +
        (u : ℝ) • ((planeCoords.symm z.1, 0) : ℂ × ℝ)).1‖ := fun u z => by
    set p := d ⟨z, sphere_subset_closedBall z.2⟩
    have hp1 : ‖p.1‖ = 1 := hz1 z
    obtain ⟨k, hk, hkp, hk1, hk2⟩ := hΨp p (hDs (hd _))
    refine ⟨(convex_closedBall (0 : ℂ) _).prod (convex_Icc _ _) (hΨB p (hDs (hd _))).1
      ⟨mem_closedBall_zero_iff.2 (by change ‖planeCoords.symm z.1‖ ≤ 1 + a; linarith [hz1 z]),
        by change -a ≤ (0 : ℝ); linarith, ha.le⟩
      (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 _), ?_⟩
    have hk3 : 1 ≤ k := by simpa [hp1] using hk2 hp1.ge
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hkp]
    rw [show (1 - (u : ℝ)) • ((k : ℂ) * p.1) + (u : ℝ) • p.1 =
      ((((1 - (u : ℝ)) * k + u : ℝ)) : ℂ) * p.1 by simp [Complex.real_smul]; ring, norm_mul, hp1,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (by nlinarith [u.2.1, u.2.2]) (le_abs_self _)
  let rim : C(I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
    ⟨fun q => ang (e ((1 - (q.1 : ℝ)) • Ψ (d ⟨q.2, sphere_subset_closedBall q.2.2⟩) +
      (q.1 : ℝ) • ((planeCoords.symm q.2.1, 0) : ℂ × ℝ))), by
      refine (continuousOn_of_forall_continuousAt hang).comp_continuous
        (e.continuousOn.comp_continuous ?_ fun q => hBs (hrimB q.1 q.2).1)
        fun q => hBV _ (hrimB q.1 q.2).1 (hrimB q.1 q.2).2
      have h1 : Continuous fun q : I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
          Ψ (d ⟨q.2, sphere_subset_closedBall q.2.2⟩) :=
        Ψ.continuousOn.comp_continuous (by fun_prop) fun q => hDs (hd _)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul h1).add
        ((continuous_subtype_val.comp continuous_fst).smul (by fun_prop))⟩
  have hrimess : ¬ (rim.comp ⟨fun z => (0, z), by fun_prop⟩).Nullhomotopic := fun ⟨w, hw⟩ =>
    hess' ⟨w, ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm ⟨{
      toFun := fun q => rim q
      continuous_toFun := rim.continuous
      map_zero_left := fun z => rfl
      map_one_left := fun z => by
        change ang (e ((1 - ((1 : I) : ℝ)) • _ + ((1 : I) : ℝ) • _)) = ang (j _)
        rw [Icc.coe_one, sub_self, zero_smul, zero_add, one_smul, (hej _ (hz1 z).le).2] }⟩) hw⟩
  obtain ⟨z, s, hs, hzs⟩ := exists_eq_of_rim_essential hc0 hc1 Dm
    (δ := m / 2) (fun z => by
      change ‖(coords _).1‖ < 1 ∧ (coords _).2 ∈ _
      rw [T.norm_tubeCoords (hdT z), T.snd_tubeCoords (hdT z)]
      exact ⟨T.height_lt_one (hdT z), hmB _ (hΨB _ (hDs (hd z))).1⟩)
    (half_pos hm).le (rim.comp ⟨fun z => (0, z), by fun_prop⟩) (fun z => by
      have h := hrimB 0 z
      rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero] at h
      obtain ⟨hV1, hV2⟩ := hBV _ h.1 h.2
      refine ⟨?_, ?_⟩
      · change c < ‖(coords _).1‖
        rw [T.norm_tubeCoords hV1]
        exact hV2
      · change (coords _).1 = ((‖(coords _).1‖ : ℝ) : ℂ) * (ang (e ((1 - ((0 : I) : ℝ)) •
          Ψ (d ⟨z.1, sphere_subset_closedBall z.2⟩) + ((0 : I) : ℝ) • _)) : ℂ)
        rw [Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact (norm_mul_circleDir _).symm) hrimess
    (γ := fun t => coords (γ.extend t))
    (coords.continuousOn.comp_continuous γ.continuous_extend fun t => hsrc.symm ▸ (hγA t).1.1)
    (fun t _ => by
      rw [T.norm_tubeCoords (hγA t).1.1]
      exact (hγA t).1.2)
    (by rw [T.snd_tubeCoords (hγA 0).1.1, γ.extend_zero]; exact hxm)
    (by rw [T.snd_tubeCoords (hγA 1).1.1, γ.extend_one]; exact hym)
  refine (hγA s).2 ?_
  rw [← coords.injOn (hsrc.symm ▸ hdT z) (hsrc.symm ▸ (hγA s).1.1) hzs]
  exact ⟨d z, hd z, rfl⟩

omit [SigmaCompactSpace N] in
/-- Spheres below height one bound balls there. -/
theorem spheresBoundBalls [CompactSpace N] [PreconnectedSpace N] {Sig : Type*}
    [TopologicalSpace Sig] [ConnectedSpace Sig] {T : GraphThickening N} {e : Sig × ℝ → N}
    (hT : T.IsSubordinate)
    (hl : IsLevelProduct T.height e) : Chartwise.SpheresBoundBalls (T.height ⁻¹' Iio 1) :=
  fun U f hU hf hreg hsub hsphere =>
    boundsSmoothBallIn_of_tubeDiscs hT (fun _ hc => hl.isPreconnected_lt hc)
      (fun i _ hc => exists_tubeDisc T i hc) ⟨hsphere, U, f, hU, hf, hreg, rfl⟩ hsub

end Canon.GraphThickening

end
