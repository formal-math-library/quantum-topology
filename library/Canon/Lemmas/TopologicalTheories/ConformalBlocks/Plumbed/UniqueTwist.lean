/-
Two coordinates on a band differ by a continuous angle.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueBand

/-!
# The angle between two coordinates of one band

Over a band, the direction of the first coordinate, that of the conjugate of the second and, on
the seam, that of the differential at the first point make one continuous direction, as the curve
is adapted to the glueing.  Two coordinates of the band which stay less than a half turn from it
differ by a continuous angle which vanishes where they agree, so neither makes a whole turn more
than the other.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.exists_bandDirection`: the direction.
* `FarTopology.ConformalBlocks.PointedCurve.exists_bandAngle`: the angle.
-/

open BordismB BordismB.MarkedSurface Metric Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- Along positive radii tending to zero the difference quotients of a map of the plane tend to
its differential on the limit direction. -/
theorem tendsto_inv_smul_polar {α : Type*} {l : Filter α} {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} (hf : HasFDerivAt f D 0) (hf0 : f 0 = 0)
    {ρ ϑ : α → ℝ} {θ : ℝ} (hρ : Tendsto ρ l (𝓝[>] 0)) (hϑ : Tendsto ϑ l (𝓝 θ)) :
    Tendsto (fun a => (ρ a)⁻¹ • f (polar (ρ a) (ϑ a))) l (𝓝 (D (polar 1 θ))) := by
  have hpolar : ∀ a, polar (ρ a) (ϑ a) = ρ a • polar 1 (ϑ a) := fun a => by
    ext i
    fin_cases i <;> simp [polar]
  have hd : Tendsto (fun a => polar (ρ a) (ϑ a)) l (𝓝 0) := by
    rw [show (0 : EuclideanSpace ℝ (Fin 2)) = (0 : ℝ) • polar 1 θ from (zero_smul ℝ _).symm]
    exact ((tendsto_nhdsWithin_iff.1 hρ).1.smul ((continuous_polar_one.tendsto θ).comp hϑ)).congr
      fun a => (hpolar a).symm
  have hcd : Tendsto (fun a => (ρ a)⁻¹ • polar (ρ a) (ϑ a)) l (𝓝 (polar 1 θ)) := by
    refine ((continuous_polar_one.tendsto θ).comp hϑ).congr' ?_
    filter_upwards [(tendsto_nhdsWithin_iff.1 hρ).2] with a ha
    rw [Function.comp_apply, hpolar a, inv_smul_smul₀ (ne_of_gt ha)]
  simpa [hf0] using (hasFDerivWithinAt_univ.2 hf).lim (c := fun a => (ρ a)⁻¹) hd (by simp) hcd

/-- The direction of a non-zero number depends continuously on it. -/
theorem continuousAt_direction {z : ℂ} (hz : z ≠ 0) : ContinuousAt (fun w : ℂ => w / ‖w‖) z :=
  continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simpa using hz)

/-- A positive multiple has the same direction. -/
theorem direction_smul {r : ℝ} (hr : 0 < r) (z : ℂ) : r • z / ‖r • z‖ = z / ‖z‖ := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, Complex.real_smul]
  push_cast
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')

namespace PointedCurve

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c : PointedCurve S m} {δ : ℝ}

/-- The coordinate at a marked point read in a frame has the frame differential as differential
at the origin. -/
theorem hasFDerivAt_frame (c : PointedCurve S m) (x : S.points)
    {P : EuclideanSpace ℝ (Fin 2) → S.surface.carrier} (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P)
    (hP0 : P 0 = x) :
    HasFDerivAt (fun v => c.coord (Sum.inl x) (P v)) (c.frameDifferential (Sum.inl x) P) 0 := by
  refine DifferentiableAt.hasFDerivAt (mdifferentiableAt_iff_differentiableAt.1 ?_)
  refine (((c.contMDiffOn_coord (Sum.inl x)).contMDiffAt
    ((c.insertion.coord (Sum.inl x)).open_source.mem_nhds ?_)).mdifferentiableAt (by simp)).comp _
      (hP.contMDiffAt.mdifferentiableAt (by simp))
  rw [hP0, ← c.point_inl x]
  exact (c.insertion.2 (Sum.inl x)).2.1

/-- The coordinate at a marked point read in a frame vanishes at the origin. -/
theorem coord_frame_zero (c : PointedCurve S m) (x : S.points)
    {P : EuclideanSpace ℝ (Fin 2) → S.surface.carrier} (hP0 : P 0 = x) :
    c.coord (Sum.inl x) (P 0) = 0 := by
  rw [hP0, ← c.point_inl x]
  exact (c.insertion.2 (Sum.inl x)).2.2

/-- **The direction of a band**: a continuous field of unit numbers which is a positive multiple
of the coordinate at the first point, of the conjugate coordinate at the second and, on the seam,
of the differential at the first point. -/
theorem exists_bandDirection (G : S.Glueing p q g S') (hc : c.IsAdapted g)
    (hrad : c.IsPlumbingRadius p q δ) :
    ∃ σ : S'.surface.carrier → ℂ,
      ContinuousOn σ (G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
        c.coordPreimage (Sum.inl q) (ball 0 δ))) ∧
      (∀ y ∉ range G.seam,
        (G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) →
          ∃ r : ℝ, 0 < r ∧ σ y = r • c.coord (Sum.inl p) (G.collapse y)) ∧
        (G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ) →
          ∃ r : ℝ, 0 < r ∧ σ y = r • conj (c.coord (Sum.inl q) (G.collapse y)))) ∧
      ∀ (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0),
        ∃ r : ℝ, 0 < r ∧ σ (G.seam (rayOfNeZero ℝ v hv)) =
          r • coordinateDifferential (c.coord (Sum.inl p)) p v := by
  classical
  have hδ : 0 < δ := hrad.1
  set Bp := c.coordPreimage (Sum.inl p) (ball 0 δ) with hBp
  set Bq := c.coordPreimage (Sum.inl q) (ball 0 δ) with hBq
  have hnot : ∀ {x}, x ∈ Bp → x ∉ Bq := fun h =>
    hrad.notMem_right ball_subset_closedBall ball_subset_closedBall h
  have hp : (p : S.surface.carrier) ∈ c.coordDomain (Sum.inl p) :=
    (c.marked_mem_coordPreimage p (mem_univ (0 : ℂ))).1
  let L : TangentSpace (𝓡 2) (p : S.surface.carrier) →L[ℝ] ℂ :=
    coordinateDifferential (c.coord (Sum.inl p)) p
  have hL : ∀ v, v ≠ 0 → L v ≠ 0 := fun v hv h => hv
    ((bijective_coordinateDifferential_of_preservesAt (c.preservesAt_coord hp)).1
      (h.trans (map_zero _).symm))
  let σ : S'.surface.carrier → ℂ := fun y =>
    if h : y ∈ range G.seam then L h.choose.someVector / ‖L h.choose.someVector‖
    else if G.collapse y ∈ Bp then
      c.coord (Sum.inl p) (G.collapse y) / ‖c.coord (Sum.inl p) (G.collapse y)‖
    else conj (c.coord (Sum.inl q) (G.collapse y)) / ‖conj (c.coord (Sum.inl q) (G.collapse y))‖
  have hseam : ∀ (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0),
      σ (G.seam (rayOfNeZero ℝ v hv)) = L v / ‖L v‖ := fun v hv => by
    have h : G.seam (rayOfNeZero ℝ v hv) ∈ range G.seam := mem_range_self _
    simp only [σ, dif_pos h]
    have he : h.choose = rayOfNeZero ℝ v hv := G.injective_seam h.choose_spec
    obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := ((ray_eq_iff (Module.Ray.someVector_ne_zero _) hv).1
      ((Module.Ray.someVector_ray h.choose).trans he)).exists_pos
        (Module.Ray.someVector_ne_zero _) hv
    rw [← direction_smul hr₁ (L _), ← direction_smul hr₂ (L v), ← map_smul, ← map_smul, hr]
  have hoffp : ∀ y, y ∉ range G.seam → G.collapse y ∈ Bp →
      σ y = c.coord (Sum.inl p) (G.collapse y) / ‖c.coord (Sum.inl p) (G.collapse y)‖ :=
    fun y hy h => by simp only [σ, dif_neg hy, if_pos h]
  have hoffq : ∀ y, y ∉ range G.seam → G.collapse y ∈ Bq → σ y =
      conj (c.coord (Sum.inl q) (G.collapse y)) / ‖conj (c.coord (Sum.inl q) (G.collapse y))‖ :=
    fun y hy h => by simp only [σ, dif_neg hy, if_neg fun h' => hnot h' h]
  have hnep : ∀ y, y ∉ range G.seam → G.collapse y ∈ Bp →
      c.coord (Sum.inl p) (G.collapse y) ≠ 0 := fun y hy h h0 =>
    hy ((G.mem_range_seam_iff y).2 ((c.eq_point_of_coord_eq_zero h.1 h0).trans (c.point_inl p)))
  have hneq : ∀ y, G.collapse y ∈ Bq → c.coord (Sum.inl q) (G.collapse y) ≠ 0 := fun y h h0 =>
    G.collapse_ne_right y ((c.eq_point_of_coord_eq_zero h.1 h0).trans (c.point_inl q))
  refine ⟨σ, ?_, fun y hy => ⟨fun h => ⟨‖c.coord (Sum.inl p) (G.collapse y)‖⁻¹,
    inv_pos.2 (norm_pos_iff.2 (hnep y hy h)), ?_⟩, fun h =>
      ⟨‖conj (c.coord (Sum.inl q) (G.collapse y))‖⁻¹,
        inv_pos.2 (norm_pos_iff.2 ((map_ne_zero _).2 (hneq y h))), ?_⟩⟩,
    fun v hv => ⟨‖L v‖⁻¹, inv_pos.2 (norm_pos_iff.2 (hL v hv)), ?_⟩⟩
  rotate_left
  · rw [hoffp y hy h, Complex.real_smul]; push_cast; ring
  · rw [hoffq y hy h, Complex.real_smul]; push_cast; ring
  · rw [hseam v hv, Complex.real_smul]; push_cast; ring
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hys : y ∈ range G.seam
  · obtain ⟨u, rfl⟩ := hys
    obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hgc, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
      G.exists_polar
    obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
    have hu : u = Module.Ray.map A (planeRay θ) := by
      rw [hθ]
      exact ((Module.Ray.map A).apply_symm_apply u).symm
    let Dp := c.frameDifferential (Sum.inl p) P
    let Dq := c.frameDifferential (Sum.inl q) Q
    have hLD : ∀ φ, L (A (polar 1 φ)) = Dp (polar 1 φ) := fun φ => by
      show _ = c.frameDifferential (Sum.inl p) P _
      rw [c.frameDifferential_apply hP hP0 hp, hA]
    have hσΨ : ∀ φ, σ (G.seam (Module.Ray.map A (planeRay φ))) =
        Dp (polar 1 φ) / ‖Dp (polar 1 φ)‖ := fun φ => by
      rw [← hLD]
      exact hseam _ (A.map_ne_zero_iff.2 (polar_one_ne_zero φ))
    have hDp : Dp (polar 1 θ) ≠ 0 :=
      hLD θ ▸ hL _ (A.map_ne_zero_iff.2 (polar_one_ne_zero θ))
    rw [ContinuousAt, hu, hσΨ]
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun l hl => ?_
    have hy' : Tendsto (fun y : S'.surface.carrier => y) l (𝓝 (Ψ (0, θ))) := by
      rw [hΨ0]; exact hl
    obtain ⟨ϑ, hϑ, hcase⟩ := G.polar_cases hε hΨ hΨ0 hPlaw hQlaw l hy'
    rcases hcase with ⟨ρ, hρ, he⟩ | he | ⟨ρ, hρ, he⟩
    · have ht := tendsto_of_eventually_eq_polar hP.continuous hP0 hρ hϑ he
      have hlim := tendsto_inv_smul_polar (c.hasFDerivAt_frame p hP hP0) (c.coord_frame_zero p hP0)
        hρ hϑ
      refine ((continuousAt_direction hDp).tendsto.comp hlim).congr' ?_
      filter_upwards [he, (tendsto_nhdsWithin_iff.1 hρ).2, hlim.eventually_ne hDp,
        ht.eventually (((c.insertion.coord (Sum.inl p)).isOpen_inter_preimage isOpen_ball).mem_nhds
          (c.marked_mem_coordPreimage p (mem_ball_self hδ)))] with a ha hρa hne hmem
      have hs : a ∉ range G.seam := notMem_seam_of_coord_ne_zero G c fun h0 =>
        hne (by rw [← ha, h0, smul_zero])
      rw [Function.comp_apply, direction_smul (inv_pos.2 hρa), hoffp a hs hmem, ha]
    · refine ((continuousAt_direction hDp).tendsto.comp ((Dp.continuous.tendsto _).comp
        ((continuous_polar_one.tendsto θ).comp hϑ))).congr' ?_
      filter_upwards [he] with a ha
      simp only [Function.comp_apply]
      conv_rhs => rw [ha]
      exact (hσΨ _).symm
    · have hq : Tendsto (fun a => G.collapse a) l (𝓝 (q : S.surface.carrier)) :=
        tendsto_of_eventually_eq_polar hQ.continuous hQ0 hρ hϑ.neg he
      have hlim := (Complex.continuous_conj.tendsto _).comp
        (tendsto_inv_smul_polar (c.hasFDerivAt_frame q hQ hQ0) (c.coord_frame_zero q hQ0) hρ
          hϑ.neg)
      rw [conj_eq_of_isAdapted hc hP hP0 hA hQ hQ0 hB hgc θ] at hlim
      have hscale : 0 < frameScale c p q P Q := by
        refine lt_of_le_of_ne (div_nonneg (norm_nonneg _) (norm_nonneg _)) fun h0 => ?_
        have h := conj_eq_of_isAdapted hc hP hP0 hA hQ hQ0 hB hgc θ
        rw [← h0, Complex.ofReal_zero, zero_mul] at h
        exact polar_one_ne_zero (-θ) ((c.bijective_frameDifferential hQ (by
          rw [show (mfderiv (𝓡 2) (𝓡 2) Q 0 : _ → _) = B from funext fun v => (hB v).symm]
          exact B.bijective) (by rw [hQ0]; exact (c.marked_mem_coordPreimage q
            (mem_univ (0 : ℂ))).1)).1 (h.trans (map_zero _).symm))
      rw [map_mul, Complex.conj_ofReal, Complex.conj_conj, ← Complex.real_smul] at hlim
      have hne : frameScale c p q P Q • Dp (polar 1 θ) ≠ 0 := smul_ne_zero hscale.ne' hDp
      have hfin := (continuousAt_direction hne).tendsto.comp hlim
      rw [direction_smul hscale] at hfin
      refine hfin.congr' ?_
      filter_upwards [he, (tendsto_nhdsWithin_iff.1 hρ).2,
        hq.eventually (((c.insertion.coord (Sum.inl q)).isOpen_inter_preimage isOpen_ball).mem_nhds
          (c.marked_mem_coordPreimage q (mem_ball_self hδ)))] with a ha hρa hmem
      have hs : a ∉ range G.seam := hrad.notMem_seam_right G ball_subset_closedBall hmem
      simp only [Function.comp_apply]
      rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← Complex.real_smul,
        direction_smul (inv_pos.2 hρa), hoffq a hs hmem, ha]
  · have hct : ContinuousAt G.collapse y := (G.contMDiffAt_collapse hys).continuousAt
    have hev := G.isClosed_range_seam.isOpen_compl.mem_nhds hys
    have hcd : ∀ x : S.points, G.collapse y ∈ c.coordDomain (Sum.inl x) →
        ContinuousAt (fun a => c.coord (Sum.inl x) (G.collapse a)) y := fun x hx =>
      ((c.contMDiffOn_coord _).continuousOn.continuousAt
        ((c.insertion.coord (Sum.inl x)).open_source.mem_nhds hx)).comp' hct
    rcases hy with h | h
    · have hpc := ContinuousAt.comp' (f := fun a => c.coord (Sum.inl p) (G.collapse a)) (x := y)
        (continuousAt_direction (hnep y hys h)) (hcd p h.1)
      refine hpc.congr ?_
      filter_upwards [hev, hct.eventually
        (((c.insertion.coord (Sum.inl p)).isOpen_inter_preimage isOpen_ball).mem_nhds h)]
        with a ha ha' using (hoffp a ha ha').symm
    · have hqc := ContinuousAt.comp' (f := fun a => conj (c.coord (Sum.inl q) (G.collapse a)))
        (x := y) (continuousAt_direction ((map_ne_zero _).2 (hneq y h)))
        (Complex.continuous_conj.continuousAt.comp' (hcd q h.1))
      refine hqc.congr ?_
      filter_upwards [hev, hct.eventually
        (((c.insertion.coord (Sum.inl q)).isOpen_inter_preimage isOpen_ball).mem_nhds h)]
        with a ha ha' using (hoffq a ha ha').symm

/-- A positive real factor does not lead out of the plane slit along the negative axis. -/
theorem smul_mem_slitPlane {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    r • z ∈ Complex.slitPlane := by
  rcases Complex.mem_slitPlane_iff.1 hz with h | h
  · exact Complex.mem_slitPlane_iff.2 (Or.inl (by simpa [Complex.real_smul] using mul_pos hr h))
  · exact Complex.mem_slitPlane_iff.2 (Or.inr (by simp [Complex.real_smul, hr.ne', h]))

/-- **Two coordinates of a band differ by a continuous angle**, zero where they agree, when each
stays less than a half turn away from the direction of the band. -/
theorem exists_bandAngle (G : S.Glueing p q g S') (hc : c.IsAdapted g)
    (hrad : c.IsPlumbingRadius p q δ) (w : Fin 2 → S'.surface.carrier → ℂ)
    (hw : ∀ i, ContinuousOn (w i) (G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ))))
    (hslit : ∀ i, ∀ y ∉ range G.seam,
      (G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ) →
        w i y * conj (c.coord (Sum.inl p) (G.collapse y)) ∈ Complex.slitPlane) ∧
      (G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ) →
        w i y * c.coord (Sum.inl q) (G.collapse y) ∈ Complex.slitPlane))
    (hseam : ∀ i, ∀ (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0),
      w i (G.seam (rayOfNeZero ℝ v hv)) *
        conj (coordinateDifferential (c.coord (Sum.inl p)) p v) ∈ Complex.slitPlane) :
    ∃ D : S'.surface.carrier → ℝ,
      ContinuousOn D (G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
        c.coordPreimage (Sum.inl q) (ball 0 δ))) ∧
      (∀ y ∈ G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
        c.coordPreimage (Sum.inl q) (ball 0 δ)),
        (‖w 1 y‖ : ℂ) * w 0 y = ‖w 0 y‖ * Complex.exp (D y * Complex.I) * w 1 y) ∧
      ∀ y, w 0 y = w 1 y → D y = 0 := by
  obtain ⟨σ, hσ, hoff, hon⟩ := exists_bandDirection G hc hrad
  set band := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ))
  have hmem : ∀ i, ∀ y ∈ band, w i y * conj (σ y) ∈ Complex.slitPlane := fun i y hy => by
    by_cases hs : y ∈ range G.seam
    · obtain ⟨u, rfl⟩ := hs
      obtain ⟨v, hv, rfl⟩ : ∃ v, ∃ hv : v ≠ 0, rayOfNeZero ℝ v hv = u :=
        ⟨u.someVector, Module.Ray.someVector_ne_zero u, Module.Ray.someVector_ray u⟩
      obtain ⟨r, hr, he⟩ := hon v hv
      rw [he, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm, ← Complex.real_smul]
      exact smul_mem_slitPlane hr (hseam i v hv)
    · rcases hy with h | h
      · obtain ⟨r, hr, he⟩ := (hoff y hs).1 h
        rw [he, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_left_comm,
          ← Complex.real_smul]
        exact smul_mem_slitPlane hr ((hslit i y hs).1 h)
      · obtain ⟨r, hr, he⟩ := (hoff y hs).2 h
        rw [he, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj,
          mul_left_comm, ← Complex.real_smul]
        exact smul_mem_slitPlane hr ((hslit i y hs).2 h)
  refine ⟨fun y => (w 0 y * conj (σ y)).arg - (w 1 y * conj (σ y)).arg, ?_, fun y hy => ?_,
    fun y he => by simp [he]⟩
  · exact ContinuousOn.sub
      (fun y hy => (Complex.continuousAt_arg (hmem 0 y hy)).comp_continuousWithinAt
        (f := fun y => w 0 y * conj (σ y))
        (((hw 0).mul (Complex.continuous_conj.comp_continuousOn hσ)) y hy))
      (fun y hy => (Complex.continuousAt_arg (hmem 1 y hy)).comp_continuousWithinAt
        (f := fun y => w 1 y * conj (σ y))
        (((hw 1).mul (Complex.continuous_conj.comp_continuousOn hσ)) y hy))
  · set a := w 0 y * conj (σ y) with ha
    set b := w 1 y * conj (σ y) with hb
    have hσ0 : conj (σ y) ≠ 0 := fun h =>
      Complex.slitPlane_ne_zero (hmem 0 y hy) (by rw [h, mul_zero])
    have h0 : a = ‖a‖ * Complex.exp (a.arg * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I a).symm
    have h1 : b = ‖b‖ * Complex.exp (b.arg * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I b).symm
    have key : (‖b‖ : ℂ) * a = ‖a‖ * Complex.exp ((a.arg - b.arg : ℝ) * Complex.I) * b := by
      generalize a.arg = α at h0 ⊢
      generalize b.arg = β at h1 ⊢
      conv_lhs => rw [h0]
      conv_rhs => rw [h1]
      rw [show ((‖a‖ : ℂ) * Complex.exp ((α - β : ℝ) * Complex.I)) *
          (‖b‖ * Complex.exp (β * Complex.I)) = ‖b‖ * (‖a‖ *
          (Complex.exp ((α - β : ℝ) * Complex.I) * Complex.exp (β * Complex.I))) by
        ring, ← Complex.exp_add]
      push_cast
      ring_nf
    refine mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hσ0)) hσ0) ?_
    rw [ha, hb, norm_mul, norm_mul] at key
    push_cast at key ⊢
    linear_combination key

end PointedCurve

end FarTopology.ConformalBlocks

end
