/-
The cylinder over the 2-sphere as a union of two balls without their centres.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.CGP.UnitBall.Witness
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Published5.SphereSum

/-!
# The cylinder over the 2-sphere, cut along the middle sphere

The closed unit ball without its centre is a part of the cylinder over the 2-sphere, in polar
coordinates: the boundary of the ball is one end of the cylinder, and the centre is sent beyond the
middle sphere.  Two such balls, one for each end, make up the cylinder, and on the overlap they are
glued by the inversion in the unit sphere of their ball charts.

* `Published5.CylinderBalls.ballChart`: a chart of the ball around its centre.
* `Published5.CylinderBalls.embed`: the ball without its centre in the cylinder.
* `Published5.CylinderBalls.isGluing_embed`: the cylinder is the sum of the two balls.
-/

open Set Metric CGP CGP.UnitBall BordismB Filter SmoothReparam
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published5.CylinderBalls

/-- A decreasing function of the distance `s` from the centre of the ball, with
`radialHeight s + radialHeight t = 1` when `s ^ 2 + t ^ 2 = 1 / 4`; near `s = 1` it is the height in
the cylinder of the point of the collar at the depth `1 - s`. -/
def radialHeight (s : ℝ) : ℝ :=
  (1 - step (1 / 2) (3 / 5) s) * (5 / 8 - s ^ 2) + step (1 / 2) (3 / 5) s * ((1 - s) / (3 - 2 * s))

theorem radialHeight_of_le {s : ℝ} (hs : s ≤ 1 / 2) : radialHeight s = 5 / 8 - s ^ 2 := by
  rw [radialHeight, step_of_le (by norm_num) hs]
  ring

theorem radialHeight_of_ge {s : ℝ} (hs : 3 / 5 ≤ s) : radialHeight s = (1 - s) / (3 - 2 * s) := by
  rw [radialHeight, step_of_ge (by norm_num) hs]
  ring

theorem contDiffOn_radialHeight : ContDiffOn ℝ ∞ radialHeight (Iio (3 / 2)) := by
  have h := contDiff_step (1 / 2) (3 / 5)
  refine ((contDiff_const.sub h).contDiffOn.mul (by fun_prop)).add (h.contDiffOn.mul ?_)
  refine ContDiffOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  have : s < 3 / 2 := hs
  linarith

theorem deriv_radialHeight_neg {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (3 / 2)) :
    deriv radialHeight s < 0 := by
  obtain ⟨h0, h1⟩ := hs
  have h3 : 0 < 3 - 2 * s := by linarith
  have d1 := hasDerivAt_step (1 / 2) (3 / 5) s
  have d2 : HasDerivAt (fun s : ℝ => 5 / 8 - s ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub (5 / 8)
  have d3 : HasDerivAt (fun s : ℝ => (1 - s) / (3 - 2 * s)) (-1 / (3 - 2 * s) ^ 2) s := by
    have e1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have e2 : HasDerivAt (fun s : ℝ => 3 - 2 * s) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_sub 3
    refine (e1.fun_div e2 h3.ne').congr_deriv ?_
    ring
  have hd := ((d1.const_sub 1).fun_mul d2).fun_add (d1.fun_mul d3)
  rw [show radialHeight = fun s => (1 - step (1 / 2) (3 / 5) s) * (5 / 8 - s ^ 2) +
    step (1 / 2) (3 / 5) s * ((1 - s) / (3 - 2 * s)) from rfl, hd.deriv]
  have hs0 := step_nonneg (1 / 2) (3 / 5) s
  have hs1 := step_le_one (1 / 2) (3 / 5) s
  have hq : -1 / (3 - 2 * s) ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have key : deriv (step (1 / 2) (3 / 5)) s * ((1 - s) / (3 - 2 * s) - (5 / 8 - s ^ 2)) ≤ 0 := by
    rcases le_or_gt s (1 / 2) with h | h
    · rw [deriv_step_of_le (by norm_num) h, zero_mul]
    rcases le_or_gt (3 / 5) s with h' | h'
    · rw [deriv_step_of_ge (by norm_num) h', zero_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (deriv_step_nonneg (by norm_num) s) ?_
    rw [sub_nonpos, div_le_iff₀ h3]
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h')]
  rcases hs1.lt_or_eq with h | h
  · nlinarith [mul_nonneg hs0 (neg_nonneg.2 hq.le), mul_pos (sub_pos.2 h) h0]
  · rw [h]
    nlinarith

theorem strictAntiOn_radialHeight : StrictAntiOn radialHeight (Ico 0 (3 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (contDiffOn_radialHeight.continuousOn.mono
    fun s hs => hs.2) fun s hs => ?_
  rw [interior_Ico] at hs
  exact deriv_radialHeight_neg hs

variable (B : UnitBall.Model)

/-- The point of the closed unit ball with given Euclidean coordinates. -/
def point (x : EuclideanSpace ℝ (Fin 3)) : B.W.carrier :=
  B.σ (Knot.coords3 x)

/-- The Euclidean coordinates of a point of the closed unit ball. -/
def coord (w : B.W.carrier) : EuclideanSpace ℝ (Fin 3) :=
  Skein.ofCoords3 (B.ι w)

theorem sq_add_sq_add_sq (x : EuclideanSpace ℝ (Fin 3)) :
    (Knot.coords3 x).1 ^ 2 + (Knot.coords3 x).2.1 ^ 2 + (Knot.coords3 x).2.2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Knot.coords3_apply]

theorem coord_point {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) : coord B (point B x) = x := by
  rw [coord, point, B.ι_σ, Skein.ofCoords3_coords3]
  rw [sq_add_sq_add_sq]
  exact pow_le_one₀ (norm_nonneg x) hx

theorem point_coord (w : B.W.carrier) : point B (coord B w) = w := by
  rw [coord, point, Skein.coords3_ofCoords3, B.σ_ι]

theorem contMDiff_coord : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ (coord B) :=
  (Skein.ofCoords3.contMDiff (n := ∞)).comp B.isSpaceModel.1

theorem norm_coord_le (w : B.W.carrier) : ‖coord B w‖ ≤ 1 := by
  have h : B.ι w ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} :=
    B.isSpaceModel.2.2.1 ▸ mem_range_self w
  have h' : (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 := h
  rw [← Skein.coords3_ofCoords3 (B.ι w), sq_add_sq_add_sq] at h'
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h'

/-- The Euclidean coordinates of the interior of the ball, backwards. -/
def pointDiffeomorph : PartialDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) (EuclideanSpace ℝ (Fin 3))
    B.W.carrier ∞ where
  toFun := point B
  invFun := coord B
  source := ball 0 1
  target := {w | ‖coord B w‖ < 1}
  map_source' x hx := by
    rw [mem_ball_zero_iff] at hx
    show ‖coord B (point B x)‖ < 1
    rwa [coord_point B hx.le]
  map_target' w hw := mem_ball_zero_iff.2 hw
  left_inv' x hx := coord_point B (mem_ball_zero_iff.1 hx).le
  right_inv' w _ := point_coord B w
  open_source := isOpen_ball
  open_target := isOpen_lt (contMDiff_coord B).continuous.norm continuous_const
  contMDiffOn_toFun := B.contMDiffOn_σ.comp (Knot.coords3.contMDiff (n := ∞)).contMDiffOn
    fun x hx => by
      show (Knot.coords3 x).1 ^ 2 + (Knot.coords3 x).2.1 ^ 2 + (Knot.coords3 x).2.2 ^ 2 < 1
      rw [sq_add_sq_add_sq]
      exact pow_lt_one₀ (norm_nonneg x) (mem_ball_zero_iff.1 hx) two_ne_zero
  contMDiffOn_invFun := (contMDiff_coord B).contMDiffOn

theorem isLocalDiffeomorphAt_point {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 1) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (point B) x :=
  (pointDiffeomorph B).isLocalDiffeomorphAt _ _ _ (mem_ball_zero_iff.2 hx)

theorem preservesAt_point {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 1) :
    (Manifold.Orientation.euclidean 3).PreservesAt B.W.orientation (point B) x := by
  have h : (Knot.coords3 x).1 ^ 2 + (Knot.coords3 x).2.1 ^ 2 + (Knot.coords3 x).2.2 ^ 2 < 1 := by
    rw [sq_add_sq_add_sq]
    exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  exact (B.preservesAt_σ _ h).comp (preserves_coords3 x)
    ((B.contMDiffOn_σ.contMDiffAt (Model.isOpen_openBall.mem_nhds h)).mdifferentiableAt (by simp))
    ((Knot.coords3.contMDiff (n := ∞)).mdifferentiableAt (by simp))

/-- Near the boundary the collar is radial. -/
theorem point_polarMap {u : EuclideanHalfSpace 1} (hu : u.1 0 < 1 / 8)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    point B (polarMap (u.1 0, x)) = B.W.outCollar (u, x) := by
  rw [← B.σ_ι (B.W.outCollar (u, x)), B.ι_outCollar u hu x, point]
  simp [polarMap, Knot.coords3_apply]

/-- Polar coordinates of the ball, read from its boundary. -/
def polar (p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier) : B.W.carrier :=
  point B (polarMap (p.1.1 0, p.2))

theorem isLocalDiffeomorphAt_polar
    {p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier} (hp : p.1.1 0 < 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (polar B) p := by
  have hc : Continuous fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
      q.1.1 0 := Manifold.continuous_halfLineCoord.comp continuous_fst
  rcases lt_or_ge (p.1.1 0) (1 / 8) with h | h
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (B.W.isLocalDiffeomorph_outCollar p) ?_
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with q hq
    exact (point_polarMap B hq q.2).symm
  · have h0 : 0 < p.1.1 0 := lt_of_lt_of_le (by norm_num) h
    have h1 := Manifold.isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 2)
      (N := (ClosedOrientedManifold.sphere 2).carrier) Manifold.isRealCoord_real
      (U := Ioi 0) (V := Ioi 0) isOpen_Ioi isOpen_Ioi (φ := id) (ψ := id) contDiff_id.contDiffOn
      contDiff_id.contDiffOn (fun t ht _ => ⟨ht, mem_univ _⟩)
      (fun s hs _ => ⟨hs, mem_Ici.2 (mem_Ioi.1 hs).le⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (p := p) h0
    have h2 := isLocalDiffeomorphAt_polarMap (p := (p.1.1 0, p.2)) hp
    have h3 : IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (point B) (polarMap (p.1.1 0, p.2)) :=
      isLocalDiffeomorphAt_point B (by rw [norm_polarMap hp]; linarith)
    exact (h1.comp _ _ h2).comp _ _ h3

theorem radialHeight_one : radialHeight 1 = 0 := by
  rw [radialHeight_of_ge (by norm_num)]
  norm_num

theorem radialHeight_mem_Icc {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    radialHeight s ∈ Icc 0 (5 / 8) := by
  have h := strictAntiOn_radialHeight.antitoneOn
  constructor
  · rw [← radialHeight_one]
    exact h ⟨h0, by linarith⟩ ⟨by norm_num, by norm_num⟩ h1
  · have := h ⟨le_rfl, by norm_num⟩ ⟨h0, by linarith⟩ h0
    rwa [radialHeight_of_le (s := 0) (by norm_num), zero_pow two_ne_zero, sub_zero] at this

/-- The height in the cylinder of the points at the distance `s` from the centre of the first ball
(`b = false`) or of the second one (`b = true`). -/
def height (b : Bool) (s : ℝ) : ℝ :=
  if b then 1 - radialHeight s else radialHeight s

theorem height_mem_Icc {b : Bool} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : height b s ∈ Icc 0 1 := by
  obtain ⟨h, h'⟩ := radialHeight_mem_Icc h0 h1
  cases b <;> simp only [height, if_true, if_false, Bool.false_eq_true] <;> constructor <;> linarith

theorem injOn_height (b : Bool) : InjOn (height b) (Ico 0 (3 / 2)) := by
  intro s hs t ht h
  refine strictAntiOn_radialHeight.injOn hs ht ?_
  cases b <;> simp only [height, if_true, if_false, Bool.false_eq_true] at h <;> linarith

theorem contDiffOn_height (b : Bool) : ContDiffOn ℝ ∞ (height b) (Iio (3 / 2)) := by
  cases b
  · exact contDiffOn_radialHeight
  · exact contDiffOn_const.sub contDiffOn_radialHeight

theorem hasDerivAt_height (b : Bool) {s : ℝ} (hs : s < 3 / 2) :
    HasDerivAt (height b) (if b then -deriv radialHeight s else deriv radialHeight s) s := by
  have h := ((contDiffOn_radialHeight.contDiffAt (isOpen_Iio.mem_nhds hs)).differentiableAt
    (by simp)).hasDerivAt
  cases b
  · exact h
  · exact h.const_sub 1

/-- The product of the height with a manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_height (b : Bool) {E H N : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N]
    [ChartedSpace H N] {p : EuclideanHalfSpace 1 × N} (hp : p.1.1 0 < 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (fun p : EuclideanHalfSpace 1 × N =>
      ((projIcc (0 : ℝ) 1 zero_le_one (height b (1 - p.1.1 0)), p.2) : Icc (0 : ℝ) 1 × N)) p := by
  set φ : ℝ → ℝ := fun u => height b (1 - u) with hφ
  have hU : MapsTo (fun u : ℝ => 1 - u) (Ioo (-(1 / 2)) 1) (Ioo 0 (3 / 2)) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hs : ContDiffOn ℝ ∞ φ (Ioo (-(1 / 2)) 1) :=
    (contDiffOn_height b).comp (by fun_prop) fun u hu => (hU hu).2
  have hinj : InjOn φ (Ioo (-(1 / 2)) 1) := fun u hu v hv h => by
    have := injOn_height b ⟨(hU hu).1.le, (hU hu).2⟩ ⟨(hU hv).1.le, (hU hv).2⟩ h
    linarith
  obtain ⟨hV, hψ⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_Ioo hs hinj
    fun u hu => by
      obtain ⟨c, hc, hd⟩ : ∃ c : ℝ, c ≠ 0 ∧ HasDerivAt φ c u :=
        ⟨_, by cases b <;> simpa using (deriv_radialHeight_neg (hU hu)).ne,
          (hasDerivAt_height b (hU hu).2).comp_const_sub 1 u⟩
      rw [hd.hasFDerivAt.fderiv]
      exact ⟨fun x y hxy => by simpa [hc] using hxy, fun y => ⟨y / c, by simp [hc]⟩⟩
  have hleft : ∀ u ∈ Ioo (-(1 / 2) : ℝ) 1, Function.invFunOn φ (Ioo (-(1 / 2)) 1) (φ u) = u :=
    fun u hu => hinj.leftInvOn_invFunOn hu
  have key := Manifold.isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := I) (N := N)
    (Manifold.isRealCoord_Icc (a := (0 : ℝ)) (b := 1)) isOpen_Ioo hV hs hψ
    (fun u hu hu0 => ⟨⟨u, hu, rfl⟩, height_mem_Icc (hU hu).1.le
      (by linarith [show (0 : ℝ) ≤ u from hu0])⟩)
    (fun s hs hs01 => ?_) (fun u hu _ => hleft u hu) (fun s hs _ => Function.invFunOn_eq hs)
    (p := p) ⟨by linarith [Manifold.halfLineCoord_nonneg p.1], hp⟩
  · exact key
  · obtain ⟨u, hu, rfl⟩ := hs
    rw [hleft u hu]
    refine ⟨hu, mem_Ici.2 (le_of_not_gt fun h0 => ?_)⟩
    have h1 := strictAntiOn_radialHeight ⟨zero_le_one, by norm_num⟩
      ⟨(hU hu).1.le, (hU hu).2⟩ (show (1 : ℝ) < 1 - u by linarith)
    rw [radialHeight_one] at h1
    cases b <;> simp only [hφ, height, if_true, if_false, Bool.false_eq_true] at hs01
    · linarith [hs01.1]
    · linarith [hs01.2]

/-! ### The ball chart -/

/-- The chart of the ball: space, contracted along the rays onto the ball of radius `1 / 2`. -/
def ballChart (x : EuclideanSpace ℝ (Fin 3)) : B.W.carrier :=
  point B (OpenPartialHomeomorph.univBall 0 (1 / 2) x)

theorem univBall_eq_smul (x : EuclideanSpace ℝ (Fin 3)) :
    OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) x =
      (1 / 2 * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  rw [OpenPartialHomeomorph.univBall, dif_pos hr, mul_smul]
  show OpenPartialHomeomorph.unitBallBall (0 : EuclideanSpace ℝ (Fin 3)) _ hr
    (OpenPartialHomeomorph.univUnitBall x) = _
  simp [OpenPartialHomeomorph.univUnitBall_apply]

theorem norm_univBall_lt (x : EuclideanSpace ℝ (Fin 3)) :
    ‖OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2) x‖ < 1 / 2 := by
  have h := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)).map_source
    (x := x) (by simp)
  rwa [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball_zero_iff] at h

theorem coord_ballChart (x : EuclideanSpace ℝ (Fin 3)) :
    coord B (ballChart B x) = OpenPartialHomeomorph.univBall 0 (1 / 2) x :=
  coord_point B ((norm_univBall_lt x).le.trans (by norm_num))

theorem isLocalDiffeomorph_ballChart : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (ballChart B) :=
  fun x => ((Manifold.partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin 3))
    (one_half_pos (α := ℝ))).isLocalDiffeomorphAt _ _ _ (by
      simp [Manifold.partialDiffeomorphUnivBall])).comp _ _
    (isLocalDiffeomorphAt_point B ((norm_univBall_lt x).trans (by norm_num)))

theorem isBall_ballChart : IsSphereSum.IsBall B.W.orientation (ballChart B) := by
  refine ⟨isLocalDiffeomorph_ballChart B, fun x y h => ?_, fun x => ?_⟩
  · have h' := congrArg (coord B) h
    rw [coord_ballChart, coord_ballChart] at h'
    exact (OpenPartialHomeomorph.univBall 0 (1 / 2)).injOn (by simp) (by simp) h'
  · refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (by simp)
      isPreconnected_univ (fun y _ => isLocalDiffeomorph_ballChart B y) (mem_univ 0) ?_ (mem_univ x)
    have h0 := OpenPartialHomeomorph.univBall_apply_zero (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)
    refine Manifold.Orientation.PreservesAt.comp (g := point B)
      (f := OpenPartialHomeomorph.univBall 0 (1 / 2)) (preservesAt_point B (by rw [h0]; simp))
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
        (Manifold.det_fderiv_univBall_pos one_half_pos))
      ((isLocalDiffeomorphAt_point B (by rw [h0]; simp)).mdifferentiableAt (by simp))
      (OpenPartialHomeomorph.contDiff_univBall.contMDiff.mdifferentiableAt (n := 1) (by simp))

/-! ### Polar coordinates -/

theorem coord_polar {p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier}
    (hp : p.1.1 0 < 1) : coord B (polar B p) = polarMap (p.1.1 0, p.2) := by
  refine coord_point B ?_
  rw [norm_polarMap hp]
  linarith [Manifold.halfLineCoord_nonneg p.1, show Manifold.halfLineCoord p.1 = p.1.1 0 from rfl]

/-- Every point of the ball but the centre has polar coordinates. -/
theorem exists_polar_eq {w : B.W.carrier} (hw : coord B w ≠ 0) :
    ∃ p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier,
      p.1.1 0 < 1 ∧ polar B p = w := by
  have h0 : (Manifold.halfLineMk (1 - ‖coord B w‖)).1 0 = 1 - ‖coord B w‖ :=
    Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 (norm_coord_le B w))
  refine ⟨(Manifold.halfLineMk (1 - ‖coord B w‖), dir (coord B w)), ?_, ?_⟩
  · show (Manifold.halfLineMk (1 - ‖coord B w‖)).1 0 < 1
    rw [h0]
    linarith [norm_pos_iff.2 hw]
  · rw [polar, h0, polarMap, sub_sub_cancel, coe_dir hw, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul, point_coord]

/-- The ball without its centre is connected. -/
theorem isPreconnected_coord_ne_zero : IsPreconnected {w : B.W.carrier | coord B w ≠ 0} := by
  have hinj : Function.Injective (coord B) := fun x y h => by
    rw [← point_coord B x, h, point_coord]
  have hemb := (contMDiff_coord B).continuous.isClosedEmbedding hinj
  have himg : coord B '' {w : B.W.carrier | coord B w ≠ 0} =
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 • p.2) '' (Ioc 0 1 ×ˢ sphere 0 1) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : coord B w ≠ 0 := hw
      refine ⟨(‖coord B w‖, ‖coord B w‖⁻¹ • coord B w), ⟨⟨norm_pos_iff.2 hw', norm_coord_le B w⟩,
        mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw')]
      · show _ • _ • _ = _
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw'), one_smul]
    · rintro ⟨⟨t, e⟩, ⟨ht, he⟩, rfl⟩
      have he' : ‖e‖ = 1 := mem_sphere_zero_iff_norm.1 he
      have hx : coord B (point B (t • e)) = t • e := coord_point B (by
        rw [norm_smul, he', mul_one, Real.norm_of_nonneg ht.1.le]
        exact ht.2)
      refine ⟨point B (t • e), ?_, hx⟩
      show coord B _ ≠ 0
      rw [hx]
      exact smul_ne_zero ht.1.ne' fun h => by simp [h] at he'
  rw [← hemb.isInducing.isPreconnected_image, himg]
  refine IsPreconnected.image (isPreconnected_Ioc.prod (isPreconnected_sphere ?_ _ _)) _
    (by fun_prop)
  simp [← Module.finrank_eq_rank]

/-! ### The two maps to the cylinder -/

section Embed

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  (χ : Y ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
    (Icc (0 : ℝ) 1 × (ClosedOrientedManifold.sphere 2).carrier))

/-- The ball without its centre as the part of the cylinder below the height `5 / 8`
(`b = false`), with its boundary at the bottom, or above the height `3 / 8` (`b = true`), with its
boundary at the top. -/
def embed (b : Bool) (w : B.W.carrier) : Y :=
  χ.symm (projIcc 0 1 zero_le_one (height b ‖coord B w‖), dir (coord B w))

theorem embed_polar (b : Bool)
    {p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier} (hp : p.1.1 0 < 1) :
    embed B χ b (polar B p) =
      χ.symm (projIcc 0 1 zero_le_one (height b (1 - p.1.1 0)), p.2) := by
  rw [embed, coord_polar B hp, norm_polarMap hp, polarMap, dir_smul_coe (by linarith)]

theorem isLocalDiffeomorphAt_embed (b : Bool) {w : B.W.carrier} (hw : coord B w ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (embed B χ b) w := by
  obtain ⟨p, hp, rfl⟩ := exists_polar_eq B hw
  have hc : Continuous fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
      q.1.1 0 := Manifold.continuous_halfLineCoord.comp continuous_fst
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_polar B hp)
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((isLocalDiffeomorphAt_height b (I := 𝓡 2) hp).comp _ _ (χ.symm.isLocalDiffeomorph _)) ?_)
  exact eventually_of_mem ((isOpen_lt hc continuous_const).mem_nhds hp) fun q hq =>
    (embed_polar B χ b hq).symm

theorem injOn_embed (b : Bool) : InjOn (embed B χ b) {w | coord B w ≠ 0} := by
  intro w hw w' hw' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (χ.symm.injective h)
  have h3 := congrArg Subtype.val h1
  simp only [] at h2
  rw [projIcc_of_mem _ (height_mem_Icc (norm_nonneg _) (norm_coord_le B w)),
    projIcc_of_mem _ (height_mem_Icc (norm_nonneg _) (norm_coord_le B w'))] at h3
  have h4 := injOn_height b ⟨norm_nonneg _, (norm_coord_le B w).trans_lt (by norm_num)⟩
    ⟨norm_nonneg _, (norm_coord_le B w').trans_lt (by norm_num)⟩ h3
  rw [← point_coord B w, ← point_coord B w']
  congr 1
  have h5 := congrArg (fun x => ‖coord B w‖ • (x.1 : EuclideanSpace ℝ (Fin 3))) h2
  simp only [coe_dir hw] at h5
  rw [h4, coe_dir hw', smul_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw'), one_smul,
    one_smul] at h5
  exact h5

/-- The two maps agree on the ball charts, up to the inversion in the unit sphere. -/
theorem embed_ballChart {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    embed B χ false (ballChart B x) =
      embed B χ true (ballChart B (EuclideanGeometry.inversion 0 1 x)) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hs : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have hinv : EuclideanGeometry.inversion 0 1 x = (‖x‖ ^ 2)⁻¹ • x := by
    simp [EuclideanGeometry.inversion]
  have hinvn : ‖EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := by
    rw [hinv, norm_smul, norm_inv, norm_pow, norm_norm, pow_two, mul_inv, mul_assoc,
      inv_mul_cancel₀ hn, mul_one]
  have hsq : ∀ y : EuclideanSpace ℝ (Fin 3), ‖coord B (ballChart B y)‖ ^ 2 =
      1 / 4 * (‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) := fun y => by
    rw [coord_ballChart, univBall_eq_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    ring
  have hle : ∀ y : EuclideanSpace ℝ (Fin 3), ‖coord B (ballChart B y)‖ ≤ 1 / 2 := fun y => by
    rw [coord_ballChart]
    exact (norm_univBall_lt y).le
  have hdir : ∀ y : EuclideanSpace ℝ (Fin 3), y ≠ 0 → dir (coord B (ballChart B y)) = dir y := by
    intro y hy
    have h := dir_smul_coe (c := 1 / 2 * (√(1 + ‖y‖ ^ 2))⁻¹ * ‖y‖)
      (by have := norm_pos_iff.2 hy; positivity) (dir y)
    rwa [coe_dir hy, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), mul_one,
      ← univBall_eq_smul, ← coord_ballChart B] at h
  have hdir' : dir (EuclideanGeometry.inversion 0 1 x) = dir x := by
    have h := dir_smul_coe (c := (‖x‖ ^ 2)⁻¹ * ‖x‖) (by positivity) (dir x)
    rwa [coe_dir hx, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one, ← hinv] at h
  have hinv0 : EuclideanGeometry.inversion 0 1 x ≠ 0 := by
    rw [← norm_ne_zero_iff, hinvn]
    exact inv_ne_zero hn
  rw [embed, embed, hdir x hx, hdir _ hinv0, hdir']
  congr 3
  simp only [height, if_true, if_false, Bool.false_eq_true]
  rw [radialHeight_of_le (hle _), radialHeight_of_le (hle _), hsq, hsq, hinvn]
  field_simp
  ring

/-- The image of the ball without its centre. -/
theorem image_embed (b : Bool) : embed B χ b '' {w | coord B w ≠ 0} =
    {y | (if b then 1 - ((χ y).1 : ℝ) else (χ y).1) < 5 / 8} := by
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : coord B w ≠ 0 := hw
    have h := strictAntiOn_radialHeight ⟨le_rfl, by norm_num⟩
      ⟨norm_nonneg _, (norm_coord_le B w).trans_lt (by norm_num)⟩ (norm_pos_iff.2 hw')
    rw [radialHeight_of_le (s := 0) (by norm_num), zero_pow two_ne_zero, sub_zero] at h
    show (if b then 1 - ((χ (embed B χ b w)).1 : ℝ) else (χ (embed B χ b w)).1) < 5 / 8
    rw [embed, χ.apply_symm_apply,
      projIcc_of_mem _ (height_mem_Icc (norm_nonneg _) (norm_coord_le B w))]
    cases b <;> simpa [height] using h
  · intro hy
    obtain ⟨h0, h1⟩ := (χ y).1.2
    set h : ℝ := if b then 1 - ((χ y).1 : ℝ) else (χ y).1 with hh
    have hh0 : 0 ≤ h := by
      cases b
      · exact h0
      · exact sub_nonneg.2 h1
    have hy' : h < 5 / 8 := hy
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ : h ∈ radialHeight '' Icc 0 1 := by
      refine intermediate_value_Icc' zero_le_one
        (contDiffOn_radialHeight.continuousOn.mono fun s hs => hs.2.trans_lt (by norm_num)) ⟨?_, ?_⟩
      · rwa [radialHeight_one]
      · rw [radialHeight_of_le (s := 0) (by norm_num), zero_pow two_ne_zero, sub_zero]
        exact hy'.le
    have hs0' : 0 < s := by
      refine lt_of_le_of_ne hs0 ?_
      rintro rfl
      rw [radialHeight_of_le (s := 0) (by norm_num), zero_pow two_ne_zero, sub_zero] at hs
      exact hy'.ne' hs
    have hn : ‖s • ((χ y).2.1 : EuclideanSpace ℝ (Fin 3))‖ = s := by
      rw [norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg hs0]
    have hc := coord_point B (x := s • ((χ y).2.1 : EuclideanSpace ℝ (Fin 3))) (hn.trans_le hs1)
    refine ⟨point B (s • ((χ y).2.1 : EuclideanSpace ℝ (Fin 3))), ?_, ?_⟩
    · show coord B _ ≠ 0
      rw [hc, ← norm_ne_zero_iff, hn]
      exact hs0'.ne'
    · rw [embed, hc, hn, dir_smul_coe hs0', ← χ.symm_apply_apply y]
      congr 1
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [projIcc_of_mem _ (height_mem_Icc hs0 hs1), χ.symm_apply_apply]
        cases b
        · simp only [height, hs, hh, if_false, Bool.false_eq_true]
        · simp only [height, hs, hh, if_true]
          ring
      · rw [χ.symm_apply_apply]

theorem compl_ballChart_zero : ({ballChart B 0}ᶜ : Set B.W.carrier) = {w | coord B w ≠ 0} := by
  have h0 : coord B (ballChart B 0) = 0 := by
    rw [coord_ballChart, univBall_eq_smul, smul_zero]
  ext w
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · rw [mem_singleton_iff.1 h, h0]
  · exact (point_coord B w).symm.trans ((congrArg (point B) (h.trans h0.symm)).trans
      (point_coord B _))

theorem image_ballChart_compl :
    ballChart B '' {0}ᶜ = {w | coord B w ≠ 0 ∧ ‖coord B w‖ < 1 / 2} := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(compl_ballChart_zero B).subset fun h => hx ((isBall_ballChart B).2.1 h), ?_⟩
    rw [coord_ballChart]
    exact norm_univBall_lt x
  · rintro ⟨hw, hw'⟩
    have h := (OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3))
      (one_half_pos (α := ℝ))).superset (mem_ball_zero_iff.2 hw')
    obtain ⟨x, -, hx⟩ := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3))
      (1 / 2)).surjOn h
    have hxw : ballChart B x = w := by rw [ballChart, hx, point_coord]
    refine ⟨x, ?_, hxw⟩
    rintro rfl
    exact (compl_ballChart_zero B).superset hw hxw.symm

/-- The two balls without their centres make up the cylinder. -/
theorem isGluing_embed [IsManifold (𝓡∂ (2 + 1)) ∞ Y] {o : Manifold.Orientation (𝓡∂ (2 + 1)) Y}
    (h₀ : ∃ w, coord B w ≠ 0 ∧ (-B.W.orientation).PreservesAt o (embed B χ false) w)
    (h₁ : ∃ w, coord B w ≠ 0 ∧ B.W.orientation.PreservesAt o (embed B χ true) w) :
    IsSphereSum.IsGluing (-B.W.orientation) B.W.orientation o (ballChart B) (ballChart B)
      (embed B χ false) (embed B χ true) := by
  have hmem : ∀ {w}, w ≠ ballChart B 0 → coord B w ≠ 0 := fun h =>
    (compl_ballChart_zero B).subset h
  obtain ⟨w₀, hw₀, h₀⟩ := h₀
  obtain ⟨w₁, hw₁, h₁⟩ := h₁
  refine ⟨?_, isBall_ballChart B, fun x => isLocalDiffeomorphAt_embed B χ false (hmem x.2), ?_,
    fun x => isLocalDiffeomorphAt_embed B χ true (hmem x.2), ?_, fun x hx => ?_, fun x hx => ?_, ?_,
    ?_, fun x hx => embed_ballChart B χ hx⟩
  · rw [Manifold.Orientation.neg_neg]
    exact isBall_ballChart B
  · rw [compl_ballChart_zero]
    exact injOn_embed B χ false
  · rw [compl_ballChart_zero]
    exact injOn_embed B χ true
  · exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_coord_ne_zero B) (fun y hy => isLocalDiffeomorphAt_embed B χ false hy) hw₀
      (hmem hx)
  · exact h₁.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_coord_ne_zero B) (fun y hy => isLocalDiffeomorphAt_embed B χ true hy) hw₁
      (hmem hx)
  · rw [compl_ballChart_zero, image_embed, image_embed]
    refine eq_univ_of_forall fun y => ?_
    by_cases h : ((χ y).1 : ℝ) < 5 / 8
    · exact Or.inl h
    · refine Or.inr (show 1 - ((χ y).1 : ℝ) < 5 / 8 from ?_)
      linarith
  · rw [compl_ballChart_zero, image_embed B χ true, image_ballChart_compl]
    ext y
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h2⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      have h2' : 1 - ((χ (embed B χ false w)).1 : ℝ) < 5 / 8 := h2
      rw [embed, χ.apply_symm_apply,
        projIcc_of_mem _ (height_mem_Icc (norm_nonneg _) (norm_coord_le B w))] at h2'
      by_contra h
      have h3 := strictAntiOn_radialHeight.antitoneOn (a := 1 / 2) ⟨by norm_num, by norm_num⟩
        ⟨norm_nonneg _, (norm_coord_le B w).trans_lt (by norm_num)⟩ (not_lt.1 h)
      rw [radialHeight_of_le le_rfl] at h3
      have h4 : 1 - radialHeight ‖coord B w‖ < 5 / 8 := h2'
      linarith
    · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, ?_⟩
      show 1 - ((χ (embed B χ false w)).1 : ℝ) < 5 / 8
      rw [embed, χ.apply_symm_apply,
        projIcc_of_mem _ (height_mem_Icc (norm_nonneg _) (norm_coord_le B w))]
      show 1 - radialHeight ‖coord B w‖ < 5 / 8
      rw [radialHeight_of_le hw'.le]
      nlinarith [norm_nonneg (coord B w)]

end Embed

end Published5.CylinderBalls
