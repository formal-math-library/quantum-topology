/-
Blowing down a round circle of framing plus or minus one keeps the presented class.
-/
import Canon.Lemmas.StatementNotions.BlowDown.Chart
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Confine
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PresentedExists
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentationTubes

/-!
# Blowing down a round circle

A framed tangle with standard ends has a horizontal round circle framed `±1` in its box, and the
other components avoid a shell about the wall of the cylinder over it.  The twist of the cube
along the disc of the circle carries tubes of the other components to tubes of their image under
the twist of the box, and the new solid torus fills the tube of the circle: both tangles present
one class.

## Main definitions

* `StatementNotions.BlowDown.SameSurgery`: surgery on two framed tangles gives one tangle.
* `StatementNotions.BlowDown.RingFits`: the box has room for the cylinder over the circle.
* `StatementNotions.BlowDown.cubeTwist`: the twist of the cube.

## Main results

* `StatementNotions.BlowDown.sameSurgery_dropCircle`
-/

open Set Filter Topology Metric
open scoped ContDiff
open FiniteTypeFoundations

noncomputable section

namespace StatementNotions.BlowDown

variable {g f k : ℕ}

/-- Surgery on two framed tangles gives one tangle: some results of surgery are homeomorphic with
the same parametrisations of the boundary and of the tubes. -/
def SameSurgery {k' : ℕ} (S : FramedTangleB (g + f) k) (S' : FramedTangleB (g + f) k') : Prop :=
  ∃ (B B' : BottomTopTangle g f) (F : B.carrier ≃ₜ B'.carrier), IsSurgeryOn S B ∧
    IsSurgeryOn S' B' ∧ (∀ q, F (B.param q) = B'.param q) ∧ ∀ a p, F (B.tube a p) = B'.tube a p

/-- The cylinder over the circle, with its shell, lies in the box. -/
structure RingFits {a c : ℕ} (T : TangleB a c) (x₀ r z₀ h : ℝ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- The half height is positive. -/
  half_pos : 0 < h
  /-- There is room on the left. -/
  left : 4 * r / 3 < x₀
  /-- There is room on the right. -/
  right : x₀ + 4 * r / 3 < T.width
  /-- There is room in depth. -/
  depth : 4 * r / 3 < 1
  /-- There is room below. -/
  below : 2 * h < z₀
  /-- There is room above. -/
  above : z₀ + 2 * h < T.height

/-- The point of the cube over a point of the model of the ring. -/
def cubePoint (T : TangleB (g + f) k) (ε : ℤ) (x₀ r z₀ h : ℝ) (q : Space) : Space :=
  boxToCube T (modelPoint ε x₀ r z₀ h q)

/-- The point of the model over a point of the cube. -/
def cubeModel (T : TangleB (g + f) k) (ε : ℤ) (x₀ r z₀ h : ℝ) (x : Space) : Space :=
  modelCoord ε x₀ r z₀ h (cubeCoords T x)

/-- The twist of the cube along the disc of the circle. -/
def cubeTwist (T : TangleB (g + f) k) (ε : ℤ) (x₀ r z₀ h : ℝ) (x : Space) : Space :=
  cubePoint T ε x₀ r z₀ h (coreTwist (cubeModel T ε x₀ r z₀ h x))

/-- The solid torus which fills the tube of the circle. -/
def torusPoint (T : TangleB (g + f) k) (ε : ℤ) (x₀ r z₀ h : ℝ)
    (p : Circle × closedBall (0 : ℂ) 1) : Space :=
  cubePoint T ε x₀ r z₀ h (blowDownTorus (Circle.exp (-(Real.pi / 2)) * p.1, p.2))

/-- The part of the cube over the shell. -/
def cubeZone (T : TangleB (g + f) k) (ε : ℤ) (x₀ r z₀ h : ℝ) : Set Space :=
  {x | cubeModel T ε x₀ r z₀ h x ∈ rimZone}

/-- The coordinates of a point of the cube give the point back. -/
theorem boxToCube_cubeCoords (T : TangleB (g + f) k) (x : Space) :
    boxToCube T (cubeCoords T x) = x :=
  cubeCoords_injective T (cubeCoords_boxToCube T _)

/-- The tube of the ring lies in the zone about the rim. -/
theorem mem_rimZone_of_ringCoord_le {q : Space} (h : ‖ringCoord q‖ ≤ 1 / 12) : q ∈ rimZone := by
  have h1 := (Complex.abs_re_le_norm (ringCoord q)).trans h
  have h2 := abs_le.1 ((Complex.abs_im_le_norm (ringCoord q)).trans h)
  simp [ringCoord] at h1 h2
  have hs := Real.sq_sqrt (show 0 ≤ q 0 ^ 2 + q 2 ^ 2 by positivity)
  exact ⟨by nlinarith [h2.1], by nlinarith [h2.2], h1.trans (by norm_num)⟩

/-- The twist of the model keeps the zone about the rim. -/
theorem coreTwist_mem_rimZone_iff (q : Space) : coreTwist q ∈ rimZone ↔ q ∈ rimZone := by
  simp only [rimZone, mem_ofPred_eq, (coreTwist_radius q).1, (coreTwist_radius q).2]

section Cube

variable {T : TangleB (g + f) k} {ε : ℤ} {x₀ r z₀ h : ℝ}

/-- The chart of the cube and its inverse, on the model. -/
theorem cubeModel_cubePoint (hε : ε = 1 ∨ ε = -1) (hr : r ≠ 0) (hh : h ≠ 0) (q : Space) :
    cubeModel T ε x₀ r z₀ h (cubePoint T ε x₀ r z₀ h q) = q := by
  rw [cubeModel, cubePoint, cubeCoords_boxToCube, modelCoord_modelPoint hε hr hh]

/-- The chart of the cube and its inverse, on the cube. -/
theorem cubePoint_cubeModel (hε : ε = 1 ∨ ε = -1) (hr : r ≠ 0) (hh : h ≠ 0) (x : Space) :
    cubePoint T ε x₀ r z₀ h (cubeModel T ε x₀ r z₀ h x) = x := by
  rw [cubeModel, cubePoint, modelPoint_modelCoord hε hr hh, boxToCube_cubeCoords]

/-- The chart of the cube is smooth. -/
theorem contDiff_cubePoint : ContDiff ℝ ∞ (cubePoint T ε x₀ r z₀ h) := by
  unfold cubePoint
  simp only [boxToCube_eq]
  exact ((boxLinear T).contDiff.comp contDiff_modelPoint).add contDiff_const

/-- The inverse of the chart of the cube is smooth. -/
theorem contDiff_cubeModel : ContDiff ℝ ∞ (cubeModel T ε x₀ r z₀ h) :=
  contDiff_modelCoord.comp (contDiff_cubeCoords T)

/-- The twist of the cube is smooth off the shell. -/
theorem contDiffAt_cubeTwist {x : Space} (hx : x ∉ cubeZone T ε x₀ r z₀ h) :
    ContDiffAt ℝ ∞ (cubeTwist T ε x₀ r z₀ h) x :=
  contDiff_cubePoint.contDiffAt.comp x
    ((contDiffAt_coreTwist hx).comp x contDiff_cubeModel.contDiffAt)

/-- The new solid torus is continuous. -/
theorem continuous_torusPoint (T : TangleB (g + f) k) {ε : ℤ} {x₀ r z₀ h : ℝ} :
    Continuous (torusPoint T ε x₀ r z₀ h) :=
  contDiff_cubePoint.continuous.comp (continuous_blowDownTorus.comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd))

variable (hε : ε = 1 ∨ ε = -1) (hfit : RingFits T x₀ r z₀ h)

include hε hfit

/-- The twist of the cube read in the model. -/
theorem cubeModel_cubeTwist (x : Space) :
    cubeModel T ε x₀ r z₀ h (cubeTwist T ε x₀ r z₀ h x) =
      coreTwist (cubeModel T ε x₀ r z₀ h x) :=
  cubeModel_cubePoint hε hfit.radius_pos.ne' hfit.half_pos.ne' _

/-- The twist of the cube keeps the shell. -/
theorem cubeTwist_mem_cubeZone_iff (x : Space) :
    cubeTwist T ε x₀ r z₀ h x ∈ cubeZone T ε x₀ r z₀ h ↔ x ∈ cubeZone T ε x₀ r z₀ h := by
  rw [cubeZone, mem_ofPred_eq, cubeModel_cubeTwist hε hfit, coreTwist_mem_rimZone_iff]
  rfl

/-- The twist of the cube is injective. -/
theorem cubeTwist_injective : Function.Injective (cubeTwist T ε x₀ r z₀ h) := fun x y e => by
  have := congrArg (cubeModel T ε x₀ r z₀ h) e
  rw [cubeModel_cubeTwist hε hfit, cubeModel_cubeTwist hε hfit] at this
  rw [← cubePoint_cubeModel (T := T) (x₀ := x₀) (z₀ := z₀) hε hfit.radius_pos.ne'
    hfit.half_pos.ne' x, coreTwist_injective this,
    cubePoint_cubeModel hε hfit.radius_pos.ne' hfit.half_pos.ne']

/-- The twist of the cube is surjective. -/
theorem exists_cubeTwist_eq (x : Space) : ∃ y, cubeTwist T ε x₀ r z₀ h y = x := by
  obtain ⟨q, hq⟩ := exists_coreTwist_eq (cubeModel T ε x₀ r z₀ h x)
  refine ⟨cubePoint T ε x₀ r z₀ h q, ?_⟩
  rw [cubeTwist, cubeModel_cubePoint hε hfit.radius_pos.ne' hfit.half_pos.ne', hq,
    cubePoint_cubeModel hε hfit.radius_pos.ne' hfit.half_pos.ne']

/-- A point of the model over a radius at most `2/3` and a depth at most `1/6` is inside. -/
theorem cubePoint_mem_openCube {q : Space} (h0 : q 0 ^ 2 + q 2 ^ 2 ≤ 4 / 9)
    (h1 : |q 1| ≤ 1 / 6) : cubePoint T ε x₀ r z₀ h q ∈ openCube := by
  obtain ⟨hr, hh, a, b, c, d, e⟩ := hfit
  have h2 := abs_le_of_sq_le_sq' (show q 0 ^ 2 ≤ (2 / 3) ^ 2 by nlinarith) (by norm_num)
  have h3 := abs_le_of_sq_le_sq' (show q 2 ^ 2 ≤ (2 / 3) ^ 2 by nlinarith) (by norm_num)
  have h4 : |(ε : ℝ) * (12 * h * q 1)| ≤ 2 * h := by
    have : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [abs_mul, this, one_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 12 * h)]
    nlinarith
  have h4' := abs_le.1 h4
  refine boxToCube_mem_openCube _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [modelPoint] <;> nlinarith

/-- Off the cylinder, hence off the open cube, the twist keeps every point. -/
theorem cubeTwist_eq_self {x : Space} (hx : x ∉ openCube) : cubeTwist T ε x₀ r z₀ h x = x := by
  have hcase : 1 / 4 < cubeModel T ε x₀ r z₀ h x 0 ^ 2 + cubeModel T ε x₀ r z₀ h x 2 ^ 2 ∨
      1 / 12 < |cubeModel T ε x₀ r z₀ h x 1| := by
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    refine hx ?_
    rw [← cubePoint_cubeModel (T := T) (x₀ := x₀) (z₀ := z₀) hε hfit.radius_pos.ne'
      hfit.half_pos.ne' x]
    exact cubePoint_mem_openCube hε hfit (by linarith [hn.1]) (by linarith [hn.2])
  rw [cubeTwist, ((eventuallyEq_coreTwist _).2 hcase).self_of_nhds]
  exact cubePoint_cubeModel hε hfit.radius_pos.ne' hfit.half_pos.ne' x

/-- The twist keeps the open cube. -/
theorem cubeTwist_mem_openCube_iff (x : Space) :
    cubeTwist T ε x₀ r z₀ h x ∈ openCube ↔ x ∈ openCube := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩ <;> by_contra hn
  · exact hn (cubeTwist_eq_self hε hfit hn ▸ hm)
  · have e := cubeTwist_eq_self hε hfit hn
    rw [cubeTwist_injective hε hfit e] at hn
    exact hn hm

/-- The twist keeps the closed cube. -/
theorem cubeTwist_mem_cube_iff (x : Space) :
    cubeTwist T ε x₀ r z₀ h x ∈ standardCube ↔ x ∈ standardCube := by
  by_cases hx : x ∈ openCube
  · exact iff_of_true (openCube_subset_standardCube ((cubeTwist_mem_openCube_iff hε hfit x).2 hx))
      (openCube_subset_standardCube hx)
  · rw [cubeTwist_eq_self hε hfit hx]

/-- The shell is compact. -/
theorem isCompact_cubeZone : IsCompact (cubeZone T ε x₀ r z₀ h) := by
  have hsub : cubeZone T ε x₀ r z₀ h ⊆ standardCube := fun x hx => by
    rw [← cubePoint_cubeModel (T := T) (x₀ := x₀) (z₀ := z₀) hε hfit.radius_pos.ne'
      hfit.half_pos.ne' x]
    exact openCube_subset_standardCube (cubePoint_mem_openCube hε hfit hx.2.1 hx.2.2)
  refine (isCompact_iff_compactSpace.2 inferInstance : IsCompact standardCube).of_isClosed_subset
    ?_ hsub
  refine IsClosed.preimage contDiff_cubeModel.continuous ?_
  have h1 : Continuous fun q : Space => q 0 ^ 2 + q 2 ^ 2 := by fun_prop
  have h2 : Continuous fun q : Space => |q 1| := by fun_prop
  exact (isClosed_le continuous_const h1).inter
    ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const))

/-- Off the shell the twist of the cube is that of the box. -/
theorem cubeTwist_boxToCube {p : ℝ × ℝ × ℝ} (hp : p ∉ ringZone x₀ r z₀ h) :
    boxToCube T p ∉ cubeZone T ε x₀ r z₀ h ∧
    cubeTwist T ε x₀ r z₀ h (boxToCube T p) =
        boxToCube T (ringTwist x₀ r z₀ h (-ε) p) ∧
      DifferentiableAt ℝ (ringTwist x₀ r z₀ h (-ε)) p ∧
      ∀ v, fderiv ℝ (cubeTwist T ε x₀ r z₀ h) (boxToCube T p) (boxToCubeLinear T v) =
        boxToCubeLinear T (fderiv ℝ (ringTwist x₀ r z₀ h (-ε)) p v) := by
  have hr := hfit.radius_pos
  have hh := hfit.half_pos
  have hm : modelCoord ε x₀ r z₀ h p ∉ rimZone :=
    mt (modelCoord_mem_rimZone_iff hε hr hh p).1 hp
  have hout : boxToCube T p ∉ cubeZone T ε x₀ r z₀ h := by
    rw [cubeZone, mem_ofPred_eq, cubeModel, cubeCoords_boxToCube]
    exact hm
  have he := ringTwist_eventuallyEq hε hr hh hp
  have hd : DifferentiableAt ℝ (ringTwist x₀ r z₀ h (-ε)) p :=
    ((contDiff_modelPoint.contDiffAt.comp p ((contDiffAt_coreTwist hm).comp p
      contDiff_modelCoord.contDiffAt)).differentiableAt (by simp)).congr_of_eventuallyEq he
  have hcomp : cubeTwist T ε x₀ r z₀ h ∘ boxToCube T =ᶠ[𝓝 p]
      boxToCube T ∘ ringTwist x₀ r z₀ h (-ε) := by
    filter_upwards [he] with x hx
    simp only [Function.comp_apply, cubeTwist, cubePoint, cubeModel, cubeCoords_boxToCube, hx]
  have hL : ∀ q, HasFDerivAt (boxToCube T) (boxLinear T) q := fun q => by
    rw [funext (boxToCube_eq T)]
    exact (boxLinear T).hasFDerivAt.add_const _
  refine ⟨hout, hcomp.self_of_nhds, hd, fun v => ?_⟩
  have h1 := (((contDiffAt_cubeTwist hout).differentiableAt (by simp)).hasFDerivAt.comp p
    (hL p)).fderiv
  have h2 := ((hL _).comp p hd.hasFDerivAt).fderiv
  rw [hcomp.fderiv_eq, h2] at h1
  simpa [boxLinear_apply] using (congrArg (fun L => L v) h1).symm

/-- The open tube of the circle is the set near the ring. -/
theorem mem_modelTube_image_iff (x : Space) :
    x ∈ (fun p => cubePoint T ε x₀ r z₀ h (modelTube p)) '' {p | ‖p.2‖ < 1} ↔
      ‖ringCoord (cubeModel T ε x₀ r z₀ h x)‖ < 1 / 12 := by
  rw [← mem_openRingTube_iff]
  constructor
  · rintro ⟨⟨t, w⟩, hw, rfl⟩
    exact ⟨(t, -Complex.I * w), by simpa using hw,
      (cubeModel_cubePoint hε hfit.radius_pos.ne' hfit.half_pos.ne' _).symm⟩
  · rintro ⟨⟨t, w⟩, hw, e⟩
    refine ⟨(t, Complex.I * w), by simpa using hw, ?_⟩
    show cubePoint T ε x₀ r z₀ h (ringTwistTube (t, -Complex.I * (Complex.I * w))) = x
    rw [show -Complex.I * (Complex.I * w) = w by linear_combination -w * Complex.I_mul_I, e,
      cubePoint_cubeModel hε hfit.radius_pos.ne' hfit.half_pos.ne']

omit hε hfit in
/-- The twist of the cube is continuous off the open tube of the circle. -/
theorem continuousOn_cubeTwist :
    ContinuousOn (cubeTwist T ε x₀ r z₀ h)
      {x | 1 / 12 ≤ ‖ringCoord (cubeModel T ε x₀ r z₀ h x)‖} :=
  contDiff_cubePoint.continuous.comp_continuousOn
    (continuousOn_coreTwist.comp contDiff_cubeModel.continuous.continuousOn fun _ hx => hx)

end Cube

/-- The tube of the circle has period one. -/
theorem modelTube_add_one (t : ℝ) (w : ℂ) : modelTube (t + 1, w) = modelTube (t, w) := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [modelTube, ringTwistTube, ringTube, mul_add, Circle.exp_add, Circle.exp_two_pi]

/-- Halving the tubes of the circles, which makes them periodic on the discs of radius four. -/
theorem exists_halved {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
    {J : Fin k → ℝ × ℂ → Space} (hT : AreTubesOf S K J) :
    ∃ J', AreTubesOf S K J' ∧ (∀ l t w, ‖w‖ ≤ 4 → J' l (t + 1, w) = J' l (t, w)) ∧
      tubeSet K J' ⊆ tubeSet K J := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := id hT
  have hw : ∀ {w : ℂ} {c : ℝ}, ‖w‖ ≤ 2 * c → ‖(1 / 2 : ℝ) • w‖ ≤ c := fun {w c} h => by
    rw [norm_smul]; norm_num; linarith
  have hw2 : ∀ {w : ℂ}, ‖w‖ ≤ 2 → ‖(1 / 2 : ℝ) • w‖ ≤ 2 := fun h => hw (h.trans (by norm_num))
  refine ⟨fun l p => J l (p.1, (1 / 2 : ℝ) • p.2), ⟨a1, fun l => (a2 l).thin contDiff_const
    fun _ => by norm_num, a3, a4, fun l t w h => a5 l t _ (hw2 h), a6, ?_,
    fun a l t w t' w' ht h h' => a8 a l t w t' _ ht h (hw2 h')⟩,
    fun l t w h => (a5 l t _ (hw (c := 2) (by linarith))).2, ?_⟩
  · rintro ⟨i, t, w⟩ ⟨ht, h⟩ ⟨i', t', w'⟩ ⟨ht', h'⟩ e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj (a7 (x₁ := (i, t, (1 / 2 : ℝ) • w)) ⟨ht, hw2 h⟩
      (x₂ := (i', t', (1 / 2 : ℝ) • w')) ⟨ht', hw2 h'⟩ e)
    obtain ⟨rfl, e''⟩ := Prod.mk.inj e'
    rw [smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) e'']
  · rintro q (hq | hq)
    · exact Or.inl hq
    · obtain ⟨l, ⟨t, w⟩, ⟨ht, h⟩, rfl⟩ := mem_iUnion.1 hq
      exact hT.mem_tubeSet_circle l t (hw2 (mem_closedBall_zero_iff.1 h))

variable {R : FramedTangleB (g + f) (k + 1)} {R' : FramedTangleB (g + f) k} {j : Fin (k + 1)}
  {ε : ℤ} {x₀ r z₀ h : ℝ} (hε : ε = 1 ∨ ε = -1) (hfit : RingFits R.toTangleB x₀ r z₀ h)

include hε hfit

omit hε in
/-- The rest of the tangle has the same box. -/
theorem RingFits.drop : RingFits (dropCircle R j).toTangleB x₀ r z₀ h :=
  ⟨hfit.1, hfit.2, hfit.3, hfit.4, hfit.5, hfit.6, hfit.7⟩

omit hfit in
/-- The tube of the round circle. -/
theorem isTubeAlong_cubePoint_modelTube (hc : ∀ t, R.circle j t = ringPoint x₀ r z₀ t)
    (hv : ∀ t, R.circleFrame j t = ringField r (6 * h) ε t) :
    IsTubeAlong (fun t => boxToCube R.toTangleB (R.circle j t))
      (fun t => boxToCubeLinear R.toTangleB (R.circleFrame j t)) univ
      fun p => cubePoint (dropCircle R j).toTangleB ε x₀ r z₀ h (modelTube p) := by
  refine ⟨contDiff_cubePoint.comp contDiff_modelTube, fun t _ => ⟨?_, 1 / 6, 0, by norm_num, ?_⟩⟩
  · show boxToCube _ (modelPoint ε x₀ r z₀ h (modelTube (t, 0))) = _
    simp only [modelPoint_modelTube, hc]
    rfl
  · set T := (dropCircle R j).toTangleB
    set P := modelPoint ε x₀ r z₀ h
    have hP : ∀ q, HasFDerivAt P (fderiv ℝ P q) q := fun q =>
      (contDiff_modelPoint.differentiable (by simp) _).hasFDerivAt
    have h1 : HasFDerivAt (fun q => boxToCube T (P q))
        ((boxLinear T).comp (fderiv ℝ P (modelTube (t, 0)))) (modelTube (t, 0)) := by
      simp only [boxToCube_eq]
      exact ((boxLinear _).hasFDerivAt.comp _ (hP _)).add_const _
    have h2 : HasFDerivAt modelTube _ (t, 0) :=
      (contDiff_modelTube.differentiable (by simp) _).hasFDerivAt
    rw [show (fun p => cubePoint T ε x₀ r z₀ h (modelTube p)) =
        (fun q => boxToCube T (P q)) ∘ modelTube from rfl, (h1.comp (t, 0) h2).fderiv,
      zero_smul, add_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [hv]
    rw [← boxLinear_apply, ← map_smul, show boxLinear R.toTangleB = boxLinear T from rfl,
      ← modelVec_fderiv_modelTube hε t]
    congr 1
    set u := fderiv ℝ modelTube (t, 0) (0, 1)
    rw [← ((contDiff_modelPoint.differentiable (by simp)) _).lineDeriv_eq_fderiv, lineDeriv]
    refine HasDerivAt.deriv ?_
    simp only [modelPoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
    · simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (u 0)).const_add _).const_mul
        (2 * r)).const_add x₀
    · simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (u 2)).const_add _).const_mul (2 * r)
    · simpa using (((((hasDerivAt_id' (0 : ℝ)).mul_const (u 1)).const_add _).const_mul
        (12 * h)).const_mul (ε : ℝ)).const_sub z₀

/-- Tubes off the shell and the tube of the circle are tubes of the whole tangle. -/
theorem areTubesOf_insertNth (hc : ∀ t, R.circle j t = ringPoint x₀ r z₀ t)
    (hv : ∀ t, R.circleFrame j t = ringField r (6 * h) ε t)
    {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}
    (hT : AreTubesOf (dropCircle R j) K J)
    (hdisj : Disjoint (tubeSet K J) (cubeZone (dropCircle R j).toTangleB ε x₀ r z₀ h)) :
    AreTubesOf R K (j.insertNth (α := fun _ => ℝ × ℂ → Space)
      (fun p => cubePoint (dropCircle R j).toTangleB ε x₀ r z₀ h (modelTube p)) J) := by
  have hfit' := hfit.drop (j := j)
  set T := (dropCircle R j).toTangleB
  set L := fun p => cubePoint T ε x₀ r z₀ h (modelTube p)
  set I := j.insertNth (α := fun _ => ℝ × ℂ → Space) L J
  have hIj : I j = L := Fin.insertNth_apply_same (α := fun _ => ℝ × ℂ → Space) j L J
  have hIs : ∀ l, I (j.succAbove l) = J l := fun l =>
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ × ℂ → Space) j L J l
  have hmodel : ∀ p, cubeModel T ε x₀ r z₀ h (L p) = modelTube p := fun p =>
    cubeModel_cubePoint hε hfit'.radius_pos.ne' hfit'.half_pos.ne' _
  have hL : ∀ t w, ‖w‖ ≤ 2 → L (t, w) ∈ cubeZone T ε x₀ r z₀ h := fun t w hw => by
    rw [cubeZone, mem_ofPred_eq, hmodel]
    exact ringTwistTube_mem_rimZone t (by simpa using hw)
  have hnot : ∀ x ∈ tubeSet K J, x ∉ cubeZone T ε x₀ r z₀ h := fun x hx =>
    disjoint_left.1 hdisj hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := id hT
  refine ⟨a1, (Fin.forall_iff_succAbove j).2 ⟨?_, fun l => ?_⟩, a3, a4,
    (Fin.forall_iff_succAbove j).2 ⟨fun t w hw => ?_, fun l t w hw => ?_⟩, a6, ?_, ?_⟩
  · rw [hIj]; exact isTubeAlong_cubePoint_modelTube hε hc hv
  · rw [hIs]; exact a2 l
  · simp only [hIj]
    refine ⟨?_, by simp only [L, modelTube_add_one]⟩
    rw [← cubePoint_cubeModel (T := T) (x₀ := x₀) (z₀ := z₀) hε hfit'.radius_pos.ne'
      hfit'.half_pos.ne' (L (t, w))]
    exact cubePoint_mem_openCube hε hfit' (hL t w hw).2.1 (hL t w hw).2.2
  · simp only [hIs]; exact a5 l t w hw
  · rintro ⟨i, t, w⟩ ⟨ht, hw⟩ ⟨i', t', w'⟩ ⟨ht', hw'⟩ e
    rcases Fin.eq_self_or_eq_succAbove j i with hi | ⟨l, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove j i' with hi' | ⟨l', rfl⟩
    · subst hi hi'
      simp only [hIj] at e
      replace e := congrArg (cubeModel T ε x₀ r z₀ h) e
      rw [hmodel, hmodel] at e
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj (ringTwistTube_injOn (x₁ := (t, -Complex.I * w))
        (x₂ := (t', -Complex.I * w')) ⟨ht, by simpa using hw⟩ ⟨ht', by simpa using hw'⟩ e)
      exact Prod.ext rfl (Prod.ext e₁ (mul_left_cancel₀ (by simp) e₂))
    · subst hi
      simp only [hIj, hIs] at e
      exact absurd (e ▸ hL t w hw) (hnot _ (hT.mem_tubeSet_circle l' t' hw'))
    · subst hi'
      simp only [hIj, hIs] at e
      exact absurd (e.symm ▸ hL t' w' hw') (hnot _ (hT.mem_tubeSet_circle l t hw))
    · simp only [hIs] at e
      obtain ⟨rfl, h'⟩ := Prod.mk.inj (a7 (x₁ := (l, t, w)) ⟨ht, hw⟩
        (x₂ := (l', t', w')) ⟨ht', hw'⟩ e)
      exact Prod.ext rfl h'
  · intro a i t w t' w' ht hw hw' e
    rcases Fin.eq_self_or_eq_succAbove j i with hi | ⟨l, rfl⟩
    · subst hi
      rw [hIj] at e
      exact hnot _ (hT.mem_tubeSet_arc a ht hw) (e ▸ hL t' w' hw')
    · rw [hIs] at e
      exact a8 a l t w t' w' ht hw hw' e

/-- The twist carries tubes off the shell to tubes of the image. -/
theorem exists_areTubesOf_twisted
    (hfree : ∀ p ∈ (dropCircle R j).carrier, p ∉ ringZone x₀ r z₀ h)
    (himg : IsImageUnder (ringTwist x₀ r z₀ h (-ε)) (dropCircle R j) R')
    {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}
    (hT : AreTubesOf (dropCircle R j) K J)
    (hdisj : Disjoint (tubeSet K J) (cubeZone (dropCircle R j).toTangleB ε x₀ r z₀ h))
    (hper : ∀ l t w, ‖w‖ ≤ 4 → J l (t + 1, w) = J l (t, w)) :
    ∃ K' J', AreTubesOf R' K' J' ∧
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 →
        K' a (t, w) = cubeTwist (dropCircle R j).toTangleB ε x₀ r z₀ h (K a (t, w))) ∧
      ∀ l t w, ‖w‖ ≤ 2 →
        J' l (t, w) = cubeTwist (dropCircle R j).toTangleB ε x₀ r z₀ h (J l (t, w)) := by
  have hfit' := hfit.drop (j := j)
  set D := dropCircle R j
  set Φ := cubeTwist D.toTangleB ε x₀ r z₀ h
  have hbox : boxToCube R'.toTangleB = boxToCube D.toTangleB ∧
      boxToCubeLinear R'.toTangleB = boxToCubeLinear D.toTangleB := by
    constructor <;> funext q <;>
      simp only [boxToCube, boxToCubeLinear, himg.size_eq.1, himg.size_eq.2]
  have hZo : IsOpen (cubeZone D.toTangleB ε x₀ r z₀ h)ᶜ :=
    (isCompact_cubeZone hε hfit').isClosed.isOpen_compl
  choose K₂ hK₂ using fun a => (exists_confined (hT.1 a).1 hZo fun t ht w hw =>
    disjoint_left.1 hdisj (hT.mem_tubeSet_arc a ht hw)).1
  choose J₂ hJ₂ using fun l => (exists_confined (hT.2.1 l).1 hZo fun t _ w hw =>
    disjoint_left.1 hdisj (hT.mem_tubeSet_circle l t hw)).2 (hper l)
  have hKe : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 → Φ (K₂ a (t, w)) = Φ (K a (t, w)) :=
    fun a t ht w hw => congrArg Φ ((hK₂ a).2.2 t ht w hw).self_of_nhds
  have hJe : ∀ l t w, ‖w‖ ≤ 2 → Φ (J₂ l (t, w)) = Φ (J l (t, w)) := fun l t w hw =>
    congrArg Φ ((hJ₂ l).2.2.2 t w hw).self_of_nhds
  have hdiff : ∀ p ∈ D.carrier,
      DifferentiableAt ℝ (ringTwist x₀ r z₀ h (-ε)) p := fun p hp =>
    (cubeTwist_boxToCube (T := D.toTangleB) hε hfit' (hfree p hp)).2.2.1
  have hinj := cubeTwist_injective (T := D.toTangleB) hε hfit'
  refine ⟨fun a => Φ ∘ K₂ a, fun l => Φ ∘ J₂ l,
    ⟨fun a => ?_, fun l => ?_, fun a w hw => ?_, fun a t ht w hw => ?_,
      fun l t w hw => ?_, ?_, ?_, fun a l t w t' w' ht hw hw' e => ?_⟩, hKe, hJe⟩
  · refine ((hT.1 a).congr (hK₂ a).1 fun t ht => (hK₂ a).2.2 t ht 0 (by simp)).map
      (fun p => contDiffAt_cubeTwist ((hK₂ a).2.1 p)) fun t ht => ?_
    obtain ⟨-, e, -, hf⟩ := cubeTwist_boxToCube hε hfit'
      (hfree _ (D.toTangleB.arc_mem_carrier (finSumFinEquiv a) ht))
    rw [hbox.1, hbox.2, deriv_boxToCube_comp _ (R'.arc_contDiff _),
      deriv_boxToCube_comp _ (D.arc_contDiff _), boxLinear_apply, boxLinear_apply, hf, hf,
      himg.deriv_arc hdiff _ ht, (himg.arc _ t ht).1, (himg.arc _ t ht).2]
    exact ⟨e.symm, rfl, rfl⟩
  · refine ((hT.2.1 l).congr (hJ₂ l).1 fun t _ => (hJ₂ l).2.2.2 t 0 (by simp)).map
      (fun p => contDiffAt_cubeTwist ((hJ₂ l).2.1 p)) fun t _ => ?_
    obtain ⟨-, e, -, hf⟩ := cubeTwist_boxToCube hε hfit'
      (hfree _ (D.toTangleB.circle_mem_carrier l t))
    rw [hbox.1, hbox.2, deriv_boxToCube_comp _ (R'.circle_contDiff _),
      deriv_boxToCube_comp _ (D.circle_contDiff _), boxLinear_apply, boxLinear_apply, hf, hf,
      himg.deriv_circle hdiff, (himg.circle _ t).1, (himg.circle _ t).2]
    exact ⟨e.symm, rfl, rfl⟩
  · obtain ⟨e0, e1⟩ := hT.2.2.1 a w hw
    constructor
    · show Φ (K₂ a (0, w)) = _
      rw [hKe a 0 (left_mem_Icc.2 zero_le_one) w hw, e0]
      exact cubeTwist_eq_self hε hfit' (mem_modelSurface_zero.1 (endPoint a false w).2).2
    · show Φ (K₂ a (1, w)) = _
      rw [hKe a 1 (right_mem_Icc.2 zero_le_one) w hw, e1]
      exact cubeTwist_eq_self hε hfit' (mem_modelSurface_zero.1 (endPoint a true w).2).2
  · show Φ (K₂ a (t, w)) ∈ _
    rw [hKe a t (Ioo_subset_Icc_self ht) w hw]
    exact (cubeTwist_mem_openCube_iff hε hfit' _).2 (hT.2.2.2.1 a t ht w hw)
  · refine ⟨?_, congrArg Φ ((hJ₂ l).2.2.1 t w)⟩
    show Φ (J₂ l (t, w)) ∈ _
    rw [hJe l t w hw]
    exact (cubeTwist_mem_openCube_iff hε hfit' _).2 (hT.2.2.2.2.1 l t w hw).1
  · rintro ⟨a, t, w⟩ ⟨ht, hw⟩ ⟨a', t', w'⟩ ⟨ht', hw'⟩ e
    simp only [Function.comp_apply, hKe a t ht w hw, hKe a' t' ht' w' hw'] at e
    exact hT.2.2.2.2.2.1 ⟨ht, hw⟩ ⟨ht', hw'⟩ (hinj e)
  · rintro ⟨l, t, w⟩ ⟨ht, hw⟩ ⟨l', t', w'⟩ ⟨ht', hw'⟩ e
    simp only [Function.comp_apply, hJe l t w hw, hJe l' t' w' hw'] at e
    exact hT.2.2.2.2.2.2.1 ⟨ht, hw⟩ ⟨ht', hw'⟩ (hinj e)
  · simp only [Function.comp_apply, hKe a t ht w hw, hJe l t' w' hw'] at e
    exact hT.2.2.2.2.2.2.2 a l t w t' w' ht hw hw' (hinj e)

omit hfit in
/-- The parallels of framing `ε` go to the meridians of the new torus. -/
theorem cubeTwist_modelTube (T : TangleB (g + f) k) (hr : r ≠ 0) (hh : h ≠ 0) (t θ : ℝ) :
    cubeTwist T ε x₀ r z₀ h (cubePoint T ε x₀ r z₀ h (modelTube (t, Circle.exp θ))) =
      cubePoint T ε x₀ r z₀ h (blowDownTorus (Circle.exp (-(Real.pi / 2)) * Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩)) := by
  rw [cubeTwist, cubeModel_cubePoint hε hr hh]
  refine congrArg _ ?_
  have hθ : -Complex.I * (Circle.exp θ : ℂ) =
      ((Circle.exp (-(Real.pi / 2) + θ) : Circle) : ℂ) := by
    rw [Circle.exp_add, Circle.coe_mul]
    congr 1
    simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
  rw [modelTube, hθ, coreTwist_of_ringCoord_le, discTwist_ringTwistTube, Circle.exp_add]
  rw [ringTwistTube_eq _ _ (Circle.norm_coe _).le, ringCoord_ringGlue, norm_div, norm_mul,
    Circle.norm_coe, Circle.norm_coe]
  norm_num

/-- The tori filled along the two families of tubes are one manifold. -/
theorem exists_homeomorph_twisted {K K' : ArcIndex g f → ℝ × ℂ → Space}
    {J J' : Fin k → ℝ × ℂ → Space} {B B' : BottomTopTangle g f}
    (hT : AreTubesOf (dropCircle R j) K J)
    (hdisj : Disjoint (tubeSet K J) (cubeZone (dropCircle R j).toTangleB ε x₀ r z₀ h))
    {I : Fin (k + 1) → ℝ × ℂ → Space}
    (hIj : I j = fun p => cubePoint (dropCircle R j).toTangleB ε x₀ r z₀ h (modelTube p))
    (hIs : ∀ l, I (j.succAbove l) = J l) (hR : AreTubesOf R K I)
    (hB : IsFilledBy K I B) (hB' : IsFilledBy K' J' B')
    (hKe : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖w‖ ≤ 2 →
      K' a (t, w) = cubeTwist (dropCircle R j).toTangleB ε x₀ r z₀ h (K a (t, w)))
    (hJe : ∀ l t w, ‖w‖ ≤ 2 →
      J' l (t, w) = cubeTwist (dropCircle R j).toTangleB ε x₀ r z₀ h (J l (t, w))) :
    ∃ F : B.carrier ≃ₜ B'.carrier, (∀ q, F (B.param q) = B'.param q) ∧
      ∀ a p, F (B.tube a p) = B'.tube a p := by
  have hfit' := hfit.drop (j := j)
  have hr := hfit'.radius_pos.ne'
  have hh := hfit'.half_pos.ne'
  set T := (dropCircle R j).toTangleB
  have hext : ∀ q ∈ cubeExterior I, 1 / 12 ≤ ‖ringCoord (cubeModel T ε x₀ r z₀ h q)‖ :=
    fun q hq => le_of_not_gt fun hlt => hq.2
      (mem_iUnion.2 ⟨j, by rw [hIj]; exact (mem_modelTube_image_iff hε hfit' q).2 hlt⟩)
  have hinj : Function.Injective (cubeTwist T ε x₀ r z₀ h) := cubeTwist_injective hε hfit'
  have hmaps : ∀ q ∈ cubeExterior I, cubeTwist T ε x₀ r z₀ h q ∈ cubeExterior J' := fun q hq => by
    refine ⟨(cubeTwist_mem_cube_iff hε hfit' q).2 hq.1, fun hm => ?_⟩
    obtain ⟨l, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 hm
    rw [hJe l t w ((show ‖w‖ < 1 from hw).le.trans one_le_two)] at e
    exact hq.2 (mem_iUnion.2 ⟨j.succAbove l, (t, w), hw, by rw [hIs]; exact hinj e⟩)
  let Θ : C(cubeExterior I, cubeExterior J') :=
    ⟨fun q => ⟨cubeTwist T ε x₀ r z₀ h q, hmaps q q.2⟩, Continuous.subtype_mk
      ((continuousOn_cubeTwist (T := T) (ε := ε) (x₀ := x₀) (r := r) (z₀ := z₀)
        (h := h)).comp_continuous continuous_subtype_val fun q => hext _ q.2) _⟩
  have hμmodel : ∀ p, ‖ringCoord (cubeModel T ε x₀ r z₀ h (torusPoint T ε x₀ r z₀ h p))‖ =
      ‖(p.2 : ℂ)‖ / 12 :=
    fun p => by rw [torusPoint, cubeModel_cubePoint hε hr hh, ringCoord_blowDownTorus]
  have hμmem : ∀ p, torusPoint T ε x₀ r z₀ h p ∈ cubeExterior J' := fun p => by
    have hZ : torusPoint T ε x₀ r z₀ h p ∈ cubeZone T ε x₀ r z₀ h :=
      mem_rimZone_of_ringCoord_le <| by
        rw [hμmodel]; linarith [mem_closedBall_zero_iff.1 p.2.2]
    refine ⟨openCube_subset_standardCube ?_, fun hm => ?_⟩
    · rw [← cubePoint_cubeModel (T := T) (x₀ := x₀) (z₀ := z₀) hε hr hh
        (torusPoint T ε x₀ r z₀ h p)]
      exact cubePoint_mem_openCube hε hfit' hZ.2.1 hZ.2.2
    obtain ⟨l, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 hm
    have hw2 : ‖w‖ ≤ 2 := (show ‖w‖ < 1 from hw).le.trans one_le_two
    rw [hJe l t w hw2] at e
    exact disjoint_left.1 hdisj (hT.mem_tubeSet_circle l t hw2)
      ((cubeTwist_mem_cubeZone_iff hε hfit' _).1 (e ▸ hZ))
  let μ : C(Circle × closedBall (0 : ℂ) 1, cubeExterior J') :=
    ⟨fun p => ⟨torusPoint T ε x₀ r z₀ h p, hμmem p⟩,
      Continuous.subtype_mk (continuous_torusPoint T) _⟩
  have hout : ∀ i, i ∉ range j.succAboveEmb → i = j := fun i hi => by
    rcases Fin.eq_self_or_eq_succAbove j i with e | ⟨l, rfl⟩
    exacts [e, absurd (mem_range_self l) hi]
  refine IsFilledBy.exists_homeomorph_of_exchange hR hB hB' j.succAboveEmb Θ
    (fun _ => μ) (fun p q e => Subtype.ext (hinj (congrArg Subtype.val e)))
    (fun q hq => cubeTwist_eq_self hε hfit' hq)
    (fun q a p e => by
      rw [hKe a _ p.1.2 _ (mem_closedBall_zero_iff.1 p.2.2), ← e]
      rfl)
    (fun q l t θ e => by
      rw [hJe l t _ (by rw [Circle.norm_coe]; norm_num), ← hIs, ← Fin.succAboveEmb_apply, ← e]
      rfl)
    (fun q i hi t θ e => ?_)
    (fun i hi i' hi' p p' e => ⟨(hout i hi).trans (hout i' hi').symm, ?_⟩)
    (fun q i hi p e => ?_) (fun x => ?_)
  · refine Subtype.ext ?_
    rw [hout i hi, hIj] at e
    show cubeTwist T ε x₀ r z₀ h q = torusPoint T ε x₀ r z₀ h _
    rw [e]
    exact cubeTwist_modelTube hε T hr hh t θ
  · have e' : torusPoint T ε x₀ r z₀ h p = torusPoint T ε x₀ r z₀ h p' := congrArg Subtype.val e
    have e'' := congrArg (cubeModel T ε x₀ r z₀ h) e'
    simp only [torusPoint, cubeModel_cubePoint hε hr hh] at e''
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (blowDownTorus_injective e'')
    exact Prod.ext (mul_left_cancel e₁) e₂
  · have e' : cubeTwist T ε x₀ r z₀ h q = torusPoint T ε x₀ r z₀ h p := congrArg Subtype.val e
    refine le_antisymm (mem_closedBall_zero_iff.1 p.2.2) ?_
    have h1 := hext q q.2
    rw [← ringCoord_coreTwist, ← cubeModel_cubeTwist hε hfit', e', hμmodel] at h1
    linarith
  · obtain ⟨y, hy⟩ := exists_cubeTwist_eq hε hfit' (x : Space)
    by_cases hyr : ‖ringCoord (cubeModel T ε x₀ r z₀ h y)‖ ≤ 1 / 12
    · obtain ⟨p, hp⟩ := exists_blowDownTorus (q := cubeModel T ε x₀ r z₀ h x) <| by
        rw [← hy, cubeModel_cubeTwist hε hfit', ringCoord_coreTwist]
        exact hyr
      refine Or.inr ⟨j, by rintro ⟨l, hl⟩; exact Fin.succAbove_ne j l hl,
        ((Circle.exp (-(Real.pi / 2)))⁻¹ * p.1, p.2), Subtype.ext ?_⟩
      show torusPoint T ε x₀ r z₀ h _ = _
      rw [torusPoint, mul_inv_cancel_left, Prod.mk.eta, hp]
      exact cubePoint_cubeModel hε hr hh _
    · refine Or.inl ⟨⟨y, (cubeTwist_mem_cube_iff hε hfit' y).1 (hy ▸ x.2.1), fun hm => ?_⟩,
        Subtype.ext hy⟩
      obtain ⟨i, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 hm
      rcases Fin.eq_self_or_eq_succAbove j i with hi | ⟨l, rfl⟩
      · rw [hi, hIj] at e
        exact hyr ((mem_modelTube_image_iff hε hfit' y).1 ⟨(t, w), hw, e⟩).le
      · rw [hIs] at e
        refine x.2.2 (mem_iUnion.2 ⟨l, (t, w), hw, ?_⟩)
        rw [hJe l t w ((show ‖w‖ < 1 from hw).le.trans one_le_two), e, hy]

/-- **Blowing down.**  Surgery on the framed tangle and on its image without the circle gives
one tangle. -/
theorem sameSurgery_dropCircle (hc : ∀ t, R.circle j t = ringPoint x₀ r z₀ t)
    (hv : ∀ t, R.circleFrame j t = ringField r (6 * h) ε t)
    (hfree : ∀ p ∈ (dropCircle R j).carrier, p ∉ ringZone x₀ r z₀ h)
    (himg : IsImageUnder (ringTwist x₀ r z₀ h (-ε)) (dropCircle R j) R')
    (hS : HasStandardEnds R) (hV : R.toTangleB.HasVerticalEnds) (hB : R.HasBlackboardEnds) :
    SameSurgery R R' := by
  have hfit' := hfit.drop (j := j)
  have hr := hfit'.radius_pos.ne'
  have hh := hfit'.half_pos.ne'
  obtain ⟨K₀, J₀, hT₀⟩ := HasStandardEnds.exists_areTubesOf (S := dropCircle R j) hS hV hB
  obtain ⟨K, J₁, hT₁, hdisj₁⟩ := hT₀.exists_disjoint_tubeSet (isCompact_cubeZone hε hfit')
    (fun q hq => by
      rw [← cubePoint_cubeModel (T := (dropCircle R j).toTangleB) (x₀ := x₀) (z₀ := z₀) hε hr hh q]
      exact (cubePoint_mem_openCube hε hfit' hq.2.1 hq.2.2).2.2)
    (fun a t ht => by
      rw [((hT₀.1 a).2 t ht).1]
      exact (cubeTwist_boxToCube hε hfit'
        (hfree _ ((dropCircle R j).toTangleB.arc_mem_carrier _ ht))).1)
    (fun l t => by
      rw [((hT₀.2.1 l).2 t trivial).1]
      exact (cubeTwist_boxToCube hε hfit'
        (hfree _ ((dropCircle R j).toTangleB.circle_mem_carrier l t))).1)
  obtain ⟨J, hT, hper, hsub⟩ := exists_halved hT₁
  have hdisj := hdisj₁.mono_left hsub
  obtain ⟨K', J', hR', hKe, hJe⟩ :=
    exists_areTubesOf_twisted hε hfit hfree himg hT hdisj hper
  have hR := areTubesOf_insertNth hε hfit hc hv hT hdisj
  obtain ⟨B, hBf⟩ := hR.exists_isFilledBy
  obtain ⟨B', hBf'⟩ := hR'.exists_isFilledBy
  obtain ⟨F, hF, hFt⟩ := exists_homeomorph_twisted hε hfit hT hdisj
    (Fin.insertNth_apply_same (α := fun _ => ℝ × ℂ → Space) j _ J)
    (fun l => Fin.insertNth_apply_succAbove (α := fun _ => ℝ × ℂ → Space) j _ J l)
    hR hBf hBf' hKe hJe
  exact ⟨B, B', F, ⟨K, _, hR, hBf⟩, ⟨K', J', hR', hBf'⟩, hF, hFt⟩

end StatementNotions.BlowDown

end
