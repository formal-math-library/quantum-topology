/-
The three-torus as a bifold, with the turn of the frames by the first angle.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel
import Canon.Lemmas.TopologicalTheories.Excision.ThreeTorus

/-!
# The three-torus as a bifold

Space covers the three-torus by three angles, and small balls are charts.  The rotation of the
frames by the first angle carries the product connection to one with constant component, and it
lifts to determinant one on a set only if the first angle winds evenly along the loops there.

## Main results

* `FarTopology.Excision.TorusTurn.even_winding_of_isCompatible`: the parity that obstructs a lift.
-/

noncomputable section

namespace FarTopology.Excision.TorusTurn

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open TorusModel (cover contMDiff_cover bijective_mfderiv_cover)
open CircleModel (halfAngle winding rotation_periodic)

/-! ### The atlas -/

/-- A circle coordinate of the torus. -/
def angle (k : Fin 3) (m : TorusModel.Torus) : Circle := Manifold.FlatTorus.piCircle m k

/-- The circle coordinates are continuous. -/
theorem continuous_angle (k : Fin 3) : Continuous (angle k) :=
  (continuous_apply k).comp Manifold.FlatTorus.piCircle.continuous

/-- The covering has the three numbers for angles. -/
theorem angle_cover (x : Coord 3) (k : Fin 3) : angle k (cover x) = Circle.exp (x k) := by
  rw [angle, cover, Manifold.FlatTorus.piCircle_proj]
  refine congrArg Circle.exp ?_
  simp [Real.pi_ne_zero, ← mul_assoc]

/-- The angles determine a point. -/
theorem eq_of_angle {m m' : TorusModel.Torus} (h : ∀ k, angle k m = angle k m') : m = m' :=
  Manifold.FlatTorus.piCircle.injective (funext h)

/-- The covering is open. -/
theorem isOpenMap_cover : IsOpenMap cover :=
  Manifold.FlatTorus.isOpenMap_proj.comp
    (isOpenMap_smul₀ (G₀ := ℝ) (α := Coord 3) (c := (2 * Real.pi)⁻¹) (by positivity))

/-- Two lifts of one point differ by whole turns. -/
theorem exists_turns {x y : Coord 3} (h : cover x = cover y) (k : Fin 3) :
    ∃ n : ℤ, y k = x k + n * (2 * Real.pi) :=
  Circle.exp_eq_exp.1 (by rw [← angle_cover y k, ← angle_cover x k, h])

/-- Lifts of one point that are less than a turn apart are equal. -/
theorem eq_of_cover_eq {x y : Coord 3} (h : cover x = cover y) (hd : dist x y < 2) : x = y := by
  refine coord_ext fun k => ?_
  obtain ⟨n, hn⟩ := exists_turns h k
  have hk : |y k - x k| < 2 := by
    have := PiLp.norm_apply_le (x - y) k
    rw [Real.norm_eq_abs, ← dist_eq_norm] at this
    rw [abs_sub_comm]
    exact lt_of_le_of_lt (by simpa using this) hd
  rw [hn, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hk
  have h2 : |(n : ℝ)| < 1 := by nlinarith [Real.two_le_pi, abs_nonneg (n : ℝ)]
  obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  simp [hn]

/-- Translation by the difference of two lifts commutes with the covering. -/
theorem cover_add {x y : Coord 3} (h : cover x = cover y) (z : Coord 3) :
    cover (z + (y - x)) = cover z :=
  eq_of_angle fun k => by
    obtain ⟨n, hn⟩ := exists_turns h k
    rw [angle_cover, angle_cover, Circle.exp_eq_exp]
    exact ⟨n, by simp [hn]⟩

/-- The atlas of the torus by the balls of radius one. -/
def torusAtlas : BifoldAtlas 3 (𝓡 3) TorusModel.Torus (∅ : Set TorusModel.Torus) where
  Index := Coord 3
  axes _ := ∅
  card_axes _ := by simp
  domain c := Metric.ball c 1
  isOpen_domain _ := Metric.isOpen_ball
  stable_domain _ _ hg _ hx := by simpa [mem_signGroup_empty.1 hg] using hx
  chart _ := cover
  continuousOn_chart _ := contMDiff_cover.continuous.continuousOn
  isOpen_image _ U hU _ := isOpenMap_cover U hU
  chart_eq_iff c x hx y hy := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      rw [eq_of_cover_eq h]
      · simp
      · calc dist x y ≤ dist x c + dist y c := dist_triangle_right x y c
          _ < 2 := by linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
    · rintro ⟨g, hg, rfl⟩
      simp [mem_signGroup_empty.1 hg]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart m := by
    choose t ht using fun k => Circle.exp_surjective (angle k m)
    exact ⟨WithLp.toLp 2 t, WithLp.toLp 2 t, Metric.mem_ball_self one_pos,
      eq_of_angle fun k => by rw [angle_cover]; exact ht k⟩
  contMDiffAt_chart _ x _ _ := contMDiff_cover x
  bijective_mfderiv _ x _ _ := bijective_mfderiv_cover x
  exists_lift c c' x hx y hy h :=
    ⟨Metric.ball c 1 ∩ (fun z => z + (y - x)) ⁻¹' Metric.ball c' 1, fun z => z + (y - x),
      Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)),
      ⟨hx, by simpa using hy⟩, inter_subset_left, by simp, fun z hz => hz.2, by fun_prop,
      fun r _ => cover_add h r⟩

/-- A continuous map over the covering is near each point a translation. -/
theorem eventuallyEq_add {X : Type*} [TopologicalSpace X] {f g : X → Coord 3} {r : X}
    (hf : ContinuousAt f r) (hg : ContinuousAt g r) (h : ∀ᶠ q in 𝓝 r, cover (f q) = cover (g q)) :
    f =ᶠ[𝓝 r] fun q => g q + (f r - g r) := by
  have hn : ∀ᶠ q in 𝓝 r, dist (f q) (g q + (f r - g r)) < 2 := by
    have : ContinuousAt (fun q => dist (f q) (g q + (f r - g r))) r :=
      hf.dist (hg.add continuousAt_const)
    exact this.eventually_lt continuousAt_const (by simp)
  filter_upwards [h, hn] with q hq hq'
  refine eq_of_cover_eq ?_ hq'
  rw [cover_add h.self_of_nhds.symm]
  exact hq

/-- A change of charts has the differential one. -/
theorem fderiv_lift {i j : torusAtlas.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : torusAtlas.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    fderiv ℝ ψ r = ContinuousLinearMap.id ℝ (Coord 3) := by
  have e := eventuallyEq_add (g := id) (hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr))
    continuousAt_id (by filter_upwards [hl.1.mem_nhds hr] with q hq; exact hl.2.2.2.2 q hq)
  rw [e.fderiv_eq]
  simp

/-! ### Bundle, connections and turn -/

/-- The trivial bundle of the torus. -/
def torusBundle : BifoldBundle torusAtlas where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ _ hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The chart ball about a point as a piece. -/
def piece (c : Coord 3) : torusAtlas.Index × Set (Coord 3) := (c, Metric.ball c 1)

/-- Its trivial lift. -/
def torusLift : SpinLift torusBundle (univ \ (∅ ∪ ∅)) where
  pieces := range piece
  isOpen_piece := by
    rintro p ⟨c, rfl⟩
    exact ⟨Metric.isOpen_ball, fun x hx => ⟨⟨hx, isFree_empty x⟩, by simp⟩⟩
  exists_piece m _ := by
    obtain ⟨c, x, hx, rfl⟩ := torusAtlas.exists_chart m
    exact ⟨piece c, ⟨c, rfl⟩, x, hx, rfl⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

open Classical in
/-- The components `c J dx₀`. -/
def torusForm (c : ℝ) : FrameOneForm torusAtlas :=
  fun i x μ => if x ∈ torusAtlas.domain i ∧ μ = 0 then c • generator else 0

/-- They are a connection of the trivial bundle. -/
theorem isConnection_torusForm (c : ℝ) : torusBundle.IsConnection (torusForm c) := by
  refine ⟨fun i μ => ?_, fun i x hx => funext fun μ => if_neg fun h => hx h.1, fun i x μ => ?_,
    fun i j U ψ hl r hr _ μ => ?_⟩
  · refine (contDiffOn_const (c := if μ = 0 then c • generator else 0)).congr fun x hx => ?_
    by_cases hμ : μ = 0 <;> simp [torusForm, hx, hμ]
  · unfold torusForm
    split_ifs
    · rw [star_smul, star_generator, star_trivial, smul_neg]
    · rw [star_zero_end, neg_zero]
  · have hJ : ∀ ν, jacobian ψ r ν μ = if ν = μ then 1 else 0 := fun ν => by
      simp [jacobian, fderiv_lift hl hr]
    have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    simp [torusBundle, torusForm, hJ, h1, h2, pderiv, zero_smul_end, eq_comm]

/-- The connection with component `c J dx₀`, marked trivially. -/
def torusConnection (c : ℝ) : MarkedConnection torusAtlas univ ∅ where
  bundle := torusBundle
  form := torusForm c
  isConnection := isConnection_torusForm c
  spin := torusLift
  isMarking := ⟨rfl, fun m hm => absurd hm.1.1 (notMem_empty m)⟩

/-- The rotation of the frames by the first angle. -/
def turnFrames : FrameZeroForm torusAtlas := fun _ x => rotation (x 0)

/-- The turn is an automorphism of the bundle. -/
theorem isBundleIso_turn : torusBundle.IsBundleIso torusBundle turnFrames := by
  refine ⟨fun a => ?_, fun a x _ => isRotation_rotation _, fun a b x y _ _ e => ?_⟩
  · have hc : ContDiff ℝ ∞ rotation := by
      rw [show rotation = fun s => _ from funext rotation_eq]
      exact (contDiff_const.add (Real.contDiff_cos.smul contDiff_const)).add
        (Real.contDiff_sin.smul contDiff_const)
    exact (hc.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ)
      (i := 0))).contDiffOn
  · show (1 : End3) * rotation (x 0) = rotation (y 0) * 1
    rw [one_mul, mul_one]
    exact rotation_periodic (by rw [← angle_cover x 0, ← angle_cover y 0]; exact congrArg _ e)

/-- It carries the product connection to the one with component `-J dx₀`. -/
theorem carries_turn : Carries turnFrames (torusForm 0) (torusForm (-1)) := by
  intro i x hx μ
  have h := (hasDerivAt_rotation (x 0)).hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hd : pderiv μ (turnFrames i) x =
      (if μ = 0 then (1 : ℝ) else 0) • (generator * rotation (x 0)) := by
    show pderiv μ (fun y : Coord 3 => rotation (y 0)) x = _
    rw [pderiv]
    erw [h.fderiv]
    simp [zero_smul_end, eq_comm]
  rw [hd]
  refine ContinuousLinearMap.ext fun v => ?_
  by_cases hμ : μ = 0 <;> simp [torusForm, turnFrames, hx, hμ]

/-! ### Its obstruction -/

/-- The first angle along a path. -/
def angleMap {m m' : TorusModel.Torus} (γ : Path m m') : Path (angle 0 m) (angle 0 m') :=
  γ.map (continuous_angle 0)

/-- Whole turns change the half angle by the sign of their parity. -/
theorem halfAngle_turns (a : ℝ) (n : ℤ) :
    halfAngle (a + n * (2 * Real.pi)) = if Even n then halfAngle a else -halfAngle a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
      (a + (n : ℤ) * (2 * Real.pi)) + 2 * Real.pi by
      push_cast; ring, CircleModel.halfAngle_add_two_pi, ih]
    by_cases hn : Even (n : ℤ) <;>
      simp only [hn, Int.even_add_one, if_true, if_false, neg_neg, not_true_eq_false,
        not_false_eq_true]
  | pred n ih =>
    have e := CircleModel.halfAngle_add_two_pi (a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [show a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
      a + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, ih] at e
    have hp : Even (-(n : ℤ) - 1) ↔ ¬Even (-(n : ℤ)) := by simp
    rw [← neg_neg (halfAngle (a + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))), ← e]
    by_cases hn : Even (-(n : ℤ)) <;>
      simp only [hn, hp, if_true, if_false, neg_neg, not_true_eq_false, not_false_eq_true]

/-- The half angle is a unit quaternion. -/
theorem halfAngle_ne_zero (a : ℝ) : halfAngle a ≠ 0 := fun e => by
  have h := (CircleModel.liftsRotation_halfAngle a).1
  rw [e, norm_zero] at h
  exact zero_ne_one h

/-- If the turn lifts on a set, the first angle winds evenly along its loops. -/
theorem even_winding_of_isCompatible {N : Set TorusModel.Torus}
    (h : torusLift.IsCompatible torusLift N turnFrames) {m : TorusModel.Torus} (γ : Path m m)
    (hγ : range γ ⊆ N) : ((winding (angleMap γ) : ℤ) : ZMod 2) = 0 := by
  obtain ⟨u, h1, h2, h3⟩ := h
  choose a ha using fun k => Circle.exp_surjective (angle k m)
  choose b Γ hb hΓ using fun k => CircleModel.exists_lift (γ.map (continuous_angle k)) (a k) (ha k)
  let P : unitInterval → Coord 3 := fun t => WithLp.toLp 2 fun k => Γ k t
  have hP : Continuous P :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => (Γ k).continuous)
  have hcov : ∀ t, cover (P t) = γ t := fun t =>
    eq_of_angle fun k => by rw [angle_cover]; exact hΓ k t
  have hN : ∀ t, cover (P t) ∈ N := fun t => hcov t ▸ hγ ⟨t, rfl⟩
  have hm : ∀ t, P t ∈ (piece (P t)).2 := fun t => Metric.mem_ball_self one_pos
  let g : unitInterval → ℍ[ℝ] := fun t => u (piece (P t)) (piece (P t)) (P t) (P t)
  have heq : ∀ t c, ∀ y ∈ (piece c).2, cover y = cover (P t) →
      u (piece c) (piece c) y y = g t := fun t c y hy e => by
    have := h2 _ ⟨P t, rfl⟩ _ ⟨c, rfl⟩ _ ⟨P t, rfl⟩ _ ⟨c, rfl⟩ _ (hm t) _ hy _ (hm t) _ hy e.symm
      rfl e.symm (hN t)
    simpa [torusLift, g] using this
  have hl : ∀ t, LiftsRotation (g t) (rotation (P t 0)) := fun t => by
    simpa [g, piece, torusBundle, turnFrames] using
      h1 _ ⟨P t, rfl⟩ _ ⟨P t, rfl⟩ _ (hm t) _ (hm t) rfl (hN t)
  let r : unitInterval → ℝ := fun t => (g t * star (halfAngle (P t 0))).re
  have hr : ∀ t, r t = 1 ∨ r t = -1 := fun t => by
    have hu : halfAngle (P t 0) * star (halfAngle (P t 0)) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        (CircleModel.liftsRotation_halfAngle _).1]
      norm_num
    rcases CircleModel.eq_or_neg_of_lifts (hl t)
      (CircleModel.liftsRotation_halfAngle (P t 0)) with e | e
    · exact Or.inl (by simp only [r, e, hu]; rfl)
    · exact Or.inr (by simp only [r, e, neg_mul, hu]; rfl)
  have hg : Continuous g := continuous_iff_continuousAt.2 fun t => by
    have ho : {z ∈ Metric.ball (P t) 1 | cover z ∈ N} ∈ 𝓝[P '' univ] (P t) := by
      refine mem_nhdsWithin.2 ⟨Metric.ball (P t) 1, Metric.isOpen_ball,
        Metric.mem_ball_self one_pos, ?_⟩
      rintro z ⟨hz, s, -, rfl⟩
      exact ⟨hz, hN s⟩
    have hc := h3 (piece (P t)) ⟨P t, rfl⟩ (piece (P t)) ⟨P t, rfl⟩ (Metric.ball (P t) 1) id
      ⟨Metric.isOpen_ball, subset_rfl, fun _ h => h, contDiffOn_id, fun _ _ => rfl⟩
    have hset : {z ∈ Metric.ball (P t) 1 ∩ (piece (P t)).2 | id z ∈ (piece (P t)).2 ∧
        torusAtlas.chart (piece (P t)).1 z ∈ N} = {z ∈ Metric.ball (P t) 1 | cover z ∈ N} := by
      ext z; simp [piece, torusAtlas]
    rw [hset] at hc
    have hat := (hc (P t) ⟨Metric.mem_ball_self one_pos, hN t⟩).mono_of_mem_nhdsWithin ho
    have hcomp := hat.comp ((continuousWithinAt_univ _ _).2 hP.continuousAt) (mapsTo_image P univ)
    rw [continuousWithinAt_univ] at hcomp
    refine hcomp.congr ?_
    filter_upwards [hP.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos)] with s hs
    exact heq s (P t) (P s) hs rfl
  have hrc : Continuous r := Quaternion.continuous_re.comp
    (hg.mul (CircleModel.continuous_halfAngle.comp
      ((PiLp.continuous_apply 2 _ 0).comp hP)).star)
  have hconst : r 1 = r 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range r := by
      rcases hr 0 with e0 | e0 <;> rcases hr 1 with e1 | e1
      · exact absurd (e1.trans e0.symm) hne
      · exact intermediate_value_univ (1 : unitInterval) 0 hrc (by simp [e0, e1])
      · exact intermediate_value_univ (0 : unitInterval) 1 hrc (by simp [e0, e1])
      · exact absurd (e1.trans e0.symm) hne
    rcases hr t with e | e <;> rw [ht] at e <;> norm_num at e
  have hends : cover (P 1) = cover (P 0) := by rw [hcov, hcov, γ.target, γ.source]
  have hg1 : g 1 = g 0 := heq 0 (P 1) (P 1) (hm 1) hends
  obtain ⟨n, hn⟩ : ∃ n : ℤ, b 0 = a 0 + n * (2 * Real.pi) :=
    Circle.exp_eq_exp.1 ((hb 0).trans (ha 0).symm)
  have hw : winding (angleMap γ) = n :=
    CircleModel.winding_eq ⟨a 0, b 0, Γ 0, hΓ 0, by linarith⟩
  rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine even_iff_two_dvd.1 ?_
  by_contra hodd
  have e1 : P 1 0 = a 0 + n * (2 * Real.pi) := (Γ 0).target.trans hn
  have e0 : P 0 0 = a 0 := (Γ 0).source
  have h0 : halfAngle (P 1 0) = -halfAngle (P 0 0) := by
    rw [e1, e0, halfAngle_turns, if_neg hodd]
  have : r 1 = -r 0 := by simp [r, hg1, h0]; ring
  rcases hr 0 with e | e <;> rw [hconst] at this <;> linarith

/-- The coordinates along a segment. -/
theorem segment_coord (a b : Coord 3) (t : unitInterval) (k : Fin 3) :
    (Path.segment a b t) k = (1 - (t : ℝ)) * a k + (t : ℝ) * b k := by
  simp [Path.segment, AffineMap.lineMap_apply_module]

/-- The loop in the first direction through the points where the second angle is a half turn. -/
def firstLoop : Path (cover (pt 0 Real.pi 0)) (cover (pt 0 Real.pi 0)) :=
  ((Path.segment (pt 0 Real.pi 0) (pt (2 * Real.pi) Real.pi 0)).map
    contMDiff_cover.continuous).cast rfl (eq_of_angle fun k => by
      fin_cases k <;> simp [angle_cover, pt])

/-- It goes once around and misses the torus where the second angle is zero. -/
theorem winding_firstLoop :
    winding (angleMap firstLoop) = 1 ∧ ∀ t, angle 1 (firstLoop t) ≠ 1 := by
  refine ⟨CircleModel.winding_eq ⟨0, 2 * Real.pi, (Path.segment 0 (2 * Real.pi)), fun t => ?_,
    by simp⟩, fun t => ?_⟩
  · show _ = angle 0 (cover ((Path.segment (pt 0 Real.pi 0) (pt (2 * Real.pi) Real.pi 0)) t))
    rw [angle_cover, segment_coord]
    simp [Path.segment, AffineMap.lineMap_apply_module, pt]
  · show angle 1 (cover ((Path.segment (pt 0 Real.pi 0) (pt (2 * Real.pi) Real.pi 0)) t)) ≠ 1
    rw [angle_cover, segment_coord]
    intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
    have e : Real.pi = (n : ℝ) * (2 * Real.pi) := by
      rw [← hn]
      simp [pt]
      ring
    have h1 : (1 : ℝ) = 2 * n := by nlinarith [Real.pi_pos]
    have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
    omega

end FarTopology.Excision.TorusTurn

end
