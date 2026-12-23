/-
The obstruction of the turn of the frames of the three-torus, and the cylinder function that
tells the two connections apart.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Canon.TopologicalTheories.Excision.SignClass
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.TopologicalTheories.Excision.TorusFrames

/-!
# The turn of the frames of the three-torus

Space covers the three-torus by three angles, and small balls are charts.  The rotation of the
frames by the first angle carries the product connection to one with constant component; its
obstruction to determinant one is the parity of the winding of the first angle, a class dual to a
torus.  The real part of the spin holonomy around the first circle is `1` for the first connection
and `-1` for the second.

## Main results

* `FarTopology.Excision.TorusTurn.isTwistedIso_turn`: the turn is an isomorphism in the gauge
  group enlarged by the dual of a torus.
* `FarTopology.Excision.TorusTurn.eval_loopPerturbation`: the two values of the cylinder
  function.
-/

noncomputable section

namespace FarTopology.Excision.TorusTurn

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel
open TorusModel (cover contMDiff_cover bijective_mfderiv_cover)
open CircleModel (halfAngle winding rotation_periodic)

/-! ### Its obstruction -/

/-- The parity of the winding of the first angle. -/
def turnClass : signClasses TorusModel.Torus :=
  ⟨fun m γ => ((winding (angleMap γ) : ℤ) : ZMod 2),
    fun m γ δ h => CircleModel.winding_parity.1 _ _ _
      (h.map ⟨angle 0, continuous_angle 0⟩),
    fun m γ δ => by
      simp only [angleMap, Path.map_trans]
      exact CircleModel.winding_parity.2.1 _ _ _,
    fun m m' p γ => by
      simp only [angleMap, Path.map_trans, ← Path.map_symm]
      exact CircleModel.winding_parity.2.2 _ _ _ _⟩

/-- If the turn lifts on a set, the first angle winds evenly along its loops. -/
theorem vanishesOn_of_isCompatible {N : Set TorusModel.Torus}
    (h : torusLift.IsCompatible torusLift N turnFrames) : VanishesOn turnClass N :=
  fun _ γ hγ => even_winding_of_isCompatible h γ hγ

/-- The base point of the path component of `m` in `N`. -/
def baseOf (N : Set TorusModel.Torus) (m : TorusModel.Torus) : TorusModel.Torus :=
  @Classical.epsilon _ ⟨m⟩ fun m' => JoinedIn N m' m

/-- A quaternion reached at `m` from the base point of its component. -/
def IsTurnValue (N : Set TorusModel.Torus) (m : TorusModel.Torus) (v : ℍ[ℝ]) : Prop :=
  ∃ (γ : Path (baseOf N m) m) (b : ℝ)
    (Γ : Path (Complex.arg (angle 0 (baseOf N m) : ℂ)) b),
    range γ ⊆ N ∧ (∀ t, Circle.exp (Γ t) = angleMap γ t) ∧ v = halfAngle b

/-- Points joined in `N` have one base point. -/
theorem baseOf_eq {N : Set TorusModel.Torus} {m m' : TorusModel.Torus} (h : JoinedIn N m m') :
    baseOf N m' = baseOf N m := by
  unfold baseOf
  congr 1
  funext p
  exact propext ⟨fun hp => hp.trans h.symm, fun hp => hp.trans h⟩

/-- The base point is joined to its point. -/
theorem joinedIn_baseOf {N : Set TorusModel.Torus} {m : TorusModel.Torus} (h : m ∈ N) :
    JoinedIn N (baseOf N m) m :=
  @Classical.epsilon_spec _ (fun m' => JoinedIn N m' m) ⟨m, JoinedIn.refl h⟩

/-- Where the class vanishes the value is unique. -/
theorem isTurnValue_unique {N : Set TorusModel.Torus} (hv : VanishesOn turnClass N)
    {m : TorusModel.Torus} {v v' : ℍ[ℝ]} (h : IsTurnValue N m v) (h' : IsTurnValue N m v') :
    v = v' := by
  obtain ⟨γ, b, Γ, hγ, hΓ, rfl⟩ := h
  obtain ⟨δ, b', Δ, hδ, hΔ, rfl⟩ := h'
  have hb : Circle.exp b = angle 0 m := by simpa using hΓ 1
  have hb' : Circle.exp b' = angle 0 m := by simpa using hΔ 1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hb.trans hb'.symm)
  have hs : Circle.exp ((n : ℝ) * (2 * Real.pi)) = 1 := Circle.exp_int_mul_two_pi n
  have hw : winding (angleMap (γ.trans δ.symm)) = n := by
    refine CircleModel.winding_eq ⟨_, _, Γ.trans
      ((Δ.symm.map (f := fun r => r + (n : ℝ) * (2 * Real.pi)) (by fun_prop)).cast hn rfl),
      fun t => ?_, by simp⟩
    show _ = angle 0 ((γ.trans δ.symm) t)
    simp only [Path.trans_apply]
    split_ifs <;> simp [hΓ, hΔ, angleMap, Circle.exp_add, hs]
  have hsub : range (γ.trans δ.symm) ⊆ N := by
    rw [Path.trans_range, Path.symm_range]
    exact union_subset hγ hδ
  have he : ((winding (angleMap (γ.trans δ.symm)) : ℤ) : ZMod 2) = 0 := hv _ _ hsub
  rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  rw [hn, halfAngle_turns, if_pos (even_iff_two_dvd.2 he)]

/-- The chosen value. -/
def turnValue (N : Set TorusModel.Torus) (m : TorusModel.Torus) : ℍ[ℝ] :=
  @Classical.epsilon _ ⟨0⟩ (IsTurnValue N m)

/-- Near each point of `N` the value is the half angle of a continuous angle. -/
theorem turnValue_local {N : Set TorusModel.Torus} (hN : IsOpen N) (hv : VanishesOn turnClass N)
    {x : Coord 3} (hx : cover x ∈ N) :
    ∃ b : ℝ, Circle.exp b = Circle.exp (x 0) ∧
      ∀ᶠ z in 𝓝 x, turnValue N (cover z) = halfAngle (b + (z 0 - x 0)) := by
  obtain ⟨γ, hγ⟩ := joinedIn_baseOf hx
  obtain ⟨b, Γ, hb, hΓ⟩ :=
    CircleModel.exists_lift (angleMap γ) (Complex.arg (angle 0 (baseOf N (cover x)) : ℂ))
      (Circle.exp_arg _)
  refine ⟨b, by rw [hb, angle_cover], ?_⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (hN.preimage contMDiff_cover.continuous) x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with z hz
  let seg : Path (cover x) (cover z) := (Path.segment x z).map contMDiff_cover.continuous
  have hseg : range seg ⊆ N := by
    rintro _ ⟨t, rfl⟩
    exact hball ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hz
      (by rw [← Path.range_segment]; exact ⟨t, rfl⟩))
  have hbase : baseOf N (cover z) = baseOf N (cover x) :=
    baseOf_eq ⟨seg, fun t => hseg ⟨t, rfl⟩⟩
  let σ : Path b (b + (z 0 - x 0)) :=
    ⟨⟨fun t => b + (t : ℝ) * (z 0 - x 0), by fun_prop⟩, by simp, by simp⟩
  have hval : IsTurnValue N (cover z) (halfAngle (b + (z 0 - x 0))) := by
    rw [IsTurnValue, hbase]
    refine ⟨γ.trans seg, _, Γ.trans σ, ?_, fun t => ?_, rfl⟩
    · rw [Path.trans_range]
      exact union_subset (range_subset_iff.2 hγ) hseg
    · show _ = angle 0 ((γ.trans seg) t)
      simp only [Path.trans_apply]
      split_ifs with ht
      · exact hΓ _
      · simp only [seg, Path.map_coe, Function.comp_apply, angle_cover, Path.segment_apply]
        show Circle.exp (b + _ * (z 0 - x 0)) = _
        rw [Circle.exp_add, hb, angle_cover, ← Circle.exp_add]
        congr 1
        simp [AffineMap.lineMap_apply_module]
        ring
  exact isTurnValue_unique hv (@Classical.epsilon_spec _ (IsTurnValue N (cover z)) ⟨_, hval⟩) hval

/-- Where the class vanishes the turn lifts. -/
theorem isCompatible_of_vanishesOn {N : Set TorusModel.Torus} (hN : IsOpen N)
    (hv : VanishesOn turnClass N) : torusLift.IsCompatible torusLift N turnFrames := by
  refine ⟨fun _ _ x _ => turnValue N (cover x), ?_, ?_, ?_⟩
  · intro p _ q _ x _ y _ _ hT
    obtain ⟨b, hb, he⟩ := turnValue_local hN hv hT
    show LiftsRotation (turnValue N (cover x)) _
    rw [he.self_of_nhds, sub_self, add_zero]
    have := CircleModel.liftsRotation_halfAngle b
    rw [rotation_periodic hb] at this
    simpa [torusBundle, turnFrames] using this
  · intro p _ p' _ q _ q' _ x _ x' _ y _ y' _ e _ _ _
    show turnValue N (cover x') * 1 = 1 * turnValue N (cover x)
    rw [mul_one, one_mul]
    exact congrArg _ (e : cover x = cover x').symm
  · intro p _ q _ U ψ _ r hr
    obtain ⟨b, -, he⟩ := turnValue_local hN hv (hr.2.2 : cover r ∈ N)
    refine (ContinuousAt.congr ?_ (he.mono fun z hz => hz.symm)).continuousWithinAt
    exact CircleModel.continuous_halfAngle.continuousAt.comp
      (continuousAt_const.add ((PiLp.continuous_apply 2 _ 0).continuousAt.sub continuousAt_const))

/-- The torus on which the first angle vanishes. -/
def firstTorus : Set TorusModel.Torus := {m | angle 0 m = 1}

/-- The class is dual to that torus. -/
theorem turnClass_mem : turnClass ∈ dualClasses firstTorus := fun m γ hγ => by
  have : winding (angleMap γ) = 0 := CircleModel.winding_eq_zero _ (a := 0) (by
    rintro ⟨t, ht⟩
    exact hγ ⟨t, rfl⟩ (show angle 0 (γ t) = 1 by simpa [angleMap] using ht))
  show ((winding (angleMap γ) : ℤ) : ZMod 2) = 0
  rw [this, Int.cast_zero]

/-- The turn is an isomorphism in the gauge group enlarged by the dual of the torus. -/
theorem isTwistedIso_turn :
    IsTwistedIso (dualClasses firstTorus) (torusConnection 0) (torusConnection (-1)) turnFrames :=
  ⟨isBundleIso_turn, carries_turn, turnClass, turnClass_mem, fun _ hN _ =>
    ⟨vanishesOn_of_isCompatible, isCompatible_of_vanishesOn hN⟩⟩

/-! ### The cylinder function around the first circle -/

/-- The disc of parallel loops. -/
def loops (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Coord 3 := pt t (y 0) (y 1)

/-- The loops as a linear equivalence. -/
theorem bijective_loops :
    Function.Bijective fun p : ℝ × EuclideanSpace ℝ (Fin 2) => loops p.1 p.2 := by
  refine ⟨fun p q h => ?_, fun x => ⟨(x 0, WithLp.toLp 2 ![x 1, x 2]), coord_ext fun k => ?_⟩⟩
  · have h0 := congrArg (fun z : Coord 3 => z 0) h
    have h1 := congrArg (fun z : Coord 3 => z 1) h
    have h2 := congrArg (fun z : Coord 3 => z 2) h
    simp [loops] at h0 h1 h2
    refine Prod.ext h0 ?_
    ext k
    fin_cases k
    · exact h1
    · exact h2
  · fin_cases k <;> simp [loops]

/-- The loops depend linearly on time and point. -/
theorem isBoundedLinearMap_loops :
    IsBoundedLinearMap ℝ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => loops p.1 p.2 := by
  have : IsLinearMap ℝ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => loops p.1 p.2 :=
    ⟨fun p q => coord_ext fun k => by fin_cases k <;> simp [loops],
      fun c p => coord_ext fun k => by fin_cases k <;> simp [loops]⟩
  exact (LinearMap.toContinuousLinearMap (this.mk' _)).isBoundedLinearMap

/-- The bump of the disc. -/
def discBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The real part of the holonomy in the lift around the first circle. -/
def loopDatum : CylinderDatum torusAtlas univ ∅ where
  l := 1
  q _ t y := cover (loops t y)
  marked _ := true
  h p := (p.1 0).re
  μ := discBump.normed volume
  contMDiff_q _ := contMDiff_cover.comp isBoundedLinearMap_loops.contDiff.contMDiff
  periodic_q _ y t := eq_of_angle fun k => by
    rw [angle_cover, angle_cover]
    fin_cases k <;> simp [loops, Circle.exp_add]
  immersion_q _ t y _ := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => loops p.1 p.2) (t, y) :=
      isBoundedLinearMap_loops.differentiableAt.mdifferentiableAt
    have h := mfderiv_comp (t, y) (contMDiff_cover.mdifferentiableAt (by simp)) h1
    show Function.Injective (mfderiv _ (𝓡 3)
      (cover ∘ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => loops p.1 p.2) (t, y))
    rw [h, mfderiv_eq_fderiv, isBoundedLinearMap_loops.fderiv]
    exact (bijective_mfderiv_cover _).1.comp bijective_loops.1
  regular_q _ _ _ _ := id
  marked_q _ _ _ _ _ := ⟨mem_univ _, id⟩
  base_q _ _ _ _ := rfl
  contDiff_h := by
    have : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.re := by
      have e : (fun q : ℍ[ℝ] => q.re) = fun q => inner ℝ q (1 : ℍ[ℝ]) :=
        funext fun q => by simp [Quaternion.inner_def]
      rw [e]
      exact contDiff_id.inner ℝ contDiff_const
    exact this.comp ((contDiff_apply ℝ ℍ[ℝ] (0 : Fin 1)).comp contDiff_fst)
  invariant_h g R hg u v := by
    have hn : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
      have h := Quaternion.normSq_eq_norm_mul_self g
      rw [hg.1, Quaternion.normSq_def'] at h
      linarith
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    linear_combination (u 0).re * hn
  contDiff_μ := discBump.contDiff_normed
  nonneg_μ _ := discBump.nonneg_normed _
  support_μ := ⟨1 / 2, by norm_num, fun y hy => by
    refine Function.notMem_support.1 fun h => ?_
    rw [discBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
    exact absurd h (not_lt.2 hy)⟩
  integral_μ := discBump.integral_normed

/-- The velocity of a lift of a parallel loop is the first axis. -/
theorem hasDerivAt_of_lift {y : EuclideanSpace ℝ (Fin 2)} {a b t : ℝ} (ht : t ∈ Ioo a b)
    {γ : ℝ → Coord 3} (hγ : ContinuousOn γ (Icc a b))
    (h : ∀ s ∈ Icc a b, cover (γ s) = cover (loops s y)) :
    HasDerivAt γ (EuclideanSpace.single 0 1) t := by
  have hl : HasDerivAt (fun s => loops s y) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
    have e : (fun s => loops s y) =
        fun s : ℝ => s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + loops 0 y :=
      funext fun s => coord_ext fun k => by fin_cases k <;> simp [loops]
    rw [e]
    exact (((hasDerivAt_id t).smul_const _).add_const _).congr_deriv (one_smul ℝ _)
  have hn : Icc a b ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  refine ((hl.add_const (γ t - loops t y))).congr_of_eventuallyEq ?_
  refine eventuallyEq_add (hγ.continuousAt hn) hl.continuousAt ?_
  filter_upwards [hn] with s hs using h s hs

/-- The velocity term of the transport equation. -/
theorem transport_term (c : ℝ) {j : torusAtlas.Index} {x v : Coord 3}
    (hx : x ∈ torusAtlas.domain j) (hv : v = EuclideanSpace.single 0 1) :
    ∑ μ, v μ • torusForm c j x μ = c • generator ∧
      ∑ μ, v μ • spinValue (torusForm c j x μ) = (c / 2) • unitI := by
  subst hv
  refine ⟨by simp [torusForm, hx, zero_smul_end], ?_⟩
  have e : spinValue (c • generator) = (c / 2) • unitI := by
    ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, unitI_re, unitI_imI, unitI_imJ,
      unitI_imK, generator, ofMatrix_apply]
  simp [torusForm, hx, e]

/-- The transport of the two connections along the loops. -/
theorem hasDerivAt_halfAngle (c t : ℝ) :
    HasDerivAt (fun s => halfAngle (-c * s)) (-((c / 2) • unitI) * halfAngle (-c * t)) t := by
  have hl : HasDerivAt (fun s : ℝ => -c * s / 2) (-c / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (-c)).div_const 2
  have h := ((hl.cos.smul_const (1 : ℍ[ℝ])).add (hl.sin.smul_const unitI))
  have e : (fun s => halfAngle (-c * s)) =
      fun s => Real.cos (-c * s / 2) • (1 : ℍ[ℝ]) + Real.sin (-c * s / 2) • unitI := by
    funext s
    ext <;> simp [halfAngle, unitI_re, unitI_imI, unitI_imJ, unitI_imK]
  rw [e]
  refine h.congr_deriv ?_
  ext <;> simp [CircleModel.halfAngle_re, CircleModel.halfAngle_imI, CircleModel.halfAngle_imJ,
    CircleModel.halfAngle_imK, unitI_re, unitI_imI, unitI_imJ, unitI_imK, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- The spin holonomy around a parallel loop is the half angle of minus `c` whole turns. -/
theorem isSpinHolonomy_iff (c : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    {p : torusAtlas.Index × Set (Coord 3)} (hp : p ∈ torusLift.pieces) {x : Coord 3}
    (hx : x ∈ p.2) (hxy : cover x = cover (loops 0 y)) (v : ℍ[ℝ]) :
    IsSpinHolonomy torusLift (torusForm c) (fun t => cover (loops t y)) p x v ↔
      v = halfAngle (-c * (2 * Real.pi)) := by
  have hlc : Continuous fun t => loops t y :=
    isBoundedLinearMap_loops.continuous.comp (continuous_id.prodMk continuous_const)
  have hper : cover (loops (2 * Real.pi) y) = cover (loops 0 y) :=
    (congrArg (fun s => cover (loops s y)) (zero_add (2 * Real.pi)).symm).trans
      (loopDatum.periodic_q (0 : Fin 1) y 0)
  constructor
  · rintro ⟨u, h0, h1, h2, h3⟩
    have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
    let W : ℝ → ℍ[ℝ] := fun t =>
      star (halfAngle (-c * t)) * u t (piece (loops t y)) (loops t y)
    have hcell : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ q ∈ torusLift.pieces, ∀ z ∈ q.2,
        cover z = cover (loops t y) → u t q z = u t (piece (loops t y)) (loops t y) := by
      intro t ht q hq z hz e
      have := h2 t ht _ ⟨loops t y, rfl⟩ q hq _ (Metric.mem_ball_self one_pos) z hz rfl e
      simpa [torusLift] using this
    have hW : ∀ t ∈ Icc 0 (2 * Real.pi), ContinuousWithinAt W (Icc 0 (2 * Real.pi)) t ∧
        (t ∈ Ioo 0 (2 * Real.pi) → HasDerivAt W 0 t) := by
      intro t₀ ht₀
      obtain ⟨δ, hδ, hin⟩ := Metric.eventually_nhds_iff_ball.1
        (hlc.continuousAt.eventually_mem (Metric.ball_mem_nhds (loops t₀ y) one_pos))
      obtain ⟨hc, hd⟩ := h3 (max 0 (t₀ - δ / 2)) (min (2 * Real.pi) (t₀ + δ / 2))
        (piece (loops t₀ y)) (fun t => loops t y) ⟨_, rfl⟩ (le_max_left _ _) (min_le_left _ _)
        (isBoundedLinearMap_loops.contDiff.comp
          (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun t ht => ⟨hin t (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [le_max_right 0 (t₀ - δ / 2), ht.1, ht.2,
            min_le_right (2 * Real.pi) (t₀ + δ / 2)]), rfl⟩
      have hnear : ∀ t ∈ Icc (max 0 (t₀ - δ / 2)) (min (2 * Real.pi) (t₀ + δ / 2)),
          W t = star (halfAngle (-c * t)) * u t (piece (loops t₀ y)) (loops t y) := fun t ht => by
        show star _ * _ = _
        rw [hcell t ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩ _ ⟨_, rfl⟩ _
          (hin t (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [le_max_right 0 (t₀ - δ / 2), ht.1, ht.2,
              min_le_right (2 * Real.pi) (t₀ + δ / 2)])) rfl]
      have hmem : Icc (max 0 (t₀ - δ / 2)) (min (2 * Real.pi) (t₀ + δ / 2)) ∈
          𝓝[Icc 0 (2 * Real.pi)] t₀ :=
        mem_nhdsWithin.2 ⟨Ioo (t₀ - δ / 2) (t₀ + δ / 2), isOpen_Ioo,
          ⟨by linarith, by linarith⟩, fun t ht =>
            ⟨max_le ht.2.1 ht.1.1.le, le_min ht.2.2 ht.1.2.le⟩⟩
      have ht₀' : t₀ ∈ Icc (max 0 (t₀ - δ / 2)) (min (2 * Real.pi) (t₀ + δ / 2)) :=
        ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
      refine ⟨((((hasDerivAt_halfAngle c t₀).star.continuousAt.continuousWithinAt.mul
        (hc t₀ ht₀')).congr hnear (hnear t₀ ht₀'))).mono_of_mem_nhdsWithin hmem, fun ht => ?_⟩
      have ht' : t₀ ∈ Ioo (max 0 (t₀ - δ / 2)) (min (2 * Real.pi) (t₀ + δ / 2)) :=
        ⟨max_lt ht.1 (by linarith), lt_min ht.2 (by linarith)⟩
      have hv : deriv (fun t => loops t y) t₀ = EuclideanSpace.single 0 1 :=
        (hasDerivAt_of_lift ht' (hlc.continuousOn) fun _ _ => rfl).deriv
      have hD := (hasDerivAt_halfAngle c t₀).star.mul (hd t₀ ht')
      rw [show ∑ μ, deriv (fun t => loops t y) t₀ μ •
          spinValue (torusForm c (piece (loops t₀ y)).1 (loops t₀ y) μ) = (c / 2) • unitI from
        (transport_term c (Metric.mem_ball_self one_pos) hv).2] at hD
      refine (hD.congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [StarMul.star_mul, star_neg, star_smul, show star unitI = -unitI by
          ext <;> simp [unitI_re, unitI_imI, unitI_imJ, unitI_imK]]
        simp [mul_assoc]
      · filter_upwards [isOpen_Ioo.mem_nhds ht'] with t ht''
        exact hnear t (Ioo_subset_Icc_self ht'')
    have hconst : W (2 * Real.pi) = W 0 := by
      have hcW : ContinuousOn W (Icc 0 (2 * Real.pi)) := fun t ht => (hW t ht).1
      have he : EqOn W (fun _ => W (2 * Real.pi)) (Ioc 0 (2 * Real.pi)) := fun a ha =>
        (constant_of_has_deriv_right_zero (hcW.mono (Icc_subset_Icc_left ha.1.le))
          (fun t ht => ((hW t ⟨ha.1.le.trans ht.1, ht.2.le⟩).2
            ⟨ha.1.trans_le ht.1, ht.2⟩).hasDerivWithinAt) _ (right_mem_Icc.2 ha.2)).symm
      exact (he.of_subset_closure hcW continuousOn_const Ioc_subset_Icc_self
        (by rw [closure_Ioc Real.two_pi_pos.ne]) (left_mem_Icc.2 Real.two_pi_pos.le)).symm
    have he0 : u 0 p x = u 0 (piece (loops 0 y)) (loops 0 y) :=
      hcell 0 (left_mem_Icc.2 Real.two_pi_pos.le) p hp x hx hxy
    have he1 : u (2 * Real.pi) p x = u (2 * Real.pi) (piece (loops (2 * Real.pi) y))
        (loops (2 * Real.pi) y) :=
      hcell _ (right_mem_Icc.2 Real.two_pi_pos.le) p hp x hx (hxy.trans hper.symm)
    have hu : halfAngle (-c * (2 * Real.pi)) * star (halfAngle (-c * (2 * Real.pi))) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        (CircleModel.liftsRotation_halfAngle _).1]
      norm_num
    have h01 : W 0 = 1 := by
      show star _ * _ = _
      rw [← he0, h0, mul_one, mul_zero, show halfAngle 0 = 1 by ext <;> simp [halfAngle],
        star_one]
    calc v = halfAngle (-c * (2 * Real.pi)) * W (2 * Real.pi) := by
          show v = _ * (star _ * _)
          rw [← he1, h1, ← mul_assoc, hu, one_mul]
      _ = _ := by rw [hconst, h01, mul_one]
  · rintro rfl
    refine ⟨fun t _ _ => halfAngle (-c * t), by ext <;> simp [halfAngle], rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm, fun a b q γ hq _ _ hγ1 hγ => ?_⟩
    refine ⟨fun t _ => (hasDerivAt_halfAngle c t).continuousAt.continuousWithinAt,
      fun t ht => ?_⟩
    have hv : deriv γ t = EuclideanSpace.single 0 1 :=
      (hasDerivAt_of_lift ht hγ1.continuousOn fun s hs => (hγ s hs).2).deriv
    rw [(transport_term c ((torusLift.isOpen_piece q hq).2 _
      (hγ t (Ioo_subset_Icc_self ht)).1).1.1 hv).2]
    exact hasDerivAt_halfAngle c t

/-- The holonomy of the frames around a parallel loop exists. -/
theorem isHolonomy_loops (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (i : torusAtlas.Index)
    (x : Coord 3) :
    IsHolonomy torusBundle (torusForm c) (fun t => cover (loops t y)) i x
      (rotation (-c * (2 * Real.pi))) := by
  have hd : ∀ t, HasDerivAt (fun s => rotation (-c * s))
      (-(c • generator) * rotation (-c * t)) t := fun t => by
    refine ((hasDerivAt_rotation (-c * t)).scomp t
      (((hasDerivAt_id' t).const_mul (-c)).congr_deriv (mul_one _))).congr_deriv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [neg_smul]
  refine ⟨fun t _ _ => rotation (-c * t), by simp [rotation_zero], rfl,
    fun _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm, fun a b j γ _ _ hγ1 hγ => ?_⟩
  refine ⟨fun t _ => (hd t).continuousAt.continuousWithinAt, fun t ht => ?_⟩
  have hv : deriv γ t = EuclideanSpace.single 0 1 :=
    (hasDerivAt_of_lift ht hγ1.continuousOn fun s hs => (hγ s hs).2).deriv
  rw [(transport_term c (hγ t (Ioo_subset_Icc_self ht)).1.1 hv).1]
  exact hd t

/-- The perturbation by that cylinder function. -/
def loopPerturbation : Perturbation torusAtlas univ ∅ := [((1 : ℝ), loopDatum)]

/-- It takes the value `cos (c π)` at the connection `c J dx₀`. -/
theorem eval_loopPerturbation (c : ℝ) :
    loopPerturbation.eval (torusConnection c).spin (torusConnection c).form =
      (halfAngle (-c * (2 * Real.pi))).re := by
  have hv : ∀ y, loopDatum.value torusLift (torusForm c) y =
      (halfAngle (-c * (2 * Real.pi))).re := fun y => by
    have e : ∀ v, loopDatum.IsValue torusLift (torusForm c) y v ↔
        v = (halfAngle (-c * (2 * Real.pi))).re := fun v => by
      constructor
      · rintro ⟨p, x, g, R, -, hm, hk, rfl⟩
        obtain ⟨hp, hx⟩ := hm ⟨(0 : Fin 1), rfl⟩
        obtain ⟨hxy, -, hs, -⟩ := hk (0 : Fin 1)
        show (g (0 : Fin 1)).re = _
        rw [(isSpinHolonomy_iff c y hp hx hxy _).1 (hs rfl)]
      · rintro rfl
        exact ⟨piece (loops 0 y), loops 0 y, fun _ => halfAngle (-c * (2 * Real.pi)),
          fun _ => rotation (-c * (2 * Real.pi)),
          ⟨Metric.mem_ball_self one_pos, isFree_empty _⟩,
          fun _ => ⟨⟨_, rfl⟩, Metric.mem_ball_self one_pos⟩,
          fun k => ⟨rfl, isHolonomy_loops c y _ _, fun _ =>
            (isSpinHolonomy_iff c y ⟨_, rfl⟩ (Metric.mem_ball_self one_pos) rfl _).2 rfl,
            fun h => absurd h (by simp [loopDatum])⟩, rfl⟩
    have hu : ∃! v, loopDatum.IsValue torusLift (torusForm c) y v :=
      ⟨_, (e _).2 rfl, fun v hv => (e v).1 hv⟩
    rw [CylinderDatum.value, dif_pos hu]
    exact (e _).1 hu.choose_spec.1
  show (List.map _ [((1 : ℝ), loopDatum)]).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
    CylinderDatum.eval, torusConnection]
  simp only [hv, MeasureTheory.integral_const_mul]
  rw [loopDatum.integral_μ, mul_one]

/-- It tells the two connections of one point of the quotient apart. -/
theorem eval_loopPerturbation_ne :
    loopPerturbation.eval (torusConnection 0).spin (torusConnection 0).form ≠
      loopPerturbation.eval (torusConnection (-1)).spin (torusConnection (-1)).form := by
  rw [eval_loopPerturbation, eval_loopPerturbation]
  norm_num [CircleModel.halfAngle_re, mul_div_cancel_left₀]

end FarTopology.Excision.TorusTurn

end
