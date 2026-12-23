import Canon.Other.Proofs.Knot.Concordance.Basic
import Canon.Other.Proofs.Knot.Concordance.SmoothlySlice
import Canon.Other.Proofs.Knot.Concordance.TopologicallySlice
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The equatorial disc of the four-ball

The disc cut out of the closed unit ball of `ℝ⁴` by the plane of the first two coordinates is a
neat smooth surface, and neat smooth surfaces in the ball are locally flat. The standard round
circle of `ℝ³` is placed on the boundary of this disc by inverse stereographic projection.
-/

noncomputable section

open scoped ContDiff

namespace Canon.EquatorialDisc

/-- Four-dimensional euclidean space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The euclidean plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The equatorial disc: the points of the closed ball in the plane of the first two axes. -/
def disc : Set E4 := {x | ‖x‖ ≤ 1 ∧ x 2 = 0 ∧ x 3 = 0}

lemma norm_sq_four (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp

lemma norm_sq_two (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

lemma norm_le_one_iff {α : Type*} [SeminormedAddCommGroup α] (x : α) :
    ‖x‖ ≤ 1 ↔ ‖x‖ ^ 2 ≤ 1 :=
  ⟨fun h => by nlinarith [norm_nonneg x], fun h => by nlinarith [norm_nonneg x]⟩

lemma norm_lt_one_iff {α : Type*} [SeminormedAddCommGroup α] (x : α) :
    ‖x‖ < 1 ↔ ‖x‖ ^ 2 < 1 :=
  ⟨fun h => by nlinarith [norm_nonneg x], fun h => by nlinarith [norm_nonneg x]⟩

lemma norm_eq_one_iff {α : Type*} [SeminormedAddCommGroup α] (x : α) :
    ‖x‖ = 1 ↔ ‖x‖ ^ 2 = 1 :=
  ⟨fun h => by simp [h], fun h => by nlinarith [norm_nonneg x]⟩

/-- The first two coordinates. -/
def proj (x : E4) : E2 := !₂[x 0, x 1]

/-- The inclusion of the plane of the first two axes. -/
def incl (y : E2) : E4 := !₂[y 0, y 1, 0, 0]

lemma norm_proj {x : E4} (h2 : x 2 = 0) (h3 : x 3 = 0) : ‖proj x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp [norm_sq_two, norm_sq_four, proj, h2, h3]

lemma norm_incl (y : E2) : ‖incl y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp [norm_sq_two, norm_sq_four, incl]

/-- The equatorial disc is a closed disc. -/
def discHomeomorph : disc ≃ₜ Metric.closedBall (0 : E2) 1 where
  toFun x := ⟨proj x.1, mem_closedBall_zero_iff.2 <| by rw [norm_proj x.2.2.1 x.2.2.2]; exact x.2.1⟩
  invFun y := ⟨incl y.1, by
    refine ⟨?_, by simp [incl], by simp [incl]⟩
    rw [norm_incl]; exact mem_closedBall_zero_iff.1 y.2⟩
  left_inv x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [incl, proj, x.2.2.1, x.2.2.2]
  right_inv y := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [incl, proj]
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

/-- A smooth chart of the ball about the interior points. -/
def innerChart : OpenPartialHomeomorph E4 E4 where
  toFun x := x + !₂[2, 0, 0, 0]
  invFun y := y - !₂[2, 0, 0, 0]
  source := Metric.ball 0 1
  target := Metric.ball !₂[2, 0, 0, 0] 1
  map_source' x hx := by simpa [dist_eq_norm] using hx
  map_target' x hx := by simpa [dist_eq_norm] using hx
  left_inv' x _ := by simp
  right_inv' x _ := by simp
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

/-- A smooth chart of the ball about the boundary points with positive first coordinate. -/
def rimChart : OpenPartialHomeomorph E4 E4 where
  toFun x := !₂[1 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2), x 1, x 2, x 3]
  invFun y := !₂[Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2), y 1, y 2, y 3]
  source := {x | 0 < x 0}
  target := {y | 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2}
  map_source' x (hx : 0 < x 0) := by simp; nlinarith
  map_target' y hy := by simpa using hy
  left_inv' x (hx : 0 < x 0) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
    rw [show x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 = x 0 ^ 2 by ring]
    exact Real.sqrt_sq hx.le
  right_inv' y (hy : 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp
    rw [Real.sq_sqrt hy.le]; ring
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  continuousOn_invFun := by
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop

lemma contDiff_rimChart : ContDiff ℝ ∞ rimChart := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [rimChart] <;> fun_prop

lemma contDiffOn_rimChart_symm : ContDiffOn ℝ ∞ rimChart.symm rimChart.target := by
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i <;> simp [rimChart]
  · refine ContDiffOn.sqrt (by fun_prop) fun y hy => (ne_of_gt ?_)
    simpa using hy
  all_goals fun_prop

/-- The isometry exchanging the first two coordinates. -/
def swap01 : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

lemma swap01_apply (x : E4) (i : Fin 4) : swap01 x i = x (Equiv.swap 0 1 i) := by
  simp [swap01, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- An isometry fixing the plane `x₂ = x₃ = 0` moves the rim chart to the other boundary
points of the disc. -/
lemma exists_chart_of_isometry (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : ∀ x : E4, (g x 2 = 0 ∧ g x 3 = 0) ↔ x 2 = 0 ∧ x 3 = 0) {p : E4} (hp : 0 < g p 0) :
    ∃ φ : OpenPartialHomeomorph E4 E4, p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x ∈ Metric.closedBall 0 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ disc ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  have key : ∀ x : E4, ‖x‖ ≤ 1 ↔ 0 ≤ rimChart (g x) 0 := fun x => by
    rw [norm_le_one_iff, ← g.norm_map, norm_sq_four]; simp [rimChart]
  refine ⟨g.toHomeomorph.toOpenPartialHomeomorph.trans rimChart, by simpa [rimChart] using hp,
    ?_, ?_, fun x _ => ?_, fun x _ => ?_⟩
  · exact (contDiff_rimChart.comp g.toContinuousLinearEquiv.contDiff).contDiffOn
  · exact (g.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_rimChart_symm.mono fun y hy => hy.1))
  · simpa using key x
  · simp [disc, key x, ← hg x, rimChart]

lemma isNeatSurfaceInBall_disc : IsNeatSurfaceInBall disc := by
  refine ⟨Metric.isCompact_of_isClosed_isBounded ?_ ?_,
    fun x hx => mem_closedBall_zero_iff.2 hx.1, fun p hp => ?_⟩
  · exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  · exact Metric.isBounded_closedBall.subset fun x hx => mem_closedBall_zero_iff.2 hx.1
  rcases hp.1.lt_or_eq with h | h
  · refine ⟨innerChart, mem_ball_zero_iff.2 h, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact (contDiff_id.add contDiff_const).contDiffOn
    · exact (contDiff_id.sub contDiff_const).contDiffOn
    all_goals
      have h1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
      have h2 : 0 ≤ x 0 + 2 := by
        have := norm_sq_four x
        nlinarith [norm_nonneg x, sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
      simp [innerChart, disc, h1.le, h2]
  · have hs : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have := norm_sq_four p
      rw [h, hp.2.1, hp.2.2] at this; linarith
    rcases lt_trichotomy (p 0) 0 with h0 | h0 | h0
    · exact exists_chart_of_isometry (LinearIsometryEquiv.neg ℝ)
        (fun x => by simp) (by simpa using h0)
    · have h1 : p 1 ≠ 0 := fun e => by simp [h0, e] at hs
      rcases lt_or_gt_of_ne h1 with h1 | h1
      · exact exists_chart_of_isometry (swap01.trans (LinearIsometryEquiv.neg ℝ))
          (fun x => by simp [swap01_apply, Equiv.swap_apply_of_ne_of_ne])
          (by simpa [swap01_apply] using h1)
      · exact exists_chart_of_isometry swap01
          (fun x => by simp [swap01_apply, Equiv.swap_apply_of_ne_of_ne])
          (by simpa [swap01_apply] using h1)
    · exact exists_chart_of_isometry (LinearIsometryEquiv.refl ℝ E4) (fun x => by simp) h0

open Classical in
/-- A neat smooth surface in the ball is a locally flat surface in it. -/
lemma isLocallyFlatSurface_of_isNeatSurfaceInBall {S : Set E4} (hS : IsNeatSurfaceInBall S) :
    IsLocallyFlatSurface (Subtype.val ⁻¹' S : Set (Metric.closedBall (0 : E4) 1)) := by
  refine ⟨(hS.1.isClosed.preimage continuous_subtype_val).isCompact, ?_⟩
  rintro ⟨p, hpB⟩ hp
  obtain ⟨φ, hpφ, -, -, hB, hSφ⟩ := hS.2.2 p hp
  refine ⟨
    { toFun := fun x => ⟨!₂[max (φ x.1 0) 0, φ x.1 1, φ x.1 2, φ x.1 3], by simp⟩
      invFun := fun y =>
        if h : φ.symm y.1 ∈ Metric.closedBall (0 : E4) 1 then ⟨_, h⟩ else ⟨p, hpB⟩
      source := {x | x.1 ∈ φ.source}
      target := {y | y.1 ∈ φ.target}
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := φ.open_source.preimage continuous_subtype_val
      open_target := φ.open_target.preimage continuous_subtype_val
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }, hpφ, ?_⟩
  case refine_7 =>
    intro x hx
    have h0 := (hB x.1 hx).1 x.2
    simp [hSφ x.1 hx, h0]
  all_goals clear hpφ hp
  · intro x hx
    have h0 := (hB x.1 hx).1 x.2
    have e : !₂[max (φ x.1 0) 0, φ x.1 1, φ x.1 2, φ x.1 3] = φ x.1 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [h0]
    simpa [e] using φ.map_source hx
  · intro y hy
    have h : φ.symm y.1 ∈ Metric.closedBall (0 : E4) 1 := by
      rw [hB _ (φ.map_target hy), φ.right_inv hy]; exact y.2
    simp only [Set.mem_ofPred_eq, dif_pos h]
    exact φ.map_target hy
  · intro x hx
    have h0 := (hB x.1 hx).1 x.2
    have e : !₂[max (φ x.1 0) 0, φ x.1 1, φ x.1 2, φ x.1 3] = φ x.1 := by
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [h0]
    simp [e, φ.left_inv hx, x.2]
  · intro y hy
    have h : φ.symm y.1 ∈ Metric.closedBall (0 : E4) 1 := by
      rw [hB _ (φ.map_target hy), φ.right_inv hy]; exact y.2
    refine Subtype.ext (PiLp.ext fun i => ?_)
    simp only [dif_pos h, φ.right_inv hy]
    fin_cases i <;> simp
    exact y.2
  · refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    have hc : ∀ j, ContinuousOn (fun x : Metric.closedBall (0 : E4) 1 => φ x.1 j)
        {x | x.1 ∈ φ.source} := fun j =>
      (PiLp.continuous_apply 2 _ j).comp_continuousOn
        (φ.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx)
    fin_cases i <;> simp
    · exact continuous_max.comp_continuousOn ((hc 0).prodMk continuousOn_const)
    all_goals exact hc _
  · refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
    refine (φ.continuousOn_symm.comp continuous_subtype_val.continuousOn fun y hy => hy).congr
      fun y hy => ?_
    have h : φ.symm y.1 ∈ Metric.closedBall (0 : E4) 1 := by
      rw [hB _ (φ.map_target hy), φ.right_inv hy]; exact y.2
    simp only [Function.comp_apply, dif_pos h]

lemma sqLength_unitCircleAt (s : ℝ) : sqLength (Link.unitCircleAt 0 s) = 1 := by
  simp [sqLength, Link.unitCircleAt]

lemma toSphereThree_unitCircleAt (s : ℝ) :
    (toSphereThree (Link.unitCircleAt 0 s)).1 =
      !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0, 0] := by
  refine PiLp.ext fun i => ?_
  have := sqLength_unitCircleAt s
  fin_cases i <;> simp [toSphereThree, SphereThree.mk', this] <;> simp [Link.unitCircleAt] <;> ring

lemma unlink_one_curve (i : Fin (Link.unlink 1).numComponents) (s : ℝ) :
    (Link.unlink 1).curve i s = Link.unitCircleAt 0 s := by
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  simp [Link.unlink]

lemma sphereImage_unlink_one :
    Subtype.val '' (Link.unlink 1).sphereImage = {x : E4 | ‖x‖ = 1 ∧ x 2 = 0 ∧ x 3 = 0} := by
  ext x
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hq
    rw [unlink_one_curve, toSphereThree_unitCircleAt, Set.mem_ofPred_eq, norm_eq_one_iff,
      norm_sq_four]
    simp
  · rintro ⟨h, h2, h3⟩
    rw [norm_eq_one_iff, norm_sq_four, h2, h3] at h
    obtain ⟨θ, hc, hs⟩ : ∃ θ : ℝ, Real.cos θ = x 0 ∧ Real.sin θ = x 1 := by
      refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_, ?_⟩
      all_goals
        have hn : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
          rw [norm_eq_one_iff, Complex.sq_norm, Complex.normSq_mk]; linarith
      · rw [Complex.cos_arg (fun e => by simp [e] at hn), hn]; simp
      · rw [Complex.sin_arg, hn]; simp
    refine ⟨_, ⟨Link.unitCircleAt 0 (θ / (2 * Real.pi)),
      Set.mem_iUnion.2 ⟨(0 : Fin 1), _, unlink_one_curve _ _⟩, rfl⟩, ?_⟩
    rw [toSphereThree_unitCircleAt, mul_div_cancel₀ θ (by positivity)]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [hc, hs, h2, h3]

lemma disc_inter_sphere :
    disc ∩ Metric.sphere 0 1 = Subtype.val '' Knot.unknot.1.sphereImage := by
  rw [show Knot.unknot.1 = Link.unlink 1 from rfl, sphereImage_unlink_one]
  ext x
  simp [disc]
  exact ⟨fun h => ⟨h.2, h.1.2.1, h.1.2.2⟩, fun h => ⟨⟨h.1.le, h.2.1, h.2.2⟩, h.1⟩⟩

/-- The inclusion of the plane as a linear map. -/
def inclₗ : E2 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := incl
      map_add' := fun x y => PiLp.ext fun i => by fin_cases i <;> simp [incl]
      map_smul' := fun r x => PiLp.ext fun i => by fin_cases i <;> simp [incl] }

lemma coe_inclₗ : ⇑inclₗ = incl := rfl

lemma incl_injective : Function.Injective incl := fun x y h => PiLp.ext fun i => by
  have h0 := congrArg (fun z : E4 => z 0) h
  have h1 := congrArg (fun z : E4 => z 1) h
  fin_cases i <;> simp [incl] at h0 h1 ⊢ <;> assumption

/-- The equatorial disc makes the unknot smoothly slice. -/
lemma isSmoothlySlice_unknot : Knot.unknot.IsSmoothlySlice := by
  refine ⟨disc, inclₗ, inclₗ.contDiff, incl_injective.injOn, fun z _ => ?_, ?_,
    isNeatSurfaceInBall_disc, disc_inter_sphere, ?_⟩
  · rw [inclₗ.fderiv]; exact incl_injective
  · rw [coe_inclₗ]
    ext x
    refine ⟨?_, fun hx => ⟨proj x, mem_closedBall_zero_iff.2 ((norm_proj hx.2.1 hx.2.2).trans_le hx.1),
      PiLp.ext fun i => by fin_cases i <;> simp [incl, proj, hx.2.1, hx.2.2]⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨(norm_incl y).trans_le (mem_closedBall_zero_iff.1 hy), by simp [incl], by simp [incl]⟩
  · rw [coe_inclₗ, show Knot.unknot.1 = Link.unlink 1 from rfl, sphereImage_unlink_one]
    ext x
    refine ⟨?_, fun hx => ⟨proj x, mem_sphere_zero_iff_norm.2 ((norm_proj hx.2.1 hx.2.2).trans hx.1),
      PiLp.ext fun i => by fin_cases i <;> simp [incl, proj, hx.2.1, hx.2.2]⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨(norm_incl y).trans (mem_sphere_zero_iff_norm.1 hy), by simp [incl], by simp [incl]⟩

end Canon.EquatorialDisc
