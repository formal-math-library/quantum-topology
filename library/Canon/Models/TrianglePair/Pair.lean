import Canon.Topology.Knot.Khovanov.Diagram
import Canon.Models.TrianglePair.Meets
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace TrianglePair

open Set Real Khovanov
open scoped ContDiff

/-- The angle function `t ↦ 2πt` has constant derivative `2π`. -/
lemma hasDerivAt_angle (t : ℝ) : HasDerivAt (fun u => 2 * π * u) (2 * π) t :=
  ((hasDerivAt_id' t).const_mul (2 * π)).congr_deriv (mul_one _)

/-- Raising the parameter by `1` raises the angle by `2π`. -/
lemma angle_add_one (t : ℝ) : 2 * π * (t + 1) = 2 * π * t + 2 * π := by
  rw [mul_add, mul_one]

/-- If two parameters give angles with the same sine and the same cosine, then they differ by an
integer. -/
lemma exists_int_of_sin_cos {x y : ℝ}
    (hsin : sin (2 * π * x) = sin (2 * π * y)) (hcos : cos (2 * π * x) = cos (2 * π * y)) :
    ∃ m : ℤ, y = x + m := by
  have key : Circle.exp (2 * π * x) = Circle.exp (2 * π * y) := by
    ext : 1
    apply Complex.ext
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hcos]
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hsin]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 key
  refine ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  push_cast
  linear_combination -hm

/-- Shifting the parameter by an integer does not move the point on a component. -/
lemma toFun_add_int (E : PlaneDiagram) (c : Fin E.n) (m : ℤ) (x : ℝ) :
    E.toFun c (x + m) = E.toFun c x := by
  have hper := (E.periodic c).int_mul m x
  rwa [mul_one] at hper

/-- The disc that supports the move: the closed unit disc of the plane. -/
def flipDisc : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 ≤ 1}

/-- Under the identification of `ℝ × ℝ` with `ℂ`, the squared norm is `x² + y²`. -/
lemma norm_chart_sq (w : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.toHomeomorph.symm w‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
  have e : Complex.equivRealProdCLM.toHomeomorph.symm w = (w.1 : ℂ) + w.2 * Complex.I :=
    Complex.equivRealProdCLM_symm_apply w
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- In the complex chart, the disc is the closed ball of radius `1` about `0`. -/
lemma flipDisc_eq : flipDisc =
    Complex.equivRealProdCLM.toHomeomorph.symm ⁻¹' Metric.closedBall 0 1 := by
  ext w
  simp only [mem_preimage, mem_closedBall_zero_iff, flipDisc, mem_ofPred_eq]
  rw [← norm_chart_sq w]
  exact sq_le_one_iff₀ (norm_nonneg _)

/-- A point is interior to the disc exactly when `x² + y² < 1`. -/
lemma mem_interior_flipDisc {w : ℝ × ℝ} :
    w ∈ interior flipDisc ↔ w.1 ^ 2 + w.2 ^ 2 < 1 := by
  rw [← norm_chart_sq w, flipDisc_eq, ← Homeomorph.preimage_interior,
    interior_closedBall _ one_ne_zero, mem_preimage, mem_ball_zero_iff]
  exact (sq_lt_one_iff₀ (norm_nonneg _)).symm

/-- A point is on the boundary of the disc exactly when `x² + y² = 1`. -/
lemma mem_frontier_flipDisc {w : ℝ × ℝ} :
    w ∈ frontier flipDisc ↔ w.1 ^ 2 + w.2 ^ 2 = 1 := by
  rw [← norm_chart_sq w, flipDisc_eq, ← Homeomorph.preimage_frontier,
    frontier_closedBall _ one_ne_zero, mem_preimage, mem_sphere_iff_norm, sub_zero]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm

/-- `flipDisc` is a closed disc in the sense of curve diagrams. -/
lemma isClosedDisc_flipDisc : CurveDiagram.IsClosedDisc (ℝ × ℝ) flipDisc := by
  refine ⟨fun z => Complex.equivRealProdCLM.toHomeomorph z,
    Complex.equivRealProdCLM.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
  ext p
  rw [flipDisc_eq]
  simp only [mem_preimage, mem_range, Subtype.exists, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, e⟩
    rw [← e, Homeomorph.symm_apply_apply]
    exact hz
  · intro hp
    exact ⟨_, hp, Homeomorph.apply_symm_apply _ _⟩

/-- A diagram is level when the height is constant along each of its components. -/
def IsLevel (D : PlaneDiagram) : Prop := ∀ j u, (D.toFun j u).2 = (D.toFun j 0).2

/-- Twisting a level component rotates its projection, and the angle of rotation at a point
depends on `x² + y²` alone. -/
lemma twist_level_fst {E : PlaneDiagram} (hE : IsLevel E) (r : ℝ) (c : Fin E.n) :
    (fun x => (twist r (E.toFun c x)).1) = fun x =>
      rot2 ((fun y => r * (radialCut y * heightCut (E.toFun c 0).2))
        ((E.toFun c x).1.1 ^ 2 + (E.toFun c x).1.2 ^ 2)) (E.toFun c x).1 := by
  funext v
  rw [twist_apply, twistAngle, hE c v]
  rfl

/-- Twisting keeps components smooth. -/
lemma twist_contDiff (E : PlaneDiagram) (r : ℝ) (c : Fin E.n) :
    ContDiff ℝ ∞ (fun x => twist r (E.toFun c x)) :=
  ContDiff.comp (contDiff_twist r) (E.smooth c)

/-- Twisting keeps the period `1` of a component. -/
lemma twist_periodic (E : PlaneDiagram) (r : ℝ) (c : Fin E.n) :
    Function.Periodic (fun x => twist r (E.toFun c x)) 1 := by
  intro u
  change twist r (E.toFun c (u + 1)) = twist r (E.toFun c u)
  rw [E.periodic c u]

/-- Twisting creates no double points in space: the link stays embedded. -/
lemma twist_eq (E : PlaneDiagram) (r : ℝ) (c d : Fin E.n) (x y : ℝ)
    (hxy : twist r (E.toFun c x) = twist r (E.toFun d y)) : c = d ∧ ∃ m : ℤ, y = x + m := by
  have hpt : E.toFun c x = E.toFun d y := twist_injective r hxy
  exact E.eq c d x y hpt

/-- The projection of a twisted level component has nowhere vanishing velocity. -/
lemma twist_deriv_ne_zero {E : PlaneDiagram} (hE : IsLevel E) (r : ℝ) (c : Fin E.n) (x : ℝ) :
    deriv (fun y => (twist r (E.toFun c y)).1) x ≠ 0 := by
  have hcut : Differentiable ℝ radialCut := contDiff_radialCut.differentiable (by norm_num)
  have hangle : Differentiable ℝ
      (fun u => r * (radialCut u * heightCut (E.toFun c 0).2)) := by
    fun_prop
  have hproj : Differentiable ℝ (fun v => (E.toFun c v).1) :=
    (contDiff_fst.comp (E.smooth c)).differentiable (by norm_num)
  rw [twist_level_fst hE]
  exact turned_deriv_ne_zero (q := fun v => (E.toFun c v).1)
    (g := fun u => r * (radialCut u * heightCut (E.toFun c 0).2)) (hproj x).hasDerivAt
    (hangle _).hasDerivAt (E.deriv_ne_zero c x)

/-- Twists do not move points whose projection is not interior to the disc. -/
lemma twist_of_not_mem_interior {r : ℝ} {z : (ℝ × ℝ) × ℝ} (hz : z.1 ∉ interior flipDisc) :
    twist r z = z := by
  have hle : 1 ≤ z.1.1 ^ 2 + z.1.2 ^ 2 :=
    not_lt.1 fun hlt => hz (mem_interior_flipDisc.2 hlt)
  refine twist_of_angle (twistAngle_of_le ?_)
  linarith

/-- Twists do not move points that project to the boundary circle of the disc. -/
lemma twist_of_mem_frontier {r : ℝ} {p : (ℝ × ℝ) × ℝ} (hz : p.1 ∈ frontier flipDisc) :
    twist r p = p := by
  refine twist_of_not_mem_interior fun hi => ?_
  have hlt := mem_interior_flipDisc.1 hi
  have heq := mem_frontier_flipDisc.1 hz
  linarith

/-- A point projects into the interior of the disc exactly when its twist does. -/
lemma twist_mem_interior_iff (r : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (twist r z).1 ∈ interior flipDisc ↔ z.1 ∈ interior flipDisc := by
  simp only [mem_interior_flipDisc, twist_sq]

/-- A point projects to the boundary of the disc exactly when its twist does. -/
lemma twist_mem_frontier_iff (r : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (twist r z).1 ∈ frontier flipDisc ↔ z.1 ∈ frontier flipDisc := by
  simp only [mem_frontier_flipDisc, twist_sq]

/-- A point projects into the disc exactly when its twist does. -/
lemma twist_mem_flipDisc_iff (r : ℝ) (z : (ℝ × ℝ) × ℝ) :
    (twist r z).1 ∈ flipDisc ↔ z.1 ∈ flipDisc := by
  simp only [twist_sq, flipDisc, mem_ofPred_eq]

/-- A diagram is isotopic, within the disc, to its image under a twist. The isotopy runs through
the twists by `u` times the full amount, for `u` from `0` to `1`. -/
theorem isotopicIn_of_twist {E F : PlaneDiagram} (r : ℝ) (hEF : E.n = F.n)
    (htw : ∀ c x, F.toFun (finCongr hEF c) x = twist r (E.toFun c x)) :
    E.IsotopicIn flipDisc F := by
  have hstart : twist (((0 : unitInterval) : ℝ) * r) = Homeomorph.refl _ := by
    ext x : 1
    rw [Set.Icc.coe_zero, zero_mul,
      twist_zero, Homeomorph.refl_apply, id]
  have hfix : ∀ (u : unitInterval) (x : (ℝ × ℝ) × ℝ), x.1 ∉ interior flipDisc →
      twist ((u : ℝ) * r) x = x := fun _ _ hx => twist_of_not_mem_interior hx
  have hcont : Continuous
      (fun q : unitInterval × ((ℝ × ℝ) × ℝ) => twist ((q.1 : ℝ) * r) q.2) :=
    continuous_rotXY.comp
      ((((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
        (continuous_twistAngle.comp continuous_snd)).prodMk continuous_snd)
  refine ⟨fun u => twist ((u : ℝ) * r), hcont, hstart, hfix, finCongr hEF, fun c =>
    ⟨Homeomorph.refl ℝ, strictMono_id, fun _ => rfl, fun v => ?_⟩⟩
  change twist (((1 : unitInterval) : ℝ) * r) (E.toFun c v) = F.toFun (finCongr hEF c) v
  rw [Set.Icc.coe_one, one_mul, htw c v]

/-- The twist of an arc in the disc is again an arc in the disc, provided the diagram is level. -/
theorem isArcIn_of_twist {E F : PlaneDiagram} (hE : IsLevel E) {r : ℝ} {c : Fin E.n}
    {d : Fin F.n} (htw : ∀ x, F.toFun d x = twist r (E.toFun c x)) {x y : ℝ}
    (harc : E.IsArcIn flipDisc c x y) : F.IsArcIn flipDisc d x y := by
  obtain ⟨hlt, hle, hx, hy, hin, hinj⟩ := harc
  refine ⟨hlt, hle, ?_, ?_, fun u hu => ?_, fun u hu v hv e => ?_⟩
  · rw [htw]
    exact (twist_mem_frontier_iff r _).2 hx
  · rw [htw]
    exact (twist_mem_frontier_iff r _).2 hy
  · rw [htw]
    exact (twist_mem_interior_iff r _).2 (hin u hu)
  · simp only [htw] at e
    have e' := twist_fst_inj (by rw [hE c u, hE c v]) e
    exact hinj hu hv (congrArg Prod.fst e')

/-- Twisting leaves the endpoints of an arc on the boundary circle where they are. -/
lemma twist_end_eq {D D' : PlaneDiagram} {s : ℝ}
    {i : Fin D.n} {j : Fin D'.n} (htw : ∀ x, D'.toFun j x = twist s (D.toFun i x)) {y : ℝ}
    (hy : (D.toFun i y).1 ∈ frontier flipDisc) : (D.toFun i y).1 = (D'.toFun j y).1 :=
  congrArg Prod.fst ((htw y).trans (twist_of_mem_frontier hy)).symm

/-- The flip uses three circles; these are their centres. -/
noncomputable def flipC :
    Fin 3 → ℝ × ℝ
  | 0 => (-43 / 10, -13 / 10)
  | 1 => (53 / 10, -13 / 10)
  | 2 => (0, -5)

/-- The circles of the flip: the one with index `c` has centre `flipC c`, radius `5` and constant
height `c`. -/
noncomputable def flipFun (c : Fin 3) (x : ℝ) : (ℝ × ℝ) × ℝ :=
  (((flipC c).1 + 5 * cos (2 * π * x), (flipC c).2 + 5 * sin (2 * π * x)), (c : ℝ))

/-- The projection of `flipFun c` stays on the circle about `flipC c`. -/
lemma onCirc_flipFun (c : Fin 3) (x : ℝ) : OnCirc (flipC c) (flipFun c x).1 := by
  have hsc := sin_sq_add_cos_sq (2 * π * x)
  unfold OnCirc flipFun
  simp only [add_sub_cancel_left]
  linear_combination 25 * hsc

/-- The projected velocity of `flipFun c` is `2π` times the radius vector after a quarter turn. -/
lemma flipFun_velocity (c : Fin 3) (x : ℝ) : deriv (fun y => (flipFun c y).1) x =
    (2 * π * -((flipFun c x).1.2 - (flipC c).2), 2 * π * ((flipFun c x).1.1 - (flipC c).1)) := by
  have hfst := ((hasDerivAt_angle x).cos.const_mul 5).const_add (flipC c).1
  have hsnd := ((hasDerivAt_angle x).sin.const_mul 5).const_add (flipC c).2
  have hboth : HasDerivAt (fun u => (flipFun c u).1)
      (5 * (-sin (2 * π * x) * (2 * π)), 5 * (cos (2 * π * x) * (2 * π))) x := hfst.prodMk hsnd
  rw [hboth.deriv]
  refine Prod.ext ?_ ?_ <;> simp only [flipFun] <;> ring

/-- No point of the plane is on all three circles. -/
lemma not_onCirc_three {z : ℝ × ℝ} (e0 : OnCirc (flipC 0) z) (e1 : OnCirc (flipC 1) z)
    (e2 : OnCirc (flipC 2) z) : False := by
  unfold OnCirc at e0 e1 e2
  simp only [flipC] at e0 e1 e2
  have hfst : z.1 = 1 / 2 := by linear_combination (5 / 96) * (e0 - e1)
  have hsnd : z.2 = -13 / 185 := by
    linear_combination (-5 / 37) * (e0 - e2) + (43 / 37) * hfst
  rw [hfst, hsnd] at e2
  norm_num at e2

/-- At a common point of two different circles the radius vectors are linearly independent, so the
circles cross transversally there. -/
lemma flip_cross_ne {c d : Fin 3} (hcd : c ≠ d) {z : ℝ × ℝ} (hc : OnCirc (flipC c) z)
    (hd : OnCirc (flipC d) z) :
    (z.1 - (flipC c).1) * (z.2 - (flipC d).2) - (z.2 - (flipC c).2) * (z.1 - (flipC d).1) ≠ 0 := by
  refine onCirc_cross_ne hc hd ?_ ?_
  all_goals
    fin_cases c <;> fin_cases d <;> first | exact absurd rfl hcd | norm_num [flipC]

/-- All points of the plane that are on at least two of the circles. -/
def flipPts : Set (ℝ × ℝ) :=
  ⋃ k : Fin 3, ⋃ l : Fin 3, {y | k ≠ l ∧ OnCirc (flipC k) y ∧ OnCirc (flipC l) y}

/-- There are only finitely many meeting points of the circles. -/
lemma finite_flipPts : Set.Finite flipPts := by
  refine Set.finite_iUnion fun c => Set.finite_iUnion fun d => ?_
  rcases eq_or_ne c d with hcd | hcd
  · exact Set.finite_empty.subset fun y hy => (hy.1 hcd).elim
  · refine (finite_onCirc_inter (A := flipC c) (B := flipC d) ?_).subset fun y hy => hy.2
    fin_cases c <;> fin_cases d <;> first | exact absurd rfl hcd | norm_num [flipC]

/-- Two distinct points of the link with the same projection belong to different circles. -/
lemma flipFun_ne {c d : Fin 3} {x y : ℝ} (hproj : (flipFun c x).1 = (flipFun d y).1)
    (hpt : flipFun c x ≠ flipFun d y) : c ≠ d := by
  intro hcd
  subst hcd
  exact hpt (Prod.ext hproj rfl)

/-- The undeformed diagram `D` of the flip. Its components are the circles of radius `5` with centres
`(-43/10, -13/10)`, `(53/10, -13/10)` and `(0, -5)`, placed at heights `0`, `1` and `2`. Inside the
unit disc they appear as three strands bounding a small triangle, whose corners are near
`(1/2, 1/10)`, `(0.54, -0.03)` and `(0.47, -0.02)`. -/
noncomputable def flipBase :
    PlaneDiagram where
  n := 3
  toFun := flipFun
  smooth _ := by
    unfold flipFun
    fun_prop
  periodic _ x := by simp only [flipFun, angle_add_one, sin_add_two_pi, cos_add_two_pi]
  eq c d x y hxy := by
    have hcd : c = d := by
      have hheight := congrArg Prod.snd hxy
      simp only [flipFun, Nat.cast_inj] at hheight
      exact Fin.ext hheight
    subst hcd
    have hcos := congrArg (fun p => p.1.1) hxy
    have hsin := congrArg (fun p => p.1.2) hxy
    simp only [flipFun, add_right_inj] at hcos hsin
    exact ⟨rfl, exists_int_of_sin_cos (by linarith) (by linarith)⟩
  deriv_ne_zero c x := by
    change deriv (fun v => (flipFun c v).1) x ≠ 0
    rw [flipFun_velocity]
    intro hzero
    obtain ⟨hsnd, hfst⟩ := Prod.ext_iff.1 hzero
    simp only [mul_eq_zero, neg_eq_zero, sub_eq_zero, pi_ne_zero, OfNat.ofNat_ne_zero, false_or,
      Prod.fst_zero, Prod.snd_zero] at hsnd hfst
    -- a vanishing velocity would put the point at the centre of its own circle
    have hcirc := onCirc_flipFun c x
    rw [OnCirc, hsnd, hfst] at hcirc
    norm_num at hcirc
  no_triple c d e x y z hxy hxz := by
    by_cases hcd : c = d
    · subst hcd
      exact Or.inl (Prod.ext hxy rfl)
    by_cases hce : c = e
    · subst hce
      exact Or.inr (Or.inl (Prod.ext hxz rfl))
    by_cases hde : d = e
    · subst hde
      exact Or.inr (Or.inr (Prod.ext (hxy.symm.trans hxz) rfl))
    exfalso
    have cover : ∀ a b c m : Fin 3, a ≠ b → a ≠ c → b ≠ c → m = a ∨ m = b ∨ m = c := by decide
    have on : ∀ (m : Fin 3) (w : ℝ), (flipFun m w).1 = (flipFun c x).1 →
        OnCirc (flipC m) (flipFun c x).1 := by
      intro m w hw
      rw [← hw]
      exact onCirc_flipFun m w
    have all : ∀ m : Fin 3, OnCirc (flipC m) (flipFun c x).1 := by
      intro m
      rcases cover c d e m hcd hce hde with rfl | rfl | rfl
      · exact on _ x rfl
      · exact on _ y hxy.symm
      · exact on _ z hxz.symm
    exact not_onCirc_three (all 0) (all 1) (all 2)
  transverse c d x y hproj hpt := by
    change (deriv (fun v => (flipFun c v).1) x).1 * (deriv (fun v => (flipFun d v).1) y).2 -
      (deriv (fun v => (flipFun c v).1) x).2 * (deriv (fun v => (flipFun d v).1) y).1 ≠ 0
    have hother := onCirc_flipFun d y
    rw [← hproj] at hother
    have hdet := flip_cross_ne (flipFun_ne hproj hpt) (onCirc_flipFun c x) hother
    rw [flipFun_velocity, flipFun_velocity, ← hproj]
    generalize (flipFun c x).1 = w at hdet ⊢
    have hscale : (2 * π) ^ 2 ≠ 0 := by positivity
    intro hzero
    dsimp only at hzero
    refine hdet (mul_left_cancel₀ hscale ?_)
    linear_combination hzero
  finite := by
    refine finite_flipPts.subset fun w hw => ?_
    obtain ⟨c, d, x, y, hx, hy, hpt⟩ := hw
    have hc : OnCirc (flipC c) w := by
      rw [← hx]
      exact onCirc_flipFun c x
    have hd : OnCirc (flipC d) w := by
      rw [← hy]
      exact onCirc_flipFun d y
    exact Set.mem_iUnion.2
      ⟨c, Set.mem_iUnion.2 ⟨d, flipFun_ne (hx.trans hy.symm) hpt, hc, hd⟩⟩

/-- Every component of `flipBase` stays at one height, so the diagram is level. -/
lemma flipBase_isLevel :
    IsLevel flipBase := by
  intro _ _
  exact rfl

/-- The curves making up the diagram after the move, `D' = twist θ₀ ∘ D`. -/
noncomputable def movedFun (c : Fin 3) (x : ℝ) :
    (ℝ × ℝ) × ℝ :=
  twist turnAngle (flipFun c x)

/-- The squared distance `x² + y²` from the origin, read along the top circle. -/
noncomputable def topSq (x : ℝ) : ℝ :=
  (flipFun 2 x).1.1 ^ 2 + (flipFun 2 x).1.2 ^ 2

/-- The move fixes the components at heights `0` and `1`. -/
lemma movedFun_of_ne {k : Fin 3} (hlow : k ≠ 2) (x : ℝ) :
    movedFun k x = flipFun k x :=
  twist_of_angle <| twistAngle_of_height_le <| by
    fin_cases k <;> first | exact absurd rfl hlow | norm_num [flipFun]

/-- On the top component the move is a rotation by the angle `θ₀ A(x² + y²)`. -/
lemma movedFun_two (x : ℝ) :
    (movedFun 2 x).1 =
      rot2 (turnAngle * radialCut (topSq x)) (flipFun 2 x).1 := by
  have full : heightCut (flipFun 2 x).2 = 1 := heightCut_of_ge (by norm_num [flipFun])
  rw [movedFun, twist_apply, twistAngle, full, mul_one]
  rfl

/-- The top component runs on the circle with centre `(0, -5)`. -/
lemma onCirc_top (x : ℝ) :
    OnCirc (0, -5) (flipFun 2 x).1 :=
  onCirc_flipFun 2 x

/-- A point of the moved top strand on a lower circle never comes from the annulus: it comes
either from beyond it, where nothing moves, or from within it, where the move is the rigid turn
by `θ₀`. -/
lemma moved_two_cases {i : Fin 3} (hlow : i ≠ 2) (x : ℝ)
    (hon : OnCirc (flipC i) (movedFun 2 x).1) :
    (81 / 100 < topSq x ∧ (movedFun 2 x).1 = (flipFun 2 x).1) ∨
      (topSq x < 49 / 100 ∧ (movedFun 2 x).1 = rot2 turnAngle (flipFun 2 x).1) := by
  by_cases far : 81 / 100 < topSq x
  · refine Or.inl ⟨far, ?_⟩
    rw [movedFun_two, radialCut_of_le far.le, mul_zero, rot2_zero]
  by_cases core : topSq x < 49 / 100
  · refine Or.inr ⟨core, ?_⟩
    rw [movedFun_two, radialCut_of_le_one core.le, mul_one]
  exfalso
  have hout := not_lt.1 far
  have hin := not_lt.1 core
  rw [movedFun_two] at hon
  have hnonneg : 0 ≤ radialCut (topSq x) := smoothTransition.nonneg _
  have hle : radialCut (topSq x) ≤ 1 := smoothTransition.le_one _
  obtain ⟨hcos, hsin, hsin'⟩ := cos_sin_turn hnonneg hle
  have hunit := sin_sq_add_cos_sq (turnAngle * radialCut (topSq x))
  fin_cases i
  · exact annulus_not_onCirc0 (onCirc_top x) hin hout hcos hsin hsin' hunit hon
  · exact annulus_not_onCirc1 (onCirc_top x) hin hout hcos hsin hsin' hunit hon
  · exact absurd rfl hlow

/-- The function `topSq` depends continuously on the parameter. -/
lemma continuous_topSq :
    Continuous topSq := by
  unfold topSq flipFun
  fun_prop

/-- Around a parameter whose point lies beyond the annulus, the top strand stays where it was. -/
lemma moved_two_eventually_far {x : ℝ} (hfar : 81 / 100 < topSq x) :
    (fun y => (movedFun 2 y).1) =ᶠ[nhds x] fun y => (flipFun 2 y).1 := by
  have near := continuousAt_const.eventually_lt continuous_topSq.continuousAt hfar
  filter_upwards [near] with v hv
  rw [movedFun_two, radialCut_of_le hv.le, mul_zero, rot2_zero]

/-- Around a parameter whose point lies within the annulus, the top strand undergoes the rigid
turn by `θ₀`. -/
lemma moved_two_eventually_core {x : ℝ} (hcore : topSq x < 49 / 100) :
    (fun y => (movedFun 2 y).1) =ᶠ[nhds x] fun y => rot2 turnAngle (flipFun 2 y).1 := by
  have near := continuous_topSq.continuousAt.eventually_lt continuousAt_const hcore
  filter_upwards [near] with v hv
  rw [movedFun_two, radialCut_of_le_one hv.le, mul_one]

/-- The formula for the velocity of a circle of the flip, stated with `HasDerivAt`. -/
lemma flipFun_hasDerivAt (c : Fin 3) (x : ℝ) :
    HasDerivAt (fun y => (flipFun c y).1)
      (2 * π * -((flipFun c x).1.2 - (flipC c).2),
        2 * π * ((flipFun c x).1.1 - (flipC c).1)) x := by
  rw [← flipFun_velocity c x]
  refine DifferentiableAt.hasDerivAt ?_
  unfold flipFun
  fun_prop

/-- Within the annulus, turning the old velocity of the top strand by `θ₀` gives the new one. -/
lemma moved_two_hasDerivAt_core {x : ℝ} (hcore : topSq x < 49 / 100) :
    HasDerivAt (fun y => (movedFun 2 y).1)
      (rot2 turnAngle
        (2 * π * -((flipFun 2 x).1.2 - (flipC 2).2), 2 * π * ((flipFun 2 x).1.1 - (flipC 2).1)))
      x := by
  have vel := flipFun_hasDerivAt 2 x
  have velx := (hasFDerivAt_fst (𝕜 := ℝ) (p := (flipFun 2 x).1)).comp_hasDerivAt x vel
  have vely := (hasFDerivAt_snd (𝕜 := ℝ) (p := (flipFun 2 x).1)).comp_hasDerivAt x vel
  have hturn := moved_two_eventually_core hcore
  refine HasDerivAt.congr_of_eventuallyEq ?_ hturn
  unfold rot2
  exact ((velx.mul_const _).sub (vely.mul_const _)).prodMk
    ((velx.mul_const _).add (vely.mul_const _))

/-- After the move, each of the lower components is still on its original circle. -/
lemma moved_on {m : Fin 3} (hlow : m ≠ 2) (x : ℝ) :
    OnCirc (flipC m) (movedFun m x).1 := by
  simpa only [movedFun_of_ne hlow] using onCirc_flipFun m x

/-- No point lies on both lower circles and on the top circle turned by `θ₀`. -/
lemma not_onCirc_turned_three {z : ℝ × ℝ} (e0 : OnCirc (flipC 0) z) (e1 : OnCirc (flipC 1) z)
    (e2 : OnCirc (7 / 5, -24 / 5) z) : False := by
  unfold OnCirc at e0 e1 e2
  simp only [flipC] at e0 e1 e2
  -- the differences of the equations are linear and determine the point
  have hfst : z.1 = 1 / 2 := by linear_combination (5 / 96) * (e0 - e1)
  have hsnd : z.2 = 22 / 175 := by
    linear_combination (-1 / 7) * (e0 - e2) + (57 / 35) * hfst
  rw [hfst, hsnd] at e2
  norm_num at e2

/-- The projections of the three moved components do not all pass through one point. -/
lemma moved_no_three (x y z : ℝ) (hxy : (movedFun 0 x).1 = (movedFun 1 y).1)
    (hxz : (movedFun 0 x).1 = (movedFun 2 z).1) : False := by
  have on0 : OnCirc (flipC 0) (movedFun 2 z).1 := by
    rw [← hxz]
    exact moved_on (m := 0) (by decide) x
  have on1 : OnCirc (flipC 1) (movedFun 2 z).1 := by
    rw [← hxz, hxy]
    exact moved_on (m := 1) (by decide) y
  rcases moved_two_cases (i := 0) (by decide) z on0 with ⟨-, hz⟩ | ⟨-, hz⟩ <;>
    rw [hz] at on0 on1
  · exact not_onCirc_three on0 on1 (onCirc_flipFun 2 z)
  · exact not_onCirc_turned_three on0 on1 (onCirc_rot_turn (onCirc_top z))

/-- The same for any three pairwise different indices: the moved components with these indices
share no point of the plane. -/
lemma moved_no_triple {c d e : Fin 3} {x y z : ℝ} (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hxy : (movedFun c x).1 = (movedFun d y).1) (hxz : (movedFun c x).1 = (movedFun e z).1) :
    False := by
  have cover : ∀ a b c m : Fin 3, a ≠ b → a ≠ c → b ≠ c → m = a ∨ m = b ∨ m = c := by decide
  have hits : ∀ m : Fin 3, ∃ w, (movedFun m w).1 = (movedFun c x).1 := by
    intro m
    rcases cover c d e m hcd hce hde with rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨y, hxy.symm⟩, ⟨z, hxz.symm⟩]
  obtain ⟨u, hu⟩ := hits 0
  obtain ⟨v, hv⟩ := hits 1
  obtain ⟨w, hw⟩ := hits 2
  exact moved_no_three u v w (hu.trans hv.symm) (hu.trans hw.symm)

/-- Two different points of the moved link with the same projection belong to different
components. -/
lemma movedFun_ne {c d : Fin 3} {x y : ℝ} (hproj : (movedFun c x).1 = (movedFun d y).1)
    (hpt : movedFun c x ≠ movedFun d y) : c ≠ d := by
  intro hcd
  subst hcd
  exact hpt (Prod.ext hproj rfl)

/-- Wherever the turned top circle meets a lower circle, the two are transverse. -/
lemma turned_cross_ne {i : Fin 3} (hlow : i ≠ 2) {z : ℝ × ℝ} (hz : OnCirc (flipC i) z)
    (hturn : OnCirc (7 / 5, -24 / 5) z) :
    (z.1 - (flipC i).1) * (z.2 - (-24 / 5)) - (z.2 - (flipC i).2) * (z.1 - 7 / 5) ≠ 0 := by
  refine onCirc_cross_ne hz hturn ?_ ?_
  all_goals
    fin_cases i <;> first | exact absurd rfl hlow | norm_num [flipC]

/-- The moved top strand crosses each lower component with independent velocities. -/
lemma moved_cross_ne {i : Fin 3} (hlow : i ≠ 2) {x y : ℝ}
    (hproj : (movedFun i x).1 = (movedFun 2 y).1) :
    (deriv (fun u => (movedFun i u).1) x).1 * (deriv (fun u => (movedFun 2 u).1) y).2 -
      (deriv (fun u => (movedFun i u).1) x).2 * (deriv (fun u => (movedFun 2 u).1) y).1 ≠ 0 := by
  have hfixed : (fun u => (movedFun i u).1) = fun u => (flipFun i u).1 := by
    funext v
    rw [movedFun_of_ne hlow]
  have hcirc := moved_on hlow x
  rw [hproj] at hcirc
  rw [hfixed]
  rcases moved_two_cases hlow y hcirc with ⟨far, hy⟩ | ⟨core, hy⟩
  · -- beyond the annulus this is a crossing of the base diagram
    rw [(moved_two_eventually_far far).deriv_eq]
    rw [movedFun_of_ne hlow, hy] at hproj
    have hpt : flipFun i x ≠ flipFun 2 y := fun heq =>
      hlow (flipBase.eq i (2 : Fin 3) x y heq).1
    exact flipBase.transverse i (2 : Fin 3) x y hproj hpt
  · -- within it the top strand runs on the turned circle
    rw [(moved_two_hasDerivAt_core core).deriv, flipFun_velocity]
    rw [movedFun_of_ne hlow, hy] at hproj
    rw [hy] at hcirc
    have hdet := turned_cross_ne hlow hcirc (onCirc_rot_turn (onCirc_top y))
    rw [hproj]
    generalize (flipFun 2 y).1 = w at hdet ⊢
    simp only [flipC, rot2, sin_turnAngle, cos_turnAngle] at hdet ⊢
    have hscale : (2 * π) ^ 2 ≠ 0 := by positivity
    intro hzero
    refine hdet (mul_left_cancel₀ hscale ?_)
    linear_combination hzero

/-- The moved diagram `D'`. It is the base diagram with the top circle rotated about the origin:
by the full angle `θ₀` where `x² + y² ≤ 49/100`, and by an angle that falls to zero as `x² + y²`
rises to `81/100`. -/
noncomputable def flipMoved :
    PlaneDiagram where
  n := 3
  toFun := movedFun
  smooth c := twist_contDiff flipBase turnAngle c
  periodic c := twist_periodic flipBase turnAngle c
  eq := twist_eq flipBase turnAngle
  deriv_ne_zero :=
    twist_deriv_ne_zero flipBase_isLevel turnAngle
  no_triple c d e x y z hxy hxz := by
    by_contra hnone
    obtain ⟨hcd, hrest⟩ := not_or.1 hnone
    obtain ⟨hce, hde⟩ := not_or.1 hrest
    exact moved_no_triple (movedFun_ne hxy hcd) (movedFun_ne hxz hce)
      (movedFun_ne (hxy.symm.trans hxz) hde) hxy hxz
  transverse c d x y hproj hpt := by
    change
      (deriv (fun v => (movedFun c v).1) x).1 *
          (deriv (fun v => (movedFun d v).1) y).2 -
        (deriv (fun v => (movedFun c v).1) x).2 *
          (deriv (fun v => (movedFun d v).1) y).1 ≠ 0
    have hcd := movedFun_ne hproj hpt
    have still : ∀ {m : Fin 3}, m ≠ 2 →
        (fun v => (movedFun m v).1) = fun v => (flipFun m v).1 :=
      fun hlow => funext fun v => by rw [movedFun_of_ne hlow]
    rcases eq_or_ne d 2 with rfl | hd
    · exact moved_cross_ne hcd hproj
    rcases eq_or_ne c 2 with rfl | hc
    · -- the same determinant with the two branches exchanged
      intro hzero
      refine moved_cross_ne hd hproj.symm ?_
      linear_combination -hzero
    · -- neither strand moves, so the base diagram settles it
      rw [still hc, still hd]
      have fixc := movedFun_of_ne hc x
      have fixd := movedFun_of_ne hd y
      rw [fixc, fixd] at hproj hpt
      exact flipBase.transverse c d x y hproj hpt
  finite := by
    have fin0 := finite_onCirc_inter (A := (7 / 5, -24 / 5)) (B := flipC 0)
      (by norm_num [flipC])
    have fin1 := finite_onCirc_inter (A := (7 / 5, -24 / 5)) (B := flipC 1)
      (by norm_num [flipC])
    refine ((finite_flipPts.union fin0).union fin1).subset ?_
    rintro z ⟨c, d, x, y, hx, hy, hpt⟩
    have hcd := movedFun_ne (hx.trans hy.symm) hpt
    have lower : ∀ m : Fin 3, m ≠ 2 → m = 0 ∨ m = 1 := by decide
    -- it is enough to treat crossings whose first strand is a lower one
    have key : ∀ {a b : Fin 3} {u v : ℝ}, a ≠ b → a ≠ 2 → (movedFun a u).1 = z →
        (movedFun b v).1 = z →
        z ∈ flipPts ∪
          {w | OnCirc (7 / 5, -24 / 5) w ∧ OnCirc (flipC 0) w} ∪
          {w | OnCirc (7 / 5, -24 / 5) w ∧ OnCirc (flipC 1) w} := by
      intro a b u v hab ha hu hv
      have hona := moved_on ha u
      rw [hu] at hona
      rcases eq_or_ne b 2 with rfl | hb
      · rw [← hv] at hona
        rcases moved_two_cases ha v hona with ⟨-, e⟩ | ⟨-, e⟩
        · rw [e] at hona
          rw [← hv, e]
          exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨2, ha, hona,
            onCirc_flipFun 2 v⟩⟩))
        · rw [e] at hona
          rw [← hv, e]
          have hturn := onCirc_rot_turn (onCirc_top v)
          rcases lower a ha with rfl | rfl
          · exact Or.inl (Or.inr ⟨hturn, hona⟩)
          · exact Or.inr ⟨hturn, hona⟩
      · have honb := moved_on hb v
        rw [hv] at honb
        exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, hab, hona, honb⟩⟩))
    rcases eq_or_ne c 2 with rfl | hc
    · exact key hcd.symm hcd.symm hy hx
    · exact key hcd hc hx hy

/-- The diagrams `D` and `D'` are isotopic inside the unit disc, through the twists by `t θ₀`. -/
theorem flipBase_isotopicIn :
    flipBase.IsotopicIn flipDisc flipMoved := by
  refine isotopicIn_of_twist turnAngle rfl ?_
  exact fun _ _ => rfl

/-- The parameter whose angle has cosine `40/401` and sine `399/401`; there the top circle passes
through `(200/401, -10/401)`. -/
noncomputable def flipProbe : ℝ :=
  arccos (40 / 401) / (2 * π)

/-- At the parameter `flipProbe` the top circle is at `(200/401, -10/401)`. -/
lemma flipFun_probe :
    (flipFun 2 flipProbe).1 = (200 / 401, -10 / 401) := by
  have hangle : 2 * π * flipProbe = arccos (40 / 401) := by
    unfold flipProbe
    field_simp
  have hcos : cos (arccos (40 / 401)) = 40 / 401 := cos_arccos (by norm_num) (by norm_num)
  have hsq : (1 : ℝ) - (40 / 401) ^ 2 = (399 / 401) ^ 2 := by norm_num
  have hsin : sin (arccos (40 / 401)) = 399 / 401 := by
    rw [sin_arccos, hsq, sqrt_sq (by norm_num)]
  simp only [flipFun, flipC, hangle, hcos, hsin, Prod.mk.injEq]
  constructor <;> norm_num

/-- `D` and `D'` are different diagrams: the probe point is moved. -/
theorem flipBase_ne_flipMoved :
    flipBase ≠ flipMoved := by
  intro heq
  unfold flipBase flipMoved at heq
  obtain ⟨-, hf⟩ := PlaneDiagram.mk.inj heq
  have hfun : flipFun = movedFun := eq_of_heq hf
  have hplane : (flipFun 2 flipProbe).1 = (movedFun 2 flipProbe).1 := by rw [hfun]
  have hcore : topSq flipProbe < 49 / 100 := by
    rw [topSq, flipFun_probe]
    norm_num
  rw [movedFun_two, radialCut_of_le_one hcore.le, mul_one, flipFun_probe] at hplane
  have hfst := congrArg Prod.fst hplane
  simp only [rot2, cos_turnAngle, sin_turnAngle] at hfst
  norm_num at hfst

end TrianglePair
