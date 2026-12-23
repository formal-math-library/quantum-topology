import Canon.Lemmas.Links3.Proofs.Topology.MooreSpace.Points
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The cells of a Moore space

The disc whose boundary points with the same `m`-th power are identified, for `m ≥ 1`, is a cell
complex: a point, an edge that runs once round the image of the boundary, and the open disc.
-/

noncomputable section

open Canon Canon.LinkHomology Metric Set Topology

namespace Published3.Links.MooreSpace

/-- The square is homeomorphic to the disc, with its boundary. -/
theorem exists_homeomorph_square : ∃ φ : (Fin 2 → ℝ) ≃ₜ ℂ,
    (∀ v, ‖φ v‖ < 1 ↔ ‖v‖ < 1) ∧ ∀ v, ‖φ v‖ = 1 ↔ ‖v‖ = 1 := by
  let L : (Fin 2 → ℝ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by rw [Complex.finrank_real_complex]; simp)
  have hc : Convex ℝ (L '' closedBall (0 : Fin 2 → ℝ) 1) :=
    (convex_closedBall _ _).linear_image L.toLinearEquiv.toLinearMap
  have hi : interior (L '' closedBall (0 : Fin 2 → ℝ) 1) = L '' ball 0 1 := by
    rw [← interior_closedBall (0 : Fin 2 → ℝ) one_ne_zero]
    exact (L.toHomeomorph.image_interior _).symm
  have hf : frontier (L '' closedBall (0 : Fin 2 → ℝ) 1) = L '' sphere 0 1 := by
    rw [← frontier_closedBall (0 : Fin 2 → ℝ) one_ne_zero]
    exact (L.toHomeomorph.image_frontier _).symm
  have hb : Bornology.IsBounded (L '' closedBall (0 : Fin 2 → ℝ) 1) :=
    ((isCompact_closedBall _ _).image L.continuous).isBounded
  obtain ⟨h, h1, -, h2⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    (by rw [hi]; exact ⟨_, 0, mem_ball_self one_pos, rfl⟩) hb
  rw [hi] at h1
  rw [hf] at h2
  have key : ∀ {A : Set (Fin 2 → ℝ)} {B : Set ℂ}, h '' (L '' A) = B → ∀ v, h (L v) ∈ B ↔ v ∈ A :=
    fun hAB v => by
      rw [← hAB, h.injective.mem_set_image, L.injective.mem_set_image]
  refine ⟨L.toHomeomorph.trans h, fun v => ?_, fun v => ?_⟩
  · rw [← mem_ball_zero_iff, ← mem_ball_zero_iff]
    exact key h1 v
  · rw [← mem_sphere_zero_iff_norm, ← mem_sphere_zero_iff_norm]
    exact key h2 v

variable (m : ℕ)

/-- The cell of dimension zero: the class of one. -/
def vertexCell : PartialEquiv (Fin 0 → ℝ) (mooreSpace m) where
  toFun _ := point m 1
  invFun _ := 0
  source := ball 0 1
  target := {point m 1}
  map_source' _ _ := rfl
  map_target' _ _ := by simp
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hx := hx.symm

/-- The point of the circle that the cell of dimension one gives at `t`. -/
def edgePoint (t : ℝ) : ℂ := Complex.exp ((Real.pi * (t + 1) / m : ℝ) * Complex.I)

/-- The points of the edge lie on the circle. -/
theorem norm_edgePoint (t : ℝ) : ‖edgePoint m t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The power of a point of the edge runs once round the circle. -/
theorem edgePoint_pow [NeZero m] (t : ℝ) :
    edgePoint m t ^ m = -Complex.exp ((Real.pi * t : ℝ) * Complex.I) := by
  have hm : (m : ℂ) ≠ 0 := NeZero.ne _
  have : (m : ℂ) * ((Real.pi * (t + 1) / m : ℝ) * Complex.I) =
      (Real.pi * t : ℝ) * Complex.I + Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [edgePoint, ← Complex.exp_nat_mul, this, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Every point of the circle is, in the Moore space, the point of the edge at the argument of the
negative of its power. -/
theorem point_edgePoint [NeZero m] {z : ℂ} (hz : ‖z‖ = 1) :
    point m (edgePoint m (Complex.arg (-z ^ m) / Real.pi)) = point m z := by
  refine point_eq_point (norm_edgePoint m _) hz ?_
  have h := Complex.norm_mul_exp_arg_mul_I (-z ^ m)
  rw [norm_neg, norm_pow, hz, one_pow, Complex.ofReal_one, one_mul] at h
  rw [edgePoint_pow, mul_div_cancel₀ _ Real.pi_ne_zero, h, neg_neg]

/-- The argument of a point of the circle given by its angle. -/
theorem arg_exp_pi_mul {t : ℝ} (h₁ : -1 < t) (h₂ : t ≤ 1) :
    Complex.arg (Complex.exp ((Real.pi * t : ℝ) * Complex.I)) = Real.pi * t := by
  have hpi := Real.pi_pos
  rw [← Complex.log_im, Complex.log_exp (by simp; nlinarith) (by simp; nlinarith)]
  simp

/-- The argument of the negative of the power of a point of the circle is `π` only for the roots
of one. -/
theorem pow_eq_one_of_arg_eq_pi {z : ℂ} (hz : ‖z‖ = 1) (h : Complex.arg (-z ^ m) = Real.pi) :
    z ^ m = 1 := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (-z ^ m)
  rw [norm_neg, norm_pow, hz, one_pow, Complex.ofReal_one, one_mul, h, Complex.exp_pi_mul_I] at h1
  exact (neg_injective h1).symm

/-- The cell of dimension one: the circle without the roots of one. -/
def edgeCell [NeZero m] : PartialEquiv (Fin 1 → ℝ) (mooreSpace m) where
  toFun t := point m (edgePoint m (t 0))
  invFun x := fun _ => Complex.arg (-rep x ^ m) / Real.pi
  source := ball 0 1
  target := {x | ‖rep x‖ = 1 ∧ rep x ^ m ≠ 1}
  map_source' t ht := by
    have h := abs_lt.1 ((norm_le_pi_norm t 0).trans_lt (mem_ball_zero_iff.1 ht))
    refine ⟨(norm_rep_point (norm_edgePoint m _).le).trans (norm_edgePoint m _), fun h1 => ?_⟩
    rw [rep_point_pow (norm_edgePoint m _).le, edgePoint_pow] at h1
    have h2 := arg_exp_pi_mul h.1 h.2.le
    rw [← neg_eq_iff_eq_neg.2 h1.symm, Complex.arg_neg_one] at h2
    nlinarith [Real.pi_pos]
  map_target' x hx := by
    have h1 := Complex.arg_mem_Ioc (-rep x ^ m)
    have h2 : Complex.arg (-rep x ^ m) < Real.pi :=
      lt_of_le_of_ne h1.2 fun h => hx.2 (pow_eq_one_of_arg_eq_pi m hx.1 h)
    rw [mem_ball_zero_iff, pi_norm_const, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos,
      div_lt_one Real.pi_pos, abs_lt]
    exact ⟨h1.1, h2⟩
  left_inv' t ht := by
    have h := abs_lt.1 ((norm_le_pi_norm t 0).trans_lt (mem_ball_zero_iff.1 ht))
    funext i
    obtain rfl := Subsingleton.elim i 0
    rw [rep_point_pow (norm_edgePoint m _).le, edgePoint_pow, neg_neg, arg_exp_pi_mul h.1 h.2.le,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  right_inv' x hx := (point_edgePoint m hx.1).trans (point_rep x)

/-- For `m ≥ 1` the Moore space is a cell complex with one cell in each of the dimensions `0`, `1`
and `2`. -/
theorem nonempty_cwComplex [NeZero m] : Nonempty (CWComplex (univ : Set (mooreSpace m))) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_homeomorph_square
  -- the cell of dimension two
  let face : PartialEquiv (Fin 2 → ℝ) (mooreSpace m) :=
    { toFun := fun v => point m (φ v)
      invFun := fun x => φ.symm (rep x)
      source := ball 0 1
      target := offCircle m
      map_source' := fun v hv => point_mem_offCircle m ((hφ v).2 (mem_ball_zero_iff.1 hv))
      map_target' := fun x hx => mem_ball_zero_iff.2 ((hφ _).1 (by
        rw [φ.apply_symm_apply]
        exact hx))
      left_inv' := fun v hv => by
        rw [rep_point ((hφ v).2 (mem_ball_zero_iff.1 hv)), φ.symm_apply_apply]
      right_inv' := fun x hx => by rw [φ.apply_symm_apply, point_rep] }
  let cellMap : ∀ n, PLift (n < 3) → PartialEquiv (Fin n → ℝ) (mooreSpace m) := fun n h =>
    match n, h with
    | 0, _ => vertexCell m
    | 1, _ => edgeCell m
    | 2, _ => face
    | n + 3, ⟨h⟩ => absurd h (by omega)
  -- the cell of a point of the circle
  have hedge : ∀ z : ℂ, ‖z‖ = 1 → ∃ t ∈ closedBall (0 : Fin 1 → ℝ) 1, edgeCell m t = point m z :=
    fun z hz => by
      have h1 := Complex.arg_mem_Ioc (-z ^ m)
      refine ⟨fun _ => Complex.arg (-z ^ m) / Real.pi, ?_, point_edgePoint m hz⟩
      rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos,
        div_le_one Real.pi_pos, abs_le]
      exact ⟨h1.1.le, h1.2⟩
  refine ⟨CWComplex.mkFinite _ (fun n => PLift (n < 3)) cellMap
    (Filter.eventually_atTop.2 ⟨3, fun n hn => ⟨fun h => by have := h.down; omega⟩⟩)
    (fun n => inferInstance) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rintro (_ | _ | _ | n) ⟨h⟩
    · rfl
    · rfl
    · rfl
    · omega
  · rintro (_ | _ | _ | n) ⟨h⟩
    · exact continuousOn_const
    · refine ((continuous_point m).comp ?_).continuousOn
      show Continuous fun t : Fin 1 → ℝ =>
        Complex.exp ((Real.pi * (t 0 + 1) / m : ℝ) * Complex.I)
      fun_prop
    · exact ((continuous_point m).comp φ.continuous).continuousOn
    · omega
  · rintro (_ | _ | _ | n) ⟨h⟩
    · exact continuousOn_const
    · refine continuousOn_pi.2 fun _ => ContinuousOn.div_const (fun x hx => ?_) _
      have hs : -rep x ^ m ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2
        ⟨fun h => hx.2 (pow_eq_one_of_arg_eq_pi m hx.1 h), neg_ne_zero.2 (pow_ne_zero _ fun h => by
          have := hx.1
          rw [h, norm_zero] at this
          exact zero_ne_one this)⟩
      exact (ContinuousAt.comp (g := Complex.arg) (f := fun x : mooreSpace m => -rep x ^ m)
        (Complex.continuousAt_arg hs) continuous_rep_pow.neg.continuousAt).continuousWithinAt
    · exact φ.symm.continuous.comp_continuousOn
        (continuousOn_iff_continuous_domRestrict.2 (continuous_rep_offCircle m))
    · omega
  · -- the targets are disjoint
    have hdim : ∀ n h, ∀ v ∈ ball (0 : Fin n → ℝ) 1,
        (‖rep (cellMap n h v)‖ < 1 ↔ n = 2) ∧ (rep (cellMap n h v) ^ m = 1 ∧
          ‖rep (cellMap n h v)‖ = 1 ↔ n = 0) := by
      rintro (_ | _ | _ | n) ⟨h⟩ v hv
      · have h1 : ‖rep (point m 1)‖ = 1 := by rw [norm_rep_point (by simp)]; simp
        have h2 : rep (point m 1) ^ m = 1 := by rw [rep_point_pow (by simp)]; simp
        exact ⟨by simp [cellMap, vertexCell, h1], by simp [cellMap, vertexCell, h1, h2]⟩
      · have h1 := (edgeCell m).map_source hv
        exact ⟨by simp [cellMap, h1.1], by simp [cellMap, h1.2]⟩
      · have h1 : ‖rep (face v)‖ < 1 := face.map_source hv
        exact ⟨by simp [cellMap, h1], by simp [cellMap, h1.ne]⟩
      · omega
    rintro ⟨n, h⟩ - ⟨n', h'⟩ - hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    have e1 := hdim n h v hv
    have e2 := hdim n' h' w hw
    rw [show cellMap n' h' w = cellMap n h v from hvw] at e2
    have hn : n = n' := by
      have := h.down
      have := h'.down
      have i1 := e1.1.symm.trans e2.1
      have i2 := e1.2.symm.trans e2.2
      omega
    subst hn
    exact hne (congrArg (Sigma.mk n) (Subsingleton.elim h h'))
  · rintro (_ | _ | _ | n) ⟨h⟩ v hv
    · rw [mem_sphere_zero_iff_norm, Subsingleton.elim v 0, norm_zero] at hv
      exact absurd hv zero_ne_one
    · refine mem_iUnion₂.2 ⟨0, one_pos, mem_iUnion.2 ⟨⟨by omega⟩, 0,
        mem_closedBall_self zero_le_one, ?_⟩⟩
      have hv' : |v 0| = 1 := by
        rw [← mem_sphere_zero_iff_norm.1 hv, ← Real.norm_eq_abs, ← pi_norm_const (ι := Fin 1) (v 0)]
        exact congrArg norm (funext fun i => by rw [Subsingleton.elim i 0])
      refine point_eq_point (by simp) (norm_edgePoint m _) ?_
      rw [edgePoint_pow, one_pow]
      rcases (abs_eq zero_le_one).1 hv' with h1 | h1
      · rw [h1]
        simp
      · rw [h1]
        simp [Complex.exp_neg]
    · obtain ⟨t, ht, he⟩ := hedge (φ v) ((hφ' v).2 (mem_sphere_zero_iff_norm.1 hv))
      exact mem_iUnion₂.2 ⟨1, one_lt_two, mem_iUnion.2 ⟨⟨by omega⟩, t, ht, he⟩⟩
    · omega
  · refine eq_univ_of_forall fun x => ?_
    rcases (norm_rep_le x).lt_or_eq with hx | hx
    · exact mem_iUnion₂.2 ⟨2, ⟨by omega⟩, face.symm x, ball_subset_closedBall (face.map_target hx),
        face.right_inv hx⟩
    · obtain ⟨t, ht, he⟩ := hedge (rep x) hx
      exact mem_iUnion₂.2 ⟨1, ⟨by omega⟩, t, ht, he.trans (point_rep x)⟩

end Published3.Links.MooreSpace
