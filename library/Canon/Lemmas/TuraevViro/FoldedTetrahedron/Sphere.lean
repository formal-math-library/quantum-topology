/-
A tetrahedron folded along two opposite edges as a triangulation of the 3-sphere.
-/
import Canon.Lemmas.TuraevViro.EdgeClasses
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The folded tetrahedron

The tetrahedron is the join of the edges `{0, 1}` and `{2, 3}`.  Folding its sides opposite to `3`
and `2` onto each other, and those opposite to `0` and `1`, closes each of the two edges to a
circle, so the result is the join of two circles, the 3-sphere: the point with barycentric
coordinates `x` goes to `(√u e^(2πi x₀/u), √v e^(2πi x₂/v))`, `u = x₀ + x₁`, `v = x₂ + x₃`.

## Main definitions

* `TuraevViro.FoldedTetrahedron.triangulation`: the triangulation of the 3-sphere, with two
  vertices and three edges.
-/

open Metric
open scoped Real

noncomputable section

namespace TuraevViro.FoldedTetrahedron

/-- The sides of the two faces. -/
def side : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), match p with
    | (0, false) => 3
    | (0, true) => 2
    | (1, false) => 0
    | (1, true) => 1)
  invFun q := match q.2 with
    | 0 => (1, false)
    | 1 => (1, true)
    | 2 => (0, true)
    | 3 => (0, false)
  left_inv := by decide
  right_inv := by decide

/-- The two folds. -/
def perm (f : Fin 2) : Equiv.Perm (Fin 4) :=
  if f = 0 then Equiv.swap 2 3 else Equiv.swap 0 1

/-- The points of the tetrahedron. -/
abbrev Point : Type := truncatedTetrahedron fun _ : Fin 4 => False

/-- The space glued from the folded tetrahedron. -/
abbrev Glued : Type := GluedSpace side perm fun _ _ => False

/-- The unit sphere of `ℝ⁴`. -/
abbrev Carrier : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The class of a point of the tetrahedron. -/
def mk (x : Point) : Glued := Quot.mk _ ⟨(), x⟩

/-- A point of an edge with coordinates `(a, b)` on the circle of radius `√(a + b)`. -/
def circlePoint (a b : ℝ) : ℂ :=
  (Real.sqrt (a + b) : ℂ) * Complex.exp ((2 * π * (a / (a + b)) : ℝ) * Complex.I)

/-- The norm of a point of a circle. -/
theorem norm_circlePoint (a b : ℝ) : ‖circlePoint a b‖ = Real.sqrt (a + b) := by
  rw [circlePoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The two ends of an edge give one point. -/
theorem circlePoint_swap {a b : ℝ} (h : a = 0 ∨ b = 0) : circlePoint a b = circlePoint b a := by
  rcases eq_or_ne (a + b) 0 with h0 | h0
  · simp [circlePoint, add_comm b a, h0]
  · rcases h with rfl | rfl
    · rw [zero_add] at h0
      simp [circlePoint, h0, Complex.exp_two_pi_mul_I]
    · rw [add_zero] at h0
      simp [circlePoint, h0, Complex.exp_two_pi_mul_I]

/-- The circle point depends continuously on the two coordinates, also where both vanish. -/
theorem continuous_circlePoint_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => circlePoint (f x) (g x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne (f x + g x) 0 with h | h
  · rw [ContinuousAt, show circlePoint (f x) (g x) = 0 by simp [circlePoint, h]]
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [norm_circlePoint]
    simpa [h] using ((hf.add hg).sqrt.tendsto x)
  · unfold circlePoint
    have h1 : ContinuousAt (fun y => (Real.sqrt (f y + g y) : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp ((hf.add hg).sqrt.continuousAt)
    have h2 : ContinuousAt (fun y => 2 * π * (f y / (f y + g y))) x :=
      continuousAt_const.mul (hf.continuousAt.div (hf.add hg).continuousAt h)
    exact h1.mul ((Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const)))

/-- Two pairs with the same circle point are equal or are the two ends of the edge. -/
theorem eq_or_swap_of_circlePoint_eq {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (h : circlePoint a b = circlePoint a' b') :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a' ∧ (a = 0 ∨ b = 0)) := by
  have hn := congrArg norm h
  rw [norm_circlePoint, norm_circlePoint, Real.sqrt_inj (by linarith) (by linarith)] at hn
  rcases eq_or_ne (a + b) 0 with h0 | h0
  · exact Or.inl ⟨by linarith, by linarith⟩
  have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm h0)
  rw [circlePoint, circlePoint, ← hn] at h
  have he := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne') h
  rw [Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨n, hnE⟩ := he
  have hi : 2 * π * (a / (a + b)) = 2 * π * (a' / (a + b)) + n * (2 * π) := by
    refine Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)
    push_cast at hnE ⊢
    linear_combination hnE
  have hdiv : a / (a + b) = a' / (a + b) + n := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    linarith
  have hmul : a = a' + n * (a + b) := by
    field_simp at hdiv
    linarith
  have h1 : (n : ℝ) ≤ 1 := by
    by_contra hc
    nlinarith
  have h2 : -1 ≤ (n : ℝ) := by
    by_contra hc
    nlinarith
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by
    have : n ≤ 1 := by exact_mod_cast h1
    have : -1 ≤ n := by exact_mod_cast h2
    omega
  · push_cast at hmul
    exact Or.inr ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  · push_cast at hmul
    exact Or.inl ⟨by linarith, by linarith⟩
  · push_cast at hmul
    exact Or.inr ⟨by linarith, by linarith, Or.inr (by linarith)⟩

/-- Every complex number is a circle point. -/
theorem exists_circlePoint_eq (z : ℂ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = ‖z‖ ^ 2 ∧ circlePoint a b = z := by
  set θ : ℝ := Int.fract (z.arg / (2 * π)) with hθ
  refine ⟨‖z‖ ^ 2 * θ, ‖z‖ ^ 2 * (1 - θ), mul_nonneg (sq_nonneg _) (Int.fract_nonneg _),
    mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Int.fract_lt_one _).le), by ring, ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp [circlePoint]
  have hs : ‖z‖ ^ 2 * θ + ‖z‖ ^ 2 * (1 - θ) = ‖z‖ ^ 2 := by ring
  rw [circlePoint, hs, Real.sqrt_sq (norm_nonneg z),
    mul_div_cancel_left₀ θ (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-⌊z.arg / (2 * π)⌋, ?_⟩
  rw [hθ, Int.fract]
  push_cast
  field_simp
  ring

/-- A pair of circle points as a vector of `ℝ⁴`. -/
def pairVector (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(circlePoint (x 0) (x 1)).re, (circlePoint (x 0) (x 1)).im,
    (circlePoint (x 2) (x 3)).re, (circlePoint (x 2) (x 3)).im]

/-- The pair of circle points of a point of the tetrahedron is a unit vector. -/
theorem norm_pairVector (x : Point) : ‖pairVector x.1‖ = 1 := by
  have hs := x.2.1.2
  rw [Fin.sum_univ_four] at hs
  have h : ‖pairVector x.1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [pairVector, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    have e (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h1 := e (circlePoint (x.1 0) (x.1 1))
    have h2 := e (circlePoint (x.1 2) (x.1 3))
    rw [norm_circlePoint, Real.sq_sqrt (add_nonneg (x.2.1.1 _) (x.2.1.1 _))] at h1 h2
    linarith
  simpa [pow_eq_one_iff_of_nonneg] using h

/-- The map of the glued space to the sphere. -/
def toSphere : Glued → Carrier :=
  Quot.lift (fun p => ⟨pairVector p.2.1, by simpa using norm_pairVector p.2⟩) fun p q h => by
    obtain ⟨f, -, h2, -, h4⟩ := h
    refine Subtype.ext ?_
    show pairVector p.2.1 = pairVector q.2.1
    fin_cases f
    · change (p.2 : Fin 4 → ℝ) 3 = 0 at h2
      simp only [pairVector, h4, perm, Function.comp_apply, Fin.zero_eta, if_true,
        Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (show (0 : Fin 4) ≠ 2 by decide) (show (0 : Fin 4) ≠ 3 by
            decide),
        Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 2 by decide) (show (1 : Fin 4) ≠ 3 by
            decide)]
      rw [circlePoint_swap (Or.inr h2)]
    · change (p.2 : Fin 4 → ℝ) 0 = 0 at h2
      simp only [pairVector, h4, perm, Function.comp_apply, Fin.mk_one,
        show ((1 : Fin 2) = 0) = False from eq_false (by decide), if_false,
        Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 4) ≠ 0 by decide) (show (2 : Fin 4) ≠ 1 by
            decide),
        Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide) (show (3 : Fin 4) ≠ 1 by
            decide)]
      rw [circlePoint_swap (Or.inl h2)]

/-- Coordinates permuted. -/
def permute (σ : Equiv.Perm (Fin 4)) (x : Point) : Point :=
  ⟨x.1 ∘ σ, ⟨fun a => x.2.1.1 (σ a), (Equiv.sum_comp σ x.1).trans x.2.1.2⟩, fun _ h => h.elim⟩

/-- The fold of the edge `{0, 1}`. -/
theorem mk_permute_zero_one {x : Point} (h : x.1 0 = 0 ∨ x.1 1 = 0) :
    mk (permute (Equiv.swap 0 1) x) = mk x := by
  rcases h with h | h
  · exact (Quot.sound ⟨(1 : Fin 2), rfl, h, rfl, by simp [perm, permute]⟩).symm
  · refine Quot.sound ⟨(1 : Fin 2), rfl, ?_, rfl, ?_⟩
    · show x.1 (Equiv.swap 0 1 0) = 0
      rwa [Equiv.swap_apply_left]
    · funext a
      simp [perm, permute, Equiv.swap_apply_self]

/-- The fold of the edge `{2, 3}`. -/
theorem mk_permute_two_three {x : Point} (h : x.1 2 = 0 ∨ x.1 3 = 0) :
    mk (permute (Equiv.swap 2 3) x) = mk x := by
  rcases h with h | h
  · refine Quot.sound ⟨(0 : Fin 2), rfl, ?_, rfl, ?_⟩
    · show x.1 (Equiv.swap 2 3 3) = 0
      rwa [Equiv.swap_apply_right]
    · funext a
      simp [perm, permute, Equiv.swap_apply_self]
  · exact (Quot.sound ⟨(0 : Fin 2), rfl, h, rfl, by simp [perm, permute]⟩).symm

/-- The map to the sphere is injective. -/
theorem injective_toSphere : Function.Injective toSphere := by
  intro p q h
  obtain ⟨⟨⟨⟩, x⟩, rfl⟩ := Quot.exists_rep p
  obtain ⟨⟨⟨⟩, y⟩, rfl⟩ := Quot.exists_rep q
  have hv : pairVector x.1 = pairVector y.1 := congrArg Subtype.val h
  have hc (i : Fin 4) := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w i) hv
  have hu : circlePoint (x.1 0) (x.1 1) = circlePoint (y.1 0) (y.1 1) := Complex.ext (hc 0) (hc 1)
  have hw : circlePoint (x.1 2) (x.1 3) = circlePoint (y.1 2) (y.1 3) := Complex.ext (hc 2) (hc 3)
  show mk x = mk y
  obtain ⟨x', hx', e0, e1, e2, e3⟩ : ∃ x' : Point, mk x' = mk x ∧ x'.1 0 = y.1 0 ∧ x'.1 1 = y.1 1 ∧
      x'.1 2 = x.1 2 ∧ x'.1 3 = x.1 3 := by
    rcases eq_or_swap_of_circlePoint_eq (x.2.1.1 0) (x.2.1.1 1) (y.2.1.1 0) (y.2.1.1 1) hu with
      ⟨a, b⟩ | ⟨a, b, h0⟩
    · exact ⟨x, rfl, a, b, rfl, rfl⟩
    · refine ⟨permute (Equiv.swap 0 1) x, mk_permute_zero_one h0, ?_, ?_, ?_, ?_⟩ <;>
        simp [permute, Equiv.swap_apply_of_ne_of_ne, a, b]
  rw [← hx']
  rcases eq_or_swap_of_circlePoint_eq (x.2.1.1 2) (x.2.1.1 3) (y.2.1.1 2) (y.2.1.1 3) hw with
    ⟨a, b⟩ | ⟨a, b, h0⟩
  · refine congrArg mk (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [*]
  · rw [← mk_permute_two_three (x := x') (by rw [e2, e3]; exact h0)]
    refine congrArg mk (Subtype.ext (funext fun i => ?_))
    fin_cases i <;> simp [permute, Equiv.swap_apply_of_ne_of_ne, *]

/-- The map to the sphere is surjective. -/
theorem surjective_toSphere : Function.Surjective toSphere := by
  rintro ⟨w, hw⟩
  obtain ⟨a, b, ha, hb, hab, he⟩ := exists_circlePoint_eq ⟨w 0, w 1⟩
  obtain ⟨c, d, hc, hd, hcd, he'⟩ := exists_circlePoint_eq ⟨w 2, w 3⟩
  have hs : a + b + c + d = 1 := by
    rw [add_assoc (a + b), hab, hcd, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    have h1 : ‖w‖ = 1 := by simpa using hw
    have := EuclideanSpace.norm_sq_eq w
    simp only [h1, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at this
    linarith
  refine ⟨mk ⟨![a, b, c, d], ⟨fun i => by fin_cases i <;> simpa,
    by simpa [Fin.sum_univ_four] using hs⟩, fun _ h => h.elim⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i <;> simp [toSphere, mk, pairVector, he, he']

/-- The map to the sphere is continuous. -/
theorem continuous_toSphere : Continuous toSphere := by
  refine continuous_quot_lift _ (continuous_sigma fun _ => Continuous.subtype_mk ?_ _)
  have hj (j : Fin 4) : Continuous fun x : Point => x.1 j :=
    (continuous_apply j).comp continuous_subtype_val
  have h1 := continuous_circlePoint_comp (hj 0) (hj 1)
  have h2 := continuous_circlePoint_comp (hj 2) (hj 3)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Complex.continuous_re.comp h1, Complex.continuous_im.comp h1,
    Complex.continuous_re.comp h2, Complex.continuous_im.comp h2]

/-- The folded tetrahedron as a triangulation of the 3-sphere. -/
@[reducible] def triangulation : GluedTetrahedra Carrier where
  Tet := Unit
  Face := Fin 2
  side := side
  perm := perm
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo :=
    haveI : CompactSpace Point :=
      isCompact_iff_compactSpace.1 (by
        simpa [truncatedTetrahedron] using isCompact_stdSimplex ℝ (Fin 4))
    haveI : CompactSpace Glued := inferInstanceAs (CompactSpace (Quot _))
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective toSphere ⟨injective_toSphere, surjective_toSphere⟩)
      continuous_toSphere

/-- The label of an edge: the edge `{0, 1}`, the edge `{2, 3}`, or one of the four others. -/
def edgeLabel (x : Unit × TetEdge) : Fin 3 :=
  if x.2.1 = {0, 1} then 0 else if x.2.1 = {2, 3} then 1 else 2

/-- A representative of each label. -/
def edgeRep : Fin 3 → Unit × TetEdge :=
  ![((), TetEdge.mk' 0 1 (by decide)), ((), TetEdge.mk' 2 3 (by decide)),
    ((), TetEdge.mk' 1 2 (by decide))]

/-- The three edges: `{0, 1}`, `{2, 3}`, and the class of the four others. -/
def edgeEquiv : triangulation.Edge ≃ Fin 3 :=
  quotEquivOfLabel (r := triangulation.EdgeStep) edgeLabel edgeRep
    (by
      rintro ⟨⟨⟩, s⟩ ⟨⟨⟩, s'⟩ ⟨f, -, h2, -, h4⟩
      have key : ∀ (f : Fin 2) (s s' : TetEdge), (side (f, false)).2 ∉ s.1 →
          s'.1 = s.1.image (perm f) → edgeLabel ((), s) = edgeLabel ((), s') := by decide
      exact key f s s' h2 h4)
    (by decide)
    (by
      rintro ⟨⟨⟩, s⟩
      have step : ∀ (f : Fin 2) (s s' : TetEdge), (side (f, false)).2 ∉ s.1 →
          s'.1 = s.1.image (perm f) → Quot.mk triangulation.EdgeStep ((), s) =
            Quot.mk triangulation.EdgeStep ((), s') :=
        fun f s s' h h' => Quot.sound ⟨f, rfl, h, rfl, h'⟩
      have e02 := step 0 (TetEdge.mk' 0 2 (by decide)) (TetEdge.mk' 0 3 (by decide)) (by decide)
        (by decide)
      have e12 := step 0 (TetEdge.mk' 1 2 (by decide)) (TetEdge.mk' 1 3 (by decide)) (by decide)
        (by decide)
      have f12 := step 1 (TetEdge.mk' 1 2 (by decide)) (TetEdge.mk' 0 2 (by decide)) (by decide)
        (by decide)
      have hs := Finset.mem_univ s
      rw [univ_tetEdge] at hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rfl, f12.symm, rfl, rfl, e12.symm, (f12.trans e02).symm])

/-- The two vertices: the ends of each folded edge are glued. -/
def vertexEquiv : triangulation.Vertex ≃ Bool :=
  quotEquivOfLabel
    (r := fun x y : {x : Unit × Fin 4 // ¬ False} => triangulation.VertexStep x.1 y.1)
    (fun x => decide (2 ≤ x.1.2.val))
    (fun b => ⟨((), if b then 2 else 0), not_false⟩)
    (by
      intro x y hxy
      obtain ⟨f, -, h2, h3⟩ := hxy
      have key : ∀ (f : Fin 2) (a a' : Fin 4), a ≠ (side (f, false)).2 → a' = perm f a →
          decide (2 ≤ a.val) = decide (2 ≤ a'.val) := by decide
      exact key f x.1.2 y.1.2 h2 (congrArg Prod.snd h3))
    (by decide)
    (by
      have step : ∀ (f : Fin 2) (a a' : Fin 4), a ≠ (side (f, false)).2 → a' = perm f a →
          Quot.mk (fun x y : {x : Unit × Fin 4 // ¬ False} => triangulation.VertexStep x.1 y.1)
            ⟨((), a), not_false⟩ = Quot.mk _ ⟨((), a'), not_false⟩ :=
        fun f a a' h h' => Quot.sound ⟨f, rfl, h, by subst h'; rfl⟩
      have h10 := step 1 1 0 (by decide) (by decide)
      have h23 := step 0 2 3 (by decide) (by decide)
      rintro ⟨⟨⟨⟩, a⟩, _⟩
      fin_cases a
      exacts [rfl, h10, rfl, h23.symm])

/-- The folded tetrahedron has two vertices. -/
theorem card_vertex : Nat.card triangulation.Vertex = 2 := by
  rw [Nat.card_congr vertexEquiv, Nat.card_eq_fintype_card, Fintype.card_bool]

end TuraevViro.FoldedTetrahedron
