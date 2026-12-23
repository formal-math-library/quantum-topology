import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.PlanarDrawing
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonTangleFunctor.Chart

/-!
# Arcs that turn once in the plane of the centres

An arc in the plane of the centres of the cube leaves a face over the point `1 / 4`, moves away from
the face, crosses the middle and comes back to the face over the point `3 / 4`. Any two such arcs
can be deformed into each other along straight lines.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.IsTurn`: the places and the depths of such an arc.
* `ComparisonTheorems.RibbonTangleFunctor.turnCurves`: the arc as a plane drawing.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isDeformableTo_of_isTurn`: two diagrams of such arcs can be
  deformed into each other.
-/

open Set Topology CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

universe v u

/-- The place `f t` and the depth `h t` of an arc that leaves a face over `1 / 4`, moves away from
it until it crosses the middle, and comes back to the face over `3 / 4`. -/
structure IsTurn (f h : ℝ → ℝ) : Prop where
  contDiff_place : ContDiff ℝ ∞ f
  contDiff_depth : ContDiff ℝ ∞ h
  start : ∀ᶠ t in 𝓝 (0 : ℝ), f t = 1 / 4
  finish : ∀ᶠ t in 𝓝 (1 : ℝ), f t = 3 / 4
  depth_start : h 0 = 0
  depth_finish : h 1 = 0
  mem : ∀ t, f t ∈ Ioo (0 : ℝ) 1
  depth_lt : ∀ t, h t < 1
  before : ∀ t < 1 / 2, f t < 1 / 2 ∧ 0 < deriv h t
  middle : f (1 / 2) = 1 / 2 ∧ 0 < deriv f (1 / 2)
  after : ∀ t > 1 / 2, 1 / 2 < f t ∧ deriv h t < 0

variable {f f' h h' : ℝ → ℝ}

/-- The derivative of a convex combination. -/
theorem deriv_combo (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (c t : ℝ) :
    deriv (fun t => (1 - c) * f t + c * f' t) t = (1 - c) * deriv f t + c * deriv f' t :=
  ((((hf.differentiable (by simp)) t).hasDerivAt.const_mul (1 - c)).add
    (((hf'.differentiable (by simp)) t).hasDerivAt.const_mul c)).deriv

/-- Arcs that turn once form a convex set. -/
theorem IsTurn.convex (H : IsTurn f h) (H' : IsTurn f' h') {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsTurn (fun t => (1 - c) * f t + c * f' t) fun t => (1 - c) * h t + c * h' t where
  contDiff_place := (contDiff_const.mul H.contDiff_place).add (contDiff_const.mul H'.contDiff_place)
  contDiff_depth := (contDiff_const.mul H.contDiff_depth).add (contDiff_const.mul H'.contDiff_depth)
  start := by
    filter_upwards [H.start, H'.start] with t h1 h2
    rw [h1, h2]
    ring
  finish := by
    filter_upwards [H.finish, H'.finish] with t h1 h2
    rw [h1, h2]
    ring
  depth_start := by simp [H.depth_start, H'.depth_start]
  depth_finish := by simp [H.depth_finish, H'.depth_finish]
  mem t := by
    have h1 := combo_pos hc (H.mem t).1 (H'.mem t).1
    have h2 := combo_pos hc (sub_pos.2 (H.mem t).2) (sub_pos.2 (H'.mem t).2)
    exact ⟨h1, by linarith⟩
  depth_lt t := by
    have h2 := combo_pos hc (sub_pos.2 (H.depth_lt t)) (sub_pos.2 (H'.depth_lt t))
    linarith
  before t ht := by
    have h1 := combo_pos hc (sub_pos.2 (H.before t ht).1) (sub_pos.2 (H'.before t ht).1)
    rw [deriv_combo H.contDiff_depth H'.contDiff_depth]
    exact ⟨by linarith, combo_pos hc (H.before t ht).2 (H'.before t ht).2⟩
  middle := by
    rw [deriv_combo H.contDiff_place H'.contDiff_place, H.middle.1, H'.middle.1]
    exact ⟨by ring, combo_pos hc H.middle.2 H'.middle.2⟩
  after t ht := by
    have h1 := combo_pos hc (sub_pos.2 (H.after t ht).1) (sub_pos.2 (H'.after t ht).1)
    have h2 := combo_pos hc (neg_pos.2 (H.after t ht).2) (neg_pos.2 (H'.after t ht).2)
    rw [deriv_combo H.contDiff_depth H'.contDiff_depth]
    exact ⟨by linarith, by linarith⟩

/-- The plane drawing of one ribbon along an arc with both ends on the face `top`. -/
def turnCurves (top dir : Bool) (f h : ℝ → ℝ) : PlanarCurves (strands 1 fun _ => dir) where
  curve _ t := (f t, level top - outward top * h t)
  across c := c.elim0
  low c := c.elim0
  high c := c.elim0

/-- The depth of an arc grows before the middle. -/
theorem IsTurn.strictMonoOn (H : IsTurn f h) : StrictMonoOn h (Iic (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) H.contDiff_depth.continuous.continuousOn fun t ht => by
    rw [interior_Iic] at ht
    exact (H.before t ht).2

/-- The depth of an arc decreases after the middle. -/
theorem IsTurn.strictAntiOn (H : IsTurn f h) : StrictAntiOn h (Ici (1 / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _) H.contDiff_depth.continuous.continuousOn fun t ht => by
    rw [interior_Ici] at ht
    exact (H.after t ht).2

/-- The depth of an arc is positive between its ends. -/
theorem IsTurn.depth_pos (H : IsTurn f h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < h t := by
  rcases le_total t (1 / 2) with h1 | h1
  · rw [← H.depth_start]
    exact H.strictMonoOn (show (0 : ℝ) ≤ 1 / 2 by norm_num) h1 ht.1
  · rw [← H.depth_finish]
    exact H.strictAntiOn h1 (show (1 : ℝ) / 2 ≤ 1 by norm_num) ht.2

/-- An arc does not meet itself. -/
theorem IsTurn.injective (H : IsTurn f h) {t t' : ℝ} (h1 : f t = f t') (h2 : h t = h t') :
    t = t' := by
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht <;>
    rcases lt_trichotomy t' (1 / 2) with ht' | rfl | ht'
  · exact H.strictMonoOn.injOn ht.le ht'.le h2
  · exact absurd h1 ((H.before t ht).1.trans_eq H.middle.1.symm).ne
  · exact absurd h1 ((H.before t ht).1.trans (H.after t' ht').1).ne
  · exact absurd h1 ((H.before t' ht').1.trans_eq H.middle.1.symm).ne'
  · rfl
  · exact absurd h1 (H.middle.1.trans_lt (H.after t' ht').1).ne
  · exact absurd h1 ((H.before t' ht').1.trans (H.after t ht).1).ne'
  · exact absurd h1 (H.middle.1.trans_lt (H.after t ht).1).ne'
  · exact H.strictAntiOn.injOn ht.le ht'.le h2

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V} {X : V} {top dir : Bool}

/-- The ribbon of a plane drawing has the colour `X`. -/
def turnColouring (dir : Bool) (X : V) : (strands 1 fun _ => dir).Colouring V :=
  ⟨fun _ => X, fun c => c.elim0⟩

/-- The boundaries `A` and `B` are those of an arc of colour `X` with both ends on the face
`top`. -/
def IsTurnBoundary (A B : Boundary V) (top dir : Bool) (X : V) : Prop :=
  (if top then A else B).pts = ∅ ∧ (if top then B else A).pts =
    {((1 / 2, 1 / 4), (1, 0), X, (false == dir) == top),
      ((1 / 2, 3 / 4), (1, 0), X, (true == dir) == top)}

/-- An arc that turns once is drawn by a ribbon diagram. -/
theorem IsTurn.isGood (H : IsTurn f h) (hAB : IsTurnBoundary A B top dir X) :
    (turnCurves top dir f h).IsGood (turnColouring dir X) A B where
  annular _ := rfl
  contDiff _ := H.contDiff_place.prodMk (contDiff_const.sub (contDiff_const.mul H.contDiff_depth))
  regular _ t _ := by
    have h1 : HasDerivAt (fun t => (f t, level top - outward top * h t))
        (deriv f t, -(outward top * deriv h t)) t :=
      ((H.contDiff_place.differentiable (by simp)) t).hasDerivAt.prodMk
        ((((H.contDiff_depth.differentiable (by simp)) t).hasDerivAt.const_mul _).const_sub _)
    show deriv (fun t => (f t, level top - outward top * h t)) t ≠ 0
    rw [h1.deriv]
    have ho : outward top ≠ 0 := by cases top <;> simp [outward]
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · exact fun e => mul_ne_zero ho (H.before t ht).2.ne' (neg_eq_zero.1 (Prod.mk.inj e).2)
    · exact fun e => H.middle.2.ne' (Prod.mk.inj e).1
    · exact fun e => mul_ne_zero ho (H.after t ht).2.ne (neg_eq_zero.1 (Prod.mk.inj e).2)
  injective r r' t _ t' _ e := by
    have ho : outward top ≠ 0 := by cases top <;> simp [outward]
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact ⟨Subsingleton.elim (α := Fin 1) r r',
      H.injective h1 (mul_left_cancel₀ ho (sub_right_injective h2))⟩
  contDiff_across c := c.elim0
  across_increases c := c.elim0
  high_pos c := c.elim0
  square_mem c := c.elim0
  square_injective c := c.elim0
  avoids _ c := c.elim0
  attached c := c.elim0
  mem r t ht hf := by
    have h0 : t ≠ 0 := by simpa [level] using hf false (strands_isFree _ _ _)
    have h1 : t ≠ 1 := by simpa [level] using hf true (strands_isFree _ _ _)
    have h2 := H.depth_pos ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne h1⟩
    have h3 := H.depth_lt t
    refine ⟨H.mem t, ?_⟩
    cases top <;> constructor <;> simp only [turnCurves, level, outward] <;> norm_num <;> linarith
  free := by
    rintro ⟨r, e⟩ -
    refine ⟨top, ?_⟩
    rw [hAB.2]
    cases e
    · refine ⟨_, Or.inl rfl, rfl, rfl, ?_, mem_nhdsWithin_of_mem_nhds H.start⟩
      exact Prod.ext H.start.self_of_nhds (by simp [turnCurves, level, H.depth_start])
    · refine ⟨_, Or.inr rfl, rfl, rfl, ?_, mem_nhdsWithin_of_mem_nhds H.finish⟩
      exact Prod.ext H.finish.self_of_nhds (by simp [turnCurves, level, H.depth_finish])
  covered top' a ha := by
    obtain rfl : top' = top := by
      by_contra hne
      have h1 : (if top' then B else A).pts = ∅ := by
        rw [← hAB.1]
        cases top <;> cases top' <;> simp_all
      rw [h1] at ha
      exact ha
    rw [hAB.2] at ha
    rcases ha with rfl | rfl
    · refine ⟨((0 : Fin 1), false), strands_isFree _ _ _, ?_⟩
      exact Prod.ext H.start.self_of_nhds (by simp [turnCurves, level, H.depth_start])
    · refine ⟨((0 : Fin 1), true), strands_isFree _ _ _, ?_⟩
      exact Prod.ext H.finish.self_of_nhds (by simp [turnCurves, level, H.depth_finish])

/-- The arc with the places `f` and the depths `h` and with both ends on the face `top`. -/
def turnArc (top : Bool) (f h : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, f t, level top - outward top * h t)

/-- The figure of the diagram of an arc. -/
theorem figure_of_turnCurves {D : Diagram A B}
    (hD : D.shape = (turnCurves top dir f h).shape (turnColouring dir X)) :
    D.figure = curveFigure (turnArc top f h) (fun _ => (1, 0, 0)) (outward dir) X := by
  rw [← D.ofShape_eq _ hD]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (eq_empty_of_forall_notMem ?_)
  · rintro ⟨r, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨t, ht, a, ha, b, hb, c, rfl⟩
  · rintro ⟨t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨(0 : Fin 1), t, ht, a, ha, b, hb, c, rfl⟩
  · rintro _ ⟨c, -⟩
    exact c.elim0

/-- **Arcs that turn once can be deformed into each other.** -/
theorem isDeformableTo_of_isTurn (H : IsTurn f h) (H' : IsTurn f' h')
    (hAB : IsTurnBoundary A B top dir X) (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B}
    (hD : D.figure = curveFigure (turnArc top f h) (fun _ => (1, 0, 0)) (outward dir) X)
    (hD' : D'.figure = curveFigure (turnArc top f' h') (fun _ => (1, 0, 0)) (outward dir) X) :
    D.IsDeformableTo D' := by
  have hc : ∀ {f f' : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ f' →
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) * f z.2 + z.1 * f' z.2 := fun hf hf' =>
    ((contDiff_const.sub contDiff_fst).mul (hf.comp contDiff_snd)).add
      (contDiff_fst.mul (hf'.comp contDiff_snd))
  let F : Diagram.Family A B (Icc (0 : ℝ) 1) :=
    { graph := strands 1 fun _ => dir
      colouring := turnColouring dir X
      strand := fun _ z => turnArc top (fun t => (1 - z.1) * f t + z.1 * f' t)
        (fun t => (1 - z.1) * h t + z.1 * h' t) z.2
      framing := fun _ _ => (1, 0, 0)
      plaque := fun c => c.elim0
      strand_contDiffOn := fun _ => (contDiff_const.prodMk
        ((hc H.contDiff_place H'.contDiff_place).prodMk (contDiff_const.sub
          (contDiff_const.mul (hc H.contDiff_depth H'.contDiff_depth))))).contDiffOn
      framing_contDiffOn := fun _ => contDiffOn_const
      plaque_contDiffOn := fun c => c.elim0
      exists_diagram := fun c hc => by
        obtain ⟨E, hE⟩ := ((H.convex H' hc).isGood hAB).exists_diagram hA hB
        refine ⟨E, hE.trans ?_⟩
        show Shape.mk _ _ _ _ _ = _
        congr 4
        exact funext fun c => c.elim0 }
  have key : ∀ c (hc : c ∈ Icc (0 : ℝ) 1), (F.diagram c hc).figure =
      curveFigure (turnArc top (fun t => (1 - c) * f t + c * f' t)
        fun t => (1 - c) * h t + c * h' t) (fun _ => (1, 0, 0)) (outward dir) X := fun c hc => by
    refine figure_of_turnCurves ?_
    show Shape.mk _ _ _ _ _ = Shape.mk _ _ _ _ _
    congr 4
    exact funext fun c => c.elim0
  have e0 := key 0 (left_mem_Icc.2 zero_le_one)
  have e1 := key 1 (right_mem_Icc.2 zero_le_one)
  simp only [sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] at e0 e1
  exact ((Diagram.isDeformableTo_of_figure_eq (hD.trans e0.symm)).trans F.isDeformableTo).trans
    (Diagram.isDeformableTo_of_figure_eq (e1.trans hD'.symm))

/-- The arc of the duality of a point in the middle is an arc that turns once. -/
theorem isTurn_arc : IsTurn (fun t => 1 / 4 + smoothStep (1 / 3) (2 / 3) t / 2) arcHeight where
  contDiff_place := contDiff_const.add ((contDiff_smoothStep _ _).div_const _)
  contDiff_depth := contDiff_arcHeight
  start := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
    rw [smoothStep_of_le (by norm_num) ht.le]
    norm_num
  finish := by
    filter_upwards [lt_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
    rw [smoothStep_of_ge (by norm_num) ht.le]
    norm_num
  depth_start := arcHeight_of_le (by norm_num)
  depth_finish := (arcHeight_of_ge (by norm_num)).trans (by norm_num)
  mem t := by
    have h1 := smoothStep_nonneg (1 / 3) (2 / 3) t
    have h2 := smoothStep_le_one (1 / 3) (2 / 3) t
    constructor <;> linarith
  depth_lt t := by
    have h1 := arcHeight_le_half t
    linarith
  before t ht := by
    have h1 := smoothStep_third_lt_half ht
    exact ⟨by linarith, deriv_arcHeight_pos ht⟩
  middle := by
    refine ⟨?_, ?_⟩
    · rw [smoothStep_half (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)]
      norm_num
    · have h1 : HasDerivAt (smoothStep (1 / 3) (2 / 3)) _ (1 / 2) :=
        ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp) _).hasDerivAt
      rw [((h1.div_const 2).const_add (1 / 4)).deriv]
      exact half_pos (deriv_smoothStep_pos (by norm_num) (by norm_num))
  after t ht := by
    have h1 := half_lt_smoothStep_third ht
    exact ⟨by linarith, deriv_arcHeight_neg ht⟩

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- The figure of the arc of the duality of a point in the middle. -/
theorem arcFigure_centre (top : Bool) (σ : ℝ) (X : V) :
    arcFigure top 0 (1 / 2, 1 / 2) (1, 0) σ X = curveFigure (turnArc top
      (fun t => 1 / 4 + smoothStep (1 / 3) (2 / 3) t / 2) arcHeight) (fun _ => (1, 0, 0)) σ X := by
  rw [arcFigure_eq_curveFigure]
  congr 1
  · funext t
    simp only [arc, turnArc]
    refine Prod.ext (by ring) (Prod.ext ?_ rfl)
    ring
  · funext t
    simp [arcFraming]

end ComparisonTheorems.RibbonTangleFunctor

end
