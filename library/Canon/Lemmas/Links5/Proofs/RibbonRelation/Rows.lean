/-
Where the strands and coupons of a figure shown in a slab lie, and its straight rows.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.RowBands
import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.RowShift

/-!
# The position of a diagram shown in a slab

A graph that shows a diagram in a slab keeps away from the sides of the column, and its coupons that
reach the slab lie inside it.  A graph that shows vertical ribbons over a nested row is straight.

## Main results

* `Links5.RibbonRelation.abs_lt_of_showsFigure`
* `Links5.RibbonRelation.coupon_inner_of_showsFigure`
* `Links5.RibbonRelation.isNestRow_of_showsFigure`
-/

universe w v u

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation TangleEnd)
open Canon.Skein (IsPositiveEmbedding columnBox)
open Canon.Skein.RibbonTangle (restrict_ribbonSet)
open RibbonDiagramB.OtherBridge (nest)
open RibbonGraphB (Boundary Diagram level openSquare outward)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M} {a b : ℝ}
  {A B : Boundary V} {D : Diagram A B}

/-- The points of the ribbons of a diagram lie over the open square, from the bottom to the top. -/
theorem openSquare_of_mem_figure {A B : Boundary V} (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} (hz : z ∈ D.figure.1) :
    (z.1.1, z.1.2.1) ∈ openSquare ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨r, s, hs, x, -, y, -, c, rfl⟩ := hz
  by_cases h : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
  · exact ⟨(D.strand_mem_openCube r s hs h).1,
      Ioo_subset_Icc_self (D.strand_mem_openCube r s hs h).2⟩
  push Not at h
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end (r, e) he
  have hv' : D.strand r (level e) = (a.1.1, a.1.2, level top) := hv.1
  rw [hv']
  exact ⟨Boundary.mem_openSquare _ a ha, by cases top <;> simp [level]⟩

/-- The strands of a diagram shown in a slab keep away from the sides of the column. -/
theorem abs_lt_of_showsFigure (hφ : IsPositiveEmbedding o φ) (h : ShowsFigure φ a b T D.figure)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ strandSet φ T) (hqb : q ∈ columnBox a b) :
    |q 0| < 1 ∧ |q 2| < 1 := by
  have hm : q ∈ (spacePicture φ T).ribbonSet ∩ columnBox a b :=
    ⟨(ribbonSet_spacePicture hφ).symm.subset hq, hqb⟩
  rw [← restrict_ribbonSet, h.ribbonSet_eq] at hm
  obtain ⟨z, hz, rfl⟩ := hm
  obtain ⟨⟨h1, h2⟩, -⟩ := openSquare_of_mem_figure D hz
  simp only [mem_Ioo] at h1 h2
  simp only [slabChart, abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

omit [FiniteDimensional ℝ E] in
/-- The coupons of a diagram shown in a slab that reach the slab lie inside it. -/
theorem coupon_inner_of_showsFigure (hφ : Injective φ) (hab : a < b)
    (h : ShowsFigure φ a b T D.figure) (hc : CouponsShown φ T (columnBox a b))
    (c : Fin T.1.numCoupons)
    (hcp : ∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) :
    ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      T.1.coupon c p ∈ φ '' {z | |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 ∈ Ioo a b} := by
  obtain ⟨p, hp, hm⟩ := hcp
  choose f hf using fun r : Icc (0 : ℝ × ℝ) 1 => hc c p hp hm r r.2
  obtain ⟨w, hw, -, ρ, hρ, -⟩ := h.coupon_subset (f, T.1.label c)
    ⟨⟨c, Prod.ext (funext fun r => (hf r).symm) rfl⟩, ⟨p, hp⟩,
      hφ.mem_set_image.1 ((hf ⟨p, hp⟩).symm ▸ hm)⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨f ⟨(x, y), hx, hy⟩, ?_, hf _⟩
  have e := hρ ⟨(x, y), ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩⟩
  obtain ⟨k, rfl⟩ := hw
  set q := ρ ⟨(x, y), ⟨⟨hx.1, hy.1⟩, hx.2, hy.2⟩⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := D.plaque_mem_openCube k q q.2
  simp only [mem_Ioo] at h1 h2 h3
  refine mem_of_eq_of_mem (show f ⟨(x, y), hx, hy⟩ = slabChart a b (D.plaque k q) from e) ?_
  simp only [slabChart, abs_lt, mem_ofPred_eq, mem_Ioo]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith

omit [FiniteDimensional ℝ E] in
/-- **A graph that shows vertical ribbons over a nested row is straight there.** -/
theorem isNestRow_of_showsFigure (hab : a < b) {s : List (TangleEnd V)}
    (h : ShowsFigure φ a b T (RibbonDiagramB.boundary (nest s)).cylinder) :
    IsNestRow φ T s a b := by
  have hplace : ∀ (k : ℕ) (t : ℝ), slabChart a b (1 / 2, rowPos k, t) =
      !₂[nestPlace k, a + t * (b - a), 0] := fun k t => by
    ext i
    fin_cases i
    · simp [slabChart, nestPlace_eq]
    · simp [slabChart]
    · simp [slabChart]
  refine ⟨fun i j hij => nestPlace_strictMono hij, fun j => abs_nestPlace_lt j,
    eq_empty_of_forall_notMem fun c hc => ?_, fun j y hy => ?_, fun d hd hm => ?_⟩
  · obtain ⟨w, hw, -⟩ := h.coupon_subset c hc.1
    exact hw
  · show _ ∈ (flatten _).ribbonSet
    rw [ribbonSet_flatten, h.ribbonSet_eq]
    refine ⟨((1 / 2, rowPos j, (y - a) / (b - a)), _), ⟨((1 / 2, rowPos j), (1, 0), s.get j),
      (boundary_nest_pts s).superset ⟨j, rfl⟩, (y - a) / (b - a),
      ⟨div_nonneg (by linarith [hy.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hy.2])⟩, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
    show slabChart a b (1 / 2, rowPos j, (y - a) / (b - a)) = _
    rw [hplace, div_mul_cancel₀ _ (by linarith), add_sub_cancel]
  · obtain ⟨d, ⟨hd, hm'⟩, rfl⟩ := hd
    obtain ⟨z, hz, he⟩ := h.ribbonSet_eq.subset ⟨d, ⟨hd, hm'⟩, rfl⟩
    obtain ⟨hcol, ⟨r, hr, hdir⟩, hdet⟩ := h.agree d hd z hz he.symm
    obtain ⟨p, hp, t, ht, x, hx, y, hy, w, rfl⟩ := hz
    obtain ⟨j, rfl⟩ := (boundary_nest_pts s).subset hp
    have hproj : (flattenPoint d).framed.proj = !₂[nestPlace j, a + t * (b - a), 0] :=
      he.symm.trans (hplace j t)
    have key : ∀ v u : EuclideanSpace ℝ (Fin 3),
        slabLinear a b (0, 0, x * outward (s.get j).2) = r • v →
        0 < Matrix.det (Matrix.of ![v.ofLp, u.ofLp, (slabLinear a b (y * 1, y * 0, w)).ofLp]) →
        v 0 = 0 ∧ v 2 = 0 ∧ (bif (s.get j).2 then 0 < v 1 else v 1 < 0) ∧
          0 < v 0 * u 1 - v 1 * u 0 := fun v u hv hu => by
      have h0 : 2 * 0 = r * v 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) hv
      have h1 : (b - a) * (x * outward (s.get j).2) = r * v 1 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) hv
      have h2 : 2 * 0 = r * v 2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hv
      have e0 : v 0 = 0 := by simpa [hr.ne'] using h0.symm
      have e2 : v 2 = 0 := by simpa [hr.ne'] using h2.symm
      have hx' : 0 < (b - a) * x := mul_pos (by linarith) hx
      refine ⟨e0, e2, ?_, ?_⟩
      · generalize (s.get j).2 = ε at h1 ⊢
        cases ε
        · simp only [outward, Bool.false_eq_true, if_false] at h1
          simp only [cond_false]
          nlinarith
        · simp only [outward, if_true] at h1
          simp only [cond_true]
          exact pos_of_mul_pos_right (h1 ▸ by nlinarith) hr.le
      · rw [Matrix.det_fin_three] at hu
        simp [e0, e2] at hu ⊢
        nlinarith
    obtain ⟨h0, h2, h1, hdet'⟩ := key d.direction.2 d.framed.2
      ((fderiv_slabChart _ _).symm.trans hdir) (fderiv_slabChart (a := a) (b := b) _ _ ▸ hdet)
    exact ⟨j, by rw [hproj]; simp, by rw [hproj]; simp, isFramedLeft_flattenPoint.2 hdet',
      ⟨hcol, h1⟩, h0, h2⟩

end Links5.RibbonRelation

end
