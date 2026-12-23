/-
The coupon inserted at a cut of a ribbon diagram is a mark, and erasing it gives back the
diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCoupon
import Canon.Lemmas.RibbonGraph.EvalLaws.Mark
import Canon.Lemmas.RibbonGraph.TangleBridge.Tangle

/-!
# The coupon inserted at a cut is a mark

For a cut `x` of a ribbon diagram `D`, the new coupon of `x.diagram` is a mark. If the arc of
the cut is a chord of the square, along which the ribbon is tangent to the square with its
framing in front, then `D` is `x.diagram` with that mark erased.

## Main definitions

* `RibbonGraphB.Diagram.Cut.coupon`: the new coupon of `x.diagram`.
* `RibbonGraphB.Diagram.Cut.IsChord`: the arc of a cut is a chord of its square.

## Main results

* `RibbonGraphB.Diagram.Cut.isMark_diagram`: the new coupon is a mark.
* `RibbonGraphB.Diagram.Cut.isErasure_diagram`: erasing it gives back the diagram.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-- The new coupon of the diagram with a coupon inserted at a cut. -/
def coupon : Fin x.diagram.graph.coupons :=
  (Finite.equivFin (Coupon D) none : Fin (Nat.card (Coupon D)))

/-- The first coordinate of the point of the bottom base of the square at which the arc of a
cut begins or ends. -/
def xbot : ℝ := if x.up then x.xin else x.xout

/-- The first coordinate of the point of the top base of the square at which the arc of a cut
begins or ends. -/
def xtop : ℝ := if x.up then x.xout else x.xin

theorem symm_coupon : (Finite.equivFin (Coupon D)).symm x.coupon = none :=
  Equiv.symm_apply_apply _ _

theorem plaque_coupon : x.diagram.plaque x.coupon = x.square := by
  show x.plaque ((Finite.equivFin (Coupon D)).symm x.coupon) = _
  rw [symm_coupon]
  rfl

theorem legs_coupon (top : Bool) :
    x.diagram.graph.legs x.coupon top = (x.legs none top).map x.assembly.endMap := by
  show (x.legs ((Finite.equivFin (Coupon D)).symm x.coupon) top).map _ = _
  rw [symm_coupon]

theorem arrow_coupon :
    Arrow.mk (x.diagram.colouring.coupon x.coupon) = Arrow.mk (𝟙 x.obj) := by
  refine (Assembly.arrow_mk_eqToHom _ _ _).trans ?_
  show x.arrow ((Finite.equivFin (Coupon D)).symm x.coupon) = _
  rw [symm_coupon]
  rfl

/-- The base of a piece attached to the bottom base of the new coupon. -/
def zbot : Piece D × Bool := if x.up then (x.fore, true) else (x.aft, false)

/-- The base of a piece attached to the top base of the new coupon. -/
def ztop : Piece D × Bool := if x.up then (x.aft, false) else (x.fore, true)

theorem legs_none_false : x.legs none false = [x.zbot] := by
  rw [legs_none, zbot]
  cases x.up <;> simp

theorem legs_none_true : x.legs none true = [x.ztop] := by
  rw [legs_none, ztop]
  cases x.up <;> simp

theorem mate_zbot : x.mate x.zbot = x.zbot := by
  unfold zbot
  split_ifs
  · exact x.mate_fore_true
  · exact x.mate_aft_false

theorem mate_ztop : x.mate x.ztop = x.ztop := by
  unfold ztop
  split_ifs
  · exact x.mate_aft_false
  · exact x.mate_fore_true

theorem curve_fore_one : x.curve x.fore 1 = x.square (x.xin, level (!x.up)) := by
  rw [curve, param_fore, x.square_entry]
  simp

theorem curve_aft_zero : x.curve x.aft 0 = x.square (x.xout, level x.up) := by
  rw [curve, param_aft, x.square_exit]
  simp

theorem curve_zbot : x.curve x.zbot.1 (level x.zbot.2) = x.square (x.xbot, 0) := by
  unfold zbot xbot
  cases hu : x.up
  · simpa [level, hu] using x.curve_aft_zero
  · simpa [level, hu] using x.curve_fore_one

theorem curve_ztop : x.curve x.ztop.1 (level x.ztop.2) = x.square (x.xtop, 1) := by
  unfold ztop xtop
  cases hu : x.up
  · simpa [level, hu] using x.curve_fore_one
  · simpa [level, hu] using x.curve_aft_zero

theorem xbot_mem : x.xbot ∈ Ioo (0 : ℝ) 1 := by
  unfold xbot
  split_ifs
  · exact x.xin_mem
  · exact x.xout_mem

theorem xtop_mem : x.xtop ∈ Ioo (0 : ℝ) 1 := by
  unfold xtop
  split_ifs
  · exact x.xout_mem
  · exact x.xin_mem

/-- The new coupon of the diagram with a coupon inserted at a cut is a mark. -/
theorem isMark_diagram : x.diagram.IsMark x.coupon x.xbot x.xtop := by
  refine ⟨x.xbot_mem, x.xtop_mem,
    ⟨x.assembly.endMap x.zbot, x.assembly.endMap x.ztop, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨x.obj, x.arrow_coupon⟩⟩
  · rw [legs_coupon, legs_none_false]
    rfl
  · rw [legs_coupon, legs_none_true]
    rfl
  · rw [plaque_coupon]
    exact (x.assembly.strand_endMap x.mate_zbot).trans x.curve_zbot
  · rw [plaque_coupon]
    exact (x.assembly.strand_endMap x.mate_ztop).trans x.curve_ztop
  · exact (x.assembly.ribbonCol_endMap x.zbot).trans
      ((x.assembly.ribbonCol_endMap x.ztop).trans (by
        unfold zbot ztop
        cases x.up <;> rfl)).symm
  · refine (x.assembly.upward_endMap x.mate_zbot true).trans
      ((x.assembly.upward_endMap x.mate_ztop false).trans ?_).symm
    show ((x.ztop.2 == x.dir x.ztop.1) == false) = ((x.zbot.2 == x.dir x.zbot.1) == true)
    cases hu : x.up <;> cases hd : D.graph.dir x.r <;> simp [zbot, ztop, dir, hu, hd]

/-- The arc of a cut is a chord of its square: its interior is the interior of the chord
between the two points at which it meets the bases, and along the arc the ribbon is tangent to
the square and its framing is on the front side of the square. -/
structure IsChord (x : D.Cut) : Prop where
  arc_eq : D.strand x.r '' Ioo x.lo x.hi =
    (fun q => x.square (chord x.xbot x.xtop q)) '' Ioo 0 1
  tangent : ∀ t ∈ Icc x.lo x.hi, ∀ q ∈ unitSquare, x.square q = D.strand x.r t →
    det3 (fderiv ℝ x.square q (1, 0)) (fderiv ℝ x.square q (0, 1)) (deriv (D.strand x.r) t) = 0
  front : ∀ t ∈ Icc x.lo x.hi, ∀ q ∈ unitSquare, x.square q = D.strand x.r t →
    0 < det3 (fderiv ℝ x.square q (1, 0)) (fderiv ℝ x.square q (0, 1)) (D.framing x.r t)

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem chord_mem_unitSquare {x₀ x₁ q : ℝ} (h₀ : x₀ ∈ Ioo (0 : ℝ) 1) (h₁ : x₁ ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : chord x₀ x₁ q ∈ unitSquare := by
  refine ⟨⟨?_, ?_⟩, hq⟩
  · show 0 ≤ x₀ + q * (x₁ - x₀)
    nlinarith [h₀.1, h₁.1, hq.1, hq.2]
  · show x₀ + q * (x₁ - x₀) ≤ 1
    nlinarith [h₀.2, h₁.2, hq.1, hq.2]

/-- If the arc of a cut is a chord of its square, the diagram is the diagram with the coupon
inserted at the cut, with that coupon erased. -/
theorem isErasure_diagram (h : x.IsChord) :
    x.diagram.IsErasure x.coupon x.xbot x.xtop D := by
  have hnew : (unitSquare.domRestrict x.square, Arrow.mk (𝟙 x.obj)) ∉ D.figure.2 := by
    rintro ⟨c, hc⟩
    have h1 := congrFun (congrArg Prod.fst hc) ⟨(0, 0), by simp [unitSquare]⟩
    exact x.square_ne_plaque (0, 0) (by simp [unitSquare]) c (0, 0) (by simp [unitSquare])
      h1.symm
  refine ⟨x.isMark_diagram, ?_, ?_, ?_, ?_⟩
  · rw [plaque_coupon, arrow_coupon, figure_diagram_snd, insert_sdiff_of_mem _ (mem_singleton _),
      sdiff_singleton_eq_self hnew]
  · rw [plaque_coupon, figure_diagram_fst, h.arc_eq]
  · intro q hq
    rw [plaque_coupon]
    obtain ⟨t, ht, hEq⟩ : x.square (chord x.xbot x.xtop q) ∈ D.strand x.r '' Ioo x.lo x.hi := by
      rw [h.arc_eq]
      exact ⟨q, hq, rfl⟩
    refine ⟨(D.strand x.r t, (1 * outward (D.graph.dir x.r)) • deriv (D.strand x.r) t,
      (1 : ℝ) • D.framing x.r t + (0 : ℝ) • deriv (D.strand x.r) t, D.colouring.ribbon x.r),
      ⟨x.r, t, ⟨by linarith [ht.1, x.lo_pos], by linarith [ht.2, x.hi_lt_one]⟩, 1, one_pos, 1,
        one_pos, 0, rfl⟩, hEq⟩
  · rintro z ⟨r', s, hs, a, ha, b, hb, c, rfl⟩ q hq hEq
    rw [plaque_coupon]
    have hqm := chord_mem_unitSquare x.xbot_mem x.xtop_mem hq
    rw [plaque_coupon] at hEq
    obtain ⟨rfl, hs'⟩ := x.meets _ hqm r' s hs hEq
    show 0 < det3 _ _ (b • D.framing x.r s + c • deriv (D.strand x.r) s)
    rw [det3_add_right, det3_smul_right, det3_smul_right, h.tangent s hs' _ hqm hEq.symm,
      mul_zero, add_zero]
    exact mul_pos hb (h.front s hs' _ hqm hEq.symm)

/-! ### The annuli of the diagram with a coupon -/

/-- An annulus of the diagram with a coupon inserted at a cut is an annulus of the diagram,
other than the ribbon of the cut: its first piece is that annulus. -/
theorem exists_annular_of_annular {ρ : Fin x.diagram.graph.ribbons}
    (hρ : x.diagram.graph.annular ρ = true) :
    ∃ r', D.graph.annular r' = true ∧ r' ≠ x.r ∧
      (x.assembly.M.start (x.assembly.chain ρ)).1 = Sum.inl r' := by
  have hpath : ¬x.assembly.M.IsPath (x.assembly.chain ρ) := (x.assembly.annular_iff ρ).1 hρ
  set z := x.assembly.M.start (x.assembly.chain ρ) with hz
  have hc : x.assembly.M.chainOf z = x.assembly.chain ρ := x.assembly.M.chainOf_start _
  have h1 : x.mate z ≠ z := x.assembly.M.mate_ne_of_not_isPath (by rw [hc]; exact hpath)
  have h2 : x.mate (Chain.turn z) ≠ Chain.turn z :=
    x.assembly.M.mate_ne_of_not_isPath (by rw [x.assembly.M.chainOf_turn, hc]; exact hpath)
  obtain ⟨p, e⟩ := z
  rcases p with r' | u
  · by_cases hr : r' = x.r
    · subst hr
      exfalso
      cases e
      · exact h2 x.mate_fore_true
      · exact h1 x.mate_fore_true
    · refine ⟨r', ?_, hr, rfl⟩
      by_contra ha
      rw [x.mate_inl_of_ne hr, if_neg ha] at h1
      exact h1 rfl
  · exfalso
    cases e
    · exact h1 x.mate_aft_false
    · exact h2 x.mate_aft_false

/-- The annulus of the diagram of which an annulus of the diagram with a coupon is made. -/
def annulus (ρ : {ρ : Fin x.diagram.graph.ribbons // x.diagram.graph.annular ρ = true}) :
    {r' : Fin D.graph.ribbons // D.graph.annular r' = true} :=
  ⟨(x.exists_annular_of_annular ρ.2).choose, (x.exists_annular_of_annular ρ.2).choose_spec.1⟩

theorem annulus_injective : Function.Injective x.annulus := by
  intro ρ₁ ρ₂ h
  have h1 := (x.exists_annular_of_annular ρ₁.2).choose_spec.2.2
  have h2 := (x.exists_annular_of_annular ρ₂.2).choose_spec.2.2
  have h3 : (x.exists_annular_of_annular ρ₁.2).choose =
      (x.exists_annular_of_annular ρ₂.2).choose := congrArg Subtype.val h
  rw [h3] at h1
  have h4 : x.assembly.chain ρ₁.1 = x.assembly.chain ρ₂.1 :=
    x.assembly.M.eq_of_piece_fst_eq (j := 0) (j' := 0) (h1.trans h2.symm)
  apply Subtype.ext
  have := congrArg x.assembly.idx h4
  exact (x.assembly.idx_chain ρ₁.1).symm.trans (this.trans (x.assembly.idx_chain ρ₂.1))

theorem annulus_ne (ρ : {ρ : Fin x.diagram.graph.ribbons // x.diagram.graph.annular ρ = true}) :
    (x.annulus ρ).1 ≠ x.r :=
  (x.exists_annular_of_annular ρ.2).choose_spec.2.1

/-- Inserting a coupon on an annulus leaves fewer annuli. -/
theorem numCircles_diagram_lt (h : D.graph.annular x.r = true) :
    x.diagram.graph.numCircles < D.graph.numCircles := by
  refine Fintype.card_lt_of_injective_of_notMem x.annulus x.annulus_injective
    (b := ⟨x.r, h⟩) ?_
  rintro ⟨ρ, hρ⟩
  exact x.annulus_ne ρ (congrArg Subtype.val hρ)

end Cut

end Diagram

end RibbonGraphB

end
