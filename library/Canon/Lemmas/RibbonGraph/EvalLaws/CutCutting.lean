/-
The cutting of a diagram that a cutting of the diagram with a mark restricts to.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutReparam
import Canon.Lemmas.RibbonGraph.EvalLaws.CutTransportPlug
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeValue
import Canon.Lemmas.RibbonGraph.Tail.IsCut

/-!
# Restricting a cutting of the diagram with a mark

Let `x` be a cut of a ribbon diagram `D` and `x.diagram` the diagram with a coupon, the mark,
inserted at the cut. A cutting of `x.diagram` whose bands, below their attaching edges, do not
meet the square of the mark restricts to a cutting of `x.reparam.diagram`, the diagram `D` with
the ribbon of the cut run at the rates of its pieces: its tails are the tails of the old
coupons, in the order of their feet.

* `RibbonGraphB.Diagram.Cut.strand_notMem_chart_band`: the bands of the old coupons do not meet
  the arc of the cut.
* `RibbonGraphB.Diagram.Cut.exists_cutting`: the restricted cutting.
* `RibbonGraphB.Diagram.Cut.fst_ne_of_legs_coupon`: the two legs of the mark lie on different
  ribbons.
* `RibbonGraphB.Diagram.Cut.mem_pts_bottom_iff`: the bottom of the restricted cutting is the
  bottom of the cutting without the two feet of the mark.
* `RibbonGraphB.Diagram.Cut.val_eq_of_freeVal_eq`: the cutting and the restricted cutting have
  the same value, if the value of the cutting is the value of a diagram without coupons on the
  bottom of the restricted cutting that has the value of the restricted cut diagram.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram cut along tails with a small splicing width: below some width, every width gives
a diagram, and every diagram with the cut ribbons of such a width is the diagram cut along the
tails. -/
theorem TailSystem.IsCut.exists_forall_isCut {D : Diagram A B} {τ : D.TailSystem}
    {A' : Boundary V} {E : Diagram A' B} (h : τ.IsCut E) :
    ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₁,
      (∃ E' : Diagram A' B, E'.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) ∧
      ∀ E' : Diagram A' B, E'.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ) →
        τ.IsCut E' := by
  obtain ⟨hp, δ₁, h₁, δ, hδ, -⟩ := h
  exact ⟨δ₁, hδ.1.trans hδ.2, fun δ' hδ' =>
    ⟨h₁ δ' hδ', fun E' hE' => ⟨hp, δ₁, h₁, δ', hδ', hE'⟩⟩⟩

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
set_option smartUnfolding false in
/-- The words of the feet of the coupons do not change when the ribbons are parametrised
anew. -/
theorem Reparam.footWords_diagram {D : Diagram A B} (Q : D.Reparam)
    (σ : List (Fin D.graph.coupons)) : Q.diagram.footWords σ = D.footWords σ := rfl

omit [Preadditive V] [MonoidalPreadditive V] in
set_option smartUnfolding false in
/-- The morphism that puts in the plugs of the coupons does not change when the ribbons are
parametrised anew. -/
theorem Reparam.plugInsert_diagram {D : Diagram A B} (Q : D.Reparam) (θ : 𝟭 V ≅ 𝟭 V)
    (σ : List (Fin D.graph.coupons)) {A' : Boundary V}
    (hw : A'.colWord = A.colWord ++ Q.diagram.footWords σ)
    (hw' : A'.colWord = A.colWord ++ D.footWords σ) :
    Q.diagram.plugInsert (Q.diagram.plug θ) σ hw = D.plugInsert (D.plug θ) σ hw' := rfl

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The bands of the old coupons do not meet the arc of the cut**, if below their attaching
edges they do not meet the square of the mark: the arc lies in that square, and the attaching
edge of a band lies in the square of its coupon. -/
theorem strand_notMem_chart_band (τ : x.diagram.TailSystem)
    (hoff : ∀ c (q : ℝ × ℝ), q ∈ (τ c).band → q.2 < 0 →
      (τ c).chart q ∉ x.diagram.plaque x.coupon '' unitSquare)
    (c : Fin D.graph.coupons) {s : ℝ} (hs : s ∈ Icc x.lo x.hi) :
    D.strand x.r s ∉ (τ (x.old c)).chart '' (τ (x.old c)).band := by
  rintro ⟨q, hq, hqs⟩
  obtain ⟨q', hq', hq's⟩ := x.arc_subset s hs
  rw [← x.plaque_coupon] at hq's
  rcases lt_or_eq_of_le hq.2.2 with hlt | h0
  · exact hoff (x.old c) q hq hlt ⟨q', hq', hq's.trans hqs.symm⟩
  · have hq1 := hq.1
    have h1 := (τ (x.old c)).column_pos
    have h2 := (τ (x.old c)).column_lt
    have hqu : q ∈ unitSquare :=
      ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩, ⟨by rw [h0], by rw [h0]; exact zero_le_one⟩⟩
    have hch : (τ (x.old c)).chart q = x.diagram.plaque (x.old c) q :=
      (τ (x.old c)).chart_eq q (by rw [h0]; linarith [(τ (x.old c)).margin_pos])
    exact x.old_ne_coupon c
      (x.diagram.plaque_injective _ _ q q' hqu hq' ((hch.symm.trans hqs).trans hq's.symm)).1

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The restricted cutting.** A cutting of the diagram with the mark whose bands, below their
attaching edges, do not meet the square of the mark restricts to a cutting of the diagram with
the ribbon of the cut run at the rates of its pieces: its tails are the tails of the old
coupons, listed in the order of their feet. -/
theorem exists_cutting (X : x.diagram.Cutting)
    (hoff : ∀ c (q : ℝ × ℝ), q ∈ (X.tails c).band → q.2 < 0 →
      (X.tails c).chart q ∉ x.diagram.plaque x.coupon '' unitSquare) :
    ∃ X' : x.reparam.diagram.Cutting,
      X'.tails = x.tails X.tails ∧ X'.order = x.oldList X.order := by
  have hfan : (x.tails X.tails).IsFanClear :=
    x.isFanClear_tails X.isFanClear fun c s hs =>
      x.strand_notMem_chart_band X.tails hoff c (Ioo_subset_Icc_self hs)
  have hsep := hfan.isClear.isSeparated
  have hr : (x.tails X.tails).IsRightFooted := x.isRightFooted_tails X.isRightFooted
  have hσ : (x.tails X.tails).IsFootOrder (x.oldList X.order) :=
    x.isFootOrder_tails X.isFootOrder
  obtain ⟨E, hE⟩ := TailSystem.exists_isCut_bottom hsep
  exact ⟨⟨x.tails X.tails, x.oldList X.order, (x.tails X.tails).bottom hsep, E, hfan,
    fun c => (x.isMonotone_tails X.tails c).2 (X.isMonotone (x.old c)),
    x.column_tails X.tails X.column_eq, hr, hσ, hE,
    (x.tails X.tails).colWord_eq hσ hr rfl⟩, rfl, rfl⟩

/-! ### The bottom and the value of the restricted cutting -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- Distinct pieces of ribbons that are not annuli lie on distinct ribbons of the diagram with
the mark. -/
theorem ribbon_injective_of_not_annular {p p' : Piece D}
    (hp : D.graph.annular (x.rib p) = false) (hp' : D.graph.annular (x.rib p') = false)
    (h : x.ribbon p = x.ribbon p') : p = p' := by
  have h1 := x.chain_ribbon p
  rw [h, x.chain_ribbon p'] at h1
  have h2 := x.piece_zero hp
  rw [← h1, x.piece_zero hp'] at h2
  exact (congrArg Prod.fst h2).symm

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The two legs of the mark lie on different ribbons**, if the ribbon of the cut is not an
annulus: the pieces before and after the arc. -/
theorem fst_ne_of_legs_coupon (hr : D.graph.annular x.r = false)
    {b t : Fin x.diagram.graph.ribbons × Bool} (hb : x.diagram.graph.legs x.coupon false = [b])
    (ht : x.diagram.graph.legs x.coupon true = [t]) : b.1 ≠ t.1 := by
  rw [x.legs_coupon, x.legs_none_false, List.map_singleton] at hb
  rw [x.legs_coupon, x.legs_none_true, List.map_singleton] at ht
  have hb := (List.cons_eq_cons.1 hb).1
  have ht := (List.cons_eq_cons.1 ht).1
  have hbot : D.graph.annular (x.rib x.zbot.1) = false := by
    unfold zbot; split_ifs <;> exact hr
  have htop : D.graph.annular (x.rib x.ztop.1) = false := by
    unfold ztop; split_ifs <;> exact hr
  rw [← hb, ← ht, x.endMap_of_not_annular hbot, x.endMap_of_not_annular htop]
  intro h
  have h' := x.ribbon_injective_of_not_annular hbot htop h
  unfold zbot ztop at h'
  split_ifs at h'

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the bottom of a restricted cutting, read with the feet of the old coupons of
the diagram with the mark. -/
theorem colWord_bottom_map_old (X : x.diagram.Cutting) (X' : x.reparam.diagram.Cutting)
    (hX' : X'.order = x.oldList X.order) {σ₁ σ₂ : List (Fin D.graph.coupons)}
    (hold : x.oldList X.order = σ₁ ++ σ₂) :
    X'.bottom.colWord =
      A.colWord ++ x.diagram.footWords (σ₁.map x.old ++ σ₂.map x.old) := by
  rw [X'.colWord_bottom, hX', hold, ← List.map_append, x.footWords_map_old,
    x.reparam.footWords_diagram]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The points of the bottom of a restricted cutting** are the points of the bottom of the
cutting of the diagram with the mark other than the two feet of the mark. -/
theorem mem_pts_bottom_iff (X : x.diagram.Cutting) (X' : x.reparam.diagram.Cutting)
    (hX' : X'.tails = x.tails X.tails) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) :
    a ∈ X'.bottom.pts ↔ a ∈ X.bottom.pts ∧ a.1 ≠ (X.tails.foot x.legBot).1 ∧
      a.1 ≠ (X.tails.foot x.legTop).1 := by
  have hsep := X.isClear.isSeparated
  rw [X'.isCut.pts_eq, X.isCut.pts_eq, hX', x.feet_eq_tails X.tails]
  constructor
  · rintro (ha | ⟨ℓ, rfl⟩)
    · exact ⟨Or.inl ha, X.tails.foot_position_ne hsep ha _, X.tails.foot_position_ne hsep ha _⟩
    · have hℓ : ∀ ℓ' : x.diagram.graph.Leg, ℓ'.coupon = x.coupon →
          ((x.tails X.tails).foot ℓ).1 ≠ (X.tails.foot ℓ').1 := by
        intro ℓ' hℓ' h
        have h1 := congrArg Leg.coupon (X.tails.foot_position_injective hsep
          ((congrArg Prod.fst (x.foot_legOld_eq X.tails ℓ)).trans h))
        exact x.old_ne_coupon _ (((x.legOld_coupon ℓ).symm.trans h1).trans hℓ')
      exact ⟨Or.inr (Or.inl ⟨ℓ, rfl⟩), hℓ _ rfl, hℓ _ rfl⟩
  · rintro ⟨ha | ha | ha, h0, h1⟩
    · exact Or.inl ha
    · exact Or.inr ha
    · rcases ha with rfl | rfl
      · exact absurd rfl h0
      · exact absurd rfl h1

/-- **The value of a cutting of the diagram with the mark, from a diagram without coupons with
the value of the restricted cut diagram.** If the value of the cutting `X` is the value of a
diagram `Y` without coupons on the bottom of the restricted cutting `X'`, with the plugs of the
old coupons put in, and `Y` has the value of the cut diagram of `X'`, then `X` and `X'` have the
same value. -/
theorem val_eq_of_freeVal_eq (X : x.diagram.Cutting) (X' : x.reparam.diagram.Cutting)
    (hX' : X'.order = x.oldList X.order) {σ₁ σ₂ : List (Fin D.graph.coupons)}
    (hold : x.oldList X.order = σ₁ ++ σ₂) (hA : A.IsCentred) (hB : B.IsCentred)
    (Y : Diagram X'.bottom B) (hY : Y.graph.coupons = 0)
    (hval : X.val hθ (x.diagram.plug θ) hA hB =
      x.diagram.plugInsert (x.diagram.plug θ) (σ₁.map x.old ++ σ₂.map x.old)
          (x.colWord_bottom_map_old X X' hX' hold) ≫
        Y.freeVal hθ hY (X'.isCut.isCentred hA) hB)
    (hfree : Y.freeVal hθ hY (X'.isCut.isCentred hA) hB =
      X'.diagram.freeVal hθ X'.isCut.coupons_eq_zero (X'.isCut.isCentred hA) hB) :
    X.val hθ (x.diagram.plug θ) hA hB = X'.val hθ (x.reparam.diagram.plug θ) hA hB := by
  rw [hval, hfree, X'.val_eq]
  congr 1
  have hw : X'.bottom.colWord = A.colWord ++ D.footWords (σ₁ ++ σ₂) := by
    rw [X'.colWord_bottom, hX', hold, x.reparam.footWords_diagram]
  have key : ∀ (σ σ' : List (Fin x.diagram.graph.coupons)) (_ : σ = σ')
      (hw : X'.bottom.colWord = A.colWord ++ x.diagram.footWords σ)
      (hw' : X'.bottom.colWord = A.colWord ++ x.diagram.footWords σ'),
      x.diagram.plugInsert (x.diagram.plug θ) σ hw =
        x.diagram.plugInsert (x.diagram.plug θ) σ' hw' := by
    rintro σ σ' rfl hw hw'
    rfl
  have hw₂ : X'.bottom.colWord = A.colWord ++ x.diagram.footWords ((σ₁ ++ σ₂).map x.old) := by
    rw [List.map_append]
    exact x.colWord_bottom_map_old X X' hX' hold
  rw [key _ _ List.map_append.symm _ hw₂, x.plugInsert_plug_map_old θ (σ₁ ++ σ₂) hw hw₂]
  have key' : ∀ (σ σ' : List (Fin D.graph.coupons)) (_ : σ = σ')
      (hw : X'.bottom.colWord = A.colWord ++ D.footWords σ)
      (hw' : X'.bottom.colWord = A.colWord ++ x.reparam.diagram.footWords σ'),
      D.plugInsert (D.plug θ) σ hw =
        x.reparam.diagram.plugInsert (x.reparam.diagram.plug θ) σ' hw' := by
    rintro σ σ' rfl hw hw'
    exact (x.reparam.plugInsert_diagram θ σ hw' hw).symm
  exact key' _ _ (hold.symm.trans hX'.symm) _ _

end Cut

end Diagram

end RibbonGraphB

end
