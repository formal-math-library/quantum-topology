/-
Inserting a coupon on a ribbon of a ribbon diagram, at a cut.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponPieces
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkFigure

/-!
# The diagram with a coupon inserted at a cut

For a cut `x` of a ribbon diagram `D`, the diagram `x.diagram` is `D` with a coupon inserted on
the ribbon of the cut: its square is the square of the cut, the arc of the ribbon inside the
square is removed, and the two ends are attached to the two bases of the square. The coupon is
coloured by the identity of the colour of the ribbon, or of its dual.

## Main definitions

* `RibbonGraphB.Diagram.Cut.obj`: the object whose identity colours the new coupon.
* `RibbonGraphB.Diagram.Cut.assembly`, `RibbonGraphB.Diagram.Cut.diagram`: the diagram with the
  coupon, assembled from the pieces of the ribbons.

## Main results

* `RibbonGraphB.Diagram.Cut.figure_diagram_snd`: the coupons of `x.diagram` are those of `D`
  and the new one.
* `RibbonGraphB.Diagram.Cut.figure_diagram_fst`: the ribbons of `x.diagram` are those of `D`
  without the interior of the arc.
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

/-! ### The bases of the pieces that come from bases of the ribbons -/

/-- The base of a piece at which a base of a ribbon of the diagram lies: the top base of the
ribbon of the cut is the end of the piece after the arc. -/
def legMap (b : Fin D.graph.ribbons × Bool) : Piece D × Bool :=
  if b.1 = x.r ∧ b.2 = true then (Sum.inr (), true) else (Sum.inl b.1, b.2)

theorem legMap_snd (b : Fin D.graph.ribbons × Bool) : (x.legMap b).2 = b.2 := by
  unfold legMap
  split_ifs with h
  · exact h.2.symm
  · rfl

theorem rib_legMap (b : Fin D.graph.ribbons × Bool) : x.rib (x.legMap b).1 = b.1 := by
  unfold legMap
  split_ifs with h
  · exact h.1.symm
  · rfl

theorem legMap_injective : Function.Injective x.legMap := by
  intro b b' h
  have h1 := congrArg (fun z => x.rib z.1) h
  have h2 := congrArg Prod.snd h
  simp only [rib_legMap, legMap_snd] at h1 h2
  exact Prod.ext h1 h2

theorem legMap_ne_aft_false (b : Fin D.graph.ribbons × Bool) : x.legMap b ≠ (x.aft, false) := by
  unfold legMap
  split_ifs with h <;> simp

theorem legMap_ne_fore_true (b : Fin D.graph.ribbons × Bool) : x.legMap b ≠ (x.fore, true) := by
  unfold legMap
  split_ifs with h
  · simp
  · intro h'
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
    exact h ⟨h'.1, h'.2⟩

theorem legMap_of_ne {b : Fin D.graph.ribbons × Bool} (h : b.1 ≠ x.r) :
    x.legMap b = (Sum.inl b.1, b.2) := by
  unfold legMap
  rw [if_neg fun h' => h h'.1]

theorem legMap_false : x.legMap (x.r, false) = (x.fore, false) := by
  simp [legMap]

theorem legMap_true : x.legMap (x.r, true) = (x.aft, true) := by
  simp [legMap]

/-- A base of a ribbon that is not an annulus is joined to no other piece. -/
theorem mate_legMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false) :
    x.mate (x.legMap b) = x.legMap b := by
  obtain ⟨r', e⟩ := b
  by_cases hr : r' = x.r
  · subst hr
    have hb' : ¬D.graph.annular x.r = true := by simpa using hb
    cases e
    · rw [legMap_false, mate_fore_false, if_neg hb']
    · rw [legMap_true, mate_aft_true, if_neg hb']
  · have hb' : ¬D.graph.annular r' = true := by simpa using hb
    rw [x.legMap_of_ne hr, x.mate_inl_of_ne hr, if_neg hb']

/-- At a base of a ribbon that is not an annulus the piece has the parameter of the ribbon. -/
theorem param_legMap_level {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false) :
    x.param (x.legMap b).1 (level b.2) = level b.2 := by
  obtain ⟨r', e⟩ := b
  by_cases hr : r' = x.r
  · subst hr
    cases e
    · rw [legMap_false, param_fore, x.base_of_not_annular hb]
      simp [level]
    · rw [legMap_true, param_aft, x.apex_of_not_annular hb]
      simp [level]
  · rw [x.legMap_of_ne hr, x.param_inl_of_ne hr]

theorem curve_legMap_level {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false) :
    x.curve (x.legMap b).1 (level (x.legMap b).2) = D.strand b.1 (level b.2) := by
  rw [curve, legMap_snd, x.param_legMap_level hb, rib_legMap]

theorem isLegAt_legMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false)
    {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {top : Bool} {x₀ : ℝ}
    (h : IsLegAt (D.strand b.1) (D.framing b.1) κ b.2 top x₀) :
    IsLegAt (x.curve (x.legMap b).1) (x.frame (x.legMap b).1) κ (x.legMap b).2 top x₀ := by
  have h1 := x.param_legMap_level hb
  rw [← x.legMap_snd b] at h1
  apply x.isLegAt_curve h1
  rw [rib_legMap, legMap_snd]
  exact h

theorem isVerticalEnd_legMap {b : Fin D.graph.ribbons × Bool}
    (hb : D.graph.annular b.1 = false) {top : Bool} {p₀ v : ℝ × ℝ}
    (h : IsVerticalEnd (D.strand b.1) (D.framing b.1) b.2 top p₀ v) :
    IsVerticalEnd (x.curve (x.legMap b).1) (x.frame (x.legMap b).1) (x.legMap b).2 top p₀ v := by
  have h1 := x.param_legMap_level hb
  rw [← x.legMap_snd b] at h1
  apply x.isVerticalEnd_curve h1
    (fun u hu => x.param_mem _ hu (by rw [rib_legMap]; exact hb))
  rw [rib_legMap, legMap_snd]
  exact h

/-! ### The legs, the colours and the squares of the coupons -/

/-- The bases attached to the coupons: for a coupon of the diagram those of the diagram, and for
the new coupon the end of the piece before the arc and the start of the piece after it, at the
bases at which the arc enters and leaves the square. -/
def legs : Coupon D → Bool → List (Piece D × Bool)
  | some c, top => (D.graph.legs c top).map x.legMap
  | none, top => if top = x.up then [(Sum.inr (), false)] else [(Sum.inl x.r, true)]

/-- The object carried by both bases of the new coupon: the colour of the ribbon of the cut if
the ribbon is directed upwards through the square, and its dual otherwise. -/
def obj : C :=
  if (D.graph.dir x.r == x.up) then D.colouring.ribbon x.r else (D.colouring.ribbon x.r)ᘁ

/-- The colours of the coupons: the new coupon is coloured by an identity. -/
def arrow : Coupon D → Arrow C
  | some c => Arrow.mk (D.colouring.coupon c)
  | none => Arrow.mk (𝟙 x.obj)

/-- The squares of the coupons. -/
def plaque : Coupon D → ℝ × ℝ → ℝ × ℝ × ℝ
  | some c => D.plaque c
  | none => x.square

theorem legs_some (c : Fin D.graph.coupons) (top : Bool) :
    x.legs (some c) top = (D.graph.legs c top).map x.legMap := rfl

theorem legs_none (top : Bool) :
    x.legs none top = if top = x.up then [(x.aft, false)] else [(x.fore, true)] := rfl

theorem mem_legs_none {z : Piece D × Bool} {top : Bool} :
    z ∈ x.legs none top ↔ (top = x.up ∧ z = (x.aft, false)) ∨ (top ≠ x.up ∧ z = (x.fore, true)) := by
  rw [legs_none]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem legs_nodup (c : Coupon D) (top : Bool) : (x.legs c top).Nodup := by
  rcases c with _ | c
  · rw [legs_none]
    split_ifs <;> simp
  · exact (D.graph.legs_nodup c top).map x.legMap_injective

theorem legs_disjoint (c : Coupon D) (top : Bool) (c' : Coupon D) (top' : Bool)
    (hne : (c, top) ≠ (c', top')) : (x.legs c top).Disjoint (x.legs c' top') := by
  intro z hz hz'
  rcases c with _ | c <;> rcases c' with _ | c'
  · rw [mem_legs_none] at hz hz'
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact hne (by rw [h1, h1'])
    · rw [h2] at h2'
      simp at h2'
    · rw [h2] at h2'
      simp at h2'
    · apply hne
      have : top = top' := by
        cases top <;> cases top' <;> cases hu : x.up <;> simp_all
      rw [this]
  · rw [legs_some] at hz'
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz'
    rw [mem_legs_none] at hz
    rcases hz with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact x.legMap_ne_aft_false b h2
    · exact x.legMap_ne_fore_true b h2
  · rw [legs_some] at hz
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    rw [mem_legs_none] at hz'
    rcases hz' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact x.legMap_ne_aft_false b h2
    · exact x.legMap_ne_fore_true b h2
  · rw [legs_some] at hz hz'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b', hb', hbb⟩ := List.mem_map.1 hz'
    have := x.legMap_injective hbb
    subst this
    refine D.graph.legs_disjoint c top c' top' ?_ hb hb'
    intro h
    apply hne
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]

theorem legs_unmatched (c : Coupon D) (top : Bool) (z : Piece D × Bool)
    (hz : z ∈ x.legs c top) : x.mate z = z := by
  rcases c with _ | c
  · rw [mem_legs_none] at hz
    rcases hz with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact x.mate_aft_false
    · exact x.mate_fore_true
  · rw [legs_some] at hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    exact x.mate_legMap (D.annular_eq_false_of_mem_legs hb)

theorem pieceColour_legMap (below : Bool) (b : Fin D.graph.ribbons × Bool) :
    pieceColour x.dir x.col below (x.legMap b) =
      D.graph.legColour D.colouring.ribbon below b := by
  unfold pieceColour RibbonGraphB.legColour RibbonGraphB.upward dir col
  rw [legMap_snd, rib_legMap]

theorem arrow_left (c : Coupon D) :
    (x.arrow c).left = tensorList ((x.legs c false).map (pieceColour x.dir x.col true)) := by
  rcases c with _ | c
  · rw [legs_none]
    cases hu : x.up <;> cases hd : D.graph.dir x.r <;>
      simp [arrow, obj, hu, hd, tensorList, pieceColour, dir, col] <;> rfl
  · rw [legs_some, List.map_map]
    show D.graph.baseColour D.colouring.ribbon c false = _
    unfold RibbonGraphB.baseColour
    congr 1
    apply List.map_congr_left
    intro b _
    exact (x.pieceColour_legMap _ b).symm

theorem arrow_right (c : Coupon D) :
    (x.arrow c).right = tensorList ((x.legs c true).map (pieceColour x.dir x.col false)) := by
  rcases c with _ | c
  · rw [legs_none]
    cases hu : x.up <;> cases hd : D.graph.dir x.r <;>
      simp [arrow, obj, hu, hd, tensorList, pieceColour, dir, col] <;> rfl
  · rw [legs_some, List.map_map]
    show D.graph.baseColour D.colouring.ribbon c true = _
    unfold RibbonGraphB.baseColour
    congr 1
    apply List.map_congr_left
    intro b _
    exact (x.pieceColour_legMap _ b).symm

/-! ### The squares -/

theorem plaque_upward (c : Coupon D) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (x.plaque c) q (0, 1)).2.2 := by
  rcases c with _ | c
  · exact x.square_upward q hq
  · exact D.plaque_upward c q hq

theorem plaque_immersion (c : Coupon D) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (x.plaque c) q) := by
  rcases c with _ | c
  · exact x.square_immersion q hq
  · exact D.plaque_immersion c q hq

theorem plaque_contDiff (c : Coupon D) : ContDiff ℝ ∞ (x.plaque c) := by
  rcases c with _ | c
  · exact x.square_contDiff
  · exact D.plaque_contDiff c

theorem plaque_injective (c c' : Coupon D) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : x.plaque c q = x.plaque c' q') : c = c' ∧ q = q' := by
  rcases c with _ | c <;> rcases c' with _ | c'
  · exact ⟨rfl, x.square_injOn hq hq' h⟩
  · exact absurd h (x.square_ne_plaque q hq c' q' hq')
  · exact absurd h.symm (x.square_ne_plaque q' hq' c q hq)
  · obtain ⟨h1, h2⟩ := D.plaque_injective c c' q q' hq hq' h
    exact ⟨by rw [h1], h2⟩

theorem plaque_mem_openCube (c : Coupon D) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    x.plaque c q ∈ openCube := by
  rcases c with _ | c
  · exact x.square_mem_openCube q hq
  · exact D.plaque_mem_openCube c q hq

/-! ### Pieces and squares -/

/-- A piece meets a coupon only where it is attached to it. -/
theorem curve_plaque (p : Piece D) (c : Coupon D) (s : ℝ) (q : ℝ × ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : x.curve p s = x.plaque c q) :
    ∃ e top, (p, e) ∈ x.legs c top ∧ s = level e ∧ q.2 = level top := by
  rcases c with _ | c
  · rcases x.curve_eq_square hs hq h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨true, !x.up, ?_, by simp [level], rfl⟩
      rw [mem_legs_none]
      exact Or.inr ⟨by cases x.up <;> simp, rfl⟩
    · refine ⟨false, x.up, ?_, by simp [level], rfl⟩
      rw [mem_legs_none]
      exact Or.inl ⟨rfl, rfl⟩
  · have ha : D.graph.annular (x.rib p) = false := by
      by_contra hc
      have hc' : D.graph.annular (x.rib p) = true := by simpa using hc
      exact D.strand_ne_plaque_of_annular hc' _ c hq h
    obtain ⟨e, top, hmem, hlev, hq2⟩ :=
      D.strand_plaque (x.rib p) c (x.param p s) q (x.param_mem p hs ha) hq h
    refine ⟨e, top, ?_, ?_, hq2⟩
    · rw [legs_some]
      refine List.mem_map.2 ⟨(x.rib p, e), hmem, ?_⟩
      rcases p with r' | u
      · by_cases hr : r' = x.r
        · subst hr
          have h1 := x.param_fore_mem hs
          rw [x.base_of_not_annular ha] at h1
          cases e
          · exact x.legMap_false
          · exfalso
            have : x.param x.fore s = 1 := by simpa [level] using hlev
            linarith [h1.2, x.lo_lt_hi, x.hi_lt_one]
        · exact x.legMap_of_ne (b := (r', e)) hr
      · have h1 := x.param_aft_mem (u := s) hs
        cases e
        · exfalso
          have : x.param x.aft s = 0 := by simpa [level] using hlev
          linarith [h1.1, x.lo_lt_hi, x.lo_pos]
        · exact x.legMap_true
    · rcases p with r' | u
      · by_cases hr : r' = x.r
        · subst hr
          have h1 := x.param_fore_mem hs
          rw [x.base_of_not_annular ha] at h1
          cases e
          · have h2 : x.param x.fore s = x.base := by
              rw [x.base_of_not_annular ha]
              simpa [level] using hlev
            rw [x.eq_zero_of_param_fore h2]
            simp [level]
          · exfalso
            have : x.param x.fore s = 1 := by simpa [level] using hlev
            linarith [h1.2, x.lo_lt_hi, x.hi_lt_one]
        · rwa [x.param_inl_of_ne hr] at hlev
      · have h1 := x.param_aft_mem (u := s) hs
        cases e
        · exfalso
          have : x.param x.aft s = 0 := by simpa [level] using hlev
          linarith [h1.1, x.lo_lt_hi, x.lo_pos]
        · have h2 : x.param x.aft s = x.apex := by
            rw [x.apex_of_not_annular ha]
            simpa [level] using hlev
          rw [x.eq_one_of_param_aft h2]
          simp [level]

/-! ### The attachment of the two ends of the arc to the square -/

/-- The start of the piece after the arc is attached to the base of the square through which
the arc leaves. -/
theorem isLegAt_aft : IsLegAt (x.curve x.aft) (x.frame x.aft) x.square false x.up x.xout := by
  have hp : x.param x.aft (level false) = x.hi := by simp [param_aft, level]
  obtain ⟨a, b, hb, hab⟩ := x.tangent_hi
  have hsa : 0 < x.apex - x.hi := sub_pos.2 x.hi_lt_apex
  refine ⟨by rw [curve, hp, x.square_exit]; rfl, ⟨(x.apex - x.hi) * a, (x.apex - x.hi) * b,
    mul_pos hsa hb, ?_⟩, by rw [frame, hp]; exact x.front_hi⟩
  rw [x.deriv_curve, hp, speed_inr]
  show -outward false • (x.apex - x.hi) • deriv (D.strand x.r) x.hi = _
  rw [hab]
  simp only [outward, Bool.false_eq_true, if_false]
  module

/-- The end of the piece before the arc is attached to the base of the square through which
the arc enters. -/
theorem isLegAt_fore :
    IsLegAt (x.curve x.fore) (x.frame x.fore) x.square true (!x.up) x.xin := by
  have hp : x.param x.fore (level true) = x.lo := by simp [param_fore, level]
  obtain ⟨a, b, hb, hab⟩ := x.tangent_lo
  have hsa : 0 < x.lo - x.base := sub_pos.2 x.base_lt_lo
  refine ⟨by rw [curve, hp, x.square_entry]; rfl, ⟨-((x.lo - x.base) * a), (x.lo - x.base) * b,
    mul_pos hsa hb, ?_⟩, by rw [frame, hp]; exact x.front_lo⟩
  rw [x.deriv_curve, hp, speed_inl, if_pos rfl]
  show -outward true • (x.lo - x.base) • deriv (D.strand x.r) x.lo = _
  rw [hab]
  have h4 : outward (!x.up) = -outward x.up := by cases x.up <;> simp [outward]
  rw [h4]
  simp only [outward, if_true]
  module

/-! ### The conditions of an assembly -/

theorem legs_attached (c : Coupon D) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x₀ ∈ xs, x₀ ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun z x₀ => IsLegAt (x.curve z.1) (x.frame z.1) (x.plaque c) z.2 top x₀)
        (x.legs c top) xs := by
  rcases c with _ | c
  · rw [legs_none]
    by_cases ht : top = x.up
    · subst ht
      rw [if_pos rfl]
      exact ⟨[x.xout], by simp [List.sortedLT_iff_pairwise],
        by simpa using x.xout_mem, List.Forall₂.cons x.isLegAt_aft List.Forall₂.nil⟩
    · rw [if_neg ht]
      have ht' : top = !x.up := by cases top <;> cases hu : x.up <;> simp_all
      subst ht'
      exact ⟨[x.xin], by simp [List.sortedLT_iff_pairwise],
        by simpa using x.xin_mem, List.Forall₂.cons x.isLegAt_fore List.Forall₂.nil⟩
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [legs_some, List.forall₂_map_left_iff]
    have key : ∀ (l : List (Fin D.graph.ribbons × Bool)) (ys : List ℝ),
        (∀ b ∈ l, D.graph.annular b.1 = false) →
        List.Forall₂ (fun b x₀ => IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x₀)
          l ys →
        List.Forall₂ (fun b x₀ => IsLegAt (x.curve (x.legMap b).1) (x.frame (x.legMap b).1)
          (D.plaque c) (x.legMap b).2 top x₀) l ys := by
      intro l ys hl hF
      induction hF with
      | nil => exact List.Forall₂.nil
      | cons hab _ ih =>
        exact List.Forall₂.cons (x.isLegAt_legMap (hl _ List.mem_cons_self) hab)
          (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
    exact key _ _ (fun b hb => D.annular_eq_false_of_mem_legs hb) h3

/-- A base of a ribbon of the diagram that is free is a base of a piece joined to nothing and
attached to no coupon. -/
theorem legMap_notMem_legs {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b)
    (c : Coupon D) (top : Bool) : x.legMap b ∉ x.legs c top := by
  intro hmem
  rcases c with _ | c
  · rw [mem_legs_none] at hmem
    rcases hmem with ⟨-, h⟩ | ⟨-, h⟩
    · exact x.legMap_ne_aft_false b h
    · exact x.legMap_ne_fore_true b h
  · rw [legs_some] at hmem
    obtain ⟨b', hb', hbb⟩ := List.mem_map.1 hmem
    rw [x.legMap_injective hbb] at hb'
    exact hb.2 c top hb'

/-- A base of a piece that is joined to nothing and attached to no coupon is a free base of a
ribbon of the diagram. -/
theorem exists_isFree_of_outer {z : Piece D × Bool} (hz : x.mate z = z)
    (hlegs : ∀ c top, z ∉ x.legs c top) : ∃ b, D.graph.IsFree b ∧ x.legMap b = z := by
  have hfree : ∀ b, x.legMap b = z → D.graph.annular b.1 = false → D.graph.IsFree b := by
    intro b hb ha
    refine ⟨ha, fun c top hmem => hlegs (some c) top ?_⟩
    rw [legs_some, ← hb]
    exact List.mem_map_of_mem hmem
  obtain ⟨r' | u, e⟩ := z
  · by_cases hr : r' = x.r
    · subst hr
      cases e
      · rw [mate_fore_false] at hz
        have ha : D.graph.annular x.r = false := by
          by_contra hc
          rw [if_pos (by simpa using hc)] at hz
          simp at hz
        exact ⟨(x.r, false), hfree _ x.legMap_false ha, x.legMap_false⟩
      · exact absurd (x.mem_legs_none.2 (Or.inr ⟨by cases x.up <;> simp, rfl⟩))
          (hlegs none (!x.up))
    · rw [x.mate_inl_of_ne hr] at hz
      have ha : D.graph.annular r' = false := by
        by_contra hc
        rw [if_pos (by simpa using hc)] at hz
        simp at hz
      exact ⟨(r', e), hfree _ (x.legMap_of_ne (b := (r', e)) hr) ha,
        x.legMap_of_ne (b := (r', e)) hr⟩
  · cases e
    · exact absurd (x.mem_legs_none.2 (Or.inl ⟨rfl, rfl⟩)) (hlegs none x.up)
    · have hz' : x.mate (x.aft, true) = (x.aft, true) := hz
      rw [mate_aft_true] at hz'
      have ha : D.graph.annular x.r = false := by
        by_contra hc
        rw [if_pos (by simpa using hc)] at hz'
        simp at hz'
      exact ⟨(x.r, true), hfree _ x.legMap_true ha, x.legMap_true⟩

theorem curve_mem_openCube (p : Piece D) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, x.mate (p, e) = (p, e) → (∀ c top, (p, e) ∉ x.legs c top) → s ≠ level e) :
    x.curve p s ∈ openCube := by
  cases ha : D.graph.annular (x.rib p)
  · refine D.strand_mem_openCube (x.rib p) (x.param p s) (x.param_mem p hs ha) fun e he hlev => ?_
    -- the parameter is a free base of the ribbon, so it is a base of the piece
    have h1 := x.param_legMap_level (b := (x.rib p, e)) ha
    have h2 : (x.legMap (x.rib p, e)).1 = p := by
      rcases p with r' | u
      · by_cases hr : r' = x.r
        · subst hr
          have h3 := x.param_fore_mem hs
          rw [x.base_of_not_annular ha] at h3
          cases e
          · exact congrArg Prod.fst x.legMap_false
          · exfalso
            have : x.param x.fore s = 1 := by simpa [level] using hlev
            linarith [h3.2, x.lo_lt_hi, x.hi_lt_one]
        · exact congrArg Prod.fst (x.legMap_of_ne (b := (r', e)) hr)
      · have h3 := x.param_aft_mem (u := s) hs
        cases e
        · exfalso
          have : x.param x.aft s = 0 := by simpa [level] using hlev
          linarith [h3.1, x.lo_lt_hi, x.lo_pos]
        · exact congrArg Prod.fst x.legMap_true
    have h4 : x.legMap (x.rib p, e) = (p, e) := Prod.ext h2 (x.legMap_snd _)
    rw [h2] at h1
    have h5 : s = level e := x.param_injective p (hlev.trans h1.symm)
    refine h e ?_ (fun c top => ?_) h5
    · rw [← h4]
      exact x.mate_legMap ha
    · rw [← h4]
      exact x.legMap_notMem_legs he c top
  · exact D.strand_mem_openCube_of_annular ha _

theorem outer_end (z : Piece D × Bool) (hz : x.mate z = z)
    (hlegs : ∀ c top, z ∉ x.legs c top) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, x.col z.1 = a.2.2.1 ∧
      a.2.2.2 = ((z.2 == x.dir z.1) == top) ∧
        IsVerticalEnd (x.curve z.1) (x.frame z.1) z.2 top a.1 a.2.1 := by
  obtain ⟨b, hb, rfl⟩ := x.exists_isFree_of_outer hz hlegs
  obtain ⟨top, a, ha, hcol, hdir, hv⟩ := D.free_end b hb
  refine ⟨top, a, ha, ?_, ?_, x.isVerticalEnd_legMap hb.1 hv⟩
  · rw [col, rib_legMap]
    exact hcol
  · rw [dir, rib_legMap, legMap_snd]
    exact hdir

theorem boundary_covered (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha : a ∈ (if top then B else A).pts) :
    ∃ z, x.mate z = z ∧ (∀ c top, z ∉ x.legs c top) ∧
      x.curve z.1 (level z.2) = (a.1.1, a.1.2, level top) := by
  obtain ⟨b, hb, hpt⟩ := D.boundary_covered top a ha
  exact ⟨x.legMap b, x.mate_legMap hb.1, fun c top => x.legMap_notMem_legs hb c top,
    by rw [x.curve_legMap_level hb.1, hpt]⟩

/-! ### The diagram -/

/-- The pieces of ribbons and the coupons left by a cut, as an assembly. -/
def assembly : Assembly A B (Piece D) (Coupon D) where
  M := x.matching
  dir := x.dir
  col := x.col
  legs := x.legs
  arrow := x.arrow
  curve := x.curve
  frame := x.frame
  plaque := x.plaque
  legs_nodup := x.legs_nodup
  legs_disjoint := x.legs_disjoint
  legs_unmatched := x.legs_unmatched
  mate_col := x.mate_col
  mate_dir := x.mate_dir
  arrow_left := x.arrow_left
  arrow_right := x.arrow_right
  curve_contDiff := x.curve_contDiff
  frame_contDiff := x.frame_contDiff
  plaque_contDiff := x.plaque_contDiff
  fits_curve := x.fits_curve
  fits_frame := x.fits_frame
  independent := fun p _ hs => x.independent p hs
  curve_injective := fun p p' _ _ hs hs' h => x.curve_injective p p' hs hs' h
  plaque_upward := x.plaque_upward
  plaque_immersion := x.plaque_immersion
  plaque_injective := x.plaque_injective
  plaque_mem_openCube := x.plaque_mem_openCube
  curve_plaque := x.curve_plaque
  legs_attached := x.legs_attached
  curve_mem_openCube := x.curve_mem_openCube
  outer_end := x.outer_end
  boundary_covered := x.boundary_covered

/-- The diagram with a coupon inserted at a cut: the arc of the ribbon inside the square of the
cut is removed, and the two ends are attached to the two bases of the square, which is coloured
by an identity. -/
def diagram : Diagram A B :=
  x.assembly.diagram

/-! ### The figure -/

/-- The coupons of the diagram with a coupon inserted at a cut: those of the diagram, and the
square of the cut coloured by an identity. -/
theorem figure_diagram_snd : x.diagram.figure.2 =
    insert (unitSquare.domRestrict x.square, Arrow.mk (𝟙 x.obj)) D.figure.2 := by
  rw [diagram, Assembly.figure_diagram]
  ext w
  simp only [mem_range, mem_insert_iff]
  constructor
  · rintro ⟨_ | c, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, rfl⟩
  · rintro (rfl | ⟨c, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some c, rfl⟩

/-- Shifting the parameter of an annulus by an integer changes nothing. -/
theorem _root_.RibbonGraphB.Diagram.strand_add_intCast' (D : Diagram A B)
    {r' : Fin D.graph.ribbons} {n : ℤ} (hn : D.graph.annular r' = false → n = 0) (s : ℝ) :
    D.strand r' (s + n) = D.strand r' s ∧ deriv (D.strand r') (s + n) = deriv (D.strand r') s ∧
      D.framing r' (s + n) = D.framing r' s := by
  cases ha : D.graph.annular r'
  · rw [hn ha]
    simp
  · exact ⟨D.strand_add_intCast ha s n, D.deriv_strand_add_intCast ha s n,
      D.framing_add_intCast ha s n⟩

/-- Every point of a ribbon outside the interior of the arc lies on a piece. -/
theorem exists_param_eq (r' : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ¬(r' = x.r ∧ s ∈ Ioo x.lo x.hi)) :
    ∃ p, ∃ u ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, x.rib p = r' ∧ x.param p u = s + n ∧
      (D.graph.annular r' = false → n = 0) := by
  by_cases hr : r' = x.r
  · subst hr
    have hbl := x.base_lt_lo
    have hha := x.hi_lt_apex
    -- a parameter between the start of the piece before the arc and the arc
    have fore : ∀ t : ℝ, x.base ≤ t → t ≤ x.lo →
        ∃ u ∈ Icc (0 : ℝ) 1, x.param x.fore u = t := by
      intro t h1 h2
      refine ⟨(t - x.base) / (x.lo - x.base), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      rw [param_fore, div_mul_cancel₀ _ (by linarith : x.lo - x.base ≠ 0)]
      ring
    have aft : ∀ t : ℝ, x.hi ≤ t → t ≤ x.apex →
        ∃ u ∈ Icc (0 : ℝ) 1, x.param x.aft u = t := by
      intro t h1 h2
      refine ⟨(t - x.hi) / (x.apex - x.hi), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      rw [param_aft, div_mul_cancel₀ _ (by linarith : x.apex - x.hi ≠ 0)]
      ring
    have hs' : s ≤ x.lo ∨ x.hi ≤ s := by
      by_contra hc
      push Not at hc
      exact h ⟨rfl, hc.1, hc.2⟩
    cases ha : D.graph.annular x.r
    · have hb := x.base_of_not_annular ha
      have hap := x.apex_of_not_annular ha
      rcases hs' with h1 | h1
      · obtain ⟨u, hu, hpu⟩ := fore s (by rw [hb]; exact hs.1) h1
        exact ⟨x.fore, u, hu, 0, rfl, by simpa using hpu, fun _ => rfl⟩
      · obtain ⟨u, hu, hpu⟩ := aft s h1 (by rw [hap]; exact hs.2)
        exact ⟨x.aft, u, hu, 0, rfl, by simpa using hpu, fun _ => rfl⟩
    · have hab := x.apex_eq_base_add_one ha
      have hb := x.base_of_annular ha
      rcases hs' with h1 | h1
      · by_cases h2 : x.base ≤ s
        · obtain ⟨u, hu, hpu⟩ := fore s h2 h1
          exact ⟨x.fore, u, hu, 0, rfl, by simpa using hpu, fun _ => rfl⟩
        · push Not at h2
          obtain ⟨u, hu, hpu⟩ := aft (s + 1) (by linarith [hs.1, x.hi_lt_one]) (by linarith)
          exact ⟨x.aft, u, hu, 1, rfl, by simpa using hpu, fun h' => absurd h' (by simp)⟩
      · by_cases h2 : s ≤ x.apex
        · obtain ⟨u, hu, hpu⟩ := aft s h1 h2
          exact ⟨x.aft, u, hu, 0, rfl, by simpa using hpu, fun _ => rfl⟩
        · push Not at h2
          obtain ⟨u, hu, hpu⟩ := fore (s - 1) (by linarith) (by linarith [hs.2, x.lo_pos])
          exact ⟨x.fore, u, hu, -1, rfl, by rw [hpu]; push_cast; ring, fun h' => absurd h' (by simp)⟩
  · exact ⟨Sum.inl r', s, hs, 0, rfl, by rw [x.param_inl_of_ne hr]; simp, fun _ => rfl⟩

/-- The points of the pieces do not lie in the interior of the arc. -/
theorem curve_notMem_arc (p : Piece D) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    x.curve p u ∉ D.strand x.r '' Ioo x.lo x.hi := by
  rintro ⟨t, ht, hEq⟩
  obtain ⟨q, hq, hsq⟩ := x.arc_subset t ⟨ht.1.le, ht.2.le⟩
  have ht01 : t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1, x.lo_pos], by linarith [ht.2, x.hi_lt_one]⟩
  have hinj : ∀ t' ∈ Icc (0 : ℝ) 1, 0 < t' → t' < 1 → D.strand x.r t = D.strand x.r t' →
      t = t' := by
    intro t' ht' h0 h1 hEq'
    rcases (D.strand_injective x.r x.r t t' ht01 ht' hEq').2 with h2 | ⟨-, h2⟩
    · exact h2
    · exfalso
      rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h3 | h3
      · linarith [ht.2, x.hi_lt_one]
      · linarith [ht.1, x.lo_pos]
  rcases x.curve_eq_square hu hq (hEq.symm.trans hsq.symm) with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · have h4 : D.strand x.r t = D.strand x.r x.lo := by
      rw [← hsq, h3, entry, x.square_entry]
    have := hinj x.lo ⟨x.lo_pos.le, by linarith [x.lo_lt_hi, x.hi_lt_one]⟩ x.lo_pos
      (by linarith [x.lo_lt_hi, x.hi_lt_one]) h4
    linarith [ht.1]
  · have h4 : D.strand x.r t = D.strand x.r x.hi := by
      rw [← hsq, h3, exit, x.square_exit]
    have := hinj x.hi ⟨by linarith [x.lo_lt_hi, x.lo_pos], x.hi_lt_one.le⟩
      (by linarith [x.lo_lt_hi, x.lo_pos]) x.hi_lt_one h4
    linarith [ht.2]

/-- The ribbons of the diagram with a coupon inserted at a cut: the points of the ribbons of
the diagram that do not lie in the interior of the arc, with their tangent directions, framing
directions and colours. -/
theorem figure_diagram_fst : x.diagram.figure.1 =
    {z ∈ D.figure.1 | z.1 ∉ D.strand x.r '' Ioo x.lo x.hi} := by
  rw [diagram, Assembly.figure_diagram]
  ext w
  constructor
  · rintro ⟨p, u, hu, a, ha, b, hb, c, rfl⟩
    refine ⟨?_, x.curve_notMem_arc p hu⟩
    -- the parameter of the ribbon, brought back to `[0, 1]`
    obtain ⟨n, hn, hn0⟩ : ∃ n : ℤ, x.param p u + n ∈ Icc (0 : ℝ) 1 ∧
        (D.graph.annular (x.rib p) = false → n = 0) := by
      cases han : D.graph.annular (x.rib p)
      · exact ⟨0, by simpa using x.param_mem p hu han, fun _ => rfl⟩
      · obtain ⟨n, hn⟩ := exists_fract_eq (x.param p u)
        exact ⟨n, ⟨hn.1, hn.2.le⟩, fun h' => absurd h' (by simp)⟩
    obtain ⟨e1, e2, e3⟩ := D.strand_add_intCast' hn0 (x.param p u)
    refine ⟨x.rib p, x.param p u + n, hn, a * x.speed p, mul_pos ha (x.speed_pos p), b, hb,
      c * x.speed p, ?_⟩
    show (x.curve p u, (a * outward (x.dir p)) • deriv (x.curve p) u,
      b • x.frame p u + c • deriv (x.curve p) u, x.col p) = _
    rw [e1, e2, e3, x.deriv_curve, smul_smul, smul_smul]
    have e4 : a * outward (x.dir p) * x.speed p =
        a * x.speed p * outward (D.graph.dir (x.rib p)) := by
      unfold dir
      ring
    rw [e4]
    rfl
  · rintro ⟨⟨r', s, hs, a, ha, b, hb, c, rfl⟩, hw⟩
    have hnot : ¬(r' = x.r ∧ s ∈ Ioo x.lo x.hi) := by
      rintro ⟨rfl, hs'⟩
      exact hw ⟨s, hs', rfl⟩
    obtain ⟨p, u, hu, n, rfl, hpu, hn0⟩ := x.exists_param_eq r' hs hnot
    obtain ⟨e1, e2, e3⟩ := D.strand_add_intCast' hn0 s
    have hsp := x.speed_pos p
    refine ⟨p, u, hu, a / x.speed p, div_pos ha hsp, b, hb, c / x.speed p, ?_⟩
    show _ = (x.curve p u, (a / x.speed p * outward (x.dir p)) • deriv (x.curve p) u,
      b • x.frame p u + (c / x.speed p) • deriv (x.curve p) u, x.col p)
    rw [x.deriv_curve, curve, frame, hpu, e1, e2, e3, smul_smul, smul_smul]
    have e4 : a / x.speed p * outward (x.dir p) * x.speed p =
        a * outward (D.graph.dir (x.rib p)) := by
      unfold dir
      field_simp
    have e5 : c / x.speed p * x.speed p = c := by field_simp
    rw [e4, e5]
    rfl

end Cut

end Diagram

end RibbonGraphB

end
