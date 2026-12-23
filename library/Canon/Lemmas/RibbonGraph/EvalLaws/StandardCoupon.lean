/-
The standard coupon over a centred object: a ribbon diagram without bottom points, made of one
coupon in the centre plane and a vertical ribbon from its top base to every point of the top.
-/
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.RibbonGraph.Eval.Objects
import Canon.Lemmas.RibbonGraph.Centred
import Mathlib.Data.List.Forall2

/-!
# The standard coupon

Let `B` be a centred object of the category of ribbon diagrams over the square and `f` a
morphism from the evaluation of the empty object to the evaluation of `B`. The standard coupon
of `f` is the diagram from the empty object to `B` with one coupon, coloured by `f`, and one
vertical ribbon for every point of `B`, from the top base of the coupon up to the point.
Everything lies in the centre plane `x = 1 / 2`, the ribbons are framed by the first coordinate
direction, and all maps are affine.

## Main definitions and results

* `RibbonGraphB.Boundary.margin`: a positive number below all second coordinates of the points
  of an object and below their distances to `1`.
* `RibbonGraphB.crownGraph`: the ribbon graph of one coupon with ribbons on its top base only.
* `RibbonGraphB.Diagram.standardCoupon`: the standard coupon of a morphism.
* `RibbonGraphB.Diagram.standardCoupon_coupon`: the colour of its coupon is the morphism, as an
  arrow.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u}

namespace Boundary

/-- The second coordinates of the points of an object stay away from `0` and `1`. -/
theorem exists_lt_snd_lt (B : Boundary V) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ a ∈ B.pts, ε < a.1.2 ∧ a.1.2 < 1 - ε := by
  suffices h : ∀ (S : Set ((ℝ × ℝ) × (ℝ × ℝ) × V × Bool)) (_ : S.Finite),
      (∀ a ∈ S, a.1 ∈ openSquare) →
        ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ a ∈ S, ε < a.1.2 ∧ a.1.2 < 1 - ε from
    h B.pts B.finite B.mem_openSquare
  intro S hS
  refine Set.Finite.induction_on (motive := fun S _ => (∀ a ∈ S, a.1 ∈ openSquare) →
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ a ∈ S, ε < a.1.2 ∧ a.1.2 < 1 - ε) S hS ?_ ?_
  · intro _
    exact ⟨1 / 4, by norm_num, by norm_num, fun a ha => absurd ha (Set.notMem_empty a)⟩
  · intro a S _ _ ih hmem
    obtain ⟨ε₀, h0, h1, h2⟩ := ih fun b hb => hmem b (Set.mem_insert_of_mem a hb)
    have ha := hmem a (Set.mem_insert a S)
    simp only [openSquare, mem_prod, mem_Ioo] at ha
    obtain ⟨-, ha1, ha2⟩ := ha
    refine ⟨min ε₀ (min a.1.2 (1 - a.1.2)) / 2, ?_, ?_, ?_⟩
    · have : 0 < min ε₀ (min a.1.2 (1 - a.1.2)) := lt_min h0 (lt_min ha1 (by linarith))
      linarith
    · have : min ε₀ (min a.1.2 (1 - a.1.2)) ≤ ε₀ := min_le_left _ _
      linarith
    · have hpos : 0 < min ε₀ (min a.1.2 (1 - a.1.2)) := lt_min h0 (lt_min ha1 (by linarith))
      have hle0 : min ε₀ (min a.1.2 (1 - a.1.2)) ≤ ε₀ := min_le_left _ _
      have hle1 : min ε₀ (min a.1.2 (1 - a.1.2)) ≤ a.1.2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hle2 : min ε₀ (min a.1.2 (1 - a.1.2)) ≤ 1 - a.1.2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      intro b hb
      rcases Set.mem_insert_iff.1 hb with rfl | hb
      · exact ⟨by linarith, by linarith⟩
      · obtain ⟨h3, h4⟩ := h2 b hb
        exact ⟨by linarith, by linarith⟩

/-- The margin of an object: a positive number below `1 / 2`, below the second coordinates of
all points of the object, and below their distances to `1`. -/
def margin (B : Boundary V) : ℝ :=
  Classical.choose B.exists_lt_snd_lt

/-- The margin is positive. -/
theorem margin_pos (B : Boundary V) : 0 < B.margin :=
  (Classical.choose_spec B.exists_lt_snd_lt).1

/-- The margin is below `1 / 2`. -/
theorem margin_lt_half (B : Boundary V) : B.margin < 1 / 2 :=
  (Classical.choose_spec B.exists_lt_snd_lt).2.1

/-- The margin is below the second coordinate of every point. -/
theorem margin_lt (B : Boundary V) {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} (ha : a ∈ B.pts) :
    B.margin < a.1.2 :=
  ((Classical.choose_spec B.exists_lt_snd_lt).2.2 a ha).1

/-- The second coordinate of every point is below one minus the margin. -/
theorem lt_one_sub_margin (B : Boundary V) {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}
    (ha : a ∈ B.pts) : a.1.2 < 1 - B.margin :=
  ((Classical.choose_spec B.exists_lt_snd_lt).2.2 a ha).2

end Boundary

/-! ### The graph -/

/-- The ribbon graph of one coupon with no ribbon attached to its bottom base and `m` ribbons
attached by their bottom bases to its top base, in order; the ribbon `j` has the direction `+`
when `η j = true`. -/
def crownGraph {m : ℕ} (η : Fin m → Bool) : RibbonGraphB where
  ribbons := m
  coupons := 1
  dir := η
  annular _ := false
  legs _ top := if top then (List.finRange m).map fun j => (j, false) else []
  legs_nodup _ top := by
    cases top
    · exact List.nodup_nil
    · exact (List.nodup_finRange m).map fun i j h => congrArg Prod.fst h
  legs_disjoint c top c' top' h := by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp_all
  annular_not_leg r e _ top h := by simp at h

/-- The free bases of the crown are the top bases of its ribbons. -/
theorem crownGraph_isFree_iff {m : ℕ} (η : Fin m → Bool) (b : Fin m × Bool) :
    (crownGraph η).IsFree b ↔ b.2 = true := by
  obtain ⟨j, e⟩ := b
  constructor
  · intro h
    by_contra he
    have he' : e = false := by simpa using he
    subst he'
    exact h.2 (0 : Fin 1) true (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
  · rintro rfl
    refine ⟨rfl, fun c top => ?_⟩
    cases top
    · exact List.not_mem_nil
    · intro h
      obtain ⟨i, -, hi⟩ := List.mem_map.1 h
      exact Bool.false_ne_true (congrArg Prod.snd hi)

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Boundary

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The points of the list of an object are points of the object. -/
theorem get_pointList_mem (B : Boundary V) (j : Fin B.pointList.length) :
    B.pointList.get j ∈ B.pts :=
  B.mem_pointList.1 (List.get_mem _ _)

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The points of a centred object are listed with increasing second coordinates. -/
theorem IsCentred.get_pointList_lt {B : Boundary V} (hB : B.IsCentred)
    {i j : Fin B.pointList.length} (h : i < j) :
    (B.pointList.get i).1.2 < (B.pointList.get j).1.2 := by
  have hb := List.pairwise_iff_get.1 B.pairwise_pointList i j h
  rcases hb with hb | ⟨-, hb⟩
  · exact hb
  · rw [(hB _ (B.get_pointList_mem i)).1, (hB _ (B.get_pointList_mem j)).1] at hb
    exact absurd hb (lt_irrefl _)

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Different points of the list of a centred object have different second coordinates. -/
theorem IsCentred.get_pointList_injective {B : Boundary V} (hB : B.IsCentred)
    {i j : Fin B.pointList.length}
    (h : (B.pointList.get i).1.2 = (B.pointList.get j).1.2) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (hB.get_pointList_lt hij).ne
  · exact hij
  · exact absurd h (hB.get_pointList_lt hij).ne'

/-- The objects that the ribbons attached to the top base of the coupon of the crown over an
object contribute, for the colours of the points, are the objects of the points. -/
theorem crownGraph_map_legColour_true (B : Boundary V) (c : Fin 1) :
    ((crownGraph fun j => (B.pointList.get j).2.2.2).legs c true).map
        ((crownGraph fun j => (B.pointList.get j).2.2.2).legColour
          (fun j => (B.pointList.get j).2.2.1) false) =
      B.pointList.map ptObj := by
  show ((List.finRange B.pointList.length).map fun j => (j, false)).map _ = B.pointList.map ptObj
  have h2 : B.pointList.map ptObj =
      (List.finRange B.pointList.length).map (ptObj ∘ B.pointList.get) := by
    have := congrArg (List.map ptObj) (List.map_get_finRange B.pointList)
    rw [List.map_map] at this
    exact this.symm
  have h3 : ((List.finRange B.pointList.length).map
      fun j : Fin B.pointList.length => (j, false)).map
        (legColour (crownGraph fun j => (B.pointList.get j).2.2.2)
          (fun j => (B.pointList.get j).2.2.1) false) =
      (List.finRange B.pointList.length).map (ptObj ∘ B.pointList.get) := by
    refine List.map_map.trans (List.map_congr_left fun j _ => ?_)
    simp only [Function.comp, legColour, upward, ptObj, crownGraph]
    rcases Bool.eq_false_or_eq_true (B.pointList.get j).2.2.2 with hd | hd <;> simp
  exact h3.trans h2.symm

/-- The object carried by the top base of the coupon of the crown over an object, coloured by
the colours of the points, is the evaluation of the object. -/
theorem crownGraph_baseColour_true (B : Boundary V) (c : Fin 1) :
    (crownGraph fun j => (B.pointList.get j).2.2.2).baseColour
      (fun j => (B.pointList.get j).2.2.1) c true = B.evalObj :=
  congrArg tensorList (B.crownGraph_map_legColour_true c)

end Boundary

namespace Diagram

open Boundary

/-- **The standard coupon.** For a centred object `B` and a morphism `f` from the evaluation of
the empty object to the evaluation of `B`: the diagram from the empty object to `B` with one
coupon, coloured by `f`, and one ribbon for every point of `B`, the vertical segment from the
top base of the coupon up to the point. The coupon is the rectangle of the centre plane
`x = 1 / 2` between the heights `1 / 3` and `2 / 3` whose second coordinate runs from the margin
of `B` to one minus the margin; the ribbons are framed by the first coordinate direction. -/
def standardCoupon {B : Boundary V} (hB : B.IsCentred)
    (f : (Boundary.empty : Boundary V).evalObj ⟶ B.evalObj) : Diagram Boundary.empty B where
  graph := crownGraph fun j => (B.pointList.get j).2.2.2
  colouring :=
    { ribbon := fun j => (B.pointList.get j).2.2.1
      coupon := fun c => eqToHom (evalObj_empty (C := V)).symm ≫ f ≫
        eqToHom (B.crownGraph_baseColour_true c).symm }
  strand := fun j => vsegment (1 / 2, (B.pointList.get j).1.2) (2 / 3) 1
  framing := fun _ _ => (1, 0, 0)
  plaque := fun _ => flatPlaque (1 / 2, B.margin, 1 / 3) (1 - 2 * B.margin) (1 / 3)
  boundary_covered := by
    intro top a ha
    cases top
    · exact absurd ha (Set.notMem_empty a)
    · have ha' : a ∈ B.pts := ha
      obtain ⟨j, hj⟩ := List.get_of_mem (B.mem_pointList.2 ha')
      refine ⟨(j, true), (crownGraph_isFree_iff _ _).2 rfl, ?_⟩
      show vsegment (1 / 2, (B.pointList.get j).1.2) (2 / 3) 1 (level true) = _
      rw [vsegment_level, hj, ← (hB a ha').1]
      rfl
  plaque_upward := by
    intro _ q _
    rw [fderiv_flatPlaque]
    norm_num
  strand_contDiff := fun _ => contDiff_vsegment _ _ _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := by
    intro j s _
    show LinearIndependent ℝ ![deriv (vsegment (1 / 2, (B.pointList.get j).1.2) (2 / 3) 1) s, _]
    rw [deriv_vsegment]
    exact linearIndependent_vertical (v := (1, 0)) (by simp) (by norm_num)
  plaque_immersion := fun _ q _ =>
    fderiv_flatPlaque_injective _ (by linarith [B.margin_lt_half]) (by norm_num) q
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp [crownGraph])
  strand_injective := by
    intro j j' s s' _ _ h
    have h2 : (B.pointList.get j).1.2 = (B.pointList.get j').1.2 := congrArg (fun z => z.2.1) h
    obtain rfl := hB.get_pointList_injective h2
    exact ⟨rfl, Or.inl (vsegment_injective _ (by norm_num) h)⟩
  plaque_injective := fun c c' q q' _ _ h =>
    ⟨Subsingleton.elim (α := Fin 1) c c',
      flatPlaque_injective _ (by linarith [B.margin_lt_half]) (by norm_num) h⟩
  strand_plaque := by
    intro j c s q hs hq h
    have h3 : 2 / 3 + (1 - 2 / 3) * s = 1 / 3 + 1 / 3 * q.2 := congrArg (fun z => z.2.2) h
    refine ⟨false, true, ?_, ?_, ?_⟩
    · exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩
    · simp only [level, Bool.false_eq_true, if_false]
      linarith [hs.1, hq.2.2]
    · simp only [level, if_true]
      linarith [hs.1, hq.2.2]
  legs_attached := by
    intro c top
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    · have hw : 0 < 1 - 2 * B.margin := by linarith [B.margin_lt_half]
      refine ⟨(List.finRange B.pointList.length).map fun j =>
        ((B.pointList.get j).1.2 - B.margin) / (1 - 2 * B.margin), ?_, ?_, ?_⟩
      · rw [List.sortedLT_iff_pairwise]
        refine List.Pairwise.map _ ?_ (List.pairwise_lt_finRange _)
        intro i j hij
        exact div_lt_div_of_pos_right (by linarith [hB.get_pointList_lt hij]) hw
      · intro x hx
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        have h1 := B.margin_lt (B.get_pointList_mem j)
        have h2 := B.lt_one_sub_margin (B.get_pointList_mem j)
        exact ⟨div_pos (by linarith) hw, (div_lt_one hw).2 (by linarith)⟩
      · have key : List.Forall₂ (fun (b : Fin B.pointList.length × Bool) (x : ℝ) =>
            IsLegAt (vsegment (1 / 2, (B.pointList.get b.1).1.2) (2 / 3) 1)
              (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
              (flatPlaque (1 / 2, B.margin, 1 / 3) (1 - 2 * B.margin) (1 / 3)) b.2 true x)
            ((List.finRange B.pointList.length).map fun j => (j, false))
            ((List.finRange B.pointList.length).map fun j =>
              ((B.pointList.get j).1.2 - B.margin) / (1 - 2 * B.margin)) := by
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          intro j _
          refine isLegAt_vsegment_flatPlaque _ _ _ _ hw (by norm_num) false true _ rfl ?_
            (by simp [level]; norm_num) (by simp [outward]; norm_num)
          show (B.pointList.get j).1.2 = B.margin + (1 - 2 * B.margin) *
            (((B.pointList.get j).1.2 - B.margin) / (1 - 2 * B.margin))
          have hne : 1 - 2 * B.margin ≠ 0 := hw.ne'
          have hmul : (1 - 2 * B.margin) *
              (((B.pointList.get j).1.2 - B.margin) / (1 - 2 * B.margin)) =
                (B.pointList.get j).1.2 - B.margin := by
            field_simp
          rw [hmul]
          ring
        exact key
  strand_mem_openCube := by
    intro j s hs h
    have h1 : s ≠ 1 := h true ((crownGraph_isFree_iff _ _).2 rfl)
    have hlt : s < 1 := lt_of_le_of_ne hs.2 h1
    have hp := B.mem_openSquare _ (B.get_pointList_mem j)
    rw [(show (B.pointList.get j).1 = (1 / 2, (B.pointList.get j).1.2) from
      Prod.ext (hB _ (B.get_pointList_mem j)).1 rfl)] at hp
    refine ⟨hp, ?_, ?_⟩
    · show 0 < 2 / 3 + (1 - 2 / 3) * s
      linarith [hs.1]
    · show 2 / 3 + (1 - 2 / 3) * s < 1
      linarith
  plaque_mem_openCube := by
    intro _ q hq
    have h0 := B.margin_pos
    have h1 := B.margin_lt_half
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      refine ⟨⟨⟨by norm_num, by norm_num⟩, h0, by linarith⟩, by norm_num, by norm_num⟩
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      refine ⟨⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩, by norm_num, by norm_num⟩
  free_end := by
    rintro ⟨j, e⟩ hb
    obtain rfl : e = true := (crownGraph_isFree_iff _ _).1 hb
    have ha := B.get_pointList_mem j
    refine ⟨true, B.pointList.get j, ha, rfl, ?_, ?_, ?_, ?_⟩
    · show (B.pointList.get j).2.2.2 = ((true == (B.pointList.get j).2.2.2) == true)
      cases (B.pointList.get j).2.2.2 <;> rfl
    · show vsegment (1 / 2, (B.pointList.get j).1.2) (2 / 3) 1 (level true) = _
      rw [vsegment_level, (hB _ ha).1]
      rfl
    · show ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = _
      rw [(hB _ ha).2]
    · exact Filter.Eventually.of_forall fun s => ⟨(hB _ ha).1.symm, rfl, rfl⟩

variable {B : Boundary V} (hB : B.IsCentred)
  (f : (Boundary.empty : Boundary V).evalObj ⟶ B.evalObj)

/-- The standard coupon has no annular ribbon. -/
theorem standardCoupon_annular (r : Fin (standardCoupon hB f).graph.ribbons) :
    (standardCoupon hB f).graph.annular r = false :=
  rfl

/-- The ribbons of the standard coupon are attached by their bottom bases to its top base, in
their order. -/
theorem standardCoupon_legs_true (c : Fin (standardCoupon hB f).graph.coupons) :
    (standardCoupon hB f).graph.legs c true =
      (List.finRange B.pointList.length).map fun j => (j, false) :=
  rfl

/-- The ribbons of the standard coupon are the vertical segments under the points of the top,
above the height `2 / 3`. -/
theorem standardCoupon_strand (r : Fin (standardCoupon hB f).graph.ribbons) :
    (standardCoupon hB f).strand r = vsegment (1 / 2, (B.pointList.get r).1.2) (2 / 3) 1 :=
  rfl

/-- The ribbons of the standard coupon are framed by the first coordinate direction. -/
theorem standardCoupon_framing (r : Fin (standardCoupon hB f).graph.ribbons) (s : ℝ) :
    (standardCoupon hB f).framing r s = (1, 0, 0) :=
  rfl

/-- The colour of the coupon of the standard coupon is the morphism, between identifications of
its source and target. -/
theorem standardCoupon_coupon (c : Fin (standardCoupon hB f).graph.coupons) :
    (standardCoupon hB f).colouring.coupon c =
      eqToHom (evalObj_empty (C := V)).symm ≫ f ≫
        eqToHom (B.crownGraph_baseColour_true c).symm :=
  rfl

/-- The colour of the coupon of the standard coupon is the morphism, as an arrow. -/
theorem arrow_standardCoupon_coupon (c : Fin (standardCoupon hB f).graph.coupons) :
    Arrow.mk ((standardCoupon hB f).colouring.coupon c) = Arrow.mk f := by
  have key : ∀ {X Y X' Y' : V} (g : X ⟶ Y) (h : X' = X) (h' : Y = Y'),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    intro X Y X' Y' g h h'
    subst h
    subst h'
    simp
  exact key f _ _

end Diagram

end RibbonGraphB

end
