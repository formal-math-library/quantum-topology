/-
A ribbon diagram that consists of one coupon between two ribbons, and the same diagram with the
coupon coloured by an identity.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.RecolourCut
import Canon.Lemmas.RibbonGraph.EvalLaws.Mark

/-!
# A coupon between two ribbons

The diagrams of this file consist of one coupon `c`, a ribbon `r` that goes up from the bottom of
the cube to the bottom base of `c`, and a ribbon `r'` that goes up from the top base of `c` to
the top of the cube (`RibbonGraphB.Diagram.IsSingleCoupon`). The bottom and the top of such a
diagram consist of one point each, the coupon has one leg on each base, and a cutting lists the
one coupon. Recolouring `r'` and the point of the top by the colour of `r`, and the coupon by
the identity of that colour, gives a diagram on the same embedded graph whose coupon is a mark
(`RibbonGraphB.Diagram.IsSingleCoupon.mark`, `RibbonGraphB.Diagram.IsSingleCoupon.isMark_mark`).
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- An identity between equal objects, as an arrow, is the identity of any object equal to
them. -/
private theorem arrow_mk_eqToHom_eq_id {X Y Z : C} (e : X = Y) (e' : X = Z) :
    Arrow.mk (eqToHom e) = Arrow.mk (𝟙 Z) := by
  subst e e'
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of the bottom `A`, or of the top `B` with new colours, lies at a point of `A` or
of `B`. -/
theorem Boundary.exists_mem_of_mem_recolour_top {A B : Boundary C} (φ : ℝ × ℝ → C) (top : Bool)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ (if top then B.recolour φ else A).pts) :
    ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1 := by
  cases top
  · exact ⟨a, ha, rfl⟩
  · obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact ⟨a₀, ha₀, rfl⟩

namespace Diagram

variable {A B : Boundary C}

/-- `D.IsSingleCoupon c r r'`: the diagram `D` consists of the coupon `c`, of the ribbon `r`,
which goes up from the bottom of the cube to the bottom base of `c`, and of the ribbon `r'`,
which goes up from the top base of `c` to the top of the cube. -/
structure IsSingleCoupon (D : Diagram A B) (c : Fin D.graph.coupons)
    (r r' : Fin D.graph.ribbons) : Prop where
  ribbons : D.graph.ribbons = 2
  coupons : D.graph.coupons = 1
  dir_bot : D.graph.dir r = true
  dir_top : D.graph.dir r' = true
  legs_bot : D.graph.legs c false = [(r, true)]
  legs_top : D.graph.legs c true = [(r', false)]
  strand_bot : (D.strand r 0).2.2 = 0
  strand_top : (D.strand r' 1).2.2 = 1

namespace IsSingleCoupon

variable {D : Diagram A B} {c : Fin D.graph.coupons} {r r' : Fin D.graph.ribbons}
  (h : D.IsSingleCoupon c r r')

include h

/-- The coupon is the only coupon of the diagram. -/
theorem coupon_eq (c' : Fin D.graph.coupons) : c' = c := by
  have : Subsingleton (Fin D.graph.coupons) := by
    rw [h.coupons]
    infer_instance
  exact Subsingleton.elim _ _

/-- The leg of the bottom base of the coupon. -/
def botLeg : D.graph.Leg :=
  ⟨c, false, ⟨0, by rw [h.legs_bot]; exact Nat.zero_lt_one⟩⟩

/-- The leg of the top base of the coupon. -/
def topLeg : D.graph.Leg :=
  ⟨c, true, ⟨0, by rw [h.legs_top]; exact Nat.zero_lt_one⟩⟩

/-- The ribbon `r` is attached to the bottom base of the coupon by its top base. -/
theorem legEnd_botLeg : D.graph.legEnd h.botLeg = (r, true) := by
  have h1 : D.graph.legEnd h.botLeg ∈ D.graph.legs c false := D.graph.legEnd_mem h.botLeg
  rw [h.legs_bot] at h1
  exact List.mem_singleton.1 h1

/-- The ribbon `r'` is attached to the top base of the coupon by its bottom base. -/
theorem legEnd_topLeg : D.graph.legEnd h.topLeg = (r', false) := by
  have h1 : D.graph.legEnd h.topLeg ∈ D.graph.legs c true := D.graph.legEnd_mem h.topLeg
  rw [h.legs_top] at h1
  exact List.mem_singleton.1 h1

/-- The two ribbons are distinct. -/
theorem ne : r ≠ r' := by
  rintro rfl
  have h1 : D.strand (D.graph.legEnd h.topLeg).1 (level (D.graph.legEnd h.topLeg).2) =
      D.plaque c (D.legBase h.topLeg) := D.strand_legEnd h.topLeg
  rw [h.legEnd_topLeg] at h1
  have h2 := D.plaque_mem_openCube c _ (D.legBase_mem_unitSquare h.topLeg)
  have h3 : (D.strand r 0).2.2 ∈ Ioo (0 : ℝ) 1 := by
    have h4 : D.strand r 0 = D.plaque c (D.legBase h.topLeg) := by
      simpa [level] using h1
    rw [h4]
    exact h2.2
  rw [h.strand_bot] at h3
  exact lt_irrefl _ h3.1

/-- Every ribbon of the diagram is one of the two ribbons. -/
theorem ribbon_eq (ρ : Fin D.graph.ribbons) : ρ = r ∨ ρ = r' := by
  have h1 := ρ.2
  have h2 := r.2
  have h3 := r'.2
  have h4 : (r : ℕ) ≠ r' := fun e => h.ne (Fin.ext e)
  simp only [h.ribbons] at h1 h2 h3
  rcases Nat.lt_or_ge (ρ : ℕ) 1 with h5 | h5
  · rcases Nat.lt_or_ge (r : ℕ) 1 with h6 | h6
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))
  · rcases Nat.lt_or_ge (r : ℕ) 1 with h6 | h6
    · exact Or.inr (Fin.ext (by omega))
    · exact Or.inl (Fin.ext (by omega))

/-- Every leg of the diagram is one of the two legs of the coupon. -/
theorem leg_eq (ℓ : D.graph.Leg) : ℓ = h.botLeg ∨ ℓ = h.topLeg := by
  have h1 := D.graph.legEnd_mem ℓ
  rw [h.coupon_eq ℓ.coupon] at h1
  cases ht : ℓ.top
  · rw [ht, h.legs_bot] at h1
    exact Or.inl (D.graph.legEnd_injective ((List.mem_singleton.1 h1).trans h.legEnd_botLeg.symm))
  · rw [ht, h.legs_top] at h1
    exact Or.inr (D.graph.legEnd_injective ((List.mem_singleton.1 h1).trans h.legEnd_topLeg.symm))

/-- The ribbons are not annuli. -/
theorem annular_eq (ρ : Fin D.graph.ribbons) : D.graph.annular ρ = false := by
  rcases h.ribbon_eq ρ with rfl | rfl
  · have := D.graph.annular_legEnd h.botLeg
    rwa [h.legEnd_botLeg] at this
  · have := D.graph.annular_legEnd h.topLeg
    rwa [h.legEnd_topLeg] at this

/-- The bottom base of the ribbon `r` is attached to no coupon. -/
theorem legOf_bot : D.graph.legOf (r, false) = none := by
  rw [D.graph.legOf_eq_none_iff]
  intro c' top hmem
  rw [h.coupon_eq c'] at hmem
  cases top
  · rw [h.legs_bot] at hmem
    simp at hmem
  · rw [h.legs_top] at hmem
    exact h.ne (Prod.mk.inj (List.mem_singleton.1 hmem)).1

/-- The top base of the ribbon `r'` is attached to no coupon. -/
theorem legOf_top : D.graph.legOf (r', true) = none := by
  rw [D.graph.legOf_eq_none_iff]
  intro c' top hmem
  rw [h.coupon_eq c'] at hmem
  cases top
  · rw [h.legs_bot] at hmem
    exact h.ne (Prod.mk.inj (List.mem_singleton.1 hmem)).1.symm
  · rw [h.legs_top] at hmem
    simp at hmem

/-- The free bases of the diagram are the bottom base of `r` and the top base of `r'`. -/
theorem isFree_iff (b : Fin D.graph.ribbons × Bool) :
    D.graph.IsFree b ↔ b = (r, false) ∨ b = (r', true) := by
  rw [D.graph.isFree_iff_legOf (h.annular_eq b.1)]
  constructor
  · intro hb
    obtain ⟨ρ, e⟩ := b
    rcases h.ribbon_eq ρ with rfl | rfl
    · cases e
      · exact Or.inl rfl
      · rw [← h.legEnd_botLeg, D.graph.legOf_legEnd] at hb
        exact absurd hb (Option.some_ne_none _)
    · cases e
      · rw [← h.legEnd_topLeg, D.graph.legOf_legEnd] at hb
        exact absurd hb (Option.some_ne_none _)
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact h.legOf_bot
    · exact h.legOf_top

/-- **The point of the bottom.** The bottom of the diagram consists of one point: the ribbon
`r` starts at it, it has the colour of `r` and the direction `+`. -/
theorem exists_bot : ∃ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, A.pts = {a} ∧
    D.strand r 0 = (a.1.1, a.1.2, 0) ∧ a.2.2.1 = D.colouring.ribbon r ∧ a.2.2.2 = true := by
  obtain ⟨top, a, ha, hcol, hdir, hv, -⟩ := D.free_end (r, false) ((h.isFree_iff _).2 (Or.inl rfl))
  have h0 : D.strand r 0 = (a.1.1, a.1.2, level top) := by simpa [level] using hv
  obtain rfl : top = false := by
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
    simp only [h.strand_bot] at h1
    cases top
    · rfl
    · simp [level] at h1
  refine ⟨a, ?_, by simpa [level] using h0, hcol.symm, ?_⟩
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨ha, fun a' ha' => ?_⟩
    obtain ⟨b, hb, hs⟩ := D.boundary_covered false a' ha'
    rcases (h.isFree_iff b).1 hb with rfl | rfl
    · refine A.position_injective a' ha' a ha ?_
      have h2 : (a'.1.1, a'.1.2, level false) = (a.1.1, a.1.2, level false) := by
        rw [← hs]
        simpa [level] using h0
      exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h2)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h2)
    · have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hs
      simp only [level, if_true, Bool.false_eq_true, if_false] at h1
      rw [h.strand_top] at h1
      exact absurd h1 one_ne_zero
  · rw [hdir]
    simp [RibbonGraphB.upward, h.dir_bot]

/-- **The point of the top.** The top of the diagram consists of one point: the ribbon `r'`
ends at it, it has the colour of `r'` and the direction `+`. -/
theorem exists_top : ∃ b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, B.pts = {b} ∧
    D.strand r' 1 = (b.1.1, b.1.2, 1) ∧ b.2.2.1 = D.colouring.ribbon r' ∧ b.2.2.2 = true := by
  obtain ⟨top, a, ha, hcol, hdir, hv, -⟩ := D.free_end (r', true) ((h.isFree_iff _).2 (Or.inr rfl))
  have h0 : D.strand r' 1 = (a.1.1, a.1.2, level top) := by simpa [level] using hv
  obtain rfl : top = true := by
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
    simp only [h.strand_top] at h1
    cases top
    · simp [level] at h1
    · rfl
  refine ⟨a, ?_, by simpa [level] using h0, hcol.symm, ?_⟩
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨ha, fun a' ha' => ?_⟩
    obtain ⟨b, hb, hs⟩ := D.boundary_covered true a' ha'
    rcases (h.isFree_iff b).1 hb with rfl | rfl
    · have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hs
      simp only [level, if_true, Bool.false_eq_true, if_false] at h1
      rw [h.strand_bot] at h1
      exact absurd h1 zero_ne_one
    · refine B.position_injective a' ha' a ha ?_
      have h2 : (a'.1.1, a'.1.2, level true) = (a.1.1, a.1.2, level true) := by
        rw [← hs]
        simpa [level] using h0
      exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h2)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h2)
  · rw [hdir]
    simp [RibbonGraphB.upward, h.dir_top]

/-- The word of the bottom base of the coupon: the colour of `r`, led down to the bottom. -/
theorem baseWord_bot : D.baseWord c false = [(D.colouring.ribbon r, false)] := by
  rw [baseWord, h.legs_bot]
  simp [RibbonGraphB.upward, h.dir_bot]

/-- The word of the top base of the coupon: the colour of `r'`. -/
theorem baseWord_top : D.baseWord c true = [(D.colouring.ribbon r', true)] := by
  rw [baseWord, h.legs_top]
  simp [RibbonGraphB.upward, h.dir_top]

/-- A cutting of the diagram lists its one coupon. -/
theorem order_eq (X : D.Cutting) : X.order = [c] := by
  obtain ⟨hmem, hpw⟩ := X.isFootOrder
  have hlt : ∀ c₁ c₂ : Fin D.graph.coupons,
      ¬ X.tails.footRight c₁ < X.tails.footLeft c₂ := by
    intro c₁ c₂
    rw [h.coupon_eq c₁, h.coupon_eq c₂, TailSystem.footRight, TailSystem.footLeft]
    have := (X.tails c).halfWidth_pos
    linarith
  match hσ : X.order with
  | [] =>
    have := hmem c
    rw [hσ] at this
    simp at this
  | [c₁] => rw [h.coupon_eq c₁]
  | c₁ :: c₂ :: σ =>
    rw [hσ] at hpw
    exact absurd (List.rel_of_pairwise_cons hpw List.mem_cons_self) (hlt c₁ c₂)

/-- If all ribbons have one colour, the two bases of the coupon carry that colour. -/
theorem baseColour_const (Z : C) (c' : Fin D.graph.coupons) (top : Bool) :
    D.graph.baseColour (fun _ => Z) c' top = Z := by
  rw [h.coupon_eq c', RibbonGraphB.baseColour]
  cases top
  · rw [h.legs_bot]
    simp [tensorList, RibbonGraphB.legColour, RibbonGraphB.upward, h.dir_bot]
  · rw [h.legs_top]
    simp [tensorList, RibbonGraphB.legColour, RibbonGraphB.upward, h.dir_top]

/-- The colouring that makes the coupon a mark: both ribbons get the colour of `r`, and the
coupon is coloured by the identity of that colour. -/
def markColouring : D.graph.Colouring C where
  ribbon _ := D.colouring.ribbon r
  coupon c' := eqToHom ((h.baseColour_const _ c' false).trans (h.baseColour_const _ c' true).symm)

/-- Every point of the bottom or of the top of the diagram, with the colour of `r`, is a point
of the bottom of the diagram, or of its top with the colour of `r`. -/
theorem mark_free (top : Bool) (a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (ha₀ : a₀ ∈ (if top then B else A).pts) (b : Fin D.graph.ribbons × Bool)
    (_hb : D.graph.IsFree b) (_hs : D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top)) :
    (a₀.1, a₀.2.1, h.markColouring.ribbon b.1, a₀.2.2.2) ∈
      (if top then B.recolour fun _ => D.colouring.ribbon r else A).pts := by
  cases top
  · obtain ⟨a, hA, -, hcol, -⟩ := h.exists_bot
    have ha₀' : a₀ ∈ A.pts := ha₀
    rw [hA] at ha₀'
    obtain rfl : a₀ = a := ha₀'
    show (a₀.1, a₀.2.1, D.colouring.ribbon r, a₀.2.2.2) ∈ A.pts
    rw [← hcol]
    exact ha₀
  · exact ⟨a₀, ha₀, rfl⟩

/-- **The diagram with the coupon coloured by an identity**: the same embedded graph, with the
ribbon `r'` and the point of the top recoloured by the colour of `r`, and the coupon coloured
by the identity of that colour. -/
def mark : Diagram A (B.recolour fun _ => D.colouring.ribbon r) :=
  D.recolour h.markColouring (Boundary.exists_mem_of_mem_recolour_top _) h.mark_free

/-- The diagram with the coupon coloured by an identity has the graph of the diagram. -/
@[simp]
theorem mark_graph : h.mark.graph = D.graph := rfl

/-- The diagram with the coupon coloured by an identity has the ribbons of the diagram. -/
@[simp]
theorem mark_strand : h.mark.strand = D.strand := rfl

/-- The diagram with the coupon coloured by an identity has the framings of the diagram. -/
@[simp]
theorem mark_framing : h.mark.framing = D.framing := rfl

/-- The diagram with the coupon coloured by an identity has the squares of the diagram. -/
@[simp]
theorem mark_plaque : h.mark.plaque = D.plaque := rfl

/-- In the diagram with the coupon coloured by an identity all ribbons have the colour of
`r`. -/
@[simp]
theorem mark_colouring_ribbon (ρ : Fin D.graph.ribbons) :
    h.mark.colouring.ribbon ρ = D.colouring.ribbon r := rfl

/-- The diagram with the coupon coloured by an identity has the same shape. -/
theorem isSingleCoupon_mark : h.mark.IsSingleCoupon c r r' :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩

/-- **The coupon of the recoloured diagram is a mark**, with its feet at the positions of the
two legs. -/
theorem isMark_mark : h.mark.IsMark c (D.legX h.botLeg) (D.legX h.topLeg) where
  mem₀ := D.legX_mem_Ioo h.botLeg
  mem₁ := D.legX_mem_Ioo h.topLeg
  exists_legs := by
    refine ⟨(r, true), (r', false), h.legs_bot, h.legs_top, ?_, ?_, rfl, ?_⟩
    · have h1 : D.strand (D.graph.legEnd h.botLeg).1 (level (D.graph.legEnd h.botLeg).2) =
          D.plaque c (D.legX h.botLeg, level false) := D.strand_legEnd h.botLeg
      rw [h.legEnd_botLeg] at h1
      show D.strand r (level true) = D.plaque c (D.legX h.botLeg, 0)
      simpa [level] using h1
    · have h1 : D.strand (D.graph.legEnd h.topLeg).1 (level (D.graph.legEnd h.topLeg).2) =
          D.plaque c (D.legX h.topLeg, level true) := D.strand_legEnd h.topLeg
      rw [h.legEnd_topLeg] at h1
      show D.strand r' (level false) = D.plaque c (D.legX h.topLeg, 1)
      simpa [level] using h1
    · show D.graph.upward (r, true) true = D.graph.upward (r', false) false
      simp [RibbonGraphB.upward, h.dir_bot, h.dir_top]
  identity := ⟨D.colouring.ribbon r,
    arrow_mk_eqToHom_eq_id ((h.baseColour_const _ c false).trans (h.baseColour_const _ c true).symm)
      (h.baseColour_const _ c false)⟩

end IsSingleCoupon

end Diagram

end RibbonGraphB

end
