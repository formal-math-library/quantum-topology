/-
The value of a ribbon diagram cut along a system of tails.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Plug
import Canon.Lemmas.RibbonGraph.Tail.Narrow
import Canon.Lemmas.RibbonGraph.TailIndep.CutSmooth

/-!
# The value of a ribbon diagram cut along tails

Let `V` be a ribbon category and `D` a `V`-coloured ribbon diagram between centred boundaries.
A cutting of `D` is a system of tails of its coupons whose feet lie to the right of the points
of the bottom of `D`, together with the diagram without coupons that is left when the coupons
are cut out and the ribbons attached to them are led down the tails. The value of a cutting is
the value of that diagram with the plugs of the coupons put in at the feet
(`RibbonGraphB.Diagram.Cutting.val`).

* `RibbonGraphB.Diagram.TailSystem.IsCut`: a diagram without coupons is the diagram cut along
  a system of tails, with a small splicing width.
* `RibbonGraphB.Diagram.TailSystem.IsCut.freeVal_eq`: the value of the cut diagram does not
  depend on the splicing width.
* `RibbonGraphB.Diagram.Cutting`: cuttings of a diagram.
* `RibbonGraphB.Diagram.Cutting.val`: the value of a cutting.
* `RibbonGraphB.Diagram.Cutting.val_eq_of_tails_eq`: two cuttings along the same tails have the
  same value.
* `RibbonGraphB.Diagram.val`: the value of a diagram, the value of a cutting with the plugs of
  the coupons.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

/-- The rows of the band of a tail are level below twice the margin: there the height in the
cube depends on the second coordinate of the chart only. -/
def Tail.IsLevel {c : Fin D.graph.coupons} (T : D.Tail c) : Prop :=
  ∀ q : ℝ × ℝ, q.2 ≤ -(2 * T.margin) → (fderiv ℝ T.chart q (1, 0)).2.2 = 0

namespace TailSystem

variable (τ : D.TailSystem)

/-- The left end of the interval of the centre line of the bottom face that holds the feet of a
coupon. -/
def footLeft (c : Fin D.graph.coupons) : ℝ :=
  (τ c).shift + (τ c).column - (τ c).halfWidth

/-- The right end of the interval of the centre line of the bottom face that holds the feet of
a coupon. -/
def footRight (c : Fin D.graph.coupons) : ℝ :=
  (τ c).shift + (τ c).column + (τ c).halfWidth

/-- The feet of the system lie to the right of the points of the bottom of the diagram: every
point of the bottom has a smaller second coordinate than every foot. -/
def IsRightFooted : Prop :=
  ∀ a ∈ A.pts, ∀ c, a.1.2 < τ.footLeft c

/-- The list `σ` holds the coupons in the order of their feet: every coupon is in the list, and
the feet of a coupon of the list lie to the left of the feet of the coupons that come after
it. -/
def IsFootOrder (σ : List (Fin D.graph.coupons)) : Prop :=
  (∀ c, c ∈ σ) ∧ σ.Pairwise fun c c' => τ.footRight c < τ.footLeft c'

/-- The diagram `E` without coupons is the diagram `D` cut along the tails `τ`: the points of
its bottom are the points of the bottom of `D` and the feet of the tails, and its ribbons are
the cut ribbons for a splicing width below a bound under which every width gives a diagram. -/
structure IsCut {A' : Boundary V} (E : Diagram A' B) : Prop where
  pts_eq : A'.pts = A.pts ∪ τ.feet
  exists_width : ∃ δ₁ : ℝ, (∀ δ ∈ Ioo 0 δ₁, ∃ E' : Diagram A' B,
      E'.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) ∧
    ∃ δ ∈ Ioo 0 δ₁, E.HasStrands D.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)

namespace IsCut

variable {τ} {A' : Boundary V} {E E' : Diagram A' B}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A cut diagram has no coupons. -/
theorem coupons_eq_zero (h : τ.IsCut E) : E.graph.coupons = 0 := by
  obtain ⟨-, -, δ, -, hE⟩ := h.exists_width
  rw [hE.1]
  rfl

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The bottom of a diagram cut along tails is centred when the bottom of the diagram is. -/
theorem isCentred (h : τ.IsCut E) (hA : A.IsCentred) : A'.IsCentred := by
  intro a ha
  rw [h.pts_eq] at ha
  rcases ha with ha | ⟨ℓ, rfl⟩
  · exact hA a ha
  · exact ⟨rfl, rfl⟩

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a cut diagram does not depend on the splicing width.** Two diagrams that are
the diagram `D` cut along the same tails have the same value. -/
theorem freeVal_eq (h : τ.IsCut E) (h' : τ.IsCut E') (hA' : A'.IsCentred) (hB : B.IsCentred) :
    E.freeVal hθ h.coupons_eq_zero hA' hB = E'.freeVal hθ h'.coupons_eq_zero hA' hB := by
  obtain ⟨-, δ₁, h₁, δ, hδ, hE⟩ := h
  obtain ⟨-, δ₂, h₂, δ', hδ', hE'⟩ := h'
  -- every width below the larger of the two given widths gives a diagram
  have hall : ∀ s ∈ Ioo (0 : ℝ) (max δ₁ δ₂), ∃ F : Diagram A' B,
      F.HasStrands D.graph.cut (τ.cutStrand s) (τ.cutFraming s) := by
    intro s hs
    rcases lt_max_iff.1 hs.2 with hs' | hs'
    · exact h₁ s ⟨hs.1, hs'⟩
    · exact h₂ s ⟨hs.1, hs'⟩
  have hδm : δ ∈ Ioo (0 : ℝ) (max δ₁ δ₂) := ⟨hδ.1, lt_max_of_lt_left hδ.2⟩
  have hδm' : δ' ∈ Ioo (0 : ℝ) (max δ₁ δ₂) := ⟨hδ'.1, lt_max_of_lt_right hδ'.2⟩
  have hsm' : IsSmoothOn (fun _ : ℝ => τ) (Ioo 0 (max δ₁ δ₂)) :=
    ⟨fun c => ((τ c).chart_contDiff.comp contDiff_snd).contDiffOn, fun c => contDiffOn_const,
      fun c => contDiffOn_const, fun c => contDiffOn_const⟩
  have hne' : ∀ x ∈ Ioo (0 : ℝ) (max δ₁ δ₂), id x ≠ 0 := fun x hx => hx.1.ne'
  exact freeVal_eq_of_hasStrands hθ _ hA' hB _ (Γ := D.graph.cut)
    (γ := fun r p => τ.cutStrand p.1 r p.2) (ν := fun r p => τ.cutFraming p.1 r p.2)
    (fun r => hsm'.contDiffOn_cutStrand contDiffOn_id hne' r)
    (fun r => hsm'.contDiffOn_cutFraming isOpen_Ioo contDiffOn_id hne' r)
    hall hδm hδm' hE hE'

end IsCut

end TailSystem

/-- **A cutting of a ribbon diagram**: a system of tails of its coupons that is clear for all
narrower bands and descends, whose bands hang from the columns `tailColumn` of the bottom bases,
with its feet to the right of the points of the bottom of the diagram, the coupons listed in the
order of their feet, and the diagram without coupons that is left when the diagram is cut along
the tails. -/
structure Cutting (D : Diagram A B) where
  /-- The tails of the coupons. -/
  tails : D.TailSystem
  /-- The coupons in the order of their feet. -/
  order : List (Fin D.graph.coupons)
  /-- The bottom of the cut diagram: the points of the bottom of the diagram and the feet. -/
  bottom : Boundary V
  /-- The cut diagram. -/
  diagram : Diagram bottom B
  isFanClear : tails.IsFanClear
  isMonotone : ∀ c, (tails c).IsMonotone
  column_eq : ∀ c, (tails c).column = D.tailColumn c
  isRightFooted : tails.IsRightFooted
  isFootOrder : tails.IsFootOrder order
  isCut : tails.IsCut diagram
  colWord_bottom : bottom.colWord = A.colWord ++ D.footWords order

namespace Cutting

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The tails of a cutting are clear. -/
theorem isClear (X : D.Cutting) : X.tails.IsClear :=
  X.isFanClear.isClear

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) (X : D.Cutting)

/-- **The value of a cutting** of a diagram between centred boundaries, with the morphisms `p c`
from the unit object put in at the feet of the coupons: the value of the cut diagram after the
morphism that puts them in. -/
def val (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred)
    (hB : B.IsCentred) : A.evalObj ⟶ B.evalObj :=
  D.plugVal hθ p X.order X.diagram X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB
    X.colWord_bottom

/-- The value of a cutting is the value of its cut diagram after the morphism that puts in the
plugs. -/
theorem val_eq (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred)
    (hB : B.IsCentred) :
    X.val hθ p hA hB = D.plugInsert p X.order X.colWord_bottom ≫
      X.diagram.freeVal hθ X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB := rfl

/-- **Two cuttings along the same tails, with the coupons in the same order, have the same
value**: the value does not depend on the splicing width. -/
theorem val_eq_of_tails_eq {X X' : D.Cutting} (hτ : X.tails = X'.tails)
    (hσ : X.order = X'.order) (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (hA : A.IsCentred) (hB : B.IsCentred) : X.val hθ p hA hB = X'.val hθ p hA hB := by
  cases X with
  | mk τ σ A₁ E _ _ _ _ _ hcut hw =>
    cases X' with
    | mk τ' σ' A₂ E' _ _ _ _ _ hcut' hw' =>
      obtain rfl : τ = τ' := hτ
      obtain rfl : σ = σ' := hσ
      obtain rfl : A₁ = A₂ := Boundary.eq_of_pts_eq (hcut.pts_eq.trans hcut'.pts_eq.symm)
      exact D.plugVal_congr hθ p σ _ _ _ hB hw
        (hcut.freeVal_eq hθ hcut' (hcut.isCentred hA) hB)

end Cutting

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

open Classical in
/-- **The value of a ribbon diagram** between centred boundaries, in a ribbon category: the
value of a cutting of the diagram with the plugs of the coupons put in at the feet. It is zero
if the diagram has no cutting. -/
def val (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred) : A.evalObj ⟶ B.evalObj :=
  if h : Nonempty D.Cutting then (Classical.choice h).val hθ (D.plug θ) hA hB else 0

/-- If all the cuttings of a diagram have the same value, this is the value of the diagram. -/
theorem val_eq_of_forall_eq (hA : A.IsCentred) (hB : B.IsCentred)
    (h : ∀ X X' : D.Cutting, X.val hθ (D.plug θ) hA hB = X'.val hθ (D.plug θ) hA hB)
    (X : D.Cutting) : D.val hθ hA hB = X.val hθ (D.plug θ) hA hB := by
  rw [val, dif_pos ⟨X⟩]
  exact h _ X

end Diagram

end RibbonGraphB

end
