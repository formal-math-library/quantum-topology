/-
A coupon with two ribbons attached to its bottom base, as explicit curves and squares: the data
from which the diagram of a morphism with two inputs is built.
-/
import Canon.Lemmas.RibbonGraph.Witness

/-!
# A coupon with two ribbons below it

The ribbon graph, the two vertical segments and the flat rectangle of a coupon that carries two
ribbons on its bottom base, with the facts that make them a ribbon diagram. Nothing here refers
to diagrams, so the same data serve for diagrams and for variants of their definition.

## Main definitions

* `RibbonGraphB.forkGraph`: the ribbon graph, with the two ribbons listed in either order.
* `RibbonGraphB.forkStrand`, `RibbonGraphB.forkPlaque`: the two segments and the rectangle.
* `RibbonGraphB.forkBoundary`: the two points at which the segments start.
-/

open Set
open scoped ContDiff Topology

universe u

noncomputable section

namespace RibbonGraphB

/-- The ribbon graph of a coupon with two ribbons of direction `+`, attached by their top bases
to the bottom base of the coupon: first the ribbon `0` and then the ribbon `1`, or in the other
order when `swap` is `true`. -/
abbrev forkGraph (swap : Bool) : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir := fun _ => true
  annular := fun _ => false
  legs := fun _ top =>
    if top then [] else if swap then [(1, true), (0, true)] else [(0, true), (1, true)]
  legs_nodup := fun _ top => by cases top <;> cases swap <;> simp
  legs_disjoint := fun c top c' top' h => by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp at h ⊢
  annular_not_leg := fun _ _ _ _ h => by simp at h

theorem forkGraph_legs (swap : Bool) (c : Fin 1) (top : Bool) :
    (forkGraph swap).legs c top =
      if top then [] else
        if swap then [((1 : Fin 2), true), ((0 : Fin 2), true)]
        else [((0 : Fin 2), true), ((1 : Fin 2), true)] :=
  rfl

/-- In the graph of a coupon with two ribbons below it, the free bases are the bottom bases of
the two ribbons. -/
theorem forkGraph_isFree_iff (swap : Bool) (b : Fin 2 × Bool) :
    (forkGraph swap).IsFree b ↔ b.2 = false := by
  obtain ⟨r, e⟩ := b
  constructor
  · intro h
    have h0 := h.2 (0 : Fin 1) false
    rw [forkGraph_legs] at h0
    fin_cases r <;> cases e <;> cases swap <;> simp_all
  · intro h
    have he : e = false := h
    subst he
    refine ⟨rfl, fun c top => ?_⟩
    rw [forkGraph_legs]
    cases top <;> cases swap <;> simp

/-- The second coordinate of the ribbon `r` below the coupon. -/
def forkY (r : Fin 2) : ℝ :=
  if r = 0 then 5 / 12 else 7 / 12

/-- The two ribbons below the coupon: the vertical segments from the bottom face to the height
`1 / 2` over the points `(1 / 2, 5 / 12)` and `(1 / 2, 7 / 12)` of the square. -/
def forkStrand (r : Fin 2) : ℝ → ℝ × ℝ × ℝ :=
  vsegment (1 / 2, forkY r) 0 (1 / 2)

/-- The coupon: the rectangle in the plane of first coordinate `1 / 2`, facing the viewer,
between the second coordinates `1 / 4` and `3 / 4` and between the heights `1 / 2` and
`3 / 4`. -/
def forkPlaque : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (1 / 2, 1 / 4, 1 / 2) (1 / 2) (1 / 4)

theorem forkStrand_apply (r : Fin 2) (s : ℝ) : forkStrand r s = (1 / 2, forkY r, 1 / 2 * s) := by
  simp [forkStrand, vsegment]

theorem forkPlaque_apply (q : ℝ × ℝ) :
    forkPlaque q = (1 / 2, 1 / 4 + 1 / 2 * q.1, 1 / 2 + 1 / 4 * q.2) :=
  rfl

theorem forkY_injective : Function.Injective forkY := by
  intro r r' h
  fin_cases r <;> fin_cases r' <;> simp [forkY] at h ⊢

theorem forkY_mem (r : Fin 2) : forkY r ∈ Ioo (0 : ℝ) 1 := by
  fin_cases r <;> simp [forkY] <;> norm_num

/-- The two ribbons are disjoint, and each of them is injective. -/
theorem forkStrand_injective {r r' : Fin 2} {s s' : ℝ} (h : forkStrand r s = forkStrand r' s') :
    r = r' ∧ s = s' := by
  rw [forkStrand_apply, forkStrand_apply] at h
  have h2 : forkY r = forkY r' := congrArg (fun z => z.2.1) h
  have h3 : 1 / 2 * s = 1 / 2 * s' := congrArg (fun z => z.2.2) h
  exact ⟨forkY_injective h2, by linarith⟩

/-- A ribbon meets the coupon only with its top base, on the bottom base of the coupon. -/
theorem forkStrand_eq_forkPlaque {r : Fin 2} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : forkStrand r s = forkPlaque q) : s = 1 ∧ q.2 = 0 := by
  rw [forkStrand_apply, forkPlaque_apply] at h
  have h3 : 1 / 2 * s = 1 / 2 + 1 / 4 * q.2 := congrArg (fun z => z.2.2) h
  constructor
  · linarith [hs.2, hq.2.1]
  · linarith [hs.2, hq.2.1]

/-- The parameter at which the ribbon `r` is attached to the bottom base of the coupon. -/
def forkX (r : Fin 2) : ℝ :=
  if r = 0 then 1 / 3 else 2 / 3

/-- The top base of the ribbon `r` is the point of the bottom base of the coupon with the
parameter `forkX r`. -/
theorem forkStrand_one (r : Fin 2) : forkStrand r 1 = forkPlaque (forkX r, 0) := by
  rw [forkStrand_apply, forkPlaque_apply]
  fin_cases r <;> simp [forkY, forkX] <;> norm_num

/-- Each ribbon leaves the coupon across its bottom base: the velocity of the ribbon at its top
base, taken pointing away from that base, is a positive multiple of the second partial
derivative of the coupon, taken pointing out of the unit square. -/
theorem forkStrand_leaves (r : Fin 2) :
    ∃ a : ℝ, ∃ b > 0, -outward true • deriv (forkStrand r) (level true) =
      a • fderiv ℝ forkPlaque (forkX r, level false) (1, 0) +
        (b * outward false) • fderiv ℝ forkPlaque (forkX r, level false) (0, 1) :=
  vsegment_leaves_flatPlaque _ _ _ _ _ (by norm_num) true false _ (by simp [outward])

/-- The coupon faces the viewer: the determinant of its two partial derivatives and a third
vector is an eighth of the first coordinate of that vector. -/
theorem det3_fderiv_forkPlaque (q : ℝ × ℝ) (ν : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ forkPlaque q (1, 0)) (fderiv ℝ forkPlaque q (0, 1)) ν = ν.1 / 8 := by
  rw [forkPlaque, det3_fderiv_flatPlaque]
  ring

/-- The bottom base of the ribbon `r` is the point of the bottom face over `(1 / 2, forkY r)`. -/
theorem forkStrand_zero (r : Fin 2) :
    forkStrand r (level false) = (1 / 2, forkY r, level false) := by
  rw [forkStrand_apply]
  simp [level]

/-- The points of a ribbon other than its bottom base lie in the open cube. -/
theorem forkStrand_mem_openCube (r : Fin 2) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    forkStrand r s ∈ openCube := by
  rw [forkStrand_apply]
  have hy := forkY_mem r
  simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] at hy ⊢
  refine ⟨⟨by norm_num, hy⟩, by linarith [hs.1], by linarith [hs.2]⟩

theorem forkPlaque_mem_openCube {q : ℝ × ℝ} (hq : q ∈ unitSquare) : forkPlaque q ∈ openCube := by
  refine flatPlaque_mem_openCube ?_ ?_ hq
  · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    norm_num
  · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    norm_num

theorem forkPlaque_upward (q : ℝ × ℝ) : 0 < (fderiv ℝ forkPlaque q (0, 1)).2.2 := by
  rw [forkPlaque, fderiv_flatPlaque]
  norm_num

/-- A ribbon below the coupon, with a constant framing along the first coordinate, is a framed
curve: velocity and framing are independent. -/
theorem linearIndependent_forkStrand (r : Fin 2) (s : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    LinearIndependent ℝ ![deriv (forkStrand r) s, ((σ, 0, 0) : ℝ × ℝ × ℝ)] := by
  rw [forkStrand, deriv_vsegment]
  exact linearIndependent_vertical (v := (σ, 0)) (by simp [hσ]) (by norm_num)

/-- The boundary with the two points at which the ribbons below the coupon start: the point
`(1 / 2, 5 / 12)` of colour `X` and the point `(1 / 2, 7 / 12)` of colour `Y`, both framed by
`(σ, 0)` and of direction `+`. -/
def forkBoundary {C : Type u} (X Y : C) (σ : ℝ) (hσ : σ ≠ 0) : Boundary C where
  pts := {((1 / 2, 5 / 12), (σ, 0), X, true), ((1 / 2, 7 / 12), (σ, 0), Y, true)}
  finite := by simp
  mem_openSquare := by
    rintro a (rfl | rfl) <;> simp only [openSquare, mem_prod, mem_Ioo] <;> norm_num
  framing_ne_zero := by
    rintro a (rfl | rfl) <;> simp [hσ]
  position_injective := by
    rintro a (rfl | rfl) b (rfl | rfl) h
    · rfl
    · norm_num at h
    · norm_num at h
    · rfl

/-- Each point of the boundary below the coupon is the bottom base of one of the two ribbons,
and that base is free. -/
theorem fork_boundary_covered {C : Type u} (swap : Bool) (X Y : C) {σ : ℝ} (hσ : σ ≠ 0)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ (forkBoundary X Y σ hσ).pts) :
    ∃ b : Fin 2 × Bool, (forkGraph swap).IsFree b ∧
      forkStrand b.1 (level b.2) = (a.1.1, a.1.2, level false) := by
  rcases ha with rfl | rfl
  · refine ⟨((0 : Fin 2), false), (forkGraph_isFree_iff _ _).2 rfl, ?_⟩
    rw [forkStrand_apply]
    simp [level, forkY]
  · refine ⟨((1 : Fin 2), false), (forkGraph_isFree_iff _ _).2 rfl, ?_⟩
    rw [forkStrand_apply]
    simp [level, forkY]

/-- The point of the boundary below the coupon at which the ribbon `r` starts. -/
theorem fork_mem_boundary {C : Type u} (X Y : C) {σ : ℝ} (hσ : σ ≠ 0) (r : Fin 2) :
    ((1 / 2, forkY r), (σ, 0), ![X, Y] r, true) ∈ (forkBoundary X Y σ hσ).pts := by
  fin_cases r
  · exact Or.inl (by simp [forkY])
  · exact Or.inr (by simp [forkY])

/-- Where a ribbon meets the coupon, its top base is attached to the bottom base of the
coupon. -/
theorem fork_strand_plaque (swap : Bool) (r : Fin 2) (c : Fin 1) {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : forkStrand r s = forkPlaque q) :
    ∃ e top, (r, e) ∈ (forkGraph swap).legs c top ∧ s = level e ∧ q.2 = level top := by
  obtain ⟨h1, h2⟩ := forkStrand_eq_forkPlaque hs hq h
  refine ⟨true, false, ?_, by simp [level, h1], by simp [level, h2]⟩
  rw [forkGraph_legs]
  fin_cases r <;> cases swap <;> simp

end RibbonGraphB

end
