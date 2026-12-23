/-
Explicit curves, squares and boundaries from which example ribbon diagrams are built: vertical
segments with constant framing and flat rectangles facing the viewer.
-/
import Canon.RibbonGraph.Graph
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

open Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

/-! ### Levels -/

theorem level_true : level true = 1 := rfl

theorem level_false : level false = 0 := rfl

theorem outward_true : outward true = 1 := rfl

theorem outward_false : outward false = -1 := rfl

theorem level_mem_Icc (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

theorem level_injective : Function.Injective level := by
  intro a b h
  cases a <;> cases b <;> simp [level] at h ⊢

/-! ### Vertical segments -/

/-- The vertical segment over the point `p` of the square from the height `t₀`, at the parameter
`0`, to the height `t₁`, at the parameter `1`. -/
def vsegment (p : ℝ × ℝ) (t₀ t₁ : ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2, t₀ + (t₁ - t₀) * s)

theorem contDiff_vsegment (p : ℝ × ℝ) (t₀ t₁ : ℝ) : ContDiff ℝ ∞ (vsegment p t₀ t₁) := by
  unfold vsegment
  fun_prop

theorem hasDerivAt_vsegment (p : ℝ × ℝ) (t₀ t₁ s : ℝ) :
    HasDerivAt (vsegment p t₀ t₁) (0, 0, t₁ - t₀) s := by
  have h : HasDerivAt (fun s : ℝ => t₀ + (t₁ - t₀) * s) (t₁ - t₀) s := by
    simpa using ((hasDerivAt_id s).const_mul (t₁ - t₀)).const_add t₀
  exact (hasDerivAt_const s p.1).prodMk ((hasDerivAt_const s p.2).prodMk h)

theorem deriv_vsegment (p : ℝ × ℝ) (t₀ t₁ s : ℝ) :
    deriv (vsegment p t₀ t₁) s = (0, 0, t₁ - t₀) :=
  (hasDerivAt_vsegment p t₀ t₁ s).deriv

theorem vsegment_zero (p : ℝ × ℝ) (t₀ t₁ : ℝ) : vsegment p t₀ t₁ 0 = (p.1, p.2, t₀) := by
  simp [vsegment]

theorem vsegment_one (p : ℝ × ℝ) (t₀ t₁ : ℝ) : vsegment p t₀ t₁ 1 = (p.1, p.2, t₁) := by
  simp [vsegment]

theorem vsegment_level (p : ℝ × ℝ) (t₀ t₁ : ℝ) (e : Bool) :
    vsegment p t₀ t₁ (level e) = (p.1, p.2, if e then t₁ else t₀) := by
  cases e <;> simp [vsegment, level]

theorem vsegment_injective (p : ℝ × ℝ) {t₀ t₁ : ℝ} (h : t₀ ≠ t₁) :
    Function.Injective (vsegment p t₀ t₁) := by
  intro s s' hs
  have h3 : t₀ + (t₁ - t₀) * s = t₀ + (t₁ - t₀) * s' := congrArg (fun z => z.2.2) hs
  have h4 : (t₁ - t₀) * (s - s') = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact absurd (sub_eq_zero.1 h5).symm h
  · exact sub_eq_zero.1 h5

/-- The height of a point of a vertical segment lies between the heights of its ends. -/
theorem vsegment_height_mem {t₀ t₁ s : ℝ} (p : ℝ × ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (vsegment p t₀ t₁ s).2.2 ∈ Icc (min t₀ t₁) (max t₀ t₁) := by
  have e : (vsegment p t₀ t₁ s).2.2 = (1 - s) * t₀ + s * t₁ := by
    simp only [vsegment]
    ring
  rw [e]
  constructor
  · have h1 := min_le_left t₀ t₁
    have h2 := min_le_right t₀ t₁
    nlinarith [hs.1, hs.2]
  · have h1 := le_max_left t₀ t₁
    have h2 := le_max_right t₀ t₁
    nlinarith [hs.1, hs.2]

/-- A vertical segment over a point of the open square between two heights of `[0, 1]` lies in
the open cube, except possibly at its ends. -/
theorem vsegment_mem_openCube {p : ℝ × ℝ} (hp : p ∈ openSquare) {t₀ t₁ s : ℝ}
    (h0 : t₀ ∈ Icc (0 : ℝ) 1) (h1 : t₁ ∈ Icc (0 : ℝ) 1) (h : t₀ ≠ t₁) (hs : s ∈ Ioo (0 : ℝ) 1) :
    vsegment p t₀ t₁ s ∈ openCube := by
  refine ⟨hp, ?_⟩
  have e : (vsegment p t₀ t₁ s).2.2 = (1 - s) * t₀ + s * t₁ := by
    simp only [vsegment]
    ring
  rw [e]
  rcases lt_or_gt_of_ne h with h' | h'
  · constructor
    · nlinarith [hs.1, hs.2, h0.1, h1.1]
    · nlinarith [hs.1, hs.2, h0.2, h1.2]
  · constructor
    · nlinarith [hs.1, hs.2, h0.1, h1.1]
    · nlinarith [hs.1, hs.2, h0.2, h1.2]

/-- A constant horizontal non-zero vector is independent of the velocity of a vertical
segment. -/
theorem linearIndependent_vertical {v : ℝ × ℝ} (hv : v ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ ![((0 : ℝ), (0 : ℝ), c), (v.1, v.2, (0 : ℝ))] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero,
    Prod.mk_eq_zero] at hab
  obtain ⟨h1, h2, h3⟩ := hab
  have ha : a = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd h hc
  have hb : b = 0 := by
    by_contra hb
    apply hv
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hb
    · rcases mul_eq_zero.1 h2 with h' | h'
      · exact absurd h' hb
      · exact Prod.ext h h'
  exact ⟨ha, hb⟩

/-! ### Flat rectangles -/

/-- The rectangle in the plane of constant first coordinate, facing the viewer, with lower left
corner `o`, width `w` in the second coordinate and height `h`. -/
def flatPlaque (o : ℝ × ℝ × ℝ) (w h : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (o.1, o.2.1 + w * q.1, o.2.2 + h * q.2)

theorem contDiff_flatPlaque (o : ℝ × ℝ × ℝ) (w h : ℝ) : ContDiff ℝ ∞ (flatPlaque o w h) := by
  unfold flatPlaque
  fun_prop

theorem hasFDerivAt_flatPlaque (o : ℝ × ℝ × ℝ) (w h : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (flatPlaque o w h)
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (h • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => o.2.1 + w * q.1) (w • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasFDerivAt_fst.const_mul w).const_add o.2.1
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => o.2.2 + h * q.2) (h • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.const_mul h).const_add o.2.2
  exact (hasFDerivAt_const o.1 q).prodMk (h1.prodMk h2)

theorem fderiv_flatPlaque (o : ℝ × ℝ × ℝ) (w h : ℝ) (q u : ℝ × ℝ) :
    fderiv ℝ (flatPlaque o w h) q u = (0, w * u.1, h * u.2) := by
  rw [(hasFDerivAt_flatPlaque o w h q).fderiv]
  simp

theorem fderiv_flatPlaque_injective (o : ℝ × ℝ × ℝ) {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0)
    (q : ℝ × ℝ) : Function.Injective (fderiv ℝ (flatPlaque o w h) q) := by
  intro u u' huu
  rw [fderiv_flatPlaque, fderiv_flatPlaque] at huu
  simp only [Prod.mk.injEq, true_and] at huu
  exact Prod.ext (mul_left_cancel₀ hw huu.1) (mul_left_cancel₀ hh huu.2)

theorem flatPlaque_injective (o : ℝ × ℝ × ℝ) {w h : ℝ} (hw : w ≠ 0) (hh : h ≠ 0) :
    Function.Injective (flatPlaque o w h) := by
  intro q q' hq
  simp only [flatPlaque, Prod.mk.injEq, true_and, add_right_inj] at hq
  exact Prod.ext (mul_left_cancel₀ hw hq.1) (mul_left_cancel₀ hh hq.2)

/-- A flat rectangle with two opposite corners in the open cube lies in the open cube. -/
theorem flatPlaque_mem_openCube {o : ℝ × ℝ × ℝ} {w h : ℝ} (ho : o ∈ openCube)
    (ho' : (o.1, o.2.1 + w, o.2.2 + h) ∈ openCube) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    flatPlaque o w h q ∈ openCube := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := ho
  obtain ⟨⟨-, h5⟩, h6⟩ := ho'
  obtain ⟨hq1, hq2⟩ := hq
  simp only [mem_Ioo, mem_Icc] at h1 h2 h3 h5 h6 hq1 hq2
  have e1 : o.2.1 + w * q.1 = (1 - q.1) * o.2.1 + q.1 * (o.2.1 + w) := by ring
  have e2 : o.2.2 + h * q.2 = (1 - q.2) * o.2.2 + q.2 * (o.2.2 + h) := by ring
  refine ⟨⟨h1, ?_, ?_⟩, ?_, ?_⟩
  · show 0 < o.2.1 + w * q.1
    rw [e1]
    rcases eq_or_lt_of_le hq1.1 with h0 | h0
    · rw [← h0]; simpa using h2.1
    · nlinarith [h2.1, h5.1, hq1.2]
  · show o.2.1 + w * q.1 < 1
    rw [e1]
    rcases eq_or_lt_of_le hq1.1 with h0 | h0
    · rw [← h0]; simpa using h2.2
    · nlinarith [h2.2, h5.2, hq1.2]
  · show 0 < o.2.2 + h * q.2
    rw [e2]
    rcases eq_or_lt_of_le hq2.1 with h0 | h0
    · rw [← h0]; simpa using h3.1
    · nlinarith [h3.1, h6.1, hq2.2]
  · show o.2.2 + h * q.2 < 1
    rw [e2]
    rcases eq_or_lt_of_le hq2.1 with h0 | h0
    · rw [← h0]; simpa using h3.2
    · nlinarith [h3.2, h6.2, hq2.2]

/-- A vertical segment ends at a point of a base of a flat rectangle when it lies in the plane
of the rectangle, over that point, and its end has the height of the base. -/
theorem vsegment_level_eq_flatPlaque (p : ℝ × ℝ) (t₀ t₁ : ℝ) (o : ℝ × ℝ × ℝ) (w h : ℝ)
    (e top : Bool) (x : ℝ) (h1 : p.1 = o.1) (h2 : p.2 = o.2.1 + w * x)
    (h3 : (if e then t₁ else t₀) = o.2.2 + h * level top) :
    vsegment p t₀ t₁ (level e) = flatPlaque o w h (x, level top) := by
  rw [vsegment_level, h3, h1, h2]
  rfl

/-- A vertical segment on the outer side of a base of a flat rectangle leaves the rectangle
across that base: its velocity, taken pointing away from its end, is a positive multiple of the
second partial derivative of the rectangle, taken pointing out of the unit square. -/
theorem vsegment_leaves_flatPlaque (p : ℝ × ℝ) (t₀ t₁ : ℝ) (o : ℝ × ℝ × ℝ) (w : ℝ) {h : ℝ}
    (hh : 0 < h) (e top : Bool) (x : ℝ) (h4 : 0 < outward top * outward e * (t₀ - t₁)) :
    ∃ a : ℝ, ∃ b > 0, -outward e • deriv (vsegment p t₀ t₁) (level e) =
      a • fderiv ℝ (flatPlaque o w h) (x, level top) (1, 0) +
        (b * outward top) • fderiv ℝ (flatPlaque o w h) (x, level top) (0, 1) := by
  refine ⟨0, outward top * outward e * (t₀ - t₁) / h, div_pos h4 hh, ?_⟩
  rw [deriv_vsegment, fderiv_flatPlaque, fderiv_flatPlaque]
  have ht : outward top * outward top = 1 := by cases top <;> simp [outward]
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add,
    Prod.mk.injEq, true_and]
  field_simp
  refine ⟨by ring, ?_⟩
  have ht' : outward top ^ 2 = 1 := by rw [sq]; exact ht
  rw [ht']
  ring

/-- The front side of a flat rectangle faces the viewer: the determinant of its two partial
derivatives and a third vector is the product of its width, its height and the first coordinate
of that vector. -/
theorem det3_fderiv_flatPlaque (o : ℝ × ℝ × ℝ) (w h : ℝ) (q : ℝ × ℝ) (ν : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (flatPlaque o w h) q (1, 0)) (fderiv ℝ (flatPlaque o w h) q (0, 1)) ν =
      w * h * ν.1 := by
  rw [fderiv_flatPlaque, fderiv_flatPlaque]
  simp only [det3, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_mul]
  ring

/-! ### Boundaries -/

/-- The boundary with the single point at the position `p`, framed by `v`, coloured by `X` and
directed by `ε`. -/
def Boundary.single {C : Type u} (p : ℝ × ℝ) (hp : p ∈ openSquare) (v : ℝ × ℝ) (hv : v ≠ 0) (X : C)
    (ε : Bool) : Boundary C where
  pts := {(p, v, X, ε)}
  finite := finite_singleton _
  mem_openSquare := by
    rintro a rfl
    exact hp
  framing_ne_zero := by
    rintro a rfl
    exact hv
  position_injective := by
    rintro a rfl b rfl -
    rfl

/-- The centre of the square lies in the open square. -/
theorem half_mem_openSquare : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ openSquare := by
  simp only [openSquare, mem_prod, mem_Ioo]
  norm_num


/-! ### Small ribbon graphs -/

/-- The ribbon graph with no ribbon and no coupon. -/
abbrev emptyGraph : RibbonGraphB where
  ribbons := 0
  coupons := 0
  dir := fun r => r.elim0
  annular := fun r => r.elim0
  legs := fun c => c.elim0
  legs_nodup := fun c => c.elim0
  legs_disjoint := fun c => c.elim0
  annular_not_leg := fun r => r.elim0

/-- The ribbon graph with one ribbon of direction `ε`, with both bases free, and no coupon. -/
abbrev strandGraph (ε : Bool) : RibbonGraphB where
  ribbons := 1
  coupons := 0
  dir := fun _ => ε
  annular := fun _ => false
  legs := fun c => c.elim0
  legs_nodup := fun c => c.elim0
  legs_disjoint := fun c => c.elim0
  annular_not_leg := fun _ _ c => c.elim0

/-- The ribbon graph with one coupon and no ribbon. -/
abbrev couponGraph : RibbonGraphB where
  ribbons := 0
  coupons := 1
  dir := fun r => r.elim0
  annular := fun r => r.elim0
  legs := fun _ _ => []
  legs_nodup := fun _ _ => List.nodup_nil
  legs_disjoint := fun _ _ _ _ _ => List.disjoint_nil_left _
  annular_not_leg := fun r => r.elim0

/-- The ribbon graph of a morphism: one coupon, one ribbon of direction `+` attached by its top
base to the bottom base of the coupon, and one ribbon of direction `+` attached by its bottom
base to the top base of the coupon. -/
abbrev elementaryGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir := fun _ => true
  annular := fun _ => false
  legs := fun _ top => if top then [(1, false)] else [(0, true)]
  legs_nodup := fun _ top => by cases top <;> simp
  legs_disjoint := fun c top c' top' h => by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp at h ⊢
  annular_not_leg := fun _ _ _ _ h => by simp at h

theorem strandGraph_isFree (ε : Bool) (b : Fin (strandGraph ε).ribbons × Bool) :
    (strandGraph ε).IsFree b :=
  ⟨rfl, fun c => c.elim0⟩

/-! ### The smallest category of colours -/

/-- A type with one element, in any universe: the object of the category of colours with one
object and one morphism, a monoidal category in which the object is its own right dual. A ribbon
graph coloured by it carries no more than the graph. -/
inductive Dot : Type u
  | pt

namespace Dot

open CategoryTheory MonoidalCategory

instance category : Category.{v} Dot.{u} where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance monoidalCategory : MonoidalCategory.{v} Dot.{u} where
  tensorObj _ _ := pt
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  tensorUnit := pt
  associator _ _ _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  leftUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩
  rightUnitor _ := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

instance rightRigidCategory : RightRigidCategory.{v} Dot.{u} where
  rightDual _ :=
    { rightDual := pt
      exact :=
        { coevaluation' := PUnit.unit
          evaluation' := PUnit.unit
          coevaluation_evaluation' := rfl
          evaluation_coevaluation' := rfl } }

end Dot

end RibbonGraphB
