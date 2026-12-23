/-
Doubled triangles.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.UnitInterval

/-!
# Doubled triangles

Two copies of a triangle, glued along the boundary, are a sphere, drawn as a pillow in space.  A
permutation of the corners turns the pillow over if it is odd, and is then a rotation in both cases.

## Main definitions

* `FundamentalShadowLink.Pillow`: the pillow.
* `FundamentalShadowLink.Pillow.turn`: the turns.
* `FundamentalShadowLink.Pillow.ofLayer`: the two sides.
* `FundamentalShadowLink.Pillow.base`: the projection to the triangle.
-/

noncomputable section

open scoped unitInterval

namespace FundamentalShadowLink

/-- The pillow: over a point of the triangle with the least barycentric coordinate `m` lie the
heights `m` and `-m`. -/
def Pillow : Type :=
  {x : (Fin 3 → ℝ) × ℝ // (∀ k, |x.2| ≤ x.1 k) ∧ (∃ k, x.1 k = |x.2|) ∧ ∑ k, x.1 k = 1}

namespace Pillow

instance : TopologicalSpace Pillow := inferInstanceAs (TopologicalSpace (Subtype _))

/-- A corner of the pillow. -/
def corner (k : Fin 3) : Pillow :=
  ⟨(Pi.single k 1, 0), fun j => by
    simp only [abs_zero, Pi.single_apply]
    split_ifs <;> norm_num, ⟨k + 1, by simp⟩, by simp⟩

/-- A permutation of the corners, as a rotation of the pillow. -/
def turn (s : Equiv.Perm (Fin 3)) (x : Pillow) : Pillow :=
  ⟨(x.1.1 ∘ s.symm, (Equiv.Perm.sign s : ℤ) * x.1.2), by
    have h : |((Equiv.Perm.sign s : ℤ) : ℝ) * x.1.2| = |x.1.2| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h]
    refine ⟨fun k => h.trans_le (x.2.1 _), ?_, (Equiv.sum_comp s.symm x.1.1).trans x.2.2.2⟩
    obtain ⟨k, hk⟩ := x.2.2.1
    exact ⟨s k, by simp only [Function.comp_apply, Equiv.symm_apply_apply, h, hk]⟩⟩

instance : T2Space Pillow := inferInstanceAs (T2Space (Subtype _))

/-- The pillow is compact, as it is closed and bounded. -/
instance : CompactSpace Pillow := by
  have h₁ : IsClosed {x : (Fin 3 → ℝ) × ℝ | ∀ k, |x.2| ≤ x.1 k} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (by fun_prop) (by fun_prop)
  have h₂ : IsClosed {x : (Fin 3 → ℝ) × ℝ | ∃ k, x.1 k = |x.2|} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun k => isClosed_eq (by fun_prop) (by fun_prop)
  have h₃ : IsClosed {x : (Fin 3 → ℝ) × ℝ | ∑ k, x.1 k = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded
    (h₁.inter (h₂.inter h₃)) ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_))
  rintro ⟨w, h⟩ ⟨hw, -, hs⟩
  have hw' : ∀ k, w k ≤ 1 := fun k => hs ▸
    Finset.single_le_sum (fun j _ => (abs_nonneg h).trans (hw j)) (Finset.mem_univ k)
  refine mem_closedBall_zero_iff.2 (max_le
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_) ?_)
  · exact (abs_of_nonneg ((abs_nonneg h).trans (hw k))).trans_le (hw' k)
  · exact (hw 0).trans (hw' 0)

/-- A turn permutes the corners. -/
theorem turn_corner (s : Equiv.Perm (Fin 3)) (k : Fin 3) : turn s (corner k) = corner (s k) := by
  refine Subtype.ext (Prod.ext (funext fun j => ?_) (mul_zero _))
  simp [turn, corner, Pi.single_apply, Equiv.symm_apply_eq]

/-- The turn of the identity. -/
theorem turn_one (x : Pillow) : turn 1 x = x :=
  Subtype.ext (Prod.ext rfl (by simp [turn]))

/-- The least of three numbers. -/
def least (w : Fin 3 → ℝ) : ℝ := min (w 0) (min (w 1) (w 2))

/-- It is a lower bound. -/
theorem least_le (w : Fin 3 → ℝ) (k : Fin 3) : least w ≤ w k := by
  fin_cases k
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- It is one of them. -/
theorem exists_eq_least (w : Fin 3 → ℝ) : ∃ k, w k = least w := by
  rcases min_choice (w 0) (min (w 1) (w 2)) with h | h
  · exact ⟨0, h.symm⟩
  · rcases min_choice (w 1) (w 2) with h' | h'
    · exact ⟨1, (h.trans h').symm⟩
    · exact ⟨2, (h.trans h').symm⟩

/-- Barycentric coordinates are not negative. -/
theorem least_nonneg (w : stdSimplex ℝ (Fin 3)) : 0 ≤ least w.1 :=
  le_min (w.2.1 _) (le_min (w.2.1 _) (w.2.1 _))

/-- The least number depends continuously on the three. -/
theorem continuous_least : Continuous least := by
  unfold least
  fun_prop

/-- The height of a point of the pillow. -/
theorem abs_eq_least (x : Pillow) : |x.1.2| = least x.1.1 := by
  obtain ⟨k, hk⟩ := x.2.2.1
  obtain ⟨l, hl⟩ := exists_eq_least x.1.1
  exact le_antisymm ((x.2.1 l).trans hl.le) ((least_le _ k).trans hk.le)

/-- The height over a point of the triangle, above or below. -/
def heightOf (b : Bool) (w : Fin 3 → ℝ) : ℝ := if b then -least w else least w

/-- Up to its sign it is the least coordinate. -/
theorem abs_heightOf (b : Bool) (w : stdSimplex ℝ (Fin 3)) : |heightOf b w.1| = least w.1 := by
  unfold heightOf
  split_ifs
  · rw [abs_neg, abs_of_nonneg (least_nonneg w)]
  · exact abs_of_nonneg (least_nonneg w)

/-- The point of the pillow over a point of the triangle, above or below. -/
def ofLayer (b : Bool) (w : stdSimplex ℝ (Fin 3)) : Pillow :=
  ⟨(w.1, heightOf b w.1), fun k => (abs_heightOf b w).trans_le (least_le _ k), by
    obtain ⟨k, hk⟩ := exists_eq_least w.1
    exact ⟨k, hk.trans (abs_heightOf b w).symm⟩, w.2.2⟩

/-- The sides depend continuously on the point. -/
theorem continuous_ofLayer : Continuous fun x : Bool × stdSimplex ℝ (Fin 3) =>
    ofLayer x.1 x.2 := by
  refine continuous_prod_of_discrete_left.2 fun b => ?_
  have h1 : Continuous fun w : stdSimplex ℝ (Fin 3) => least w.1 :=
    continuous_least.comp continuous_subtype_val
  refine (continuous_subtype_val.prodMk ?_).subtype_mk _
  cases b
  · exact h1
  · exact h1.neg

/-- The point of the triangle below a point of the pillow. -/
def base (x : Pillow) : stdSimplex ℝ (Fin 3) :=
  ⟨x.1.1, fun k => (abs_nonneg _).trans (x.2.1 k), x.2.2.2⟩

/-- The projection is continuous. -/
theorem continuous_base : Continuous base :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- The two sides of the pillow. -/
theorem ofLayer_base (x : Pillow) : ofLayer (decide (x.1.2 < 0)) (base x) = x := by
  refine Subtype.ext (Prod.ext rfl ?_)
  show heightOf _ x.1.1 = x.1.2
  unfold heightOf
  rw [← abs_eq_least]
  split_ifs with h1
  · rw [abs_of_neg (of_decide_eq_true h1), neg_neg]
  · exact abs_of_nonneg (not_lt.1 fun h2 => h1 (decide_eq_true h2))

/-- The two sides meet on the boundary of the triangle. -/
theorem ofLayer_eq_iff {b b' : Bool} {w w' : stdSimplex ℝ (Fin 3)} :
    ofLayer b w = ofLayer b' w' ↔ w = w' ∧ (b = b' ∨ ∃ k, w.1 k = 0) := by
  have hz : (∃ k, w.1 k = 0) ↔ least w.1 = 0 := by
    constructor
    · rintro ⟨k, hk⟩
      exact le_antisymm (hk ▸ least_le _ k) (least_nonneg w)
    · intro h
      obtain ⟨k, hk⟩ := exists_eq_least w.1
      exact ⟨k, hk.trans h⟩
  constructor
  · intro h
    obtain rfl : w = w' := Subtype.ext (congrArg (fun x : Pillow => x.1.1) h)
    refine ⟨rfl, ?_⟩
    have h2 : heightOf b w.1 = heightOf b' w.1 := congrArg (fun x : Pillow => x.1.2) h
    rw [hz]
    cases b <;> cases b' <;> simp only [heightOf, if_true, Bool.false_eq_true, if_false] at h2 <;>
      first | exact Or.inl rfl | exact Or.inr (by linarith)
  · rintro ⟨rfl, h⟩
    rcases h with rfl | h
    · rfl
    · rw [hz] at h
      refine Subtype.ext (Prod.ext rfl ?_)
      show heightOf b w.1 = heightOf b' w.1
      simp [heightOf, h]

end Pillow

end FundamentalShadowLink
