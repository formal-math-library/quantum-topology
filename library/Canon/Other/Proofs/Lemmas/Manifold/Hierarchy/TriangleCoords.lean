import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Coordinates on a triangle

Two of the barycentric coordinates identify a triangle of a normed space with the corner
`0 ≤ u, 0 ≤ v, u + v ≤ 1` of the plane; its sides go to the zero sets of the three coordinates.

## Main definitions

* `Canon.stdCorner`, `Canon.triangleMap`
-/

open Set

namespace Canon

/-- The triangle of the plane with corners `(0, 0)`, `(1, 0)` and `(0, 1)`. -/
def stdCorner : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- The standard triangle is convex. -/
theorem convex_stdCorner : Convex ℝ stdCorner := by
  rintro x ⟨x1, x2, x3⟩ y ⟨y1, y2, y3⟩ u v hu hv huv
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> nlinarith

/-- The standard triangle is compact. -/
theorem isCompact_stdCorner : IsCompact stdCorner := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_
    (fun q (hq : q ∈ stdCorner) => (⟨⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩,
      ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩⟩ : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c : V}

/-- The affine map of the plane that carries the standard triangle to the triangle `a b c`. -/
def triangleMap (a b c : V) (q : ℝ × ℝ) : V := a + q.1 • (b - a) + q.2 • (c - a)

/-- The derivative of `triangleMap`. -/
def triangleMapLinear (a b c : V) : ℝ × ℝ →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (b - a) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c - a)

/-- `triangleMap` is affine, with linear part `triangleMapLinear`. -/
theorem triangleMap_eq (q : ℝ × ℝ) :
    triangleMap a b c q = a + triangleMapLinear a b c q := by
  simp [triangleMap, triangleMapLinear, add_assoc]

/-- `triangleMap` is continuous. -/
theorem continuous_triangleMap : Continuous (triangleMap a b c) := by
  unfold triangleMap
  fun_prop

/-- The map is injective on independent vertices. -/
theorem triangleMap_injective (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    [DecidableEq V]
    (hind : AffineIndependent ℝ ((↑) : ({a, b, c} : Finset V) → V)) :
    Function.Injective (triangleMap a b c) := by
  intro p q h
  set d := p - q
  have hd : d.1 • (b - a) + d.2 • (c - a) = 0 := by
    have e : p.1 • (b - a) + p.2 • (c - a) = q.1 • (b - a) + q.2 • (c - a) := by
      simpa [triangleMap, add_assoc] using h
    rw [Prod.fst_sub, Prod.snd_sub, sub_smul, sub_smul, sub_add_sub_comm, e, sub_self]
  let w : V → ℝ := fun y => if y = a then -(d.1 + d.2) else if y = b then d.1 else d.2
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset V) := by simp [hbc]
  have key := hind.eq_zero_of_sum_eq_zero_subtype (w := w)
    (by rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
        simp [w, hab.symm, hac.symm, hbc.symm])
    (by rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
        simp only [w, if_true, if_neg hab.symm, if_neg hac.symm, if_neg hbc.symm]
        linear_combination (norm := module) hd)
  have h1 : d.1 = 0 := by simpa [w, hab.symm] using key b (by simp)
  have h2 : d.2 = 0 := by simpa [w, hac.symm, hbc.symm] using key c (by simp)
  exact sub_eq_zero.1 (Prod.ext h1 h2)

/-- The standard triangle is mapped onto the triangle. -/
theorem image_triangleMap :
    triangleMap a b c '' stdCorner = convexHull ℝ ({a, b, c} : Set V) := by
  refine subset_antisymm ?_ (convexHull_min ?_ ?_)
  · rintro _ ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    have h := (convex_convexHull ℝ ({a, b, c} : Set V)).sum_mem (t := Finset.univ)
      (w := ![1 - q.1 - q.2, q.1, q.2]) (z := ![a, b, c])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    convert h using 1
    simp [Fin.sum_univ_three, triangleMap]
    module
  · intro y hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨(0, 0), by simp [stdCorner], by simp [triangleMap]⟩
    · exact ⟨(1, 0), by simp [stdCorner], by simp [triangleMap]⟩
    · exact ⟨(0, 1), by simp [stdCorner], by simp [triangleMap]⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u v hu hv huv
    refine ⟨u • x + v • y, convex_stdCorner hx hy hu hv huv, ?_⟩
    simp only [triangleMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    obtain rfl : v = 1 - u := by linarith
    module

/-- The side opposite to `b`. -/
theorem triangleMap_mem_side_fst (hinj : Function.Injective (triangleMap a b c)) {q : ℝ × ℝ}
    (hq : q ∈ stdCorner) : triangleMap a b c q ∈ segment ℝ a c ↔ q.1 = 0 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, -, he⟩
    have h : triangleMap a b c (0, θ) = triangleMap a b c q := by simpa [triangleMap] using he
    exact (congrArg Prod.fst (hinj h)).symm
  · intro h
    exact ⟨q.2, ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩, by simp [triangleMap, h]⟩

/-- The side opposite to `c`. -/
theorem triangleMap_mem_side_snd (hinj : Function.Injective (triangleMap a b c)) {q : ℝ × ℝ}
    (hq : q ∈ stdCorner) : triangleMap a b c q ∈ segment ℝ a b ↔ q.2 = 0 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, -, he⟩
    have h : triangleMap a b c (θ, 0) = triangleMap a b c q := by simpa [triangleMap] using he
    exact (congrArg Prod.snd (hinj h)).symm
  · intro h
    exact ⟨q.1, ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩, by simp [triangleMap, h]⟩

/-- The side opposite to `a`. -/
theorem triangleMap_mem_side_sum (hinj : Function.Injective (triangleMap a b c)) {q : ℝ × ℝ}
    (hq : q ∈ stdCorner) : triangleMap a b c q ∈ segment ℝ b c ↔ q.1 + q.2 = 1 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, -, he⟩
    have h : triangleMap a b c (1 - θ, θ) = triangleMap a b c q := by
      rw [← he]
      simp only [triangleMap]
      module
    rw [← hinj h]
    ring
  · intro h
    refine ⟨q.2, ⟨hq.2.1, by linarith [hq.1]⟩, ?_⟩
    simp only [triangleMap]
    rw [show q.1 = 1 - q.2 by linarith]
    module

end Canon
