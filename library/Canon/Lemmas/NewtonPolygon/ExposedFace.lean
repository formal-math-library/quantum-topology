/-
Exposed faces of convex hulls of lattice points, and the exponent pairs of polynomials in two
variables.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Exposed faces of lattice polygons and exponent pairs of polynomials

The lemmas behind the tests of Newton polygons of polynomials in two variables, in four parts:
exposed faces of convex hulls, with a criterion for segments in the real plane; a decidable test
for the edges of the convex hull of finitely many lattice points; the exponent pairs of a
polynomial in two variables, read off from its coefficients; and the exponent pairs and polygon
edges of the explicit polynomials used in the tests.
-/

section

/-!
## Exposed faces of convex hulls

The face of a convex hull `convexHull ℝ S` on which a linear form is greatest is the convex hull of
the points of `S` at which the form is greatest.  In the real plane this gives a test, in terms of
two real coefficients, for a segment to be an exposed face of the convex hull of a set of points.
These lemmas serve the tests of Newton polygons.
-/

open Set

namespace PlaneConvex

/-- A point of the convex hull of `S` at which a linear form `ℓ`, bounded above by `c` on `S`,
takes the value `c` lies in the convex hull of the points of `S` where `ℓ` equals `c`. -/
theorem mem_convexHull_maximizers {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (ℓ : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : ∀ s ∈ S, ℓ s ≤ c) {x : E} (hx : x ∈ convexHull ℝ S)
    (hxc : ℓ x = c) : x ∈ convexHull ℝ {s ∈ S | ℓ s = c} := by
  classical
  obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hsum : ∑ i, w i * (c - ℓ (z i)) = 0 := by
    have h1 : ∑ i, w i * (c - ℓ (z i)) = (∑ i, w i) * c - ∑ i, w i * ℓ (z i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hw1, one_mul, ← hxc, map_sum]
    simp [map_smul]
  have hterm : ∀ i, w i * (c - ℓ (z i)) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw0 i) (sub_nonneg.2 (hc _ (hz i))))).1 hsum i (Finset.mem_univ i)
  have hmem : ∀ i, w i ≠ 0 → z i ∈ {s ∈ S | ℓ s = c} := by
    intro i hi
    refine ⟨hz i, ?_⟩
    rcases mul_eq_zero.1 (hterm i) with h | h
    · exact absurd h hi
    · linarith
  have key : ∀ {M : Type} [AddCommMonoid M] (g : ι → M), (∀ i, w i = 0 → g i = 0) →
      ∑ i : {i // w i ≠ 0}, g i = ∑ i, g i := by
    intro M _ g hg
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => w i ≠ 0) (by simp) g,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : w i = 0 <;> simp [h, hg]
  refine mem_convexHull_of_exists_fintype (ι := {i // w i ≠ 0}) (fun i => w i) (fun i => z i)
    (fun i => hw0 i) ?_ (fun i => hmem i i.2) ?_
  · rw [← hw1]
    exact key (fun i => w i) fun i h => h
  · rw [← Finset.sum_subtype (Finset.univ.filter fun i => w i ≠ 0) (by simp) (fun i => w i • z i),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : w i = 0 <;> simp [h]

/-- A linear form bounded above by `c` on `S` is bounded above by `c` on the convex hull of `S`. -/
theorem le_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (ℓ : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : ∀ s ∈ S, ℓ s ≤ c) {x : E} (hx : x ∈ convexHull ℝ S) :
    ℓ x ≤ c :=
  convexHull_min (fun s hs => hc s hs) (convex_halfSpace_le ℓ.isLinear c) hx

/-- The convex hull of the points of `S` at which a continuous linear form attains its greatest
value on `S` is an exposed face of the convex hull of `S`. -/
theorem isExposed_convexHull_maximizers {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} (ℓ : StrongDual ℝ E) {c : ℝ} (hc : ∀ s ∈ S, ℓ s ≤ c)
    (hne : ∃ s ∈ S, ℓ s = c) :
    IsExposed ℝ (convexHull ℝ S) (convexHull ℝ {s ∈ S | ℓ s = c}) := by
  intro _
  refine ⟨ℓ, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hxS : x ∈ convexHull ℝ S := convexHull_mono (fun s hs => hs.1) hx
    have hxc : ℓ x = c := by
      have h1 : ℓ x ≤ c := le_of_mem_convexHull (ℓ : E →ₗ[ℝ] ℝ) hc hxS
      have h2 : c ≤ ℓ x := by
        have : ∀ y ∈ convexHull ℝ {s ∈ S | ℓ s = c}, c ≤ ℓ y := fun y hy =>
          convexHull_min (fun s hs => hs.2.ge)
            (convex_halfSpace_ge (ℓ : E →ₗ[ℝ] ℝ).isLinear c) hy
        exact this x hx
      exact le_antisymm h1 h2
    exact ⟨hxS, fun y hy => hxc ▸ le_of_mem_convexHull (ℓ : E →ₗ[ℝ] ℝ) hc hy⟩
  · obtain ⟨s, hs, hsc⟩ := hne
    have hxc : ℓ x = c := le_antisymm (le_of_mem_convexHull (ℓ : E →ₗ[ℝ] ℝ) hc hx.1)
      (hsc ▸ hx.2 s (subset_convexHull ℝ S hs))
    exact mem_convexHull_maximizers (ℓ : E →ₗ[ℝ] ℝ) hc hx.1 hxc

/-- The left end point of a segment is an extreme point of the segment. -/
theorem left_mem_extremePoints_segment {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    a ∈ (segment ℝ a b).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨left_mem_segment ℝ a b, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hmem
  by_cases hab : b = a
  · subst hab
    simpa using hx₁
  rw [segment_eq_image'] at hx₁ hx₂
  obtain ⟨t₁, ht₁, rfl⟩ := hx₁
  obtain ⟨t₂, ht₂, rfl⟩ := hx₂
  obtain ⟨α, β, hα, hβ, hαβ, h⟩ := hmem
  have h2 : (α * t₁ + β * t₂) • (b - a) = 0 := by
    have : α • (a + t₁ • (b - a)) + β • (a + t₂ • (b - a)) = (α + β) • a
        + (α * t₁ + β * t₂) • (b - a) := by
      simp only [smul_add, add_smul, mul_smul]
      abel
    rw [this, hαβ, one_smul] at h
    simpa using h
  have h3 : α * t₁ + β * t₂ = 0 := by
    rcases smul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hab
  have ht₁0 : t₁ = 0 := by
    have h4 : 0 ≤ β * t₂ := mul_nonneg hβ.le ht₂.1
    have h5 : α * t₁ ≤ 0 := by linarith
    have h6 : 0 ≤ α * t₁ := mul_nonneg hα.le ht₁.1
    have h7 : α * t₁ = 0 := le_antisymm h5 h6
    rcases mul_eq_zero.1 h7 with h | h
    · exact absurd h hα.ne'
    · exact h
  simp [ht₁0]

/-- If a segment is an exposed face of the convex hull of `S`, then there is a continuous linear
form that is greatest on `S` exactly along the segment, and both end points belong to `S`. -/
theorem exists_dual_of_isExposed_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {S : Set E} {a b : E}
    (h : IsExposed ℝ (convexHull ℝ S) (segment ℝ a b)) :
    a ∈ S ∧ b ∈ S ∧ ∃ ℓ : StrongDual ℝ E, (∀ s ∈ S, ℓ s ≤ ℓ a) ∧ ℓ b = ℓ a ∧
      ∀ s ∈ S, ℓ s = ℓ a → s ∈ segment ℝ a b := by
  have hext : IsExtreme ℝ (convexHull ℝ S) (segment ℝ a b) := h.isExtreme
  have ha : a ∈ S := extremePoints_convexHull_subset
    (hext.extremePoints_subset_extremePoints (left_mem_extremePoints_segment a b))
  have hb : b ∈ S := extremePoints_convexHull_subset
    (hext.extremePoints_subset_extremePoints
      (segment_symm ℝ b a ▸ left_mem_extremePoints_segment b a))
  obtain ⟨ℓ, hℓ⟩ := h ⟨a, left_mem_segment ℝ a b⟩
  have hmem : ∀ x, x ∈ segment ℝ a b ↔
      x ∈ convexHull ℝ S ∧ ∀ y ∈ convexHull ℝ S, ℓ y ≤ ℓ x := fun x => by
    constructor
    · intro hx
      rw [hℓ] at hx
      exact hx
    · intro hx
      rw [hℓ]
      exact hx
  have hamax := ((hmem a).1 (left_mem_segment ℝ a b)).2
  have hbmax := ((hmem b).1 (right_mem_segment ℝ a b)).2
  refine ⟨ha, hb, ℓ, fun s hs => hamax s (subset_convexHull ℝ S hs), ?_, fun s hs hsa => ?_⟩
  · exact le_antisymm (hamax b (subset_convexHull ℝ S hb)) (hbmax a (subset_convexHull ℝ S ha))
  · exact (hmem s).2 ⟨subset_convexHull ℝ S hs, fun y hy => hsa ▸ hamax y hy⟩

/-- The continuous linear form `(x, y) ↦ α * x + β * y` on the real plane. -/
noncomputable def dual (α β : ℝ) : StrongDual ℝ (ℝ × ℝ) :=
  α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The value of the linear form `dual α β` at a point of the plane. -/
theorem dual_apply (α β : ℝ) (p : ℝ × ℝ) : dual α β p = α * p.1 + β * p.2 := by
  simp [dual]

/-- Every continuous linear form on the real plane is `(x, y) ↦ α * x + β * y` for its values
`α` at `(1, 0)` and `β` at `(0, 1)`. -/
theorem strongDual_apply (ℓ : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) :
    ℓ p = ℓ (1, 0) * p.1 + ℓ (0, 1) * p.2 := by
  have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul]
  simp [mul_comm]

/-- A segment with end points `a` and `b` is an exposed face of the convex hull of a set `S` of
points of the real plane exactly when `a` and `b` lie in `S` and some linear form
`(x, y) ↦ α * x + β * y` is greatest on `S` at `a` and `b`, all points of `S` where it is greatest
lying on the segment. -/
theorem isExposed_convexHull_segment_iff {S : Set (ℝ × ℝ)} {a b : ℝ × ℝ} :
    IsExposed ℝ (convexHull ℝ S) (segment ℝ a b) ↔
      a ∈ S ∧ b ∈ S ∧ ∃ α β : ℝ, (∀ s ∈ S, α * s.1 + β * s.2 ≤ α * a.1 + β * a.2) ∧
        α * b.1 + β * b.2 = α * a.1 + β * a.2 ∧
        ∀ s ∈ S, α * s.1 + β * s.2 = α * a.1 + β * a.2 → s ∈ segment ℝ a b := by
  constructor
  · intro h
    obtain ⟨ha, hb, ℓ, h1, h2, h3⟩ := exists_dual_of_isExposed_segment h
    refine ⟨ha, hb, ℓ (1, 0), ℓ (0, 1), fun s hs => ?_, ?_, fun s hs hsa => h3 s hs ?_⟩
    · rw [← strongDual_apply, ← strongDual_apply]
      exact h1 s hs
    · rw [← strongDual_apply, ← strongDual_apply]
      exact h2
    · rw [strongDual_apply ℓ s, strongDual_apply ℓ a]
      exact hsa
  · rintro ⟨ha, hb, α, β, h1, h2, h3⟩
    have hface : convexHull ℝ {s ∈ S | dual α β s = dual α β a} = segment ℝ a b := by
      apply Subset.antisymm
      · refine convexHull_min (fun s hs => h3 s hs.1 ?_) (convex_segment a b)
        have := hs.2
        rwa [dual_apply, dual_apply] at this
      · rw [← convexHull_pair]
        refine convexHull_mono ?_
        rintro x (rfl | rfl)
        · exact ⟨ha, rfl⟩
        · exact ⟨hb, by rw [dual_apply, dual_apply]; exact h2⟩
    rw [← hface]
    refine isExposed_convexHull_maximizers (dual α β) (fun s hs => ?_) ⟨a, ha, rfl⟩
    rw [dual_apply, dual_apply]
    exact h1 s hs

/-- A point of the real plane lies on the segment from `a` to `b` exactly when it is
`a + t (b - a)` for some `t` between `0` and `1`, coordinate by coordinate. -/
theorem mem_segment_iff {a b s : ℝ × ℝ} :
    s ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ s.1 = a.1 + t * (b.1 - a.1) ∧
      s.2 = a.2 + t * (b.2 - a.2) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by simp, by simp⟩
  · rintro ⟨t, h0, h1, e1, e2⟩
    refine ⟨t, ⟨h0, h1⟩, ?_⟩
    ext
    · simp [e1]
    · simp [e2]

end PlaneConvex


end

section

/-!
## Edges of lattice polygons

For a finite set `F` of points of the integer lattice `ℤ × ℤ`, the segment joining two distinct
points `a` and `b` is an exposed face of the convex hull of `F` in the real plane exactly when
`a` and `b` belong to `F`, the whole of `F` lies on one side of the line through `a` and `b`, and
the points of `F` on that line lie between `a` and `b`.  These conditions are inequalities between
integers, so they can be decided; this is how the sides of explicit Newton polygons are computed
in the tests.
-/

open Set

namespace PlaneConvex

/-- The point of the real plane with the coordinates of an integer lattice point. -/
def toReal (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- Distinct lattice points give distinct points of the real plane. -/
theorem toReal_injective : Function.Injective toReal := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toReal, Prod.mk.injEq] at h
  ext
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- The cross product of `b - a` and `s - a`: it is positive when `s` lies to the left of the
oriented line from `a` to `b`, negative to the right, and zero on the line. -/
def cross (a b s : ℤ × ℤ) : ℤ := (b.1 - a.1) * (s.2 - a.2) - (b.2 - a.2) * (s.1 - a.1)

/-- The scalar product of `s - a` and `b - a`. -/
def dot (a b s : ℤ × ℤ) : ℤ := (s.1 - a.1) * (b.1 - a.1) + (s.2 - a.2) * (b.2 - a.2)

/-- The decidable test for the segment from `a` to `b` to be an edge of the convex hull of a finite
set `F` of lattice points: both ends lie in `F`, all of `F` lies on one side of the line through
them, and the points of `F` on that line lie between them. -/
def IsEdge (F : Finset (ℤ × ℤ)) (a b : ℤ × ℤ) : Prop :=
  a ∈ F ∧ b ∈ F ∧ ((∀ s ∈ F, 0 ≤ cross a b s) ∨ (∀ s ∈ F, cross a b s ≤ 0)) ∧
    ∀ s ∈ F, cross a b s = 0 → 0 ≤ dot a b s ∧ dot a b s ≤ dot a b b

/-- The test `IsEdge` is decidable: it consists of finitely many comparisons of integers. -/
instance (F : Finset (ℤ × ℤ)) (a b : ℤ × ℤ) : Decidable (IsEdge F a b) := by
  unfold IsEdge
  infer_instance

/-- A lattice point `s` lies on the segment joining two distinct lattice points `a` and `b` exactly
when it is on the line through them and its scalar product with `b - a`, taken from `a`, lies
between `0` and that of `b`. -/
theorem mem_segment_toReal_iff {a b s : ℤ × ℤ} (hab : a ≠ b) :
    toReal s ∈ segment ℝ (toReal a) (toReal b) ↔
      cross a b s = 0 ∧ 0 ≤ dot a b s ∧ dot a b s ≤ dot a b b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨s1, s2⟩ := s
  have hd : (0 : ℝ) < ((b1 : ℝ) - a1) ^ 2 + ((b2 : ℝ) - a2) ^ 2 := by
    by_contra hneg
    have h0 : ((b1 : ℝ) - a1) ^ 2 + ((b2 : ℝ) - a2) ^ 2 = 0 :=
      le_antisymm (not_lt.1 hneg) (by positivity)
    have h1 : (b1 : ℝ) - a1 = 0 := by nlinarith [sq_nonneg ((b1 : ℝ) - a1), sq_nonneg ((b2 : ℝ) - a2)]
    have h2 : (b2 : ℝ) - a2 = 0 := by nlinarith [sq_nonneg ((b1 : ℝ) - a1), sq_nonneg ((b2 : ℝ) - a2)]
    apply hab
    ext
    · simp only
      have : (a1 : ℝ) = b1 := by linarith
      exact_mod_cast this
    · simp only
      have : (a2 : ℝ) = b2 := by linarith
      exact_mod_cast this
  rw [mem_segment_iff]
  simp only [toReal, cross, dot]
  constructor
  · rintro ⟨t, h0, h1, e1, e2⟩
    have e1' : (s1 : ℝ) - a1 = t * (b1 - a1) := by linarith
    have e2' : (s2 : ℝ) - a2 = t * (b2 - a2) := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have : ((b1 : ℝ) - a1) * (s2 - a2) - (b2 - a2) * (s1 - a1) = 0 := by
        rw [e1', e2']; ring
      exact_mod_cast this
    · have : (0 : ℝ) ≤ (s1 - a1) * (b1 - a1) + (s2 - a2) * (b2 - a2) := by
        rw [e1', e2']
        have : t * ((b1 : ℝ) - a1) * (b1 - a1) + t * (b2 - a2) * (b2 - a2)
            = t * (((b1 : ℝ) - a1) ^ 2 + ((b2 : ℝ) - a2) ^ 2) := by ring
        rw [this]
        positivity
      exact_mod_cast this
    · have : ((s1 : ℝ) - a1) * (b1 - a1) + (s2 - a2) * (b2 - a2)
          ≤ ((b1 : ℝ) - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2) := by
        rw [e1', e2']
        nlinarith
      exact_mod_cast this
  · rintro ⟨hc, h0, h1⟩
    have hc' : ((b1 : ℝ) - a1) * (s2 - a2) - (b2 - a2) * (s1 - a1) = 0 := by exact_mod_cast hc
    have h0' : (0 : ℝ) ≤ (s1 - a1) * (b1 - a1) + (s2 - a2) * (b2 - a2) := by exact_mod_cast h0
    have h1' : ((s1 : ℝ) - a1) * (b1 - a1) + (s2 - a2) * (b2 - a2)
          ≤ ((b1 : ℝ) - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2) := by exact_mod_cast h1
    have hne : ((b1 : ℝ) - a1) ^ 2 + ((b2 : ℝ) - a2) ^ 2 ≠ 0 := hd.ne'
    have ht : (((s1 : ℝ) - a1) * (b1 - a1) + (s2 - a2) * (b2 - a2)) /
        (((b1 : ℝ) - a1) ^ 2 + ((b2 : ℝ) - a2) ^ 2) * (((b1 : ℝ) - a1) ^ 2 + ((b2 : ℝ) - a2) ^ 2)
        = ((s1 : ℝ) - a1) * (b1 - a1) + (s2 - a2) * (b2 - a2) := div_mul_cancel₀ _ hne
    refine ⟨(((s1 : ℝ) - a1) * (b1 - a1) + (s2 - a2) * (b2 - a2)) /
        (((b1 : ℝ) - a1) ^ 2 + ((b2 : ℝ) - a2) ^ 2), div_nonneg h0' hd.le, ?_, ?_, ?_⟩
    · rw [div_le_one hd]
      nlinarith
    · apply mul_right_cancel₀ hne
      linear_combination (-((b2 : ℝ) - a2)) * hc' - ((b1 : ℝ) - a1) * ht
    · apply mul_right_cancel₀ hne
      linear_combination ((b1 : ℝ) - a1) * hc' - ((b2 : ℝ) - a2) * ht

/-- The segment joining two distinct lattice points is an exposed face of the convex hull of a
finite set of lattice points exactly when the decidable test `IsEdge` holds. -/
theorem isExposed_iff_isEdge {F : Finset (ℤ × ℤ)} {a b : ℤ × ℤ} (hab : a ≠ b) :
    IsExposed ℝ (convexHull ℝ (toReal '' (F : Set (ℤ × ℤ)))) (segment ℝ (toReal a) (toReal b)) ↔
      IsEdge F a b := by
  have hd : (0 : ℝ) < ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by
    by_contra hneg
    have h0 : ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 = 0 :=
      le_antisymm (not_lt.1 hneg) (by positivity)
    have h1 : (b.1 : ℝ) - a.1 = 0 := by
      nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
    have h2 : (b.2 : ℝ) - a.2 = 0 := by
      nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
    apply hab
    ext
    · have : (a.1 : ℝ) = b.1 := by linarith
      exact_mod_cast this
    · have : (a.2 : ℝ) = b.2 := by linarith
      exact_mod_cast this
  have hcross : ∀ s : ℤ × ℤ, ((cross a b s : ℤ) : ℝ) =
      ((b.1 : ℝ) - a.1) * (s.2 - a.2) - (b.2 - a.2) * (s.1 - a.1) := by
    intro s
    simp only [cross]
    push_cast
    ring
  rw [isExposed_convexHull_segment_iff]
  constructor
  · rintro ⟨ha, hb, α, β, h1, h2, h3⟩
    have ha' : a ∈ F := by
      obtain ⟨x, hx, hxa⟩ := ha
      rwa [← toReal_injective hxa]
    have hb' : b ∈ F := by
      obtain ⟨x, hx, hxb⟩ := hb
      rwa [← toReal_injective hxb]
    simp only [toReal] at h1 h2 h3
    -- the linear form is a multiple `lam` of the normal form of the segment
    obtain ⟨lam, hlamD⟩ : ∃ lam : ℝ, lam * (((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2) =
        β * ((b.1 : ℝ) - a.1) - α * ((b.2 : ℝ) - a.2) := ⟨_, div_mul_cancel₀ _ hd.ne'⟩
    have hα : α = -lam * ((b.2 : ℝ) - a.2) := by
      apply mul_right_cancel₀ hd.ne'
      linear_combination ((b.2 : ℝ) - a.2) * hlamD + ((b.1 : ℝ) - a.1) * h2
    have hβ : β = lam * ((b.1 : ℝ) - a.1) := by
      apply mul_right_cancel₀ hd.ne'
      linear_combination (-((b.1 : ℝ) - a.1)) * hlamD + ((b.2 : ℝ) - a.2) * h2
    have key : ∀ s : ℤ × ℤ, α * (s.1 : ℝ) + β * (s.2 : ℝ) - (α * (a.1 : ℝ) + β * (a.2 : ℝ)) =
        lam * (cross a b s : ℤ) := by
      intro s
      rw [hcross, hα, hβ]
      ring
    have hle : ∀ s ∈ F, lam * ((cross a b s : ℤ) : ℝ) ≤ 0 := by
      intro s hs
      have := h1 (toReal s) ⟨s, hs, rfl⟩
      simp only [toReal] at this
      rw [← key]
      linarith
    have hseg : ∀ s ∈ F, cross a b s = 0 → 0 ≤ dot a b s ∧ dot a b s ≤ dot a b b := by
      intro s hs hc
      have hmem := h3 (toReal s) ⟨s, hs, rfl⟩ (by
        have := key s
        rw [hc] at this
        simp only [toReal]
        simp only [Int.cast_zero, mul_zero] at this
        linarith)
      exact ((mem_segment_toReal_iff hab).1 hmem).2
    refine ⟨ha', hb', ?_, hseg⟩
    rcases lt_trichotomy lam 0 with hneg | hzero | hpos
    · left
      intro s hs
      have := hle s hs
      have h' : (0 : ℝ) ≤ ((cross a b s : ℤ) : ℝ) := by nlinarith
      exact_mod_cast h'
    · left
      intro s hs
      have hmem := h3 (toReal s) ⟨s, hs, rfl⟩ (by
        have := key s
        rw [hzero] at this
        simp only [toReal]
        linarith)
      exact ((mem_segment_toReal_iff hab).1 hmem).1.ge
    · right
      intro s hs
      have := hle s hs
      have h' : ((cross a b s : ℤ) : ℝ) ≤ 0 := by nlinarith
      exact_mod_cast h'
  · rintro ⟨ha, hb, hside, hseg⟩
    refine ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
    rcases hside with hside | hside
    · refine ⟨(b.2 : ℝ) - a.2, -((b.1 : ℝ) - a.1), ?_, ?_, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩
        have h' : (0 : ℝ) ≤ ((cross a b s : ℤ) : ℝ) := by exact_mod_cast hside s hs
        rw [hcross] at h'
        simp only [toReal]
        linarith
      · simp only [toReal]
        ring
      · rintro _ ⟨s, hs, rfl⟩ heq
        simp only [toReal] at heq
        have hc : ((cross a b s : ℤ) : ℝ) = 0 := by
          rw [hcross]
          linarith
        have hc' : cross a b s = 0 := by exact_mod_cast hc
        exact (mem_segment_toReal_iff hab).2 ⟨hc', hseg s hs hc'⟩
    · refine ⟨-((b.2 : ℝ) - a.2), (b.1 : ℝ) - a.1, ?_, ?_, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩
        have h' : ((cross a b s : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hside s hs
        rw [hcross] at h'
        simp only [toReal]
        linarith
      · simp only [toReal]
        ring
      · rintro _ ⟨s, hs, rfl⟩ heq
        simp only [toReal] at heq
        have hc : ((cross a b s : ℤ) : ℝ) = 0 := by
          rw [hcross]
          linarith
        have hc' : cross a b s = 0 := by exact_mod_cast hc
        exact (mem_segment_toReal_iff hab).2 ⟨hc', hseg s hs hc'⟩

/-- The ordered pairs of distinct points of `F` that span an edge of the convex hull of `F`. -/
def edges (F : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (F ×ˢ F).filter fun q => q.1 ≠ q.2 ∧ IsEdge F q.1 q.2

/-- A pair of distinct lattice points spans an edge of the hull of `F` exactly when it is listed in
`edges F`. -/
theorem mem_edges {F : Finset (ℤ × ℤ)} {a b : ℤ × ℤ} :
    (a, b) ∈ edges F ↔ a ≠ b ∧ IsEdge F a b := by
  simp only [edges, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.2.1, h.2.2.1⟩, h⟩⟩

end PlaneConvex


end

section

/-!
## Exponent pairs of polynomials in two variables

The monomial `X 0 ^ i * X 1 ^ j` of `MvPolynomial (Fin 2) R` has the exponent vector
`PlaneConvex.exp2 i j`.  The image of the support of a polynomial in the real plane is described
through the coefficients at these vectors, so that the exponent pairs of an explicit polynomial can
be listed by computing coefficients.  These lemmas serve the tests of Newton polygons.
-/

open MvPolynomial

namespace PlaneConvex

/-- The exponent vector of the monomial `X 0 ^ i * X 1 ^ j` in two variables. -/
noncomputable def exp2 (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

/-- The exponent of `X 0` in `exp2 i j` is `i`. -/
@[simp] theorem exp2_apply_zero (i j : ℕ) : exp2 i j 0 = i := by simp [exp2]

/-- The exponent of `X 1` in `exp2 i j` is `j`. -/
@[simp] theorem exp2_apply_one (i j : ℕ) : exp2 i j 1 = j := by simp [exp2]

/-- Two exponent vectors `exp2 i j` agree exactly when both exponents agree. -/
theorem exp2_eq_iff {i j i' j' : ℕ} : exp2 i j = exp2 i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every exponent vector in two variables is `exp2` of its two exponents. -/
theorem eq_exp2 (e : Fin 2 →₀ ℕ) : e = exp2 (e 0) (e 1) := by
  ext k
  fin_cases k <;> simp

variable {R : Type*} [CommSemiring R]

/-- The product `X 0 ^ a * X 1 ^ b` is the monomial with exponent vector `exp2 a b`. -/
theorem X0_pow_mul_X1_pow (a b : ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) = monomial (exp2 a b) 1 := by
  rw [exp2, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

/-- The coefficient of `X 0 ^ i * X 1 ^ j` in `X 0 ^ a * X 1 ^ b` is `1` if the exponents agree and
`0` otherwise. -/
theorem coeff_exp2_mul_pow (i j a b : ℕ) :
    coeff (exp2 i j) (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) R) =
      if a = i ∧ b = j then 1 else 0 := by
  rw [X0_pow_mul_X1_pow, coeff_monomial]
  simp only [exp2_eq_iff]

/-- The exponent pairs of a polynomial in two variables as a finite set of lattice points: the
pairs `(i, j)` for which the coefficient of `X 0 ^ i * X 1 ^ j` is not zero. -/
noncomputable def expPairs (p : MvPolynomial (Fin 2) R) : Finset (ℤ × ℤ) :=
  p.support.image fun e => ((e 0 : ℤ), (e 1 : ℤ))

/-- A lattice point is an exponent pair of `p` exactly when it is `(i, j)` for natural numbers
`i` and `j` with the coefficient of `X 0 ^ i * X 1 ^ j` in `p` not zero. -/
theorem mem_expPairs {p : MvPolynomial (Fin 2) R} {q : ℤ × ℤ} :
    q ∈ expPairs p ↔ ∃ i j : ℕ, coeff (exp2 i j) p ≠ 0 ∧ q = ((i : ℤ), (j : ℤ)) := by
  simp only [expPairs, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨e 0, e 1, ?_, rfl⟩
    rw [← eq_exp2]
    exact mem_support_iff.1 he
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨exp2 i j, mem_support_iff.2 h, by simp⟩

/-- The points of the real plane attached to the support of `p` are the exponent pairs of `p`. -/
theorem image_support_eq (p : MvPolynomial (Fin 2) R) :
    (fun e : Fin 2 →₀ ℕ => ((e 0 : ℝ), (e 1 : ℝ))) '' (p.support : Set (Fin 2 →₀ ℕ)) =
      toReal '' (expPairs p : Set (ℤ × ℤ)) := by
  ext q
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨((e 0 : ℤ), (e 1 : ℤ)), ?_, by simp [toReal]⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨e, he, rfl⟩)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨e, he, by simp [toReal]⟩

/-- The segment joining two lattice points `u ≠ v` is an exposed face of the convex hull of the
points of the real plane attached to the support of `p` exactly when the pair `(u, v)` is listed
among the edges of the hull of the exponent pairs of `p`. -/
theorem ne_and_isExposed_iff_mem_edges (p : MvPolynomial (Fin 2) R) (u v : ℤ × ℤ) :
    (u ≠ v ∧ IsExposed ℝ
      (convexHull ℝ
        ((fun e : Fin 2 →₀ ℕ => ((e 0 : ℝ), (e 1 : ℝ))) '' (p.support : Set (Fin 2 →₀ ℕ))))
      (segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) (((v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ))) ↔
      (u, v) ∈ edges (expPairs p) := by
  rw [image_support_eq, mem_edges]
  exact and_congr_right fun h => isExposed_iff_isEdge h

/-- The segment joining two lattice points `u ≠ v` is an exposed face of the convex hull of the
points of the real plane attached to the support of `p` exactly when `u` and `v` are exponent
pairs of `p`, the cross products of `v - u` with the vectors from `u` to the exponent pairs all
have the same sign, and the exponent pairs on the line through `u` and `v` lie between `u` and
`v`. -/
theorem ne_and_isExposed_iff_forall_support (p : MvPolynomial (Fin 2) R) (u v : ℤ × ℤ) :
    (u ≠ v ∧ IsExposed ℝ
      (convexHull ℝ
        ((fun e : Fin 2 →₀ ℕ => ((e 0 : ℝ), (e 1 : ℝ))) '' (p.support : Set (Fin 2 →₀ ℕ))))
      (segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) (((v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ))) ↔
      u ≠ v ∧ (∃ e ∈ p.support, ((e 0 : ℤ), (e 1 : ℤ)) = u) ∧
        (∃ e ∈ p.support, ((e 0 : ℤ), (e 1 : ℤ)) = v) ∧
        ((∀ e ∈ p.support, 0 ≤ (v.1 - u.1) * (e 1 - u.2) - (v.2 - u.2) * (e 0 - u.1)) ∨
          ∀ e ∈ p.support, (v.1 - u.1) * (e 1 - u.2) - (v.2 - u.2) * (e 0 - u.1) ≤ 0) ∧
        ∀ e ∈ p.support, (v.1 - u.1) * (e 1 - u.2) - (v.2 - u.2) * (e 0 - u.1) = 0 →
          0 ≤ (e 0 - u.1) * (v.1 - u.1) + (e 1 - u.2) * (v.2 - u.2) ∧
            (e 0 - u.1) * (v.1 - u.1) + (e 1 - u.2) * (v.2 - u.2) ≤
              (v.1 - u.1) * (v.1 - u.1) + (v.2 - u.2) * (v.2 - u.2) := by
  rw [image_support_eq]
  refine and_congr_right fun h => (isExposed_iff_isEdge h).trans ?_
  simp only [IsEdge, expPairs, Finset.forall_mem_image, cross, dot]
  simp only [Finset.mem_image]

/-- The coefficient of `X 0 ^ i * X 1 ^ j` in a polynomial written as a list of terms
`c * X 0 ^ a * X 1 ^ b` is the sum of the coefficients `c` of the terms with `(a, b) = (i, j)`. -/
theorem coeff_list_sum (L : List (ℕ × ℕ × R)) (i j : ℕ) :
    coeff (exp2 i j) (L.map fun t => C t.2.2 * (X 0 ^ t.1 * X 1 ^ t.2.1)).sum =
      (L.map fun t => if t.1 = i ∧ t.2.1 = j then t.2.2 else 0).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.sum_cons, coeff_add, ih, List.map_cons, List.sum_cons, coeff_C_mul,
      coeff_exp2_mul_pow]
    split_ifs <;> simp

/-- The exponent pairs of a polynomial written as a list of terms `c * X 0 ^ a * X 1 ^ b` with
pairwise distinct exponent pairs and coefficients different from zero are the pairs `(a, b)` of
the list. -/
theorem expPairs_eq_of_list {p : MvPolynomial (Fin 2) R} (L : List (ℕ × ℕ × R))
    (hp : p = (L.map fun t => C t.2.2 * (X 0 ^ t.1 * X 1 ^ t.2.1)).sum)
    (hnd : (L.map fun t => (t.1, t.2.1)).Nodup) (hne : ∀ t ∈ L, t.2.2 ≠ 0) :
    expPairs p = (L.map fun t => ((t.1 : ℤ), (t.2.1 : ℤ))).toFinset := by
  have key : ∀ (L : List (ℕ × ℕ × R)), (L.map fun t => (t.1, t.2.1)).Nodup →
      (∀ t ∈ L, t.2.2 ≠ 0) → ∀ i j : ℕ,
      ((L.map fun t => if t.1 = i ∧ t.2.1 = j then t.2.2 else 0).sum ≠ 0 ↔
        (i, j) ∈ L.map fun t => (t.1, t.2.1)) := by
    intro L
    induction L with
    | nil => intro _ _ i j; simp
    | cons t L ih =>
      intro hnd hne i j
      rw [List.map_cons, List.nodup_cons] at hnd
      have ih' := ih hnd.2 (fun s hs => hne s (List.mem_cons_of_mem _ hs)) i j
      rw [List.map_cons, List.sum_cons, List.map_cons, List.mem_cons]
      by_cases h : t.1 = i ∧ t.2.1 = j
      · have hnot : (i, j) ∉ L.map fun t => (t.1, t.2.1) := by
          rw [← h.1, ← h.2]
          exact hnd.1
        have hzero : (L.map fun t => if t.1 = i ∧ t.2.1 = j then t.2.2 else 0).sum = 0 := by
          by_contra hcon
          exact hnot (ih'.1 hcon)
        rw [if_pos h, hzero, add_zero]
        constructor
        · intro _
          left
          rw [← h.1, ← h.2]
        · intro _
          exact hne t List.mem_cons_self
      · rw [if_neg h, zero_add, ih']
        constructor
        · intro hmem
          exact Or.inr hmem
        · rintro (heq | hmem)
          · exact absurd ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩ h
          · exact hmem
  ext q
  rw [mem_expPairs, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, j, hcoeff, rfl⟩
    rw [hp, coeff_list_sum, key L hnd hne i j, List.mem_map] at hcoeff
    obtain ⟨t, ht, heq⟩ := hcoeff
    refine ⟨t, ht, ?_⟩
    rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.1, t.2.1, ?_, rfl⟩
    rw [hp, coeff_list_sum, key L hnd hne t.1 t.2.1, List.mem_map]
    exact ⟨t, ht, rfl⟩

end PlaneConvex


end

section

/-!
## Exponent pairs of explicit polynomials

The exponent pairs, and the edges of their convex hulls, of the polynomials used in the tests of
Newton polygons: `X 0 - 1` (the A-polynomial of the unknot), `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)` (the
trefoil with its abelian factor), the polynomial of the figure-eight knot with its abelian factor,
the square `(1 + X 0) * (1 + X 1)`, and `1 + X 0 + X 0 ^ 2`, whose exponent pairs
are collinear.
-/

open MvPolynomial

namespace PlaneConvex

/-- The exponent pairs of `X 0 - 1` are `(0, 0)` and `(1, 0)`. -/
theorem expPairs_X_sub_one :
    expPairs (X 0 - 1 : MvPolynomial (Fin 2) ℤ) = {(0, 0), (1, 0)} := by
  refine (expPairs_eq_of_list [(0, 0, -1), (1, 0, 1)] ?_ (by decide) (by decide)).trans (by decide)
  simp
  ring

/-- The exponent pairs of `X 0 * X 1 ^ 6 + 1` are `(0, 0)` and `(1, 6)`. -/
theorem expPairs_trefoil_factor :
    expPairs (X 0 * X 1 ^ 6 + 1 : MvPolynomial (Fin 2) ℤ) = {(0, 0), (1, 6)} := by
  refine (expPairs_eq_of_list [(0, 0, 1), (1, 6, 1)] ?_ (by decide) (by decide)).trans (by decide)
  simp
  ring

/-- The exponent pairs of `(X 0 - 1) * (X 0 * X 1 ^ 6 + 1)` are the corners of a parallelogram. -/
theorem expPairs_trefoil :
    expPairs ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1) : MvPolynomial (Fin 2) ℤ) =
      {(0, 0), (1, 0), (1, 6), (2, 6)} := by
  refine (expPairs_eq_of_list [(0, 0, -1), (1, 0, 1), (1, 6, -1), (2, 6, 1)] ?_ (by decide)
    (by decide)).trans (by decide)
  simp
  ring

/-- The twelve exponent pairs of the polynomial of the figure-eight knot multiplied by the abelian
factor `X 0 - 1`. -/
theorem expPairs_figureEight :
    expPairs ((X 0 - 1) *
      (X 0 * (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) - X 0 ^ 2 * X 1 ^ 4 - X 1 ^ 4) :
      MvPolynomial (Fin 2) ℤ) =
      {(0, 4), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8),
        (3, 4)} := by
  refine (expPairs_eq_of_list [(0, 4, 1), (1, 0, -1), (1, 2, 1), (1, 4, 1), (1, 6, 1), (1, 8, -1),
    (2, 0, 1), (2, 2, -1), (2, 4, -1), (2, 6, -1), (2, 8, 1), (3, 4, -1)] ?_ (by decide)
    (by decide)).trans (by decide)
  simp
  ring

/-- The exponent pairs of `(1 + X 0) * (1 + X 1)` are the corners of the unit square. -/
theorem expPairs_square :
    expPairs ((1 + X 0) * (1 + X 1) : MvPolynomial (Fin 2) ℤ) =
      {(0, 0), (1, 0), (0, 1), (1, 1)} := by
  refine (expPairs_eq_of_list [(0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)] ?_ (by decide)
    (by decide)).trans (by decide)
  simp
  ring

/-- The exponent pairs of `1 + X 0 + X 0 ^ 2` are three collinear points. -/
theorem expPairs_collinear :
    expPairs (1 + X 0 + X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = {(0, 0), (1, 0), (2, 0)} := by
  refine (expPairs_eq_of_list [(0, 0, 1), (1, 0, 1), (2, 0, 1)] ?_ (by decide)
    (by decide)).trans (by decide)
  simp
  ring

/-- The hull of `(0, 0)` and `(1, 0)` has one edge, listed in both directions. -/
theorem edges_X_sub_one :
    edges {(0, 0), (1, 0)} = {((0, 0), (1, 0)), ((1, 0), (0, 0))} := by
  decide

/-- The four edges of the parallelogram with corners `(0, 0)`, `(1, 0)`, `(2, 6)`, `(1, 6)`. -/
theorem edges_trefoil :
    edges {(0, 0), (1, 0), (1, 6), (2, 6)} =
      {((0, 0), (1, 0)), ((1, 0), (0, 0)), ((1, 0), (2, 6)), ((2, 6), (1, 0)),
        ((2, 6), (1, 6)), ((1, 6), (2, 6)), ((1, 6), (0, 0)), ((0, 0), (1, 6))} := by
  decide

/-- The six edges of the hexagon with corners `(0, 4)`, `(1, 0)`, `(2, 0)`, `(3, 4)`, `(2, 8)`,
`(1, 8)`. -/
theorem edges_figureEight :
    edges {(0, 4), (1, 0), (1, 2), (1, 4), (1, 6), (1, 8), (2, 0), (2, 2), (2, 4), (2, 6), (2, 8),
        (3, 4)} =
      {((0, 4), (1, 0)), ((1, 0), (0, 4)), ((1, 0), (2, 0)), ((2, 0), (1, 0)),
        ((2, 0), (3, 4)), ((3, 4), (2, 0)), ((3, 4), (2, 8)), ((2, 8), (3, 4)),
        ((2, 8), (1, 8)), ((1, 8), (2, 8)), ((1, 8), (0, 4)), ((0, 4), (1, 8))} := by
  decide

/-- The four edges of the unit square. -/
theorem edges_square :
    edges {(0, 0), (1, 0), (0, 1), (1, 1)} =
      {((0, 0), (1, 0)), ((1, 0), (0, 0)), ((1, 0), (1, 1)), ((1, 1), (1, 0)),
        ((1, 1), (0, 1)), ((0, 1), (1, 1)), ((0, 1), (0, 0)), ((0, 0), (0, 1))} := by
  decide

/-- Three collinear points span one edge, joining the two outer points. -/
theorem edges_collinear :
    edges {(0, 0), (1, 0), (2, 0)} = {((0, 0), (2, 0)), ((2, 0), (0, 0))} := by
  decide

end PlaneConvex


end
