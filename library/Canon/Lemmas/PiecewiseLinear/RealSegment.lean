/-
Simplicial complexes in the real line: a segment and a segment broken at an inner point.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Segments of the real line as simplicial complexes

* `Geometry.SimplicialComplex.realSegment a b`: the complex with the vertices `a < b` and the
  edge `[a, b]`; its underlying space is `Set.Icc a b`.
* `Geometry.SimplicialComplex.realBrokenSegment a b c`: the complex with the vertices
  `a < b < c` and the two edges `[a, b]` and `[b, c]`; its underlying space is `Set.Icc a c`.
* `Geometry.SimplicialComplex.realSegmentSq`: the homeomorphism `x ↦ x ^ 2` of the underlying
  space of `realSegment 0 1`.
-/

namespace Geometry.SimplicialComplex

open Set

/-- A finite set of reals inside `{p, q}` with `p ≠ q` is affinely independent. -/
theorem affineIndependent_of_subset_pair {p q : ℝ} (hpq : p ≠ q) {s : Finset ℝ}
    (hs : s ⊆ {p, q}) : AffineIndependent ℝ ((↑) : s → ℝ) := by
  have h := (affineIndependent_of_ne ℝ hpq).range
  refine h.mono fun x hx => ?_
  have hx' := hs (Finset.mem_coe.1 hx)
  rw [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- The convex hull of the pair `{a, b}` of reals with `a ≤ b` is the interval `[a, b]`. -/
theorem convexHull_coe_pair {a b : ℝ} (hab : a ≤ b) :
    convexHull ℝ (({a, b} : Finset ℝ) : Set ℝ) = Icc a b := by
  rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc hab]

/-- The convex hull of a finite set of reals inside `{a, b}`, `a ≤ b`, lies in `[a, b]`. -/
theorem convexHull_subset_Icc_of_subset_pair {a b : ℝ} (hab : a ≤ b) {s : Finset ℝ}
    (hs : s ⊆ {a, b}) : convexHull ℝ (s : Set ℝ) ⊆ Icc a b :=
  (convexHull_mono (Finset.coe_subset.2 hs)).trans (convexHull_coe_pair hab).subset

/-- If `p` lies in the convex hull of a finite set inside `{p, q}`, `p ≠ q`, then `p` is one
of its points. -/
theorem mem_of_mem_convexHull_of_subset_pair {p q : ℝ} (hpq : p ≠ q) {s : Finset ℝ}
    (hs : s ⊆ {p, q}) (h : p ∈ convexHull ℝ (s : Set ℝ)) : p ∈ s := by
  by_contra hp
  have hsub : (s : Set ℝ) ⊆ {q} := fun x hx => by
    have hx' := hs (Finset.mem_coe.1 hx)
    rw [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact absurd (Finset.mem_coe.1 hx) hp
    · rfl
  exact hpq (convexHull_min hsub (convex_singleton q) h)

/-- The simplicial complex in `ℝ` with the two vertices `a < b` and the edge `[a, b]`. -/
def realSegment (a b : ℝ) (hab : a < b) : SimplicialComplex ℝ ℝ where
  faces := {s | s.Nonempty ∧ s ⊆ {a, b}}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩
  indep := fun hs => affineIndependent_of_subset_pair hab.ne hs.2
  inter_subset_convexHull := fun hs ht =>
    (AffineIndependent.convexHull_inter (R := ℝ)
      (affineIndependent_of_subset_pair hab.ne (Finset.Subset.refl _)) hs.2 ht.2).ge

theorem mem_faces_realSegment {a b : ℝ} {hab : a < b} {s : Finset ℝ} :
    s ∈ (realSegment a b hab).faces ↔ s.Nonempty ∧ s ⊆ {a, b} :=
  Iff.rfl

/-- The edge `{a, b}` is a face of `realSegment a b`. -/
theorem pair_mem_faces_realSegment {a b : ℝ} (hab : a < b) :
    ({a, b} : Finset ℝ) ∈ (realSegment a b hab).faces :=
  ⟨⟨a, Finset.mem_insert_self a _⟩, Finset.Subset.refl _⟩

/-- The underlying space of `realSegment a b` is the interval `[a, b]`. -/
theorem space_realSegment {a b : ℝ} (hab : a < b) : (realSegment a b hab).space = Icc a b := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact convexHull_subset_Icc_of_subset_pair hab.le hs.2 hxs
  · exact mem_space_iff.2 ⟨{a, b}, pair_mem_faces_realSegment hab,
      (convexHull_coe_pair hab.le).ge hx⟩

/-- The simplicial complex in `ℝ` with the three vertices `a < b < c` and the two edges
`[a, b]` and `[b, c]`. -/
def realBrokenSegment (a b c : ℝ) (hab : a < b) (hbc : b < c) : SimplicialComplex ℝ ℝ where
  faces := {s | s.Nonempty ∧ (s ⊆ {a, b} ∨ s ⊆ {b, c})}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp hts.trans hts.trans⟩⟩
  indep := fun hs => hs.2.elim (affineIndependent_of_subset_pair hab.ne)
    (affineIndependent_of_subset_pair hbc.ne)
  inter_subset_convexHull := by
    have key : ∀ {s t : Finset ℝ}, s ⊆ {a, b} → t ⊆ {b, c} →
        convexHull ℝ (s : Set ℝ) ∩ convexHull ℝ (t : Set ℝ) ⊆ {b} := fun hs ht x hx =>
      le_antisymm (convexHull_subset_Icc_of_subset_pair hab.le hs hx.1).2
        (convexHull_subset_Icc_of_subset_pair hbc.le ht hx.2).1
    have mixed : ∀ {s t : Finset ℝ}, s ⊆ {a, b} → t ⊆ {b, c} →
        convexHull ℝ (s : Set ℝ) ∩ convexHull ℝ (t : Set ℝ) ⊆
          convexHull ℝ ((s : Set ℝ) ∩ (t : Set ℝ)) := fun {s t} hs ht x hx => by
      obtain rfl : x = b := key hs ht hx
      exact subset_convexHull ℝ _
        ⟨mem_of_mem_convexHull_of_subset_pair hab.ne' (Finset.pair_comm a x ▸ hs) hx.1,
          mem_of_mem_convexHull_of_subset_pair hbc.ne ht hx.2⟩
    rintro s t ⟨-, hs | hs⟩ ⟨-, ht | ht⟩
    · exact (AffineIndependent.convexHull_inter (R := ℝ)
        (affineIndependent_of_subset_pair hab.ne (Finset.Subset.refl _)) hs ht).ge
    · exact mixed hs ht
    · rw [inter_comm, inter_comm (s : Set ℝ)]
      exact mixed ht hs
    · exact (AffineIndependent.convexHull_inter (R := ℝ)
        (affineIndependent_of_subset_pair hbc.ne (Finset.Subset.refl _)) hs ht).ge

theorem mem_faces_realBrokenSegment {a b c : ℝ} {hab : a < b} {hbc : b < c} {s : Finset ℝ} :
    s ∈ (realBrokenSegment a b c hab hbc).faces ↔ s.Nonempty ∧ (s ⊆ {a, b} ∨ s ⊆ {b, c}) :=
  Iff.rfl

/-- The underlying space of `realBrokenSegment a b c` is the interval `[a, c]`. -/
theorem space_realBrokenSegment {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (realBrokenSegment a b c hab hbc).space = Icc a c := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, ⟨-, hs | hs⟩, hxs⟩ := mem_space_iff.1 hx
    · exact Icc_subset_Icc_right hbc.le (convexHull_subset_Icc_of_subset_pair hab.le hs hxs)
    · exact Icc_subset_Icc_left hab.le (convexHull_subset_Icc_of_subset_pair hbc.le hs hxs)
  · rcases le_total x b with hxb | hbx
    · exact mem_space_iff.2 ⟨{a, b}, ⟨⟨a, Finset.mem_insert_self a _⟩,
        Or.inl (Finset.Subset.refl _)⟩, (convexHull_coe_pair hab.le).ge ⟨hx.1, hxb⟩⟩
    · exact mem_space_iff.2 ⟨{b, c}, ⟨⟨b, Finset.mem_insert_self b _⟩,
        Or.inr (Finset.Subset.refl _)⟩, (convexHull_coe_pair hbc.le).ge ⟨hbx, hx.2⟩⟩

/-- The homeomorphism `x ↦ x ^ 2` of the interval `[0, 1]`. -/
noncomputable def sqIcc : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 where
  toFun x := ⟨(x : ℝ) ^ 2, sq_nonneg _, pow_le_one₀ x.2.1 x.2.2⟩
  invFun y := ⟨Real.sqrt y, Real.sqrt_nonneg _, Real.sqrt_le_one.2 y.2.2⟩
  left_inv x := Subtype.ext (Real.sqrt_sq x.2.1)
  right_inv y := Subtype.ext (Real.sq_sqrt y.2.1)
  continuous_toFun := (continuous_subtype_val.pow 2).subtype_mk _
  continuous_invFun := (Real.continuous_sqrt.comp continuous_subtype_val).subtype_mk _

/-- The homeomorphism `x ↦ x ^ 2` of the underlying space `[0, 1]` of the complex
`realSegment 0 1`. -/
noncomputable def realSegmentSq :
    (realSegment 0 1 zero_lt_one).space ≃ₜ (realSegment 0 1 zero_lt_one).space :=
  (Homeomorph.setCongr (space_realSegment zero_lt_one)).trans
    (sqIcc.trans (Homeomorph.setCongr (space_realSegment zero_lt_one).symm))

theorem coe_realSegmentSq (x : (realSegment 0 1 zero_lt_one).space) :
    (realSegmentSq x : ℝ) = (x : ℝ) ^ 2 :=
  rfl

end Geometry.SimplicialComplex
