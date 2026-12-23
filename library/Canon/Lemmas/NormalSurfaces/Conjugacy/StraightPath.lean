/-
Straight paths in a subset of a vector space and the values a path transport takes on them.
-/
import Canon.Topology.PathTransport
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Homotopy.Path

/-!
# Straight paths

On a straight path inside a subset of a vector space the value of a path transport depends only
on the two ends, and inside a convex part the values compose along any three points.

* `IsStraight`, `exists_isStraight`: straight paths.
* `segVal`, `segVal_eq`, `segVal_mul`: the values on straight paths.
-/

open unitInterval

namespace NormalSurfaces.Conjugacy

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {X : Set E}

/-- The path runs along the segment of its ends at constant speed. -/
def IsStraight {x y : X} (γ : Path x y) : Prop :=
  ∀ t : I, (γ t : E) = (1 - (t : ℝ)) • (x : E) + (t : ℝ) • (y : E)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Two points joined by a segment inside `X` are joined by a straight path. -/
theorem exists_isStraight (x y : X) (h : segment ℝ (x : E) y ⊆ X) :
    ∃ γ : Path x y, IsStraight γ :=
  ⟨{ toFun := fun t => ⟨(1 - (t : ℝ)) • (x : E) + (t : ℝ) • (y : E),
        h ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩⟩
     continuous_toFun := by fun_prop
     source' := Subtype.ext (by simp)
     target' := Subtype.ext (by simp) }, fun _ => rfl⟩

/-- Paths with the same ends in one convex part of `X` are homotopic. -/
theorem homotopic_of_convex {K : Set E} (hK : Convex ℝ K) (hKX : K ⊆ X) {x y : X}
    {γ δ : Path x y} (hγ : ∀ t, (γ t : E) ∈ K) (hδ : ∀ t, (δ t : E) ∈ K) : γ.Homotopic δ :=
  ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (γ p.2 : E) + (p.1 : ℝ) • (δ p.2 : E),
        hKX (hK (hγ p.2) (hδ p.2) (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _))⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun t => Subtype.ext (by simp)
     map_one_left := fun t => Subtype.ext (by simp)
     prop' := fun s t ht => Subtype.ext (by
       rcases ht with rfl | rfl <;> simp [← add_smul]) }⟩

variable {G : Type*} [Group G]

open scoped Classical in
/-- The value of `hol` on the straight path from `a` to `b`, and one when there is none. -/
noncomputable def segVal (hol : PathTransport X G) (a b : E) : G :=
  if h : ∃ p : (x : X) × (y : X) × Path x y, (p.1 : E) = a ∧ (p.2.1 : E) = b ∧ IsStraight p.2.2
  then hol.toFun h.choose.2.2 else 1

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem segVal_eq (hol : PathTransport X G) {x y : X} {γ : Path x y}
    (hγ : IsStraight γ) : segVal hol (x : E) y = hol.toFun γ := by
  have h : ∃ p : (x : X) × (y : X) × Path x y, (p.1 : E) = (x : E) ∧ (p.2.1 : E) = (y : E) ∧
      IsStraight p.2.2 := ⟨⟨x, y, γ⟩, rfl, rfl, hγ⟩
  rw [segVal, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  revert h1 h2 h3
  generalize h.choose = p
  obtain ⟨x', y', δ⟩ := p
  intro h1 h2 h3
  obtain rfl : x' = x := Subtype.ext h1
  obtain rfl : y' = y := Subtype.ext h2
  exact congrArg hol.toFun (Path.ext (funext fun t => Subtype.ext ((h3 t).trans (hγ t).symm)))

variable {hol : PathTransport X G} {K : Set E}

theorem segVal_mul (hK : Convex ℝ K) (hKX : K ⊆ X) {a b c : E}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    segVal hol a b * segVal hol b c = segVal hol a c := by
  obtain ⟨γ, hγ⟩ := exists_isStraight ⟨a, hKX ha⟩ ⟨b, hKX hb⟩ ((hK.segment_subset ha hb).trans hKX)
  obtain ⟨δ, hδ⟩ := exists_isStraight ⟨b, hKX hb⟩ ⟨c, hKX hc⟩ ((hK.segment_subset hb hc).trans hKX)
  obtain ⟨ε, hε⟩ := exists_isStraight ⟨a, hKX ha⟩ ⟨c, hKX hc⟩ ((hK.segment_subset ha hc).trans hKX)
  rw [segVal_eq hol hγ, segVal_eq hol hδ, segVal_eq hol hε, ← hol.map_trans]
  have mem {x y : X} {η : Path x y} (hη : IsStraight η) (hx : (x : E) ∈ K) (hy : (y : E) ∈ K)
      (t : I) : (η t : E) ∈ K :=
    hη t ▸ hK hx hy (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  refine hol.map_homotopic (homotopic_of_convex hK hKX (fun t => ?_) (mem hε ha hc))
  rw [Path.trans_apply]
  split_ifs
  · exact mem hγ ha hb _
  · exact mem hδ hb hc _

theorem segVal_self (hK : Convex ℝ K) (hKX : K ⊆ X) {a : E}
    (ha : a ∈ K) : segVal hol a a = 1 :=
  mul_eq_left.1 (segVal_mul (hol := hol) hK hKX ha ha ha)

theorem segVal_mul_symm (hK : Convex ℝ K) (hKX : K ⊆ X) {a b : E}
    (ha : a ∈ K) (hb : b ∈ K) : segVal hol a b * segVal hol b a = 1 := by
  rw [segVal_mul hK hKX ha hb ha, segVal_self hK hKX ha]

end NormalSurfaces.Conjugacy
