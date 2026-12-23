import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Finite unions of convex sets have homology of finite type

A convex set is empty or contractible, and the intersection of two convex sets is convex.  By
induction on the number of sets, with the Mayer–Vietoris sequence for the step, a finite union
of relatively open convex subsets of a convex set has integral homology of finite type.

## Main results

* `AlgebraicTopology.isHomologyFinite_biUnion_of_inter`: the induction, for a class of open
  sets that is closed under intersection and whose members have homology of finite type.
* `AlgebraicTopology.isHomologyFinite_of_convex`: a convex set has homology of finite type.
* `AlgebraicTopology.isHomologyFinite_biUnion_convex_inter`: finitely many open convex sets,
  each cut down to a fixed convex set, have a union with homology of finite type.
* `AlgebraicTopology.isHomologyFinite_biUnion_ball_inter_range`: the case of open balls in the
  range of a model with corners, which is the shape of a compact piece of a chart of a manifold
  with boundary.
-/

universe u

open Set Topology

namespace AlgebraicTopology

section Induction

variable {Y : Type u} [TopologicalSpace Y]

/-- **The induction.**  Let `P` be a class of open subsets of a space that is closed under
intersection and whose members have homology of finite type below `1`.  Then the union of a
finite family of members of `P` has homology of finite type. -/
theorem isHomologyFinite_biUnion_of_inter {P : Set Y → Prop}
    (hinter : ∀ U V, P U → P V → P (U ∩ V)) (hopen : ∀ U, P U → IsOpen U)
    (hone : ∀ U, P U → IsHomologyFinite U 1) {ι : Type*} (t : Finset ι) (U : ι → Set Y)
    (hU : ∀ i ∈ t, P (U i)) : IsHomologyFinite ↥(⋃ i ∈ t, U i) (t.card + 1) := by
  classical
  induction t using Finset.induction_on generalizing U with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), U i) := ⟨fun x => by
      obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 x.2
      exact Finset.notMem_empty i hi⟩
    exact isHomologyFinite_of_isEmpty.mono (Nat.zero_le _)
  | insert a s ha ih =>
    have hB := ih U fun i hi => hU i (Finset.mem_insert_of_mem hi)
    have hI := ih (fun i => U a ∩ U i) fun i hi =>
      hinter _ _ (hU a (Finset.mem_insert_self a s)) (hU i (Finset.mem_insert_of_mem hi))
    rw [← inter_iUnion₂] at hI
    have hA := (hone _ (hU a (Finset.mem_insert_self a s))).mono (Nat.succ_le_succ s.card.zero_le)
    have h := (IsHomologyFinite.union_of_isOpen (hopen _ (hU a (Finset.mem_insert_self a s)))
      (isOpen_biUnion fun i hi => hopen _ (hU i (Finset.mem_insert_of_mem hi))) hA hB hI).1
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    exact h

end Induction

section Convex

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- A convex subset of a real topological vector space has homology of finite type below `1`:
it is empty or contractible. -/
theorem isHomologyFinite_of_convex {T : Set E} (hT : Convex ℝ T) : IsHomologyFinite T 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · have : IsEmpty ↥(∅ : Set E) := ⟨fun x => x.2⟩
    exact isHomologyFinite_of_isEmpty.mono zero_le_one
  · have := hT.contractibleSpace hne
    exact isHomologyFinite_of_contractibleSpace

/-- Let `S` be a convex subset of a real topological vector space and `O i`, for `i` in a finite
set `t`, open convex subsets.  Then the union of the sets `O i ∩ S` has homology of finite
type. -/
theorem isHomologyFinite_biUnion_convex_inter {S : Set E} (hS : Convex ℝ S) {ι : Type*}
    (t : Finset ι) {O : ι → Set E} (hO : ∀ i ∈ t, IsOpen (O i))
    (hc : ∀ i ∈ t, Convex ℝ (O i)) : IsHomologyFinite ↥(⋃ i ∈ t, O i ∩ S) (t.card + 1) := by
  have h := isHomologyFinite_biUnion_of_inter
    (P := fun U : Set ↥S => ∃ O : Set E, IsOpen O ∧ Convex ℝ O ∧ U = Subtype.val ⁻¹' O)
    (by
      rintro _ _ ⟨O, hO, hc, rfl⟩ ⟨O', hO', hc', rfl⟩
      exact ⟨O ∩ O', hO.inter hO', hc.inter hc', rfl⟩)
    (by
      rintro _ ⟨O, hO, -, rfl⟩
      exact hO.preimage continuous_subtype_val)
    (by
      rintro _ ⟨O, -, hc, rfl⟩
      exact (isHomologyFinite_of_convex (hc.inter hS)).of_homeomorph
        (SingularHomology.subspaceHomeomorph (Subtype.val ⁻¹' O : Set ↥S)
          (inter_subset_right : O ∩ S ⊆ S) fun x => ⟨fun hx => ⟨hx, x.2⟩, fun hx => hx.1⟩).symm)
    t (fun i => (Subtype.val ⁻¹' O i : Set ↥S)) fun i hi => ⟨O i, hO i hi, hc i hi, rfl⟩
  exact h.of_homeomorph (SingularHomology.subspaceHomeomorph _
    (iUnion₂_subset fun _ _ => inter_subset_right) fun x => by
      simp only [mem_iUnion, mem_preimage, mem_inter_iff, x.2, and_true])

end Convex

section Balls

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a model with corners `I` on the normed space `E` and finitely many open balls of `E`,
the union of the parts of the balls that lie in the range of `I` has homology of finite type. -/
theorem isHomologyFinite_biUnion_ball_inter_range {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {ι : Type*} (t : Finset ι) (c : ι → E) (r : ι → ℝ) :
    IsHomologyFinite ↥(⋃ i ∈ t, Metric.ball (c i) (r i) ∩ range I) (t.card + 1) :=
  isHomologyFinite_biUnion_convex_inter I.convex_range t (fun _ _ => Metric.isOpen_ball)
    fun i _ => convex_ball (c i) (r i)

end Balls

end AlgebraicTopology
