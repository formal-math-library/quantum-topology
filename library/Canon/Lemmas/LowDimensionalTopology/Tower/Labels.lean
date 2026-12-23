/-
Labels of vectors by the nearest points of an orbit.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Labels of vectors

A group acts linearly on the vectors of a cone, and for each element of the group a linear function
measures how far a vector is from the point of that element, as minus the Lorentz product with the
orbit point does in the hyperboloid model.  The label of a vector is the set of the elements for
which this is least: the open Dirichlet cells are the vectors of one label, also for the null
vectors of cusps, whose labels are infinite.

On a straight simplex the labels come from a finite list that is read off at the vertices: if each
vertex either is timelike or has a chosen element in its label, an element of a label on the
simplex is at some timelike vertex no further than the chosen one.

## Main definitions

* `LowDimensionalTopology.Tower.labels`: the elements of least distance.
* `LowDimensionalTopology.Tower.IsLabelSpace`: an invariant open cone in which labels are finite.

## Main results

* `LowDimensionalTopology.Tower.labels_add`: on a segment the label is the common part of those of the ends.
* `LowDimensionalTopology.Tower.nonempty_labels_sum`: the labels on a straight simplex.
* `LowDimensionalTopology.Tower.eq_one_of_image_mul_eq`: a free group moves every finite label.
-/

open Set Filter Pointwise
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : G → V →L[ℝ] ℝ}

/-- The elements for which `B` is least at `v`. -/
def labels (B : G → V →L[ℝ] ℝ) (v : V) : Set G := {g | ∀ d, B g v ≤ B d v}

theorem mem_labels {v : V} {g : G} : g ∈ labels B v ↔ ∀ d, B g v ≤ B d v := Iff.rfl

/-- Elements of one label are at the same distance. -/
theorem apply_eq_of_mem_labels {v : V} {g h : G} (hg : g ∈ labels B v) (hh : h ∈ labels B v) :
    B g v = B h v :=
  le_antisymm (hg h) (hh g)

/-- A positive factor keeps the label. -/
theorem labels_smul {c : ℝ} (hc : 0 < c) (v : V) : labels B (c • v) = labels B v := by
  ext g
  simp [mem_labels, mul_le_mul_iff_right₀ hc]

/-- The label of a sum is the common part of the labels, if there is one. -/
theorem labels_add {v w : V} (h : (labels B v ∩ labels B w).Nonempty) :
    labels B (v + w) = labels B v ∩ labels B w := by
  obtain ⟨a, hv, hw⟩ := h
  refine Subset.antisymm (fun g hg => ?_) fun g hg d => ?_
  · have := hg a
    rw [map_add, map_add] at this
    refine ⟨fun d => le_trans ?_ (hv d), fun d => le_trans ?_ (hw d)⟩
    · linarith [hw g]
    · linarith [hv g]
  · rw [map_add, map_add]
    exact add_le_add (hg.1 d) (hg.2 d)

/-- On a segment strictly before its end the label is that of the first end, if the label of the
second end is larger. -/
theorem labels_segment {x y : V} (hne : (labels B x).Nonempty) (h : labels B x ⊆ labels B y)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : labels B ((1 - t) • x + t • y) = labels B x := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  rw [labels_add, labels_smul (by linarith [ht.2]), labels_smul ht0, inter_eq_left.2 h]
  rw [labels_smul (by linarith [ht.2]), labels_smul ht0, inter_eq_left.2 h]
  exact hne

/-- The vectors that have a given element in their label form a closed set. -/
theorem isClosed_setOf_mem_labels (g : G) : IsClosed {v : V | g ∈ labels B v} := by
  simp only [mem_labels, ofPred_forall]
  exact isClosed_iInter fun d => isClosed_le (B g).continuous (B d).continuous

variable [Fintype ι] {z : ι → V} {w : ι → ℝ} {g₀ : G}

/-- The elements that are at one of the vertices in `P` no further than `g₀`. -/
def nearElements (B : G → V →L[ℝ] ℝ) (z : ι → V) (P : Finset ι) (g₀ : G) : Set G :=
  insert g₀ (⋃ i ∈ P, {d | B d (z i) ≤ B g₀ (z i)})

omit [Fintype ι] in
theorem finite_nearElements {P : Finset ι} (hfin : ∀ i ∈ P, ∀ c, {d | B d (z i) ≤ c}.Finite) :
    (nearElements B z P g₀).Finite :=
  Finite.insert _ (P.finite_toSet.biUnion fun i hi => hfin i hi _)

/-- An element that is no further at a combination than `g₀` is no further at one of the vertices
in `P` of positive weight, if `g₀` is least at the others. -/
theorem mem_nearElements_of_le {P : Finset ι} (hP : ∀ i ∉ P, g₀ ∈ labels B (z i))
    (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i ∈ P, 0 < w i) {d : G}
    (hd : B d (∑ i, w i • z i) ≤ B g₀ (∑ i, w i • z i)) : d ∈ nearElements B z P g₀ := by
  by_contra h
  simp only [nearElements, mem_insert_iff, mem_iUnion, mem_ofPred_eq, not_or, not_exists,
    not_le] at h
  simp only [map_sum, map_smul, smul_eq_mul] at hd
  obtain ⟨i, hi, hi0⟩ := hpos
  have hle : ∀ j, w j * B g₀ (z j) ≤ w j * B d (z j) := fun j =>
    mul_le_mul_of_nonneg_left ((em (j ∈ P)).elim (fun hj => (h.2 j hj).le) (hP j · d)) (hw j)
  exact (Finset.sum_lt_sum (fun j _ => hle j)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (h.2 i hi) hi0⟩).not_ge hd

/-- **The labels on a straight simplex.**  Off the face of the vertices outside `P` a label is
nonempty and comes from the finite set of elements near the vertices. -/
theorem nonempty_labels_sum {P : Finset ι} (hP : ∀ i ∉ P, g₀ ∈ labels B (z i))
    (hfin : ∀ i ∈ P, ∀ c, {d | B d (z i) ≤ c}.Finite) (hw : ∀ i, 0 ≤ w i)
    (hpos : ∃ i ∈ P, 0 < w i) :
    (labels B (∑ i, w i • z i)).Nonempty ∧
      labels B (∑ i, w i • z i) ⊆ nearElements B z P g₀ := by
  obtain ⟨g, hg, hmin⟩ := exists_min_image (nearElements B z P g₀)
    (fun d => B d (∑ i, w i • z i)) (finite_nearElements hfin) ⟨g₀, mem_insert _ _⟩
  refine ⟨⟨g, fun d => ?_⟩, fun d hd => mem_nearElements_of_le hP hw hpos (hd g₀)⟩
  by_cases hd : B d (∑ i, w i • z i) ≤ B g₀ (∑ i, w i • z i)
  · exact hmin d (mem_nearElements_of_le hP hw hpos hd)
  · exact (hmin g₀ (mem_insert _ _)).trans (not_le.1 hd).le

variable [Group G]

/-- A linear action on an open cone, with linear functions which move with it and at each vector of
the cone exceed every bound for all but finitely many elements. -/
structure IsLabelSpace (ρ : G →* (V ≃L[ℝ] V)) (B : G → V →L[ℝ] ℝ) (τ : V →L[ℝ] ℝ)
    (future : Set V) : Prop where
  /-- The cone is open. -/
  isOpen : IsOpen future
  /-- The cone is kept by positive factors. -/
  smul_mem : ∀ v ∈ future, ∀ c : ℝ, 0 < c → c • v ∈ future
  /-- The cone is kept on adding vectors of its closure. -/
  add_mem : ∀ v ∈ future, ∀ w ∈ closure future, v + w ∈ future
  /-- Time is positive on the closed cone. -/
  time_pos : ∀ v ∈ closure future, v ≠ 0 → 0 < τ v
  /-- The group keeps the cone. -/
  map_future : ∀ g, ∀ v ∈ future, ρ g v ∈ future
  /-- The functions move with the group. -/
  equivariant : ∀ g h v, B (g * h) (ρ g v) = B h v
  /-- At a vector of the cone only finitely many functions are below a bound. -/
  finite_le : ∀ v ∈ future, ∀ c, {g | B g v ≤ c}.Finite
  /-- The functions are positive on the closed cone. -/
  apply_pos : ∀ g, ∀ v ∈ closure future, v ≠ 0 → 0 < B g v

namespace IsLabelSpace

variable {ρ : G →* (V ≃L[ℝ] V)} {τ : V →L[ℝ] ℝ} {future : Set V}
  (hS : IsLabelSpace ρ B τ future)
include hS

/-- A vector of the cone has a finite nonempty label. -/
theorem finite_labels {v : V} (hv : v ∈ future) :
    (labels B v).Finite ∧ (labels B v).Nonempty := by
  refine ⟨(hS.finite_le v hv (B 1 v)).subset fun g hg => hg 1, ?_⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image {g | B g v ≤ B 1 v} (fun g => B g v)
    (hS.finite_le v hv _) ⟨1, le_refl (B 1 v)⟩
  exact ⟨g, fun d => (le_total (B d v) (B 1 v)).elim (hmin d) fun h => le_trans hg h⟩

/-- Near a vector of the cone the labels are parts of its label. -/
theorem eventually_labels_subset {v : V} (hv : v ∈ future) :
    ∀ᶠ u in 𝓝 v, labels B u ⊆ labels B v := by
  obtain ⟨a, ha⟩ := (hS.finite_labels hv).2
  have hhalf : ∀ᶠ u in 𝓝 v, u - (1 / 2 : ℝ) • v ∈ future := by
    refine (continuous_id'.sub continuous_const).continuousAt.preimage_mem_nhds
      (hS.isOpen.mem_nhds ?_)
    have : v - (1 / 2 : ℝ) • v = (1 / 2 : ℝ) • v := by
      rw [← one_smul ℝ v, smul_smul, ← sub_smul]
      norm_num
    show v - (1 / 2 : ℝ) • v ∈ future
    rw [this]
    exact hS.smul_mem v hv (1 / 2) (by norm_num)
  have hbound : ∀ᶠ u in 𝓝 v, B a u < B a v + 1 :=
    (B a).continuous.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  have hcomp : ∀ᶠ u in 𝓝 v, ∀ d ∈ {d | B d v ≤ 2 * (B a v + 1)}, d ∉ labels B v →
      B a u < B d u := by
    refine (eventually_all_finite (hS.finite_le v hv _)).2 fun d _ => ?_
    by_cases hd : d ∈ labels B v
    · exact Eventually.of_forall fun u h => absurd hd h
    · simp only [mem_labels, not_forall, not_le] at hd
      obtain ⟨e, he⟩ := hd
      filter_upwards [(B a).continuous.continuousAt.eventually_lt
        (B d).continuous.continuousAt ((ha e).trans_lt he)] with u hu using fun _ => hu
  filter_upwards [hhalf, hbound, hcomp] with u hu hau hlt
  refine fun d hd => by_contra fun hnot => (hlt d ?_ hnot).not_ge (hd a)
  have hnn : 0 ≤ B d (u - (1 / 2 : ℝ) • v) := by
    rcases eq_or_ne (u - (1 / 2 : ℝ) • v) 0 with h0 | h0
    · rw [h0, map_zero]
    · exact (hS.apply_pos d _ (subset_closure hu) h0).le
  rw [map_sub, map_smul, smul_eq_mul] at hnn
  show B d v ≤ 2 * (B a v + 1)
  linarith [hd a]

/-- Labels move with the group. -/
theorem labels_map (g : G) (v : V) : labels B (ρ g v) = g • labels B v := by
  ext d
  rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_labels, mem_labels]
  have key : ∀ e, B e (ρ g v) = B (g⁻¹ * e) v := fun e => by
    conv_lhs => rw [show e = g * (g⁻¹ * e) by group]
    exact hS.equivariant _ _ _
  refine ⟨fun h e => ?_, fun h e => ?_⟩
  · have := h (g * e)
    rwa [key, hS.equivariant] at this
  · rw [key, key]
    exact h _

end IsLabelSpace

/-- Only the identity of a group without torsion keeps a finite nonempty set. -/
theorem eq_one_of_image_mul_eq (htf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) {A : Set G}
    (hA : A.Finite) (hne : A.Nonempty) {g : G} (hg : g • A = A) : g = 1 := by
  by_contra h1
  obtain ⟨a, ha⟩ := hne
  have hpow : ∀ n : ℕ, g ^ n * a ∈ A := by
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [← hg, pow_succ', mul_assoc]
      exact smul_mem_smul_set ih
  have hinj : Function.Injective fun n : ℕ => g ^ n * a := fun m n h =>
    injective_pow_iff_not_isOfFinOrder.2 (htf g h1) (mul_right_cancel h)
  exact (infinite_range_of_injective hinj) (hA.subset (range_subset_iff.2 hpow))

end LowDimensionalTopology.Tower
