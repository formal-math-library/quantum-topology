/-
A union of pairwise disjoint contractible open sets is homotopy equivalent to a discrete space.
-/
import Mathlib.Topology.Homotopy.Contractible

/-!
# Disjoint unions of contractible open sets

A union of pairwise disjoint open sets, each of them contractible, is homotopy equivalent to the
discrete space of the indices of the sets: every set is contracted to a point of its own.
-/

open ContinuousMap

variable {X : Type*} [TopologicalSpace X] {J : Type*} [TopologicalSpace J] [DiscreteTopology J]

/-- The union of a family of pairwise disjoint contractible open sets is homotopy equivalent to
the discrete space of the indices of the family. -/
theorem nonempty_homotopyEquiv_iUnion_of_contractibleSpace (W : J → Set X)
    (hopen : ∀ j, IsOpen (W j)) (hdisj : ∀ j j' x, x ∈ W j → x ∈ W j' → j = j')
    [∀ j, ContractibleSpace (W j)] : Nonempty (↥(⋃ j, W j) ≃ₕ J) := by
  have hex : ∀ w : ↥(⋃ j, W j), ∃ j, (w : X) ∈ W j := fun w => Set.mem_iUnion.1 w.2
  choose idx hidx using hex
  have hidx' : ∀ (w : ↥(⋃ j, W j)) j, (w : X) ∈ W j → idx w = j :=
    fun w j h => hdisj _ _ _ (hidx w) h
  have hcont : Continuous idx := by
    rw [continuous_discrete_rng]
    intro j
    have h : idx ⁻¹' {j} = Subtype.val ⁻¹' W j := by
      ext w
      exact ⟨fun h => h ▸ hidx w, fun h => hidx' w j h⟩
    rw [h]
    exact (hopen j).preimage continuous_subtype_val
  have hnull : ∀ j, ∃ y : W j,
      Nonempty (Homotopy (ContinuousMap.id (W j)) (ContinuousMap.const _ y)) :=
    fun j => id_nullhomotopic (W j)
  choose y hG using hnull
  let G : ∀ j, Homotopy (ContinuousMap.id (W j)) (ContinuousMap.const _ (y j)) :=
    fun j => (hG j).some
  let incl : ∀ j, W j → ↥(⋃ j, W j) := fun j x => ⟨x.1, Set.mem_iUnion.2 ⟨j, x.2⟩⟩
  have hincl : ∀ j, Continuous (incl j) := fun j => continuous_subtype_val.subtype_mk _
  let H : unitInterval × ↥(⋃ j, W j) → ↥(⋃ j, W j) :=
    fun p => incl (idx p.2) (G (idx p.2) (p.1, ⟨p.2.1, hidx p.2⟩))
  have key : ∀ (q : unitInterval × ↥(⋃ j, W j)) (i : J) (hi : (q.2 : X) ∈ W i),
      H q = incl i (G i (q.1, ⟨q.2.1, hi⟩)) := by
    intro q i hi
    obtain rfl := hidx' q.2 i hi
    rfl
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro p
    have hO : IsOpen {q : unitInterval × ↥(⋃ j, W j) | (q.2 : X) ∈ W (idx p.2)} :=
      (hopen (idx p.2)).preimage (continuous_subtype_val.comp continuous_snd)
    refine ContinuousOn.continuousAt ?_ (hO.mem_nhds (hidx p.2))
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Set.domRestrict {q : unitInterval × ↥(⋃ j, W j) | (q.2 : X) ∈ W (idx p.2)} H =
        fun q => incl (idx p.2) (G (idx p.2) (q.1.1, ⟨q.1.2.1, q.2⟩)) :=
      funext fun q => key q.1 _ q.2
    rw [h]
    refine (hincl _).comp ((G _).continuous.comp ?_)
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  refine ⟨{ toFun := ⟨idx, hcont⟩
            invFun := ⟨fun j => incl j (y j), continuous_of_discreteTopology⟩
            left_inv := ?_
            right_inv := ?_ }⟩
  · refine Homotopic.symm ⟨{ toFun := H
                             continuous_toFun := hH
                             map_zero_left := fun w => ?_
                             map_one_left := fun w => ?_ }⟩
    · change incl (idx w) (G (idx w) (0, ⟨w.1, hidx w⟩)) = w
      rw [(G (idx w)).apply_zero]
      rfl
    · change incl (idx w) (G (idx w) (1, ⟨w.1, hidx w⟩)) = incl (idx w) (y (idx w))
      rw [(G (idx w)).apply_one]
      rfl
  · have h : (⟨idx, hcont⟩ : C(↥(⋃ j, W j), J)).comp
        ⟨fun j => incl j (y j), continuous_of_discreteTopology⟩ = ContinuousMap.id J := by
      ext j
      exact hidx' _ j (y j).2
    rw [h]
