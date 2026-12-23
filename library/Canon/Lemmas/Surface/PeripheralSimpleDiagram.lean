/-
Peripheral simple diagrams: general properties, and the diagrams of the plane, of the punctured
plane and of compact spaces.
-/
import Canon.Surface.PeripheralSimpleDiagram
import Canon.Lemmas.Surface.PeripheralLoop
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Lemmas on peripheral simple diagrams

A peripheral simple diagram is a multicurve; in a Hausdorff space it is a multicurve all of
whose connected components are peripheral loops.  Compact spaces and the plane have only the
empty peripheral simple diagram, while in the punctured plane every multicurve is one.
-/

namespace Surface

open Topology Set Metric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The empty set is a peripheral simple diagram. -/
theorem isPeripheralSimpleDiagram_empty : IsPeripheralSimpleDiagram (∅ : Set X) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- A peripheral simple diagram is a multicurve. -/
theorem IsPeripheralSimpleDiagram.isMulticurve {α : Set X} (h : IsPeripheralSimpleDiagram α) :
    IsMulticurve α := by
  obtain ⟨n, c, hc, hd, rfl⟩ := h
  exact ⟨n, c, fun i => ⟨(hc i).1.isSimpleClosedCurve, (hc i).2⟩, hd, rfl⟩

/-- A single peripheral loop that does not bound a disc is a peripheral simple diagram. -/
theorem IsPeripheralLoop.isPeripheralSimpleDiagram {C : Set X} (h : IsPeripheralLoop C)
    (hC : ¬ BoundsDisk C) : IsPeripheralSimpleDiagram C :=
  ⟨1, fun _ => C, fun _ => ⟨h, hC⟩, fun i j hij => (hij (Subsingleton.elim i j)).elim,
    (iUnion_const C).symm⟩

/-- The union of two disjoint peripheral simple diagrams is a peripheral simple diagram. -/
theorem IsPeripheralSimpleDiagram.union {α β : Set X} (hα : IsPeripheralSimpleDiagram α)
    (hβ : IsPeripheralSimpleDiagram β) (hαβ : Disjoint α β) :
    IsPeripheralSimpleDiagram (α ∪ β) := by
  obtain ⟨n, c, hc, hcd, rfl⟩ := hα
  obtain ⟨m, d, hd, hdd, rfl⟩ := hβ
  refine ⟨n + m, Sum.elim c d ∘ finSumFinEquiv.symm, fun i => ?_, fun i j hij => ?_, ?_⟩
  · rcases h : finSumFinEquiv.symm i with a | b
    · simpa [h] using hc a
    · simpa [h] using hd b
  · have hne : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j :=
      fun h => hij (finSumFinEquiv.symm.injective h)
    simp only [Function.onFun, Function.comp_apply]
    rcases hi : finSumFinEquiv.symm i with a | a <;> rcases hj : finSumFinEquiv.symm j with b | b
    · exact hcd fun h => hne (by rw [hi, hj, h])
    · exact hαβ.mono (subset_iUnion c a) (subset_iUnion d b)
    · exact hαβ.symm.mono (subset_iUnion d a) (subset_iUnion c b)
    · exact hdd fun h => hne (by rw [hi, hj, h])
  · rw [← iUnion_sumElim]
    exact (finSumFinEquiv.symm.surjective.iUnion_comp (Sum.elim c d)).symm

/-- A homeomorphism maps peripheral simple diagrams to peripheral simple diagrams. -/
theorem IsPeripheralSimpleDiagram.image_homeomorph (e : X ≃ₜ Y) {α : Set X}
    (h : IsPeripheralSimpleDiagram α) : IsPeripheralSimpleDiagram (e '' α) := by
  obtain ⟨n, c, hc, hd, rfl⟩ := h
  refine ⟨n, fun i => e '' c i, fun i => ⟨(hc i).1.image_homeomorph e, ?_⟩, fun i j hij => ?_,
    image_iUnion⟩
  · rw [boundsDisk_image_homeomorph]
    exact (hc i).2
  · exact (disjoint_image_iff e.injective).2 (hd hij)

/-- In a Hausdorff space a subset is a peripheral simple diagram exactly when it is a multicurve
each of whose connected components is a peripheral loop. -/
theorem isPeripheralSimpleDiagram_iff_forall_connectedComponentIn [T2Space X] {α : Set X} :
    IsPeripheralSimpleDiagram α ↔
      IsMulticurve α ∧ ∀ x ∈ α, IsPeripheralLoop (connectedComponentIn α x) := by
  constructor
  · intro h
    refine ⟨h.isMulticurve, ?_⟩
    obtain ⟨n, c, hc, hd, rfl⟩ := h
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (fun j => (hc j).1.isSimpleClosedCurve.isConnected)
      (fun j => (hc j).1.isSimpleClosedCurve.isCompact.isClosed) hd hi]
    exact (hc i).1
  · rintro ⟨⟨n, c, hc, hd, rfl⟩, h⟩
    refine ⟨n, c, fun i => ⟨?_, (hc i).2⟩, hd, rfl⟩
    obtain ⟨x, hx⟩ := (hc i).1.isConnected.nonempty
    have := h x (mem_iUnion.2 ⟨i, hx⟩)
    rwa [connectedComponentIn_iUnion_eq_of_pairwise_disjoint (fun j => (hc j).1.isConnected)
      (fun j => (hc j).1.isCompact.isClosed) hd hx] at this

/-- In a Hausdorff space a connected subset is a peripheral simple diagram exactly when it is a
peripheral loop that does not bound a disc. -/
theorem isPeripheralSimpleDiagram_iff_of_isConnected [T2Space X] {α : Set X}
    (hconn : IsConnected α) :
    IsPeripheralSimpleDiagram α ↔ IsPeripheralLoop α ∧ ¬ BoundsDisk α := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hconn.nonempty
    have h1 := (isPeripheralSimpleDiagram_iff_forall_connectedComponentIn.1 h).2 x hx
    rw [hconn.isPreconnected.connectedComponentIn hx] at h1
    exact ⟨h1, (h.isMulticurve.isSimpleClosedCurve_of_isConnected hconn).2⟩
  · rintro ⟨h, hC⟩
    exact h.isPeripheralSimpleDiagram hC

/-- A compact space, for instance a closed surface, has no peripheral simple diagram but the
empty one. -/
theorem isPeripheralSimpleDiagram_iff_eq_empty_of_compactSpace [CompactSpace X] {α : Set X} :
    IsPeripheralSimpleDiagram α ↔ α = ∅ := by
  constructor
  · rintro ⟨n, c, hc, -, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (not_isPeripheralLoop_of_compactSpace _ (hc ⟨0, hn⟩).1).elim
  · rintro rfl
    exact isPeripheralSimpleDiagram_empty

/-- The plane has no peripheral simple diagram but the empty one: each of its loops bounds a
disc. -/
theorem isPeripheralSimpleDiagram_complex_iff {α : Set ℂ} :
    IsPeripheralSimpleDiagram α ↔ α = ∅ :=
  ⟨fun h => isMulticurve_complex_iff.1 h.isMulticurve,
    fun h => h ▸ isPeripheralSimpleDiagram_empty⟩

/-- A round circle about the puncture is a peripheral loop of the punctured plane. -/
theorem isPeripheralLoop_punctured_plane_sphere {r : ℝ} (hr : 0 < r) :
    IsPeripheralLoop {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = r} := by
  have hS : sphere (0 : ℂ) r ⊆ {z : ℂ | z ≠ 0} := by
    rintro z hz rfl
    rw [mem_sphere_zero_iff_norm, norm_zero] at hz
    exact hr.ne hz
  have hU : ({z : ℂ | z ≠ 0}ᶜ).Finite := compl_setOf_ne_zero ▸ finite_singleton 0
  have heq : {x : {z : ℂ // z ≠ 0} | ‖(x : ℂ)‖ = r} =
      {x : ↥{z : ℂ | z ≠ 0} | (x : ℂ) ∈ sphere (0 : ℂ) r} := by
    ext x
    exact mem_sphere_zero_iff_norm.symm
  rw [heq]
  refine (isPeripheralLoop_round_circle_iff hU hr hS).2 (Or.inr ?_)
  intro z hz
  have hz0 : z = 0 := by
    by_contra h
    exact hz h
  rw [hz0]
  exact mem_ball_self hr

/-- In the punctured plane, a sphere with two punctures, the peripheral simple diagrams are the
multicurves: every loop that does not bound a disc goes around the puncture. -/
theorem isPeripheralSimpleDiagram_punctured_plane_iff {α : Set {z : ℂ // z ≠ 0}} :
    IsPeripheralSimpleDiagram α ↔ IsMulticurve α := by
  refine ⟨fun h => h.isMulticurve, ?_⟩
  rintro ⟨n, c, hc, hd, rfl⟩
  refine ⟨n, c, fun i => ⟨?_, (hc i).2⟩, hd, rfl⟩
  obtain ⟨h, -, -, h1⟩ := ((hc i).1.ambientIsotopic_punctured_plane_unit_circle (hc i).2).symm
  rw [← h1]
  exact (isPeripheralLoop_punctured_plane_sphere one_pos).image_homeomorph (h 1)

/-- A round circle in the plane with finitely many points removed is a peripheral simple diagram
exactly when one removed point lies inside it, or all of them do and there is at least one. -/
theorem isPeripheralSimpleDiagram_round_circle_iff {U : Set ℂ} (hU : Uᶜ.Finite) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) :
    IsPeripheralSimpleDiagram {x : ↥U | (x : ℂ) ∈ sphere c r} ↔
      (∃ v, Uᶜ ∩ ball c r = {v}) ∨ (Uᶜ.Nonempty ∧ Uᶜ ⊆ ball c r) := by
  rw [isPeripheralSimpleDiagram_iff_of_isConnected
      (isSimpleClosedCurve_round_circle hr hS).isConnected,
    isPeripheralLoop_round_circle_iff hU hr hS, boundsDisk_round_circle_iff hr hS]
  constructor
  · rintro ⟨⟨v, hv⟩ | h, hb⟩
    · exact Or.inl ⟨v, hv⟩
    · obtain ⟨z, -, hzU⟩ := not_subset.1 hb
      exact Or.inr ⟨⟨z, hzU⟩, h⟩
  · rintro (⟨v, hv⟩ | ⟨⟨z, hz⟩, h⟩)
    · have hvm : v ∈ Uᶜ ∩ ball c r := hv ▸ mem_singleton v
      exact ⟨Or.inl ⟨v, hv⟩, fun hb => hvm.1 (hb (ball_subset_closedBall hvm.2))⟩
    · exact ⟨Or.inr h, fun hb => hz (hb (ball_subset_closedBall (h hz)))⟩

/-- In a Hausdorff space the union of two simple closed curves that meet in exactly one point is
not a multicurve. -/
theorem not_isMulticurve_union_of_inter_eq_singleton [T2Space X] {C D : Set X}
    (hC : IsSimpleClosedCurve C) (hD : IsSimpleClosedCurve D) {p : X} (h : C ∩ D = {p}) :
    ¬ IsMulticurve (C ∪ D) := by
  intro hm
  have hp : p ∈ C ∩ D := h ▸ mem_singleton p
  have hconn : IsConnected (C ∪ D) := IsConnected.union ⟨p, hp⟩ hC.isConnected hD.isConnected
  have hs := (hm.isSimpleClosedCurve_of_isConnected hconn).1
  have hpre := (hs.isConnected_diff_singleton (x := p) (Or.inl hp.1)).isPreconnected
  have key : ∀ {A B : Set X}, A ∩ B = {p} → (A ∪ B) \ {p} ⊆ A → B ⊆ {p} := by
    intro A B hAB hsub y hy
    by_contra hyp
    have hyA : y ∈ A := hsub ⟨Or.inr hy, hyp⟩
    exact hyp (hAB ▸ (⟨hyA, hy⟩ : y ∈ A ∩ B))
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre C D hC.isCompact.isClosed
    hD.isCompact.isClosed sdiff_subset (by
      rw [h]
      exact sdiff_inter_self) with h1 | h1
  · exact hD.infinite ((finite_singleton p).subset (key h h1))
  · rw [union_comm] at h1
    rw [inter_comm] at h
    exact hC.infinite ((finite_singleton p).subset (key h h1))

/-- Of two disjoint closed sets whose union is a peripheral simple diagram, the first is a
peripheral simple diagram: its loops are the loops of the union that lie in it. -/
theorem IsPeripheralSimpleDiagram.of_union_left {α β : Set X}
    (h : IsPeripheralSimpleDiagram (α ∪ β)) (hα : IsClosed α) (hβ : IsClosed β)
    (hd : Disjoint α β) : IsPeripheralSimpleDiagram α := by
  classical
  obtain ⟨n, c, hc, hcd, hU⟩ := h
  have hside : ∀ i, c i ⊆ α ∨ c i ⊆ β := fun i =>
    isPreconnected_iff_subset_of_disjoint_closed.1
      (hc i).1.isSimpleClosedCurve.isConnected.isPreconnected α β hα hβ
      (hU ▸ subset_iUnion c i) (by rw [hd.inter_eq, inter_empty])
  let e := Fintype.equivFin {i // c i ⊆ α}
  refine ⟨Fintype.card {i // c i ⊆ α}, fun j => c (e.symm j).1, fun j => hc _,
    fun j k hjk => hcd fun h => hjk (e.symm.injective (Subtype.ext h)), ?_⟩
  ext x
  constructor
  · intro hx
    have hxU : x ∈ ⋃ i, c i := hU ▸ Or.inl hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
    rcases hside i with h | h
    · exact mem_iUnion.2 ⟨e ⟨i, h⟩, by simpa using hi⟩
    · exact (hd.le_bot ⟨hx, h hi⟩).elim
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact (e.symm j).2 hj

/-- The union of two disjoint closed sets is a peripheral simple diagram exactly when both sets
are. -/
theorem isPeripheralSimpleDiagram_union_iff {α β : Set X} (hα : IsClosed α) (hβ : IsClosed β)
    (hd : Disjoint α β) :
    IsPeripheralSimpleDiagram (α ∪ β) ↔
      IsPeripheralSimpleDiagram α ∧ IsPeripheralSimpleDiagram β :=
  ⟨fun h => ⟨h.of_union_left hα hβ hd,
    (union_comm α β ▸ h).of_union_left hβ hα hd.symm⟩, fun h => h.1.union h.2 hd⟩

end Surface
