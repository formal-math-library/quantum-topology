/-
Plans of hierarchies: cuts of listed manifolds, taken up to homeomorphism, down to balls.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.JoinList
import Canon.Lemmas.Topology.SimplexBallHomeomorph

/-!
# Plans of hierarchies

A plan of a space says that it is finitely many balls, or that it has a list of tetrahedra with
numbers of discs that pass a given step condition and whose cut list has a plan.  Plans are
invariant under homeomorphisms, and a finite disjoint union of spaces with plans has one, when the
step condition passes to a joined list.

## Main definitions and results

* `NormalSurfaces.Haken.Hierarchy.HasPlan`, `NormalSurfaces.Haken.Hierarchy.ballsList`.
* `NormalSurfaces.Haken.Hierarchy.HasPlan.of_homeomorph`, `HasPlan.sum`, `HasPlan.of_iUnion`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Metric Topology Manifold3
open NormalSurface NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- A space has a plan for a step condition when it is finitely many closed balls, or the space of
a list with numbers of discs meeting the condition whose cut list has a plan. -/
inductive HasPlan (step : ℕ × List (List ℕ) → List ℕ → Prop) :
    (X : Type) → [TopologicalSpace X] → Prop
  /-- Finitely many balls. -/
  | balls {X : Type} [TopologicalSpace X] {n : ℕ}
      (e : Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ X) : HasPlan step X
  /-- One cut, then a plan of what is left. -/
  | cut {X : Type} [TopologicalSpace X] {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
      {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
      (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
      {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
      (hstep : step d (coordinateList y)) (e : tetrahedraSpace d ≃ₜ X)
      (h : HasPlan step (tetrahedraSpace (cutList d (coordinateList y)))) : HasPlan step X

/-- The list of `n` tetrahedra without common labels. -/
def ballsList : ℕ → ℕ × List (List ℕ)
  | 0 => (0, [])
  | n + 1 => joinList (4, [[1, 2, 3, 4]]) (ballsList n)

/-- The list of one tetrahedron is one. -/
theorem isTetrahedronList_one : IsTetrahedronList (4, [[1, 2, 3, 4]]) := by
  intro l hl
  obtain rfl := List.mem_singleton.1 hl
  refine ⟨rfl, by decide, fun v hv => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> decide

/-- Its space is a ball. -/
theorem nonempty_homeomorph_one :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      tetrahedraSpace (4, [[1, 2, 3, 4]])) := by
  obtain ⟨V, -, hV, -, -, -, hspace⟩ := exists_cornerLabels isTetrahedronList_one
  have h1 : (tetraList (4, [[1, 2, 3, 4]])).length = 1 := by decide
  let t : Fin (tetraList (4, [[1, 2, 3, 4]])).length := ⟨0, by omega⟩
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  let φ : stdSimplex ℝ (Fin 4) → Fin (4 + 1) → ℝ := fun z => placeMap V t z
  have hφ : IsClosedEmbedding φ :=
    ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val).isClosedEmbedding
      ((placeMap_injective hV t).comp Subtype.val_injective)
  have hrange : range φ = tetrahedraSpace (4, [[1, 2, 3, 4]]) := by
    refine Eq.trans (Subset.antisymm (fun x hx => mem_iUnion.2 ⟨t, ?_⟩) ?_) hspace.symm
    · rwa [image_univ]
    · refine iUnion_subset fun s => ?_
      rw [show s = t from Fin.ext (by have := s.isLt; show (s : ℕ) = 0; omega), image_univ]
  obtain ⟨b⟩ := SimplexBall.nonempty_homeomorph_closedBall 3
  exact ⟨b.symm.trans (hφ.isEmbedding.toHomeomorph.trans (.setCongr hrange))⟩

/-- The list of balls is a list of tetrahedra. -/
theorem isTetrahedronList_ballsList : ∀ n, IsTetrahedronList (ballsList n)
  | 0 => fun _ hl => absurd hl List.not_mem_nil
  | n + 1 => isTetrahedronList_joinList isTetrahedronList_one (isTetrahedronList_ballsList n)

/-- Its space is that many balls. -/
theorem nonempty_homeomorph_ballsList : ∀ n,
    Nonempty (Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      tetrahedraSpace (ballsList n))
  | 0 => by
    have : IsEmpty (tetrahedraSpace (ballsList 0)) := ⟨fun x => by
      obtain ⟨l, hl, -⟩ := mem_iUnion₂.1 x.2
      exact List.not_mem_nil hl⟩
    exact ⟨Homeomorph.empty⟩
  | n + 1 => by
    obtain ⟨e⟩ := nonempty_homeomorph_ballsList n
    obtain ⟨b⟩ := nonempty_homeomorph_one
    obtain ⟨j, -, -⟩ := exists_homeomorph_joinList isTetrahedronList_one
      (isTetrahedronList_ballsList n)
    exact ⟨((((finSumFinEquiv (m := 1) (n := n)).trans
        (finCongr (Nat.add_comm 1 n))).toHomeomorphOfDiscrete.symm.prodCongr (.refl _)).trans
      (Homeomorph.sumProdDistrib.trans
        (((Homeomorph.uniqueProd (Fin 1) _).trans b).sumCongr e))).trans j⟩

variable {step : ℕ × List (List ℕ) → List ℕ → Prop} {X Y : Type} [TopologicalSpace X]
  [TopologicalSpace Y]

/-- A plan is carried by a homeomorphism. -/
theorem HasPlan.of_homeomorph (h : HasPlan step X) (f : X ≃ₜ Y) : HasPlan step Y := by
  cases h with
  | balls e => exact .balls (e.trans f)
  | cut hd hlab hy hs e h => exact .cut hd hlab hy hs (e.trans f) h

/-- A space with a plan has a list, of balls or meeting the step condition. -/
theorem HasPlan.exists_list (h : HasPlan step X) :
    ∃ d, IsTetrahedronList d ∧ Nonempty (tetrahedraSpace d ≃ₜ X) ∧
      ((∃ n, d = ballsList n) ∨ ∃ w, step d w) := by
  cases h with
  | @balls _ _ n e =>
    obtain ⟨b⟩ := nonempty_homeomorph_ballsList n
    exact ⟨_, isTetrahedronList_ballsList n, ⟨b.symm.trans e⟩, .inl ⟨n, rfl⟩⟩
  | cut hd _ _ hs e _ => exact ⟨_, hd, ⟨e⟩, .inr ⟨_, hs⟩⟩

/-- The step condition passes to a list joined with one of balls or of a step. -/
def PassesToJoin (step : ℕ × List (List ℕ) → List ℕ → Prop) : Prop :=
  ∀ {d d₀ : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {y : Fin (tetraList d).length × Fin 10 → ℕ},
    IsTetrahedronList d → IsTetrahedronList d₀ →
    (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) →
    IsLabelledNumbers V y → step d (coordinateList y) →
    ((∃ n, d₀ = ballsList n) ∨ ∃ w, step d₀ w) →
    step (joinList d d₀) (coordinateList (joinNumbers d d₀ y))

/-- One cut, made inside a summand. -/
private theorem HasPlan.cut_join (hjoin : PassesToJoin step) {d d₀ : ℕ × List (List ℕ)}
    (hd : IsTetrahedronList d) (hd₀ : IsTetrahedronList d₀)
    (hd₀' : (∃ n, d₀ = ballsList n) ∨ ∃ w, step d₀ w)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    (hs : step d (coordinateList y)) (e : tetrahedraSpace d ≃ₜ X) (e₀ : tetrahedraSpace d₀ ≃ₜ Y)
    (h : HasPlan step (↥(tetrahedraSpace (cutList d (coordinateList y))) ⊕ Y)) :
    HasPlan step (X ⊕ Y) := by
  obtain ⟨W, hW, hyW, -, ⟨k⟩⟩ := exists_cutList_joinList hd hd₀ hlab hy
  obtain ⟨j, -, -⟩ := exists_homeomorph_joinList hd hd₀
  exact .cut (isTetrahedronList_joinList hd hd₀) hW hyW (hjoin hd hd₀ hlab hy hs hd₀')
    (j.symm.trans (e.sumCongr e₀))
    (h.of_homeomorph (((Homeomorph.refl _).sumCongr e₀.symm).trans k))

/-- Balls may be added to a plan. -/
theorem HasPlan.sum_balls (hjoin : PassesToJoin step) (h : HasPlan step X) (n : ℕ) :
    HasPlan step (X ⊕ Fin n × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  induction h with
  | balls e =>
    exact .balls ((finSumFinEquiv.toHomeomorphOfDiscrete.symm.prodCongr (.refl _)).trans
      (Homeomorph.sumProdDistrib.trans (e.sumCongr (.refl _))))
  | cut hd hlab hy hs e _ ih =>
    obtain ⟨b⟩ := nonempty_homeomorph_ballsList n
    exact cut_join hjoin hd (isTetrahedronList_ballsList n) (.inl ⟨n, rfl⟩) hlab hy hs e b.symm ih

/-- **A disjoint union of two spaces with plans has one.** -/
theorem HasPlan.sum (hjoin : PassesToJoin step) (h : HasPlan step X) (h' : HasPlan step Y) :
    HasPlan step (X ⊕ Y) := by
  induction h with
  | @balls _ _ n e =>
    exact ((h'.sum_balls hjoin n).of_homeomorph (Homeomorph.sumComm _ _)).of_homeomorph
      (e.sumCongr (.refl _))
  | cut hd hlab hy hs e _ ih =>
    obtain ⟨d₀, hd₀, ⟨e₀⟩, hd₀'⟩ := h'.exists_list
    exact cut_join hjoin hd hd₀ hd₀' hlab hy hs e e₀ ih

/-- **Finitely many clopen pieces with plans make a space with one.** -/
theorem HasPlan.of_iUnion (hjoin : PassesToJoin step) {ι : Type*} [Finite ι] {U : ι → Set X}
    (hU : ∀ i, IsClopen (U i)) (hdis : Pairwise (Disjoint on U)) (hcov : ⋃ i, U i = univ)
    (h : ∀ i, HasPlan step (U i)) : HasPlan step X := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, HasPlan step ↥(⋃ i ∈ s, U i) by
    refine (H Finset.univ).of_homeomorph ((Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ X))
    simp [hcov]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), U i) := ⟨fun x => by simpa using x.2⟩
    exact .balls (n := 0) Homeomorph.empty
  | @insert i s hi ih =>
    have hd : Disjoint (U i) (⋃ j ∈ s, U j) :=
      disjoint_iUnion₂_right.2 fun j hj => hdis fun e => hi (e ▸ hj)
    let f : ↥(U i) ⊕ ↥(⋃ j ∈ s, U j) → ↥(⋃ j ∈ insert i s, U j) := Sum.elim
      (fun x => ⟨x, by simp only [Finset.set_biUnion_insert, mem_union]; exact Or.inl x.2⟩)
      (fun x => ⟨x, by simp only [Finset.set_biUnion_insert, mem_union]; exact Or.inr x.2⟩)
    have hopen : IsOpen (⋃ j ∈ s, U j) := isOpen_biUnion fun j _ => (hU j).2
    have hf : IsOpenMap f := isOpenMap_sum.2
      ⟨IsOpenMap.subtype_mk (hU i).2.isOpenMap_subtype_val _,
        IsOpenMap.subtype_mk hopen.isOpenMap_subtype_val _⟩
    have hfb : Bijective f := by
      refine ⟨?_, fun ⟨x, hx⟩ => ?_⟩
      · rintro (a | a) (b | b) e <;> replace e := congrArg Subtype.val e
        · exact congrArg _ (Subtype.ext e)
        · exact (Set.disjoint_left.1 hd a.2 (show (a : X) ∈ _ from e ▸ b.2)).elim
        · exact (Set.disjoint_left.1 hd b.2 (show (b : X) ∈ _ from e ▸ a.2)).elim
        · exact congrArg _ (Subtype.ext e)
      · simp only [Finset.set_biUnion_insert, mem_union] at hx
        rcases hx with h | h
        exacts [⟨.inl ⟨x, h⟩, rfl⟩, ⟨.inr ⟨x, h⟩, rfl⟩]
    have hfc : Continuous f := continuous_sum_dom.2
      ⟨continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
    exact ((h i).sum hjoin ih).of_homeomorph
      ((Equiv.ofBijective f hfb).toHomeomorphOfContinuousOpen hfc hf)

end NormalSurfaces.Haken.Hierarchy
