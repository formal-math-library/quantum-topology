/-
Tests for lists of tetrahedra as encodings of complexes.
-/
import Canon.Manifold3.SphereRecognition
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Topology.SimplexBallHomeomorph
import Canon.Lemmas.TopManifold.Closed

/-!
# Tests: lists of tetrahedra

* The five tetrahedra on five labels encode a triangulated closed 3-manifold, a 3-sphere.
* One tetrahedron encodes a closed ball, which is a valid list but no closed manifold.
* The empty list encodes the empty manifold.
* Lists that repeat a label, use the label `0`, exceed the number of labels or have the wrong
  length are rejected.
* The space depends on the sets of labels alone, and unused labels contribute nothing.
-/

namespace Manifold3.SphereRecognitionSanity

open AbstractSimplicialComplex Metric

/-- A set of functions on `0, …, n` that vanish at `0`, cut out by a condition on the other
values, is homeomorphic to the set of functions on `n` points with that condition. -/
noncomputable def dropZero {n : ℕ} (P : (Fin n → ℝ) → Prop) :
    {x : Fin (n + 1) → ℝ | x 0 = 0 ∧ P fun i => x i.succ} ≃ₜ {y : Fin n → ℝ | P y} where
  toFun x := ⟨fun i => x.1 i.succ, x.2.2⟩
  invFun y := ⟨Fin.cons 0 y.1, by
    refine ⟨rfl, ?_⟩
    simp only [Fin.cons_succ]
    exact y.2⟩
  left_inv x := Subtype.ext (funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [x.2.1]
    · simp)
  right_inv y := Subtype.ext (funext fun i => by simp)
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun j => Fin.cases (by simp only [Fin.cons_zero]; exact continuous_const)
      (fun i => by simp only [Fin.cons_succ]; exact (continuous_apply i).comp continuous_subtype_val)
      j) _

/-- A point lies in the space exactly when it is a point of the standard simplex and all its
non-zero coordinates are labels of one listed tetrahedron. -/
theorem mem_tetrahedraSpace {c : ℕ × List (List ℕ)} {x : Fin (c.1 + 1) → ℝ} :
    x ∈ tetrahedraSpace c ↔
      x ∈ stdSimplex ℝ (Fin (c.1 + 1)) ∧ ∃ l ∈ c.2, ∀ v, x v ≠ 0 → (v : ℕ) ∈ l := by
  simp only [tetrahedraSpace, Set.mem_iUnion, closedFace, Set.mem_ofPred_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨l, hl, hx, h⟩ => ⟨hx, l, hl, fun v hv => not_not.1 fun hn => hv (h v hn)⟩,
    fun ⟨hx, l, hl, h⟩ => ⟨l, hl, hx, fun v hv => not_not.1 fun hn => hv (h v hn)⟩⟩

/-- Two lists with the same sets of labels, in any order and with any repetition, give the same
space. -/
theorem tetrahedraSpace_congr {n : ℕ} {L L' : List (List ℕ)}
    (h : ∀ s : Finset ℕ, (∃ l ∈ L, l.toFinset = s) ↔ ∃ l ∈ L', l.toFinset = s) :
    tetrahedraSpace (n, L) = tetrahedraSpace (n, L') := by
  have key : ∀ {A B : List (List ℕ)}, (∀ l ∈ A, ∃ l' ∈ B, l'.toFinset = l.toFinset) →
      tetrahedraSpace (n, A) ⊆ tetrahedraSpace (n, B) := by
    intro A B hAB x hx
    obtain ⟨h₁, l, hl, h₂⟩ := mem_tetrahedraSpace.1 hx
    obtain ⟨l', hl', he⟩ := hAB l hl
    refine mem_tetrahedraSpace.2 ⟨h₁, l', hl', fun v hv => ?_⟩
    rw [← List.mem_toFinset, he, List.mem_toFinset]
    exact h₂ v hv
  exact Set.Subset.antisymm (key fun l hl => (h _).1 ⟨l, hl, rfl⟩)
    (key fun l hl => (h _).2 ⟨l, hl, rfl⟩)

/-- A label that occurs in no tetrahedron has coordinate zero on the whole space. -/
theorem apply_eq_zero_of_unused {c : ℕ × List (List ℕ)} {x : Fin (c.1 + 1) → ℝ}
    (hx : x ∈ tetrahedraSpace c) (v : Fin (c.1 + 1)) (hv : ∀ l ∈ c.2, (v : ℕ) ∉ l) : x v = 0 := by
  obtain ⟨-, l, hl, h⟩ := mem_tetrahedraSpace.1 hx
  exact not_not.1 fun hn => hv l hl (h v hn)

/-- The five tetrahedra on five labels: the boundary of a 4-simplex. -/
abbrev fiveTetrahedra : ℕ × List (List ℕ) :=
  (5, [[2, 3, 4, 5], [1, 3, 4, 5], [1, 2, 4, 5], [1, 2, 3, 5], [1, 2, 3, 4]])

/-- One tetrahedron. -/
abbrev oneTetrahedron : ℕ × List (List ℕ) := (4, [[1, 2, 3, 4]])

/-- A label of the five tetrahedra other than `0` and `i + 1` lies in the member number `i`. -/
theorem mem_five : ∀ (i : Fin 5) (v : Fin 6), v ≠ i.succ → v ≠ 0 →
    (v : ℕ) ∈ fiveTetrahedra.2[i.val]'(by simp) := by
  decide

/-- A label of one tetrahedron other than `0` is one of its corners. -/
theorem mem_one : ∀ v : Fin 5, v ≠ 0 → (v : ℕ) ∈ [1, 2, 3, 4] := by
  decide

/-- The space of the five tetrahedra consists of the points of the standard simplex with vanishing
coordinate at `0` and at one further label. -/
theorem space_fiveTetrahedra :
    tetrahedraSpace fiveTetrahedra = {x : Fin 6 → ℝ | x 0 = 0 ∧
      (fun i : Fin 5 => x i.succ) ∈ (simplexBoundaryB 3).stdRealization} := by
  ext x
  rw [mem_tetrahedraSpace]
  simp only [Manifold.mem_realization_simplexBoundary_iff]
  rw [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hn, hs⟩, l, hl, h⟩
    have h0 : x 0 = 0 := by
      by_contra hne
      have := h 0 hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp at this
    refine ⟨h0, ⟨fun i => hn _, ?_⟩, ?_⟩
    · exact ((Fin.sum_univ_succ (n := 5) x).trans (by rw [h0, zero_add])).symm.trans hs
    · have miss : ∀ i : Fin 5, (i.succ : Fin 6).val ∉ l → x i.succ = 0 := fun i hi =>
        not_not.1 fun hne => hi (h _ hne)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, miss 0 (by decide)⟩
      · exact ⟨1, miss 1 (by decide)⟩
      · exact ⟨2, miss 2 (by decide)⟩
      · exact ⟨3, miss 3 (by decide)⟩
      · exact ⟨4, miss 4 (by decide)⟩
  · rintro ⟨h0, ⟨hn, hs⟩, i, hi⟩
    have hsum : ∑ j : Fin 6, x j = 1 :=
      ((Fin.sum_univ_succ (n := 5) x).trans (by rw [h0, zero_add])).trans hs
    refine ⟨⟨fun j => Fin.cases h0.ge (fun k => hn k) j, hsum⟩, ?_⟩
    refine ⟨fiveTetrahedra.2[i.val]'(by simp), List.getElem_mem _,
      fun v hv => ?_⟩
    have hvi : (v : Fin 6) ≠ i.succ := fun e => hv (e ▸ hi)
    have hv0 : (v : Fin 6) ≠ 0 := fun e => hv (e ▸ h0)
    exact mem_five i v hvi hv0

/-- The five tetrahedra give the 3-sphere. -/
theorem nonempty_fiveTetrahedra_homeomorph :
    Nonempty (tetrahedraSpace fiveTetrahedra ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨((Homeomorph.setCongr space_fiveTetrahedra).trans
    (dropZero fun y => y ∈ (simplexBoundaryB 3).stdRealization)).trans
    ((Homeomorph.setCongr rfl).trans (Manifold.simplexBoundaryHomeomorphSphere 3))⟩

/-- The five tetrahedra encode a triangulated closed 3-manifold. -/
theorem isTriangulatedClosedManifold_fiveTetrahedra :
    IsTriangulatedClosedManifold fiveTetrahedra := by
  refine ⟨by simp [IsTetrahedronList], ?_⟩
  obtain ⟨e⟩ := nonempty_fiveTetrahedra_homeomorph
  exact (TopManifold.isClosedManifold_sphere 3).of_homeomorph e.symm

/-- The space of one tetrahedron is the face opposite the unused label `0`. -/
theorem space_oneTetrahedron :
    tetrahedraSpace oneTetrahedron =
      {x : Fin 5 → ℝ | x 0 = 0 ∧ (fun i : Fin 4 => x i.succ) ∈ stdSimplex ℝ (Fin 4)} := by
  ext x
  rw [mem_tetrahedraSpace]
  simp only [List.mem_singleton, exists_eq_left]
  rw [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hn, hs⟩, h⟩
    have h0 : x 0 = 0 := by
      by_contra hne
      simpa using h 0 hne
    refine ⟨h0, fun i => hn _, ?_⟩
    exact ((Fin.sum_univ_succ (n := 4) x).trans (by rw [h0, zero_add])).symm.trans hs
  · rintro ⟨h0, hn, hs⟩
    have hsum : ∑ j : Fin 5, x j = 1 :=
      ((Fin.sum_univ_succ (n := 4) x).trans (by rw [h0, zero_add])).trans hs
    refine ⟨⟨fun j => Fin.cases h0.ge (fun k => hn k) j, hsum⟩, fun v hv => ?_⟩
    have hv0 : (v : Fin 5) ≠ 0 := fun e => hv (e ▸ h0)
    exact mem_one v hv0

/-- One tetrahedron is a well-formed list whose space is a closed ball, hence not a closed
3-manifold and not the 3-sphere. -/
theorem oneTetrahedron_ball :
    IsTetrahedronList oneTetrahedron ∧
      Nonempty (tetrahedraSpace oneTetrahedron ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬ IsTriangulatedClosedManifold oneTetrahedron ∧
      IsEmpty (tetrahedraSpace oneTetrahedron ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨b⟩ := SimplexBall.nonempty_homeomorph_closedBall 3
  let e : tetrahedraSpace oneTetrahedron ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ((Homeomorph.setCongr space_oneTetrahedron).trans
      (dropZero fun y => y ∈ stdSimplex ℝ (Fin 4))).trans b
  refine ⟨by simp [IsTetrahedronList], ⟨e⟩, fun h => ?_, ⟨fun f => ?_⟩⟩
  · exact TopManifold.not_isClosedManifold_closedBall (h.2.of_homeomorph e)
  · exact TopManifold.not_isClosedManifold_closedBall
      (((TopManifold.isClosedManifold_sphere 3).of_homeomorph f.symm).of_homeomorph e)

/-- The empty list encodes the empty manifold, whatever the number of labels. -/
theorem empty_list (n : ℕ) :
    IsTriangulatedClosedManifold (n, []) ∧ tetrahedraSpace (n, []) = ∅ := by
  have he : tetrahedraSpace (n, []) = ∅ := by simp [tetrahedraSpace]
  refine ⟨⟨by simp [IsTetrahedronList], ?_⟩, he⟩
  have : IsEmpty (tetrahedraSpace (n, [])) := by rw [he]; infer_instance
  exact TopManifold.isClosedManifold_of_isEmpty

/-- Lists with a repeated label, the label `0`, a label above the bound or three entries are no
inputs. -/
theorem malformed :
    ¬ IsTetrahedronList (5, [[1, 1, 2, 3]]) ∧ ¬ IsTetrahedronList (5, [[0, 1, 2, 3]]) ∧
      ¬ IsTetrahedronList (3, [[1, 2, 3, 4]]) ∧ ¬ IsTetrahedronList (5, [[1, 2, 3]]) ∧
      ¬ IsTetrahedronList (5, [[1, 2, 3, 4, 5]]) ∧ IsTetrahedronList (4, [[4, 3, 2, 1]]) := by
  simp [IsTetrahedronList]

/-- Four distinct labels among `1, …, 4` in any order form a list of tetrahedra. -/
theorem isTetrahedronList_reversed : IsTetrahedronList (4, [[4, 3, 2, 1]]) := by
  simp [IsTetrahedronList]

/-- A malformed list is no encoding, even when its realisation is a closed manifold: labels out
of range give the empty space. -/
theorem malformed_empty :
    ¬ IsTriangulatedClosedManifold (3, [[7, 7, 7, 7]]) ∧
      tetrahedraSpace (3, [[7, 7, 7, 7]]) = ∅ := by
  refine ⟨fun h => by simpa using (h.1 [7, 7, 7, 7] (by simp)).2.1, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨⟨-, hs⟩, l, hl, h⟩ := mem_tetrahedraSpace.1 hx
  simp only [List.mem_singleton] at hl
  subst hl
  have hz : ∀ v : Fin 4, x v = 0 := fun v => not_not.1 fun hne => by
    have h7 := h v hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h7
    omega
  change ∑ v : Fin 4, x v = 1 at hs
  simp [hz] at hs

end Manifold3.SphereRecognitionSanity
