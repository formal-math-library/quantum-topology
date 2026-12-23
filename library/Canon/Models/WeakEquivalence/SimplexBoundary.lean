import Canon.Models.WeakEquivalence.Defs
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

open scoped Topology

namespace WeakEquivalence

variable {m : ℕ}

/-- The `i`-th face `Δᵐ → Δᵐ⁺¹`: insert the coordinate `0` at the place `i`. -/
def face (i : Fin (m + 2)) : C(Simplex m, Simplex (m + 1)) where
  toFun y := ⟨Fin.insertNth i (0 : ℝ) y.1, fun j => by
      induction j using Fin.succAboveCases i with
      | x => rw [Fin.insertNth_apply_same]
      | p k => rw [Fin.insertNth_apply_succAbove]; exact y.2.1 k, by
      rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_add]
      simp only [Fin.insertNth_apply_succAbove]
      exact y.2.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun j => by
    induction j using Fin.succAboveCases i with
    | x => simp only [Fin.insertNth_apply_same]; exact continuous_const
    | p k =>
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply k).comp continuous_subtype_val) _

/-- The `i`-th coordinate vanishes on the `i`-th face. -/
theorem face_apply_same (i : Fin (m + 2)) (y : Simplex m) :
    (face i y).1 i = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 y.1

/-- The other coordinates of a point of the `i`-th face are those of the point of `Δᵐ`. -/
theorem face_apply_succAbove (i : Fin (m + 2)) (y : Simplex m) (k : Fin (m + 1)) :
    (face i y).1 (i.succAbove k) = y.1 k :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 0 y.1 k

/-- The faces are injective. -/
theorem face_injective (i : Fin (m + 2)) : Function.Injective (face (m := m) i) := fun y y' h =>
  Subtype.ext (funext fun k => by
    rw [← face_apply_succAbove i y k, ← face_apply_succAbove i y' k, h])

/-- The faces lie in the boundary. -/
theorem face_mem_boundary (i : Fin (m + 2)) (y : Simplex m) :
    face i y ∈ simplexBoundary (m + 1) := ⟨i, face_apply_same i y⟩

/-- A point of `Δᵐ⁺¹` whose `i`-th coordinate vanishes lies on the `i`-th face. -/
theorem exists_face_eq (i : Fin (m + 2)) (x : Simplex (m + 1))
    (hx : x.1 i = 0) : ∃ y, face i y = x := by
  refine ⟨⟨fun k => x.1 (i.succAbove k), fun k => x.2.1 _, ?_⟩,
    Subtype.ext (funext fun j => ?_)⟩
  · have h := x.2.2
    rw [Fin.sum_univ_succAbove _ i, hx, zero_add] at h
    exact h
  · induction j using Fin.succAboveCases i with
    | x => rw [face_apply_same, hx]
    | p k => rw [face_apply_succAbove]

/-- The continuous map from the disjoint union of the `m + 2` faces of the simplex onto its
boundary, given on each summand by the corresponding face inclusion. -/
def faces : C(Σ _ : Fin (m + 2), Simplex m, simplexBoundary (m + 1)) where
  toFun q := ⟨face q.1 q.2, face_mem_boundary q.1 q.2⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_sigma fun i => (face i).continuous) _

/-- The faces cover the boundary. -/
theorem faces_surjective : Function.Surjective (faces (m := m)) := by
  rintro ⟨x, i, hx⟩
  obtain ⟨y, rfl⟩ := exists_face_eq i x hx
  exact ⟨⟨i, y⟩, rfl⟩

/-- The boundary of `Δᵐ⁺¹` is a quotient of the disjoint union of the faces. -/
theorem isQuotientMap_faces : Topology.IsQuotientMap (faces (m := m)) :=
  Topology.IsQuotientMap.of_surjective_continuous faces_surjective faces.continuous

/-- The `i`-th face is the map of standard simplices induced by `i.succAbove`. -/
theorem map_succAbove (i : Fin (m + 2)) (y : Simplex m) :
    stdSimplex.map i.succAbove y = face i y := by
  refine Subtype.ext (funext fun j => ?_)
  refine (congrFun (stdSimplex.map_coe i.succAbove y) j).trans ?_
  rw [FunOnFinite.linearMap_apply_apply]
  induction j using Fin.succAboveCases i with
  | x =>
    rw [face_apply_same]
    exact Finset.sum_eq_zero fun k hk => absurd (Finset.mem_filter.1 hk).2 (Fin.succAbove_ne i k)
  | p k =>
    rw [face_apply_succAbove, Finset.sum_eq_single k]
    · rfl
    · intro k' hk' hne
      exact absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 hk').2) hne
    · intro hk
      exact (hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩)).elim

/-- The cosimplicial identity `dʲ⁺¹ dⁱ = dⁱ dʲ` for `i ≤ j`. -/
theorem face_face {i j : Fin (m + 2)} (h : i ≤ j) (w : Simplex m) :
    face j.succ (face i w) = face i.castSucc (face j w) := by
  rw [← map_succAbove, ← map_succAbove, ← map_succAbove, ← map_succAbove,
    stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  congr 1
  exact funext fun k => congrArg (fun φ : (SimplexCategory.mk m) ⟶ (SimplexCategory.mk (m + 2)) =>
    φ.toOrderHom k) (SimplexCategory.δ_comp_δ h)

/-- Two different faces of `Δᵐ⁺²` meet in a common face of both. -/
theorem exists_face_face {i j : Fin (m + 2)} (h : i ≤ j) {y y' : Simplex (m + 1)}
    (e : face i.castSucc y = face j.succ y') : ∃ w, y = face j w ∧ y' = face i w := by
  have h1 : y.1 j = 0 := by
    have := face_apply_succAbove i.castSucc y j
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h), e,
      face_apply_same] at this
    exact this.symm
  have h2 : y'.1 i = 0 := by
    have := face_apply_succAbove j.succ y' i
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h), ← e,
      face_apply_same] at this
    exact this.symm
  obtain ⟨w, rfl⟩ := exists_face_eq j y h1
  obtain ⟨w', rfl⟩ := exists_face_eq i y' h2
  rw [← face_face h] at e
  exact ⟨w, rfl, congrArg _ (face_injective i (face_injective j.succ e)).symm⟩

/-- The two faces of `Δ¹` do not meet. -/
theorem face_ne_face_zero {i j : Fin 2} (h : i ≠ j) (y y' : Simplex 0) : face i y ≠ face j y' := by
  intro e
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h.symm
  have h1 := face_apply_succAbove i y k
  rw [hk, e, face_apply_same] at h1
  have h2 := y.2.2
  rw [Fin.sum_univ_one, Subsingleton.elim 0 k, ← h1] at h2
  exact zero_ne_one h2

variable {E : Type*} [TopologicalSpace E]

/-- The map on the boundary of `Δᵐ⁺¹` glued from maps on the faces that agree where faces meet. -/
noncomputable def glue (θ : Fin (m + 2) → C(Simplex m, E))
    (h : ∀ i j y y', face i y = face j y' → θ i y = θ j y') : C(simplexBoundary (m + 1), E) :=
  isQuotientMap_faces.lift ⟨fun q => θ q.1 q.2, continuous_sigma fun i => (θ i).continuous⟩
    fun q q' hq => h q.1 q'.1 q.2 q'.2 (congrArg Subtype.val hq)

/-- The glued map is `θᵢ` on the `i`-th face. -/
theorem glue_face (θ : Fin (m + 2) → C(Simplex m, E))
    (h : ∀ i j y y', face i y = face j y' → θ i y = θ j y') (i : Fin (m + 2)) (y : Simplex m) :
    glue θ h ⟨face i y, face_mem_boundary i y⟩ = θ i y :=
  congrArg (fun g : C(Σ _ : Fin (m + 2), Simplex m, E) => g ⟨i, y⟩)
    (isQuotientMap_faces.lift_comp
      ⟨fun q => θ q.1 q.2, continuous_sigma fun i => (θ i).continuous⟩
      fun q q' hq => h q.1 q'.1 q.2 q'.2 (congrArg Subtype.val hq))

end WeakEquivalence
