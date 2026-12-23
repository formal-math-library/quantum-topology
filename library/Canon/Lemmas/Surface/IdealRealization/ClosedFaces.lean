/-
The characteristic maps of the faces of an ideal triangulation are closed maps with finite fibres.
-/
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange

/-!
# The characteristic maps of the faces are closed maps

The characteristic map of a face of an ideal triangulation is a closed map: the points of the
triangles which are glued to the points of a closed subset of a triangle form a closed set, a
finite union of reflected copies of its traces on the sides.  Every point of the surface has
finitely many preimages in a triangle.

## Main statements

* `Surface.IdealTriangulation.isClosedMap_faceMap`
* `Surface.IdealTriangulation.finite_preimage_faceMap`
-/

open Topology

namespace Surface

namespace IdealTriangulation

open DiagonalExchange

/-- The reflection of the triangle which carries the side `l` onto the side `k` with the ends
exchanged: the point with coordinates `a, b, c` at `l, l + 1, l + 2` goes to the point with
coordinates `b, a, c` at `k, k + 1, k + 2`. -/
def sideSwap (k l : Fin 3) (y : idealTriangle) : idealTriangle :=
  ⟨tri k ((y : Fin 3 → ℝ) (l + 1)) ((y : Fin 3 → ℝ) l) ((y : Fin 3 → ℝ) (l + 2)), by
    have hs := idealTriangle_sum y.2 l
    exact tri_mem k (idealTriangle_nonneg y.2 _) (idealTriangle_nonneg y.2 _)
      (idealTriangle_nonneg y.2 _) (by linarith) (idealTriangle_lt_one y.2 _)
      (idealTriangle_lt_one y.2 _) (idealTriangle_lt_one y.2 _)⟩

/-- The reflection of the triangle is continuous. -/
theorem continuous_sideSwap (k l : Fin 3) : Continuous (sideSwap k l) :=
  Continuous.subtype_mk
    (continuous_tri k (continuous_coord (l + 1)) (continuous_coord l) (continuous_coord (l + 2))) _

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The points of the face `g` which have the same image in the surface as some point of a set
`C` of points of the face `f`: the points of `C` itself if `g = f`, and the reflections of the
points of `C` on the sides of `f` glued to sides of `g`. -/
theorem exists_mem_faceMap_eq_iff (f g : F) (C : Set idealTriangle) (y : idealTriangle) :
    (∃ x ∈ C, T.faceMap f x = T.faceMap g y) ↔
      (g = f ∧ y ∈ C) ∨ ∃ k l : Fin 3, ((f, k) ≠ (g, l) ∧ T.side f k = T.side g l) ∧
        (y : Fin 3 → ℝ) (l + 2) = 0 ∧ sideSwap k l y ∈ C := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases T.faceMap_eq_faceMap_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨k, l, hne, hs, hxk, hyl, h1, h2⟩
    · exact Or.inl ⟨rfl, hx⟩
    · refine Or.inr ⟨k, l, ⟨hne, hs⟩, hyl, ?_⟩
      have : sideSwap k l y = x := by
        refine ext_at k ?_ ?_ ?_
        · show tri k _ _ _ k = _
          rw [tri_self]
          exact h2
        · show tri k _ _ _ (k + 1) = _
          rw [tri_add_one]
          exact h1
        · show tri k _ _ _ (k + 2) = _
          rw [tri_add_two]
          exact hyl.trans hxk.symm
      rw [this]
      exact hx
  · rintro (⟨rfl, hy⟩ | ⟨k, l, ⟨hne, hs⟩, hyl, hC⟩)
    · exact ⟨y, hy, rfl⟩
    · refine ⟨sideSwap k l y, hC,
        T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hne, hs, ?_, hyl, ?_, ?_⟩)⟩
      · show tri k _ _ _ (k + 2) = 0
        rw [tri_add_two]
        exact hyl
      · show _ = tri k _ _ _ (k + 1)
        rw [tri_add_one]
      · show _ = tri k _ _ _ k
        rw [tri_self]

/-- The points of a closed set at which a fixed proposition holds form a closed set. -/
theorem isClosed_setOf_and {X : Type*} [TopologicalSpace X] (P : Prop) {A : Set X}
    (hA : IsClosed A) : IsClosed {y | P ∧ y ∈ A} := by
  by_cases hP : P
  · have : {y | P ∧ y ∈ A} = A := by
      ext y
      exact ⟨fun h => h.2, fun h => ⟨hP, h⟩⟩
    rw [this]
    exact hA
  · have : {y | P ∧ y ∈ A} = ∅ := by
      ext y
      exact ⟨fun h => hP h.1, fun h => h.elim⟩
    rw [this]
    exact isClosed_empty

/-- The characteristic map of a face of an ideal triangulation is a closed map. -/
theorem isClosedMap_faceMap (f : F) : IsClosedMap (T.faceMap f) := by
  intro C hC
  rw [← isOpen_compl_iff, T.isOpen_iff_faceMap]
  intro g
  have h : {y : idealTriangle | T.faceMap g y ∈ (T.faceMap f '' C)ᶜ} =
      ({y : idealTriangle | g = f ∧ y ∈ C} ∪ ⋃ k : Fin 3, ⋃ l : Fin 3,
        {y : idealTriangle | ((f, k) ≠ (g, l) ∧ T.side f k = T.side g l) ∧
          y ∈ {y : idealTriangle | (y : Fin 3 → ℝ) (l + 2) = 0} ∩ sideSwap k l ⁻¹' C})ᶜ := by
    ext y
    have h1 := T.exists_mem_faceMap_eq_iff f g C y
    constructor
    · intro hy hy'
      have h2 : ∃ x ∈ C, T.faceMap f x = T.faceMap g y := by
        refine h1.2 ?_
        rcases hy' with hy' | hy'
        · exact Or.inl hy'
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy'
          obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hk
          exact Or.inr ⟨k, l, hl.1, hl.2.1, hl.2.2⟩
      exact hy h2
    · intro hy hy'
      obtain ⟨x, hx, hxy⟩ := hy'
      refine hy ?_
      rcases h1.1 ⟨x, hx, hxy⟩ with h2 | ⟨k, l, h2, h3, h4⟩
      · exact Or.inl h2
      · exact Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨l, h2, h3, h4⟩⟩)
  rw [h, isOpen_compl_iff]
  refine IsClosed.union (isClosed_setOf_and _ hC)
    (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun l => ?_)
  exact isClosed_setOf_and _ ((isClosed_eq (continuous_coord (l + 2)) continuous_const).inter
    (hC.preimage (continuous_sideSwap k l)))

/-- A point of the surface has finitely many preimages in a triangle. -/
theorem finite_preimage_faceMap (f : F) (s : S) : (T.faceMap f ⁻¹' {s}).Finite := by
  by_cases h0 : ∃ x₀, T.faceMap f x₀ = s
  · obtain ⟨x₀, hx₀⟩ := h0
    by_cases h1 : ∃ x₁, T.faceMap f x₁ = s ∧ x₁ ≠ x₀
    · obtain ⟨x₁, hx₁, hne⟩ := h1
      refine (Set.toFinite {x₀, x₁}).subset fun x hx => ?_
      have hx' : T.faceMap f x = s := hx
      rcases T.preimage_le_two (p := ⟨f, x₀⟩) (q := ⟨f, x₁⟩) (r := ⟨f, x⟩)
        (hx₀.trans hx₁.symm) (hx₁.trans hx'.symm) with h | h | h
      · exact absurd (eq_of_heq (Sigma.mk.inj h).2).symm hne
      · exact Or.inr (eq_of_heq (Sigma.mk.inj h).2).symm
      · exact Or.inl (eq_of_heq (Sigma.mk.inj h).2).symm
    · refine (Set.finite_singleton x₀).subset fun x hx => ?_
      by_contra hne
      exact h1 ⟨x, hx, hne⟩
  · refine Set.finite_empty.subset fun x hx => ?_
    exact absurd ⟨x, hx⟩ h0

end IdealTriangulation

end Surface
