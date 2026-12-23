/-
The sphere as a 0-handle and a 2-handle.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CoordinateSurface
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Topology.PiecewiseLinear.HandleDecomposition

/-!
# Two squares that make up the boundary of a tetrahedron

* `HandleDecompositionSanity.facetMap`: the square onto the facet `y 3 = 0` of the tetrahedron.
* `HandleDecompositionSanity.capMap`: the square onto the other three facets.
* `HandleDecompositionSanity.edge_subset_boundary_facet`: the edges of the facet are its boundary.
-/

noncomputable section

namespace HandleDecompositionSanity

open Set Geometry.SimplicialComplex Geometry.SimplicialComplex.CoordinateSurface

/-- Weights over the three vertices of a triangle of the points of the square, affine on either
side of the diagonal. -/
def weights (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(1 - max (p 0) (p 1)) / 2, max (p 0 - p 1) 0 / 2 + (1 + min (p 0) (p 1)) / 4,
    max (p 1 - p 0) 0 / 2 + (1 + min (p 0) (p 1)) / 4]

/-- The square onto the facet. -/
def facetMap (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![weights p 0, weights p 1, weights p 2, 0]

/-- The least weight. -/
def least (p : Fin 2 → ℝ) : ℝ :=
  min (weights p 0) (min (weights p 1) (weights p 2))

/-- The square onto the three facets at the vertex `3`. -/
def capMap (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![weights p 0 - least p, weights p 1 - least p, weights p 2 - least p, 3 * least p]

theorem weights_injective : Function.Injective weights := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [weights] at h0 h1 h2
  ext i
  rcases le_total (p 0) (p 1) with a | a <;> rcases le_total (q 0) (q 1) with b | b <;>
    simp [a, b] at h0 h1 h2 <;> fin_cases i <;> simp <;> linarith

theorem facetMap_injective : Function.Injective facetMap := fun p q h => weights_injective <|
  funext fun i => by
    fin_cases i
    exacts [congrFun h 0, congrFun h 1, congrFun h 2]

theorem capMap_injective : Function.Injective capMap := fun p q h => by
  have h3 : least p = least q := by simpa [capMap] using congrFun h 3
  refine weights_injective (funext fun i => ?_)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [capMap, h3] at h0 h1 h2
  fin_cases i <;> assumption

theorem exists_three {P : Fin 3 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  simp [Fin.exists_fin_succ]

theorem weights_facts {p : Fin 2 → ℝ} (hp : p ∈ Icc (-1) 1) :
    (∀ i, 0 ≤ weights p i) ∧ weights p 0 + weights p 1 + weights p 2 = 1 ∧
      ((∃ i, weights p i = 0) ↔ p ∈ attachingRegion 2 2) := by
  have a0 : -1 ≤ p 0 := hp.1 0
  have a1 : -1 ≤ p 1 := hp.1 1
  have b0 : p 0 ≤ 1 := hp.2 0
  have b1 : p 1 ≤ 1 := hp.2 1
  have hreg : p ∈ attachingRegion 2 2 ↔ p 0 = 1 ∨ p 0 = -1 ∨ p 1 = 1 ∨ p 1 = -1 := by
    show (p ∈ Icc (-1) 1 ∧ _) ↔ _
    rw [and_iff_right hp]
    simp [Fin.exists_fin_two, abs_eq, or_assoc]
  rcases le_total (p 0) (p 1) with h | h
  · refine ⟨fun i => by fin_cases i <;> simp [weights, h] <;> linarith,
      by simp [weights, h]; ring, ?_⟩
    rw [hreg, exists_three]
    simp only [weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, max_eq_right h,
      min_eq_left h, max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
    constructor
    · rintro (e | e | e)
      exacts [Or.inr (Or.inr (Or.inl (by linarith))), Or.inr (Or.inl (by linarith)),
        Or.inr (Or.inl (by linarith))]
    · rintro (e | e | e | e)
      exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith)), Or.inl (by linarith),
        Or.inr (Or.inl (by linarith))]
  · refine ⟨fun i => by fin_cases i <;> simp [weights, h] <;> linarith,
      by simp [weights, h]; ring, ?_⟩
    rw [hreg, exists_three]
    simp only [weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, max_eq_left h,
      min_eq_right h, max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
    constructor
    · rintro (e | e | e)
      exacts [Or.inl (by linarith), Or.inr (Or.inr (Or.inr (by linarith))),
        Or.inr (Or.inr (Or.inr (by linarith)))]
    · rintro (e | e | e | e)
      exacts [Or.inl (by linarith), Or.inr (Or.inr (by linarith)), Or.inl (by linarith),
        Or.inr (Or.inr (by linarith))]

theorem weights_surjective {w : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : w 0 + w 1 + w 2 = 1) :
    ∃ p ∈ Icc (-1 : Fin 2 → ℝ) 1, weights p = w := by
  refine ⟨![1 - 2 * w 0 - max (2 * (w 2 - w 1)) 0, 1 - 2 * w 0 - max (2 * (w 1 - w 2)) 0], ?_, ?_⟩
  · have := h0 0; have := h0 1; have := h0 2
    rcases max_cases (2 * (w 2 - w 1)) 0 with ⟨e1, h⟩ | ⟨e1, h⟩ <;>
      rcases max_cases (2 * (w 1 - w 2)) 0 with ⟨e2, h'⟩ | ⟨e2, h'⟩ <;>
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [e1, e2] <;> linarith
  · rcases le_total (w 1) (w 2) with h | h
    · have e1 : max (2 * (w 2 - w 1)) 0 = 2 * (w 2 - w 1) := max_eq_left (by linarith)
      have e2 : max (2 * (w 1 - w 2)) 0 = 0 := max_eq_right (by linarith)
      ext i
      simp only [weights, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
      rw [max_eq_right (by linarith), min_eq_left (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith)]
      fin_cases i <;> simp <;> linarith
    · have e1 : max (2 * (w 2 - w 1)) 0 = 0 := max_eq_right (by linarith)
      have e2 : max (2 * (w 1 - w 2)) 0 = 2 * (w 1 - w 2) := max_eq_left (by linarith)
      ext i
      simp only [weights, Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2]
      rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith)]
      fin_cases i <;> simp <;> linarith

theorem least_nonneg {p : Fin 2 → ℝ} (hp : p ∈ Icc (-1) 1) : 0 ≤ least p :=
  le_min ((weights_facts hp).1 0) (le_min ((weights_facts hp).1 1) ((weights_facts hp).1 2))

theorem least_eq_zero_iff {p : Fin 2 → ℝ} (hp : p ∈ Icc (-1) 1) :
    least p = 0 ↔ p ∈ attachingRegion 2 2 := by
  obtain ⟨h0, -, h⟩ := weights_facts hp
  rw [← h, exists_three, least]
  constructor
  · intro e
    rcases min_choice (weights p 0) (min (weights p 1) (weights p 2)) with e' | e' <;>
      rw [e'] at e
    · exact Or.inl e
    · rcases min_choice (weights p 1) (weights p 2) with e'' | e'' <;> rw [e''] at e
      exacts [Or.inr (Or.inl e), Or.inr (Or.inr e)]
  · intro e
    refine le_antisymm ?_ (le_min (h0 0) (le_min (h0 1) (h0 2)))
    rcases e with e | e | e
    · exact (min_le_left _ _).trans e.le
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans e.le)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans e.le)

/-- The square covers the facet. -/
theorem image_facetMap : facetMap '' Icc (-1) 1 = (realised facetFaces).space := by
  ext y
  rw [mem_space_facet]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h0, h1, -⟩ := weights_facts hp
    exact ⟨fun i => by fin_cases i <;> simp [facetMap, h0], by
      rw [Fin.sum_univ_four]; simpa [facetMap] using h1, by simp [facetMap]⟩
  · rintro ⟨h0, h1, h3⟩
    rw [Fin.sum_univ_four, h3, add_zero] at h1
    obtain ⟨p, hp, e⟩ := weights_surjective (w := ![y 0, y 1, y 2])
      (fun i => by fin_cases i <;> simp [h0]) (by simpa using h1)
    exact ⟨p, hp, funext fun i => by fin_cases i <;> simp [facetMap, e, h3]⟩

/-- The square covers the part of the sphere where one of the first three weights is `0`. -/
theorem image_capMap : capMap '' Icc (-1) 1 =
    {y | (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 + y 3 = 1 ∧ (y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0)} := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h0, h1, -⟩ := weights_facts hp
    have hl : ∀ i, least p ≤ weights p i := fun i => by
      fin_cases i
      exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)]
    refine ⟨fun i => ?_, by simp [capMap]; linarith, ?_⟩
    · fin_cases i <;> simp [capMap, hl, least_nonneg hp]
    · rcases min_choice (weights p 0) (min (weights p 1) (weights p 2)) with e | e
      · exact Or.inl (by simp [capMap, least, e])
      · rcases min_choice (weights p 1) (weights p 2) with e' | e'
        · exact Or.inr (Or.inl (by simp [capMap, show least p = _ from e.trans e']))
        · exact Or.inr (Or.inr (by simp [capMap, show least p = _ from e.trans e']))
  · rintro ⟨h0, h1, h⟩
    obtain ⟨p, hp, e⟩ := weights_surjective (w := fun i => ![y 0, y 1, y 2] i + y 3 / 3)
      (fun i => by have := h0 0; have := h0 1; have := h0 2; have := h0 3
                   fin_cases i <;> simp <;> linarith)
      (by simp; linarith)
    have hl : least p = y 3 / 3 := by
      have := h0 0; have := h0 1; have := h0 2
      simp only [least, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine le_antisymm ?_ (le_min (by linarith) (le_min (by linarith) (by linarith)))
      rcases h with h | h | h
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
    refine ⟨p, hp, funext fun i => ?_⟩
    fin_cases i <;> simp [capMap, e, hl] <;> ring

/-- Both maps are PL embeddings of the square. -/
theorem isPLEmbeddingOn_facetMap_capMap :
    IsPLEmbeddingOn (Icc (-1 : Fin 2 → ℝ) 1) facetMap ∧
      IsPLEmbeddingOn (Icc (-1 : Fin 2 → ℝ) 1) capMap := by
  classical
  let x : Fin 2 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    (LinearMap.proj i : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  let c : ℝ → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun r => AffineMap.const ℝ _ r
  -- the weights on the two sides of the diagonal
  let w : Bool → Fin 3 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun s =>
    if s then ![(1 / 2 : ℝ) • (c 1 - x 0), (1 / 2 : ℝ) • (x 0 - x 1) + (1 / 4 : ℝ) • (c 1 + x 1),
      (1 / 4 : ℝ) • (c 1 + x 1)]
    else ![(1 / 2 : ℝ) • (c 1 - x 1), (1 / 4 : ℝ) • (c 1 + x 0),
      (1 / 2 : ℝ) • (x 1 - x 0) + (1 / 4 : ℝ) • (c 1 + x 0)]
  let L : Set ((Fin 2 → ℝ) →ᵃ[ℝ] ℝ) := insert (x 0 - x 1)
    (range fun q : Bool × Fin 3 × Fin 3 => w q.1 q.2.1 - w q.1 q.2.2)
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (-1 : Fin 2 → ℝ) 1 (L := L)
    ((finite_range _).insert _)
  have key : ∀ σ ∈ T.faces, ∃ a : Fin 4 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ,
      ∀ p ∈ convexHull ℝ (σ : Set (Fin 2 → ℝ)),
        (∀ i, weights p i = ![a 0, a 1, a 2] i p) ∧ least p = a 3 p := by
    intro σ hσ
    obtain ⟨s, hs⟩ : ∃ s, ∀ p ∈ convexHull ℝ (σ : Set (Fin 2 → ℝ)), ∀ i, weights p i = w s i p := by
      rcases hsign σ hσ (x 0 - x 1) (mem_insert _ _) with h | h
      · refine ⟨true, fun p hp i => ?_⟩
        have h' : p 1 ≤ p 0 := by simpa [x, sub_nonneg] using h p hp
        fin_cases i <;> simp [weights, w, x, c, h'] <;> ring
      · refine ⟨false, fun p hp i => ?_⟩
        have h' : p 0 ≤ p 1 := by simpa [x, sub_nonpos] using h p hp
        fin_cases i <;> simp [weights, w, x, c, h'] <;> ring
    have cmp : ∀ i j, (∀ p ∈ convexHull ℝ (σ : Set (Fin 2 → ℝ)), w s j p ≤ w s i p) ∨
        ∀ p ∈ convexHull ℝ (σ : Set (Fin 2 → ℝ)), w s i p ≤ w s j p := fun i j =>
      (hsign σ hσ _ (mem_insert_of_mem _ ⟨(s, i, j), rfl⟩)).imp
        (fun h p hp => by simpa [sub_nonneg] using h p hp)
        fun h p hp => by simpa [sub_nonpos] using h p hp
    obtain ⟨k, hk⟩ : ∃ k, ∀ p ∈ convexHull ℝ (σ : Set (Fin 2 → ℝ)),
        min (w s 0 p) (min (w s 1 p) (w s 2 p)) = w s k p := by
      rcases cmp 1 2 with h | h
      · rcases cmp 0 2 with h' | h'
        · exact ⟨2, fun p hp => by rw [min_eq_right (h p hp), min_eq_right (h' p hp)]⟩
        · exact ⟨0, fun p hp => by rw [min_eq_right (h p hp), min_eq_left (h' p hp)]⟩
      · rcases cmp 0 1 with h' | h'
        · exact ⟨1, fun p hp => by rw [min_eq_left (h p hp), min_eq_right (h' p hp)]⟩
        · exact ⟨0, fun p hp => by rw [min_eq_left (h p hp), min_eq_left (h' p hp)]⟩
    refine ⟨![w s 0, w s 1, w s 2, w s k], fun p hp => ⟨fun i => ?_, ?_⟩⟩
    · rw [hs p hp i]
      fin_cases i <;> simp
    · simp [least, hs p hp, hk p hp]
  refine ⟨isPLEmbeddingOn_of_cells T hT hsp facetMap_injective.injOn fun σ hσ => ?_,
    isPLEmbeddingOn_of_cells T hT hsp capMap_injective.injOn fun σ hσ => ?_⟩
  · obtain ⟨a, ha⟩ := key σ hσ
    refine ⟨AffineMap.pi fun i => ![a 0, a 1, a 2, 0] i, fun p hp => ?_⟩
    obtain ⟨h, -⟩ := ha p hp
    ext i
    fin_cases i <;> simp [facetMap, h]
  · obtain ⟨a, ha⟩ := key σ hσ
    refine ⟨AffineMap.pi fun i => ![a 0 - a 3, a 1 - a 3, a 2 - a 3, (3 : ℝ) • a 3] i,
      fun p hp => ?_⟩
    obtain ⟨h, h'⟩ := ha p hp
    ext i
    fin_cases i <;> simp [capMap, h, h']

/-- The edges of the facet lie in its boundary. -/
theorem edge_subset_boundary_facet {y : Fin 4 → ℝ} (hy : y ∈ (realised facetFaces).space)
    (hz : y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0) : y ∈ ((realised facetFaces).boundary 2).space := by
  classical
  obtain ⟨k, hk3, hk⟩ : ∃ k : Fin 4, k ≠ 3 ∧ y k = 0 := by
    rcases hz with h | h | h
    exacts [⟨0, by decide, h⟩, ⟨1, by decide, h⟩, ⟨2, by decide, h⟩]
  obtain ⟨h0, h1, h3⟩ := mem_space_facet.1 hy
  let u : Finset (Fin 4) := {i | i ≠ k ∧ i ≠ 3}
  have hu : u ∈ facetFaces.faces ∧ u.card = 2 := by
    have : ∀ j : Fin 4, j ≠ 3 →
        ((({i | i ≠ j ∧ i ≠ 3} : Finset (Fin 4)).Nonempty ∧
          3 ∉ ({i | i ≠ j ∧ i ≠ 3} : Finset (Fin 4))) ∧
            ({i | i ≠ j ∧ i ≠ 3} : Finset (Fin 4)).card = 2) := by decide
    exact this k hk3
  have hyu : y ∈ convexHull ℝ ((u.image basis : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)) := by
    have e : y = ∑ i ∈ u, y i • basis i := by
      rw [Finset.sum_subset (Finset.subset_univ u) fun i _ hi => ?_]
      · ext j
        simp [basis, Pi.single_apply]
      · simp [u] at hi
        by_cases hik : i = k
        · simp [hik, hk]
        · simp [hi hik, h3]
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) ?_ fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
    rw [← h1]
    refine Finset.sum_subset (Finset.subset_univ u) fun i _ hi => ?_
    simp [u] at hi
    by_cases hik : i = k
    · simp [hik, hk]
    · simp [hi hik, h3]
  refine mem_space_iff.2 ⟨u.image basis, ⟨image_basis_mem_faces_iff.2 hu.1, u.image basis,
    image_basis_mem_faces_iff.2 hu.1, subset_rfl, ?_, ?_⟩, hyu⟩
  · rw [Finset.card_image_of_injective _ basis_injective, hu.2]
  refine ⟨({i | i ≠ 3} : Finset (Fin 4)).image basis, ⟨?_, ?_, ?_⟩, fun w hw => ?_⟩
  · refine image_basis_mem_faces_iff.2 ?_
    simp only [mem_facetFaces]
    decide
  · exact Finset.image_subset_image fun i hi => by simp [u] at hi ⊢; exact hi.2
  · rw [Finset.card_image_of_injective _ basis_injective]
    decide
  · obtain ⟨hw, -, hwc⟩ := hw
    obtain ⟨v, hv, rfl⟩ := mem_faces_iff.1 hw
    rw [Finset.card_image_of_injective _ basis_injective] at hwc
    have key : ∀ v : Finset (Fin 4), 3 ∉ v → v.card = 3 → v = ({i | i ≠ 3} : Finset (Fin 4)) := by
      decide
    rw [key v (mem_facetFaces.1 hv).2 hwc]

end HandleDecompositionSanity
