/-
PL arcs on the boundary of a triangle, for the tests of handle decompositions.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.SegmentManifold

/-!
# Arcs on a triangle

* `Geometry.SimplicialComplex.exists_edge_arc`: a PL embedded interval onto an edge.
* `Geometry.SimplicialComplex.exists_bent_arc`: a PL embedded interval onto two edges.
* `Geometry.SimplicialComplex.space_triangleCircle_subset`: the circle is its three edges.
-/

namespace Geometry.SimplicialComplex

open Set

/-- The circle is covered by its edges. -/
theorem space_triangleCircle_subset {x : Fin 3 → ℝ} (hx : x ∈ triangleCircle.space) :
    x ∈ segment ℝ (Pi.single 0 (1 : ℝ)) (Pi.single 1 1) ∪
      segment ℝ (Pi.single 1 (1 : ℝ)) (Pi.single 2 1) ∪
        segment ℝ (Pi.single 2 (1 : ℝ)) (Pi.single 0 1) := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨w, hw, rfl⟩ := hu
  have he : ∀ k : Fin (2 + 1), toCoordinates (Finsupp.single k 1) = (Pi.single k 1 : Fin 3 → ℝ) :=
    fun k => by
    ext l
    show (Finsupp.single k (1 : ℝ)) l = _
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hsub : w ⊆ {0, 1} ∨ w ⊆ {1, 2} ∨ w ⊆ {2, 0} := by
    have key : ∀ w : Finset (Fin 3), w ≠ Finset.univ →
        w ⊆ {0, 1} ∨ w ⊆ {1, 2} ∨ w ⊆ {2, 0} := by decide
    exact key w hw.2
  have hmono : ∀ i j : Fin 3, w ⊆ {i, j} →
      x ∈ segment ℝ (Pi.single i (1 : ℝ)) (Pi.single j 1) := fun i j h => by
    rw [← convexHull_pair]
    refine convexHull_mono ?_ hxs
    intro y hy
    simp only [Finset.coe_image, mem_image] at hy
    obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := hy
    have := h hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact Or.inl (he _)
    · exact Or.inr (he _)
  rcases hsub with h | h | h
  exacts [Or.inl (Or.inl (hmono 0 1 h)), Or.inl (Or.inr (hmono 1 2 h)), Or.inr (hmono 2 0 h)]

/-- An interval onto an edge. -/
theorem exists_edge_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E}
    (hab : a ≠ b) : ∃ h : (Fin 1 → ℝ) → E, IsPLEmbeddingOn (Icc (-1) 1) h ∧
      h '' Icc (-1) 1 = segment ℝ a b := by
  let g : (Fin 1 → ℝ) →ᵃ[ℝ] E := (AffineMap.lineMap a b).comp
    ((2 : ℝ)⁻¹ • ((LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ _ 1))
  have hg : ∀ p, g p = AffineMap.lineMap a b ((p 0 + 1) / 2) := fun p => by
    simp [g, div_eq_inv_mul, mul_add]
  refine ⟨g, isPLEmbeddingOn_affine (isCompactPolyhedron_Icc _ _) g fun p _ q _ h => ?_, ?_⟩
  · rw [hg, hg] at h
    have := AffineMap.lineMap_injective ℝ hab h
    funext i
    rw [Fin.eq_zero i]
    linarith
  · rw [segment_eq_image_lineMap]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : -1 ≤ p 0 := hp.1 0
      have h2 : p 0 ≤ 1 := hp.2 0
      exact ⟨(p 0 + 1) / 2, ⟨by linarith, by linarith⟩, (hg p).symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun _ => 2 * t - 1, ⟨fun i => ?_, fun i => ?_⟩, by rw [hg]; ring_nf⟩
      · simp; linarith [ht.1]
      · simp; linarith [ht.2]

/-- An interval onto the two edges at `e 2`. -/
theorem exists_bent_arc : ∃ h : (Fin 1 → ℝ) → (Fin 3 → ℝ), IsPLEmbeddingOn (Icc (-1) 1) h ∧
    h '' Icc (-1) 1 = segment ℝ (Pi.single 1 (1 : ℝ)) (Pi.single 2 1) ∪
      segment ℝ (Pi.single 2 (1 : ℝ)) (Pi.single 0 1) ∧
    h (fun _ => -1) = Pi.single 1 1 ∧ h (fun _ => 1) = Pi.single 0 1 := by
  let f : (Fin 1 → ℝ) → (Fin 3 → ℝ) := fun p =>
    ![max (p 0) 0, max (-(p 0)) 0, 1 - max (p 0) 0 - max (-(p 0)) 0]
  let ℓ : (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (-1 : Fin 1 → ℝ) 1 (L := {ℓ}) (finite_singleton _)
  refine ⟨f, isPLEmbeddingOn_of_cells T hT hsp (fun p _ q _ h => ?_) (fun σ hσ => ?_), ?_,
    funext fun i => by fin_cases i <;> simp [f], funext fun i => by fin_cases i <;> simp [f]⟩
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    funext i
    rw [Fin.eq_zero i]
    linarith [max_zero_sub_max_neg_zero_eq_self (p 0), max_zero_sub_max_neg_zero_eq_self (q 0)]
  · rcases hsign σ hσ ℓ rfl with hs | hs
    · refine ⟨AffineMap.pi fun i => ![ℓ, AffineMap.const ℝ _ 0, AffineMap.const ℝ _ 1 - ℓ] i,
        fun p hp => ?_⟩
      have : 0 ≤ p 0 := hs p hp
      funext i
      fin_cases i <;> simp [f, ℓ, this]
    · refine ⟨AffineMap.pi fun i => ![AffineMap.const ℝ _ 0, -ℓ, AffineMap.const ℝ _ 1 + ℓ] i,
        fun p hp => ?_⟩
      have : p 0 ≤ 0 := hs p hp
      funext i
      fin_cases i <;> simp [f, ℓ, this]
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : -1 ≤ p 0 := hp.1 0
      have h2 : p 0 ≤ 1 := hp.2 0
      rcases le_total 0 (p 0) with h | h
      · refine Or.inr ⟨1 - p 0, p 0, by linarith, h, by ring, ?_⟩
        funext i
        fin_cases i <;> simp [f, h]
      · refine Or.inl ⟨-p 0, 1 + p 0, by linarith, by linarith, by ring, ?_⟩
        funext i
        fin_cases i <;> simp [f, h]
    · rintro (⟨s, t, hs, ht, hst, rfl⟩ | ⟨s, t, hs, ht, hst, rfl⟩)
      · refine ⟨fun _ => -s, ⟨fun i => ?_, fun i => ?_⟩, funext fun i => ?_⟩
        · simp; linarith
        · simp; linarith
        · fin_cases i <;> simp [f, hs]
          linarith
      · refine ⟨fun _ => t, ⟨fun i => ?_, fun i => ?_⟩, funext fun i => ?_⟩
        · simp; linarith
        · simp; linarith
        · fin_cases i <;> simp [f, ht]
          linarith

end Geometry.SimplicialComplex
