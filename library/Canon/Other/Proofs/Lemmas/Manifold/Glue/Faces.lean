import Canon.Other.Proofs.Lemmas.Manifold.GlueProd

/-!
# Faces of glued manifolds with corners

The zero section of a collar lies in the boundary; a point of the seam is a boundary point exactly
when its point of the glued face is one; glued faces over disjoint edges are disjoint.
-/

open scoped Manifold Topology ContDiff
open Function Set Filter TopologicalSpace Topology

noncomputable section

namespace Canon.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'}

/-- The zero section of a collar consists of boundary points. -/
theorem isBoundaryPoint_zeroSection {A M : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold J ∞ A] {f : A × EuclideanHalfSpace 1 → M}
    (hf : IsLocalDiffeomorph (J.prod (𝓡∂ 1)) I ∞ f) (a : A) : I.IsBoundaryPoint (f (a, 0)) := by
  rw [← (hf (a, 0)).isBoundaryPoint_iff (by simp)]
  change (a, (0 : EuclideanHalfSpace 1)) ∈ (J.prod (𝓡∂ 1)).boundary _
  rw [ModelWithCorners.boundary_prod]
  exact Or.inl ⟨mem_univ _, isBoundaryPoint_halfLine_iff.2 halfLineCoord_zero⟩

/-- The images of the zero sections of collars lie in the boundary. -/
theorem image_zero_subset_boundary {A M : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold J ∞ A] {f : A × EuclideanHalfSpace 1 → M}
    (hf : IsLocalDiffeomorph (J.prod (𝓡∂ 1)) I ∞ f) :
    f '' {p | p.2 = 0} ⊆ I.boundary M := by
  rintro _ ⟨⟨a, t⟩, ht, rfl⟩
  obtain rfl : t = 0 := ht
  exact isBoundaryPoint_zeroSection hf a

namespace CollarGluing

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂] (G : CollarGluing J Y W₁ W₂)

/-- A point of the seam is a boundary point exactly when it lies over the boundary of the glued
face. -/
theorem isBoundaryPoint_seam_iff (q : Y × ℝ) :
    (J.prod (𝓡∂ 1)).IsBoundaryPoint (G.seam q) ↔ J.IsBoundaryPoint q.1 := by
  rw [← (G.isLocalDiffeomorph_seam q).isBoundaryPoint_iff (by simp)]
  change q ∈ (J.prod 𝓘(ℝ)).boundary _ ↔ _
  rw [J.boundary_of_boundaryless_right]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩

/-- A boundary point of the glued manifold comes from a boundary point of one of the two
manifolds which, if it lies on the glued face, lies over the boundary of that face. -/
theorem exists_of_isBoundaryPoint {p : G.Space} (hp : (J.prod (𝓡∂ 1)).IsBoundaryPoint p) :
    (∃ w, G.inl w = p ∧ (J.prod (𝓡∂ 1)).IsBoundaryPoint w ∧
      ∀ y, w = G.collar₁ (y, 0) → J.IsBoundaryPoint y) ∨
    ∃ w, G.inr w = p ∧ (J.prod (𝓡∂ 1)).IsBoundaryPoint w ∧
      ∀ y, w = G.collar₂ (y, 0) → J.IsBoundaryPoint y := by
  rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · refine Or.inl ⟨w, rfl, ?_, ?_⟩
    · by_cases hw : w ∈ G.away₁
      · exact (G.isBoundaryPoint_inl hw).1 hp
      · obtain ⟨y, rfl⟩ := not_not.1 hw
        exact isBoundaryPoint_zeroSection G.isLocalDiffeomorph₁ y
    · rintro y rfl
      rw [G.inl_collar₁] at hp
      exact (G.isBoundaryPoint_seam_iff _).1 hp
  · refine Or.inr ⟨w, rfl, ?_, ?_⟩
    · by_cases hw : w ∈ G.away₂
      · exact (G.isBoundaryPoint_inr hw).1 hp
      · obtain ⟨y, rfl⟩ := not_not.1 hw
        exact isBoundaryPoint_zeroSection G.isLocalDiffeomorph₂ y
    · rintro y rfl
      rw [G.inr_collar₂] at hp
      exact (G.isBoundaryPoint_seam_iff _).1 hp

end CollarGluing

namespace CollarGluing.FaceData

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ E₀ H₀}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) Y]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ Y]
  {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) N]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ N]
  {G : CollarGluing (J₀.prod (𝓡∂ 1)) Y M N}
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀] [IsManifold J₀ ∞ Y₀]
  {A B : Type*} [TopologicalSpace A] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) A]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ A] [TopologicalSpace B]
  [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) B] [IsManifold (J₀.prod (𝓡∂ 1)) ∞ B]
  {G₀ : CollarGluing J₀ Y₀ A B} [CompactSpace Y₀] [CompactSpace A] [CompactSpace B]
  {Z₀ : Type*} [TopologicalSpace Z₀] [ChartedSpace H₀ Z₀] [IsManifold J₀ ∞ Z₀]
  {C C' : Type*} [TopologicalSpace C] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) C]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ C] [TopologicalSpace C']
  [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) C'] [IsManifold (J₀.prod (𝓡∂ 1)) ∞ C']
  {K₀ : CollarGluing J₀ Z₀ C C'} [CompactSpace Z₀] [CompactSpace C] [CompactSpace C']
  (D : FaceData G₀ G) (D' : FaceData K₀ G)

/-- Glued faces with disjoint faces and disjoint edges have disjoint collars. -/
theorem disjoint_range_collar (h₁ : Disjoint (range D.face₁) (range D'.face₁))
    (h₂ : Disjoint (range D.face₂) (range D'.face₂))
    (he : Disjoint (range D.edge) (range D'.edge)) :
    Disjoint (range D.collar) (range D'.collar) := by
  have h0 : ∀ {δ : ℝ}, 0 < δ → halfLineCoord (0 : EuclideanHalfSpace 1) < δ := fun h ↦ by
    simpa [halfLineCoord_zero] using h
  rw [disjoint_left]
  rintro q ⟨⟨p, s⟩, rfl⟩ ⟨⟨p', t⟩, h⟩
  rcases G₀.exists_inl_or_inr p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases K₀.exists_inl_or_inr p' with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact disjoint_left.1 h₁ ⟨_, rfl⟩ ⟨_, G.inl_injective h⟩
  · by_cases ha : a ∈ G₀.away₁
    · exact G.inl_ne_inr (D.face₁_mem_away ha s) h.symm
    by_cases hb : b ∈ K₀.away₂
    · exact G.inr_ne_inl (D'.face₂_mem_away hb t) h
    obtain ⟨y, rfl⟩ := not_not.1 ha
    obtain ⟨z, rfl⟩ := not_not.1 hb
    rw [collar_inl, collar_inr,
      D.face₁_collar (h0 D.width_pos) (halfLineCoord_shrinkCoord_lt D.width_pos _),
      D'.face₂_collar (h0 D'.width_pos) (halfLineCoord_shrinkCoord_lt D'.width_pos _)] at h
    obtain ⟨w, hw₁, hw₂⟩ := G.inl_eq_inr_iff.1 h.symm
    exact disjoint_left.1 he ⟨_, congrArg Prod.fst (G.injective₁ hw₁)⟩
      ⟨_, congrArg Prod.fst (G.injective₂ hw₂)⟩
  · by_cases hb : b ∈ K₀.away₁
    · exact G.inl_ne_inr (D'.face₁_mem_away hb t) h
    by_cases ha : a ∈ G₀.away₂
    · exact G.inr_ne_inl (D.face₂_mem_away ha s) h.symm
    obtain ⟨y, rfl⟩ := not_not.1 hb
    obtain ⟨z, rfl⟩ := not_not.1 ha
    rw [collar_inl, collar_inr,
      D'.face₁_collar (h0 D'.width_pos) (halfLineCoord_shrinkCoord_lt D'.width_pos _),
      D.face₂_collar (h0 D.width_pos) (halfLineCoord_shrinkCoord_lt D.width_pos _)] at h
    obtain ⟨w, hw₁, hw₂⟩ := G.inl_eq_inr_iff.1 h
    exact disjoint_left.1 he ⟨_, congrArg Prod.fst (G.injective₂ hw₂)⟩
      ⟨_, congrArg Prod.fst (G.injective₁ hw₁)⟩
  · exact disjoint_left.1 h₂ ⟨_, rfl⟩ ⟨_, G.inr_injective h⟩

/-- The zero section of the glued face consists of the zero sections of the two faces. -/
theorem collar_zero_inl (a : A) : D.collar (G₀.inl a, 0) = G.inl (D.face₁ (a, 0)) :=
  D.collar_inl_of_le (by rw [halfLineCoord_zero]; linarith [D.width_pos])

/-- The zero section of the glued face consists of the zero sections of the two faces. -/
theorem collar_zero_inr (b : B) : D.collar (G₀.inr b, 0) = G.inr (D.face₂ (b, 0)) :=
  D.collar_inr_of_le (by rw [halfLineCoord_zero]; linarith [D.width_pos])

end CollarGluing.FaceData

end Canon.Manifold
