/-
Smooth ideal triangulations with the edges of a triangulation of a marked surface.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.SideParameter
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Canon.Lemmas.Surface.IdealRealization.SideSlide

/-!
# Smooth triangulations of marked surfaces

The faces of a triangulation of a marked surface are only smooth in their interiors.  They can be
replaced by faces that are smooth up to the sides, with the same edges.

## Main results

* `Links5.exists_isSmooth_idealTriangulation`: a smooth triangulation with the given edges.
-/

open Set Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open Canon Canon.SmoothDisc
open Surface (IsPositiveFace idealTriangle planeToTriangle planeSide)

section Comp

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}

/-- A smooth orientation preserving map carries smooth positive faces to smooth positive faces. -/
theorem isPositiveFace_comp {h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2} {φ : idealTriangle → S}
    (hφ : IsPositiveFace o h φ) {j : S → S'} (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (ho : o.Preserves o' j) : IsPositiveFace o' h (j ∘ φ) := by
  obtain ⟨g, hg, hs, hb⟩ := hφ
  refine ⟨j ∘ g, fun p hp => congrArg j (hg p hp), hj.comp_contMDiffOn hs, fun p hp => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hb p hp
  obtain ⟨A, hA, hAo⟩ := ho (g p)
  have hchain := mfderiv_comp_mfderivWithin p (hj.mdifferentiableAt (by simp) (x := g p))
    ((hs p hp).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (Surface.uniqueDiffOn_planeTriangle p hp))
  refine ⟨b.map A, fun i => ?_, ?_⟩
  · rw [Basis.map_apply, hb1, hA, hchain]
    rfl
  · rw [show (b.map A).reindex (finCongr h.symm) = (b.reindex (finCongr h.symm)).map A from
      Basis.eq_of_apply_eq fun i => by simp, Basis.orientation_map, hb2]
    refine Eq.trans ?_ hAo
    change _ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr rfl) _
    rw [finCongr_refl, _root_.Orientation.reindex_refl]
    rfl

/-- All sides of a triangle can be re-parametrised at once. -/
theorem exists_slides {F E : Type*} {D : Surface.IdealTriangulation S F E}
    (hD : D.IsSmooth (𝓡∂ 2) o) (g : F) (hb : ∀ k, D.IsBoundaryEdge (D.side g k))
    {σ : Fin 3 → ℝ → ℝ} (hσ : ∀ k, ContDiffOn ℝ ∞ (σ k) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (σ k) t) ∧ MapsTo (σ k) (Ioo 0 1) (Ioo 0 1) ∧
        SurjOn (σ k) (Ioo 0 1) (Ioo 0 1)) :
    ∃ D' : Surface.IdealTriangulation S F E, D'.IsSmooth (𝓡∂ 2) o ∧ D'.side = D.side ∧
      (∀ e, D'.edgeSet e = D.edgeSet e) ∧
      ∀ k t s, D'.IsSidePoint g k t s → D.IsSidePoint g k (σ k t) s := by
  have hb' : ∀ {D' : Surface.IdealTriangulation S F E}, D'.side = D.side → ∀ k,
      D'.IsBoundaryEdge (D'.side g k) := fun {D'} h k => by
    simpa only [Surface.IdealTriangulation.IsBoundaryEdge, h] using hb k
  have hne : ∀ {k l : Fin 3}, k ≠ l → (g, k) ≠ (g, l) := fun h e => h (Prod.mk.inj e).2
  obtain ⟨D₀, h₀, s₀, -, e₀, a₀, r₀⟩ :=
    hD.exists_slide (hb 0) (hσ 0).1 (hσ 0).2.1 (hσ 0).2.2.1 (hσ 0).2.2.2
  obtain ⟨D₁, h₁, s₁, -, e₁, a₁, r₁⟩ :=
    h₀.exists_slide (hb' s₀ 1) (hσ 1).1 (hσ 1).2.1 (hσ 1).2.2.1 (hσ 1).2.2.2
  obtain ⟨D₂, h₂, s₂, -, e₂, a₂, r₂⟩ := h₁.exists_slide (hb' (s₁.trans s₀) 2) (hσ 2).1 (hσ 2).2.1
    (hσ 2).2.2.1 (hσ 2).2.2.2
  refine ⟨D₂, h₂, s₂.trans (s₁.trans s₀), fun e => (e₂ e).trans ((e₁ e).trans (e₀ e)),
    fun k t s h => ?_⟩
  fin_cases k
  · exact a₀ _ _ ((r₁ g 0 (hne (by decide)) _ _).1 ((r₂ g 0 (hne (by decide)) _ _).1 h))
  · exact (r₀ g 1 (hne (by decide)) _ _).1 (a₁ _ _ ((r₂ g 1 (hne (by decide)) _ _).1 h))
  · exact (r₀ g 2 (hne (by decide)) _ _).1 ((r₁ g 2 (hne (by decide)) _ _).1 (a₂ _ _ h))

end Comp

variable {S : MarkedSurface} (T : Canon.IdealTriangulation S)

/-- **Smooth triangulations.**  Every triangulation of a marked surface has the edges and the labels
of the sides of a smooth triangulation of the punctured surface. -/
theorem exists_isSmooth_idealTriangulation :
    ∃ lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges),
      lam.IsSmooth (𝓡∂ 2) (Manifold.Orientation.ofOther S.puncturedOrientation) ∧
      lam.side = T.side ∧ ∀ e, Subtype.val '' lam.edgeSet e = (T.edge e).inner := by
  obtain ⟨D, hD, hk, hf, he⟩ := exists_isSmooth_trianglePoints
  let g : Fin triangleTriangulation.numFaces := (0 : Fin 1)
  have hb : ∀ k, D.IsBoundaryEdge (D.side g k) := fun k =>
    ⟨(g, k), rfl, fun q hq => Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      ((hk _ _).symm.trans (hq.trans (hk _ _)))⟩
  obtain ⟨σ, hσ, hm⟩ := exists_matching_params T g
  choose D' hD' hs' he' hp' using fun f => exists_slides hD g hb (hσ f)
  have hinj : ∀ f, IsClosedEmbedding ((D' f).faceMap g) := fun f =>
    ((D' f).isClosedEmbedding_faceMap_iff g).2 fun k l h => by
      rw [hs'] at h
      exact (hk _ _).symm.trans (h.trans (hk _ _))
  have hsurj : ∀ f, Surjective ((D' f).faceMap g) := fun f y => by
    obtain ⟨g', x, hx⟩ := (D' f).exists_faceMap_eq y
    obtain rfl : g' = g := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨x, hx⟩
  let P : Fin T.numFaces → (discSurface trianglePoints).punctured → S.punctured :=
    T.faceGluing.proj
  have hP : IsQuotientMap fun p : (_ : Fin T.numFaces) × (discSurface trianglePoints).punctured =>
      P p.1 p.2 := T.faceGluing.isQuotientMap
  have hopen : ∀ f, IsOpenEmbedding ((D' f).faceMap g) := fun f =>
    ⟨(hinj f).isEmbedding, (hsurj f).range_eq ▸ isOpen_univ⟩
  have hemb := (isOpenEmbedding_sigmaMap (σ := fun _ : Fin T.numFaces => idealTriangle)
    (τ := fun _ => (discSurface trianglePoints).punctured) (f₂ := fun f => (D' f).faceMap g)
    injective_id).2 hopen
  have hψ : IsQuotientMap fun p : (_ : Fin T.numFaces) × idealTriangle =>
      P p.1 ((D' p.1).faceMap g p.2) :=
    hP.comp (hemb.isOpenMap.isQuotientMap hemb.continuous
      (surjective_id.sigma_map hsurj))
  -- the sides and the inside of the disc
  have hside : ∀ f k (x : idealTriangle), x.1 (k + 2) = 0 →
      ((D' f).faceMap g x : (discSurface trianglePoints).carrier) ∈ (triangleEdge k).inner :=
    fun f k x hx => (he k).subset ⟨_, he' f k ▸ ⟨g, k, x, by rw [hs', hk], hx, rfl⟩, rfl⟩
  have hin : ∀ f (x : idealTriangle), (∀ i, 0 < x.1 i) →
      ((D' f).faceMap g x : (discSurface trianglePoints).carrier) ∈
        (discSurface trianglePoints).interior := fun f x hx => by
    refine (IdealTriangulation.mem_interior_or_mem_triangleEdge
      ((D' f).faceMap g x).2).resolve_right ?_
    rintro ⟨k, hk'⟩
    obtain ⟨w, hw, hwx⟩ := (he k).superset hk'
    rw [← he' f k] at hw
    obtain ⟨g', l, y, -, hy, rfl⟩ := hw
    obtain rfl : g' = g := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl := (hinj f).injective (Subtype.ext hwx)
    exact (hx (l + 2)).ne' hy
  have hspec := fun f => (T.facePiece_spec f).2.2.2.2
  -- the parameters of the sides
  have key : ∀ f k (x : idealTriangle), x.1 (k + 2) = 0 → (P f ((D' f).faceMap g x) : S.carrier) =
      T.facePiece f (triangleTriangulation.face g (planeSide k (σ f k (x.1 (k + 1))))) :=
    fun f k x hx => by
      obtain ⟨z, hz, hz', hzx⟩ := hp' f k _ _ ⟨x, hx, rfl, rfl⟩
      rw [← hz', ← triangleToPlane_eq_planeSide z.2 hz, ← hf, hzx]
      rfl
  obtain ⟨lam, h1, h2, h3⟩ := exists_idealTriangulation_of_face (T := T) (d := 0)
    (ψ := fun f x => P f ((D' f).faceMap g x)) hψ
    (fun f x hx => (hspec f).1.mapsTo (hin f x hx))
    (fun f x hx y hy h => (hinj f).injective (Subtype.ext
      ((hspec f).1.injOn (hin f x hx) (hin f y hy) (congrArg Subtype.val h))))
    (fun f k x hx => (congrArg (fun k => (T.edge (T.side f k)).inner) (add_zero k)).superset
      (((hspec f).2 k).mapsTo (hside f k x hx)))
    (fun f k x hx y hy h => (hinj f).injective (Subtype.ext
      (((hspec f).2 k).injOn (hside f k x hx) (hside f k y hy) (congrArg Subtype.val h))))
    fun f k f' k' hne h x y hx hy hxy => Subtype.ext <| by
      have hy' := Surface.idealTriangle_sum y.2 k'
      rw [key f k x hx, key f' k' y hy, hm f k f' k' hne (by simpa using h), ← hxy,
        show 1 - y.1 k' = y.1 (k' + 1) by linarith]
  refine ⟨lam, ⟨finrank_euclideanSpace_fin, fun f => ?_⟩, funext₂ fun f k => by simpa using h1 f k,
    h3⟩
  have hF : IsPositiveFace _ finrank_euclideanSpace_fin ((D' f).faceMap g) := (hD' f).2 g
  exact (congrArg (IsPositiveFace _ _) (h2 f)).mpr (isPositiveFace_comp hF
    (T.faceGluing.proj_contMDiff f) ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
      (T.faceGluing.proj_orientation f)))

end Links5
