/-
Homeomorphisms of triangulated surfaces made piecewise affine relative to the boundary.
-/
import Canon.Lemmas.DecompositionSpace.BingWhitehead.Isotopy
import Canon.Lemmas.DefectTQFT.PL.AffineImage
import Canon.Lemmas.HandleCalculus.Collapse.Union
import Canon.Lemmas.Surface.PiecewiseIsotopy.Proofs.Listed
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Piecewise affine maps of surfaces relative to the boundary

A homeomorphism of compact triangulated surfaces which is piecewise affine on the boundary becomes
piecewise affine by an isotopy that fixes the boundary.  It is a part of a homeomorphism of the
disjoint union to itself, which exchanges the two surfaces.

## Main results

* `Surface.apply_mem_boundary_iff`: embeddings onto open and closed sets keep the boundary.
* `Surface.exists_sum_homeomorph`: two complexes side by side.
* `Surface.exists_isotopy_isPiecewiseAffineOn`: the isotopy.
-/

open Set Topology Geometry Canon DecompositionSpace

namespace Surface

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

/-- The polyhedron of a finite complex is compact. -/
theorem compactSpace_space (hK : K.faces.Finite) : CompactSpace K.space :=
  isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))

/-- Embeddings of surfaces onto open and closed sets keep the boundary. -/
theorem apply_mem_boundary_iff (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 K.space)
    (hN : TopManifold.IsTopologicalManifold 2 L.space) {f : K.space → L.space} (hf : IsEmbedding f)
    (hr : IsClopen (range f)) {x : K.space} :
    (f x : F) ∈ (L.boundary 2).space ↔ (x : E) ∈ (K.boundary 2).space := by
  rw [← not_iff_not, notMem_boundary_iff hK hM, notMem_boundary_iff hL hN]
  constructor
  · rintro ⟨δ, hδ, z, hz, he⟩
    have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    have hs : range δ ⊆ range f := (isPreconnected_range δ.continuous).subset_isClopen hr
      ⟨f x, ⟨z, he⟩, x, rfl⟩
    choose g hg using fun u => hs (mem_range_self u)
    refine ⟨⟨g, hf.continuous_iff.2 (by simpa [Function.comp_def, hg] using δ.continuous)⟩,
      fun u u' h => hδ ?_, z, hz, hf.injective ((hg z).trans he)⟩
    rw [← hg, ← hg]
    exact congrArg f h
  · rintro ⟨δ, hδ, z, hz, he⟩
    exact ⟨⟨f ∘ δ, hf.continuous.comp δ.continuous⟩, hf.injective.comp hδ, z, hz, congrArg f he⟩

/-- Two finite complexes side by side. -/
theorem exists_sum_homeomorph (hK : K.faces.Finite) (hL : L.faces.Finite) :
    ∃ (J : SimplicialComplex ℝ (E × F × ℝ)) (e : K.space ⊕ L.space ≃ₜ J.space), J.faces.Finite ∧
      (∀ x : K.space, (e (.inl x) : E × F × ℝ) = (↑x, 0, 0)) ∧
      ∀ y : L.space, (e (.inr y) : E × F × ℝ) = (0, ↑y, 1) := by
  classical
  have := compactSpace_space hK
  have := compactSpace_space hL
  let A := K.imageOfAffineOnFaces (fun x => (x, (0 : F), (0 : ℝ)))
    (fun x _ y _ h => congrArg Prod.fst h) fun s _ w _ hw => by
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  let B := L.imageOfAffineOnFaces (fun y => ((0 : E), y, (1 : ℝ)))
    (fun x _ y _ h => congrArg (fun p => p.2.1) h) fun s _ w _ hw => by
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, hw]
  have hA : A.space = (fun x => (x, (0 : F), (0 : ℝ))) '' K.space := K.space_imageOfAffineOnFaces ..
  have hB : B.space = (fun y => ((0 : E), y, (1 : ℝ))) '' L.space := L.space_imageOfAffineOnFaces ..
  obtain ⟨J, hJf, hJ⟩ := HandleCalculus.exists_union (A := A) (B := B) (C := ⊥) (empty_subset _)
    (empty_subset _) (by
      rw [hA, hB]
      rintro _ ⟨⟨x, -, rfl⟩, y, -, h⟩
      simp at h)
  have hKJ : ∀ x : K.space, ((x : E), (0 : F), (0 : ℝ)) ∈ J.space := fun x =>
    hJ ▸ Or.inl (hA ▸ mem_image_of_mem _ x.2)
  have hLJ : ∀ y : L.space, ((0 : E), (y : F), (1 : ℝ)) ∈ J.space := fun y =>
    hJ ▸ Or.inr (hB ▸ mem_image_of_mem _ y.2)
  let f : K.space ⊕ L.space → J.space := Sum.elim (fun x => ⟨_, hKJ x⟩) fun y => ⟨_, hLJ y⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, fun ⟨p, hp⟩ => ?_⟩
    · rintro (x | x) (y | y) h <;> simp_all [f, Subtype.ext_iff]
    · rw [hJ, hA, hB] at hp
      obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hp
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨y, hy⟩, rfl⟩
  have hfc : Continuous f := by fun_prop
  exact ⟨J, hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf), hJf ▸
    (hK.image _).union (hL.image _), fun _ => rfl, fun _ => rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- **Relative to the boundary, homeomorphisms of surfaces are isotopic to piecewise affine ones.**
-/
theorem exists_isotopy_isPiecewiseAffineOn (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 K.space) (h : K.space ≃ₜ L.space) {σ : E → F}
    (hσ : IsPiecewiseAffineOn σ (K.boundary 2).space)
    (hσh : ∀ x : K.space, (x : E) ∈ (K.boundary 2).space → σ x = h x) :
    ∃ (Φ : SupportedIsotopy L.space univ) (τ : E → F),
      (∀ (x : K.space) t, (x : E) ∈ (K.boundary 2).space → Φ.slice t (h x) = h x) ∧
      IsPiecewiseAffineOn τ K.space ∧ ∀ x : K.space, τ x = Φ.slice 1 (h x) := by
  have hN := hM.of_homeomorph h
  have := compactSpace_space hL
  obtain ⟨J, e, hJ, heK, heL⟩ := exists_sum_homeomorph hK hL
  have hV : TopManifold.IsTopologicalManifold 2 J.space := by
    have : SecondCountableTopology K.space := hM.1
    have : SecondCountableTopology L.space := hN.1
    refine (TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_).of_homeomorph e
    rcases x with x | x
    · exact hM.exists_halfSpace_chart_apply IsOpenEmbedding.inl x
    · exact hN.exists_halfSpace_chart_apply IsOpenEmbedding.inr x
  have hcK : IsClopen (range (e ∘ Sum.inl)) := by
    rw [range_comp]
    exact ⟨e.isClosed_image.2 isClosed_range_inl, e.isOpen_image.2 isOpen_range_inl⟩
  have hcL : IsClopen (range (e ∘ Sum.inr)) := by
    rw [range_comp]
    exact ⟨e.isClosed_image.2 isClosed_range_inr, e.isOpen_image.2 isOpen_range_inr⟩
  have hbK : ∀ x : K.space, (e (.inl x) : E × F × ℝ) ∈ (J.boundary 2).space ↔
      (x : E) ∈ (K.boundary 2).space := fun x =>
    apply_mem_boundary_iff hK hJ hM hV (e.isEmbedding.comp IsEmbedding.inl) hcK
  have hbL : ∀ y : L.space, (e (.inr y) : E × F × ℝ) ∈ (J.boundary 2).space ↔
      (y : F) ∈ (L.boundary 2).space := fun y =>
    apply_mem_boundary_iff hL hJ hN hV (e.isEmbedding.comp IsEmbedding.inr) hcL
  have hbh : ∀ x : K.space, (h x : F) ∈ (L.boundary 2).space ↔ (x : E) ∈ (K.boundary 2).space :=
    fun x => apply_mem_boundary_iff hK hL hM hN h.isEmbedding
      (h.surjective.range_eq ▸ isClopen_univ)
  let H : J.space ≃ₜ J.space := e.symm.trans (((h.sumCongr h.symm).trans
    (Homeomorph.sumComm _ _)).trans e)
  have hHK : ∀ x, H (e (.inl x)) = e (.inr (h x)) := fun x =>
    congrArg (fun p => e (Homeomorph.sumComm _ _ (h.sumCongr h.symm p))) (e.symm_apply_apply _)
  have hHL : ∀ y, H (e (.inr y)) = e (.inl (h.symm y)) := fun x =>
    congrArg (fun p => e (Homeomorph.sumComm _ _ (h.sumCongr h.symm p))) (e.symm_apply_apply _)
  -- the map is piecewise affine on the boundary
  have hKs : (K.boundary 2).space ⊆ K.space := biUnion_subset_biUnion_left fun _ hs => hs.1
  have hLs : (L.boundary 2).space ⊆ L.space := biUnion_subset_biUnion_left fun _ hs => hs.1
  have hσb : IsPiecewiseAffineBijOn σ (K.boundary 2).space (L.boundary 2).space := by
    refine ⟨hσ, fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · rw [hσh ⟨x, hKs hx⟩ hx]
      exact (hbh ⟨x, hKs hx⟩).2 hx
    · rw [hσh ⟨x, hKs hx⟩ hx, hσh ⟨y, hKs hy⟩ hy] at hxy
      exact congrArg Subtype.val (h.injective (Subtype.ext hxy))
    · have := (hbh (h.symm ⟨y, hLs hy⟩)).1 (by simpa using hy)
      exact ⟨_, this, by simp [hσh _ this]⟩
  have hbf : (K.boundary 2).faces.Finite := hK.subset fun _ hs => hs.1
  obtain ⟨σ', hσ', hσσ', -⟩ := Ends.exists_symm_space hbf hσb
  let a : F →ᴬ[ℝ] E × F × ℝ := ((ContinuousLinearMap.inr ℝ E (F × ℝ)).comp
    (ContinuousLinearMap.inl ℝ F ℝ)).toContinuousAffineMap + ContinuousAffineMap.const ℝ F (0, 0, 1)
  let S : E × F × ℝ → E × F × ℝ := fun p => if p.2.2 = 0 then (0, σ p.1, 1) else (σ' p.2.1, 0, 0)
  have hJs : (J.boundary 2).space ⊆ J.space := biUnion_subset_biUnion_left fun _ hs => hs.1
  have hcases : ∀ p ∈ (J.boundary 2).space, (∃ x ∈ (K.boundary 2).space, (x, 0, 0) = p) ∨
      ∃ y ∈ (L.boundary 2).space, (0, y, 1) = p := fun p hp => by
    obtain ⟨x | y, hq⟩ := e.surjective ⟨p, hJs hp⟩
    · exact Or.inl ⟨x, (hbK x).1 (by rwa [hq]), by rw [← heK, hq]⟩
    · exact Or.inr ⟨y, (hbL y).1 (by rwa [hq]), by rw [← heL, hq]⟩
  have hS : IsPiecewiseAffineOn S (J.boundary 2).space := by
    have hc : IsClosed (J.boundary 2).space := ((hJ.subset fun _ hs => hs.1).isCompact_biUnion
      fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hp : Continuous fun p : E × F × ℝ => p.2.2 := by fun_prop
    refine (IsPiecewiseAffineOn.union (hc.inter (isClosed_singleton.preimage hp))
      (hc.inter (isClosed_singleton.preimage hp)) (s₁ := _ ∩ _ ⁻¹' {0}) (s₂ := _ ∩ _ ⁻¹' {1})
        ?_ ?_).mono fun p hp => ?_
    · refine ((isPiecewiseAffineOn_continuousAffineMap a univ).comp (hσ.comp
        (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.fst ℝ E (F × ℝ)).toContinuousAffineMap _) ?_)
        (mapsTo_univ _ _)).congr ?_
      · rintro p ⟨hp, h0⟩
        obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hcases p hp
        · exact hx
        · simp at h0
      · rintro p ⟨-, h0⟩
        simp [S, a, show p.2.2 = 0 from h0]
    · refine ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.inl ℝ E (F × ℝ)).toContinuousAffineMap univ).comp
          (hσ'.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
            ((ContinuousLinearMap.fst ℝ F ℝ).comp
              (ContinuousLinearMap.snd ℝ E (F × ℝ))).toContinuousAffineMap _) ?_)
        (mapsTo_univ _ _)).congr ?_
      · rintro p ⟨hp, h0⟩
        obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hcases p hp
        · simp at h0
        · exact hy
      · rintro p ⟨-, h0⟩
        simp [S, show p.2.2 = 1 from h0]
    · obtain ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ := hcases p hp
      · exact Or.inl ⟨hp, rfl⟩
      · exact Or.inr ⟨hp, rfl⟩
  have hSH : ∀ x : J.space, (x : E × F × ℝ) ∈ (J.boundary 2).space → S x = H x := fun x hx => by
    obtain ⟨x | y, rfl⟩ := e.surjective x
    · rw [hHK, heK, heL]
      simp [S, hσh x ((hbK x).1 hx)]
    · rw [hHL, heK, heL]
      have := (hbh (h.symm y)).1 (by simpa using (hbL y).1 hx)
      have h1 := hσσ' this
      simp only [hσh _ this, Homeomorph.apply_symm_apply] at h1
      simp [S, h1]
  obtain ⟨G, τ, hG0, hG, hGb, hτ, hτG⟩ := exists_isotopy_self hJ hV H hS hSH
  -- its isotopy keeps the two surfaces
  have key : ∀ U : Set J.space, IsClopen U → ∀ t, ∀ p ∈ U, G (t, p) ∈ U := fun U hU t p hp =>
    ((hU.preimage (f := fun t => G (t, p)) (by fun_prop)).eq_univ ⟨0, by simpa [hG0]⟩).superset
      (mem_univ t)
  choose φ hφ' using fun p : unitInterval × L.space => key _ hcL p.1 _ (mem_range_self p.2)
  have hφ : ∀ t y, e (.inr (φ (t, y))) = G (t, e (.inr y)) := fun t y => hφ' (t, y)
  have hφc : Continuous φ := (e.isEmbedding.comp IsEmbedding.inr).continuous_iff.2 (by
    simp only [Function.comp_def, hφ]
    fun_prop)
  have hT : Function.Bijective fun p : unitInterval × L.space => (p.1, φ p) := by
    refine ⟨fun ⟨t, y⟩ ⟨t', y'⟩ h => ?_, fun ⟨t, y⟩ => ?_⟩
    · obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
      obtain ⟨g, hg⟩ := hG t
      have := congrArg (fun z => e (.inr z)) h
      simp only [hφ, ← hg] at this
      simpa using this
    · obtain ⟨g, hg⟩ := hG t
      obtain ⟨p, hp⟩ := g.surjective (e (.inr y))
      obtain ⟨x | z, rfl⟩ := e.surjective p
      · obtain ⟨x', hx'⟩ := key _ hcK t _ (mem_range_self x)
        rw [Function.comp_apply, Function.comp_apply, ← hg, hp] at hx'
        simp at hx'
      · refine ⟨(t, z), Prod.ext rfl (Sum.inr_injective (e.injective ?_))⟩
        rw [hφ, ← hg, hp]
  let T : unitInterval × L.space ≃ₜ unitInterval × L.space :=
    (continuous_fst.prodMk hφc).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hT)
  have hT0 : ∀ p, T p = (p.1, φ p) := fun _ => rfl
  refine ⟨⟨T, fun p => by rw [hT0], fun y => ?_, fun _ w hw => (hw (mem_univ w)).elim⟩,
    fun x => (τ (x, 0, 0)).2.1, fun x t hx => ?_, ?_, fun x => ?_⟩
  · rw [hT0]
    exact Prod.ext rfl (Sum.inr_injective (e.injective ((hφ _ _).trans (hG0 _))))
  · rw [SupportedIsotopy.slice_apply, hT0]
    exact Sum.inr_injective (e.injective ((hφ _ _).trans (hGb _ _ ((hbL _).2 ((hbh x).2 hx)))))
  · refine (isPiecewiseAffineOn_continuousAffineMap ((ContinuousLinearMap.fst ℝ F ℝ).comp
      (ContinuousLinearMap.snd ℝ E (F × ℝ))).toContinuousAffineMap univ).comp
        (hτ.comp (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.inl ℝ E (F × ℝ)).toContinuousAffineMap _) fun x hx => ?_)
        (mapsTo_univ _ _)
    exact mem_of_eq_of_mem (heK ⟨x, hx⟩).symm (e (.inl ⟨x, hx⟩)).2
  · have := hτG (e (.inl x))
    rw [hHK, ← hφ, heK, heL] at this
    simp only [this, SupportedIsotopy.slice_apply, hT0]

end Surface
