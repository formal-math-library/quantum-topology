/-
Heegaard diagrams on surfaces by themselves and on the Heegaard surfaces of three-manifolds.
-/
import Canon.Export.Surgery.SurfaceDiagram
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.DiscType
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Heegaard diagrams of surfaces and of three-manifolds

A multi-pointed Heegaard diagram is given either on a closed oriented surface, with no
three-manifold in sight (`Export.IsSurfaceDiagram`), or on the surface of a Heegaard splitting
(`Manifold3.IsPointedHeegaardDiagram`).  An embedding of the surface onto the surface of a
splitting makes the first the second exactly when the circles of the two families bound discs in
the two handlebodies.

## Main results

* `SharedLemmasB.SurfaceDiagrams.isPointedHeegaardDiagram`: the diagram of the three-manifold.
* `SharedLemmasB.SurfaceDiagrams.isSurfaceDiagram`: the way back, for smooth transverse circles.
-/

open Set Topology Manifold Manifold3 Export
open scoped ContDiff

namespace SharedLemmasB.SurfaceDiagrams

variable {S : Type*} [TopologicalSpace S] {M : Type*} [TopologicalSpace M] {f : S → M}

/-- A chart of the surface in which two sets are the two axes gives a crossing chart. -/
theorem exists_isCrossingChart {A B : Set S} {p : S}
    {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (hct : c.target = univ)
    (hp : p ∈ c.source) (hp0 : c p = 0) (hA : ∀ x ∈ c.source, x ∈ A ↔ c x 1 = 0)
    (hB : ∀ x ∈ c.source, x ∈ B ↔ c x 0 = 0) :
    ∃ c, IsCrossingChart (univ : Set S) A B p c := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  refine ⟨(Homeomorph.Set.univ S).toOpenPartialHomeomorph.trans
    ((c.transHomeomorph e).trans OpenPartialHomeomorph.univUnitBall), ?_, ?_, fun z hz => ?_⟩
  · ext z
    simp [hct, e, OpenPartialHomeomorph.univUnitBall]
  · simp [e, OpenPartialHomeomorph.univUnitBall_symm_apply_zero, ← hp0, c.left_inv hp]
  · have hq : ∀ q, c.symm q ∈ c.source ∧ c (c.symm q) = q := fun q =>
      ⟨c.map_target (hct ▸ mem_univ q), c.right_inv (hct ▸ mem_univ q)⟩
    obtain ⟨hs, he⟩ := hq (e.symm (OpenPartialHomeomorph.univUnitBall.symm z))
    have hpos : 0 < (√(1 - ‖z‖ ^ 2))⁻¹ := by
      have : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
      have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    constructor
    · refine (hA _ hs).trans ?_
      rw [he]
      simp [e, OpenPartialHomeomorph.univUnitBall, hpos.ne']
    · refine (hB _ hs).trans ?_
      rw [he]
      simp [e, OpenPartialHomeomorph.univUnitBall, hpos.ne']

/-- An embedding keeps the number of marked points in the pieces that a family of circles cuts
out. -/
theorem existsUnique_mem_component_iff {ι κ : Type*} (hf : IsEmbedding f) {T : Set M}
    (hr : range f = T) (γ : ι → Circle → S) (w : κ → S) :
    (∀ x ∈ T \ circleSet (fun i => f ∘ γ i),
        ∃! i, (f ∘ w) i ∈ connectedComponentIn (T \ circleSet fun i => f ∘ γ i) x) ↔
      ∀ x ∈ (circleSet γ)ᶜ, ∃! i, w i ∈ connectedComponentIn (circleSet γ)ᶜ x := by
  have hT : f '' (circleSet γ)ᶜ = T \ circleSet fun i => f ∘ γ i := by
    rw [circleSet_comp, ← hr, compl_eq_univ_sdiff, image_sdiff hf.injective, image_univ]
  have hc : ∀ x i, (f ∘ w) i ∈ connectedComponentIn (T \ circleSet fun i => f ∘ γ i) (f x) ↔
      w i ∈ connectedComponentIn (circleSet γ)ᶜ x := fun x i => by
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding hf hT]
    exact hf.injective.mem_set_image
  constructor
  · intro h x hx
    simpa only [hc] using h (f x) (hT ▸ mem_image_of_mem f hx)
  · intro h x hx
    obtain ⟨x, hx', rfl⟩ := hT.symm ▸ hx
    simpa only [hc] using h x hx'

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {g k : ℕ}
  {α β : Fin (g + k - 1) → Circle → S} {w : Fin k → S} [T2Space M] {H₁ H₂ : Set M}

/-- **The diagram of a three-manifold.**  A diagram on a surface that is embedded as the surface
of a Heegaard splitting, such that the circles bound discs in the two handlebodies, is a pointed
Heegaard diagram. -/
theorem isPointedHeegaardDiagram (h : IsSurfaceDiagram o g k α β w) (hf : IsEmbedding f)
    (hr : range f = H₁ ∩ H₂) (hs : IsHeegaardSplitting g H₁ H₂)
    (hα : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₁ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = f (α i u))
    (hβ : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = f (β i u)) :
    IsPointedHeegaardDiagram g k H₁ H₂ (fun i => f ∘ α i) (fun i => f ∘ β i) (f ∘ w) where
  isHeegaardSplitting := hs
  lower_isEmbedding i := hf.comp (h.alpha_isSmoothEmbedding i).isEmbedding
  upper_isEmbedding i := hf.comp (h.beta_isSmoothEmbedding i).isEmbedding
  lower_subset i := hr ▸ range_comp_subset_range _ _
  upper_subset i := hr ▸ range_comp_subset_range _ _
  lower_disjoint i j hij := by
    simpa only [range_comp] using (disjoint_image_iff hf.injective).2 (h.alpha_disjoint hij)
  upper_disjoint i j hij := by
    simpa only [range_comp] using (disjoint_image_iff hf.injective).2 (h.beta_disjoint hij)
  lower_bounds := hα
  upper_bounds := hβ
  transverse p hp := by
    rw [circleSet_comp, circleSet_comp] at hp ⊢
    rw [← image_inter hf.injective] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨c, -, -, hct, hps, hp0, hA, hB⟩ := h.transverse p hp
    obtain ⟨c, hc⟩ := exists_isCrossingChart hct hps hp0 hA hB
    rw [← hr, ← image_univ]
    exact ⟨_, hc.imageChart hf⟩
  basepoint_pos := h.basepoint_pos
  basepoint_injective := hf.injective.comp fun i j hij => by
    have hi : w i ∈ (circleSet α)ᶜ := fun hi => h.basepoint_notMem i (Or.inl hi)
    exact (h.alpha_component _ hi).unique (mem_connectedComponentIn hi)
      (hij ▸ mem_connectedComponentIn hi)
  basepoint_mem i := by
    rw [circleSet_comp, circleSet_comp, ← image_union]
    exact ⟨hr ▸ mem_range_self _, fun hi => h.basepoint_notMem i (hf.injective.mem_set_image.1 hi)⟩
  lower_component := (existsUnique_mem_component_iff hf hr α w).2 h.alpha_component
  upper_component := (existsUnique_mem_component_iff hf hr β w).2 h.beta_component

/-- **The diagram of a surface.**  A pointed Heegaard diagram with smooth circles, which cross
transversally on the smooth surface of the splitting, is a diagram of that surface. -/
theorem isSurfaceDiagram (hf : IsEmbedding f) (hr : range f = H₁ ∩ H₂)
    (h : IsPointedHeegaardDiagram g k H₁ H₂ (fun i => f ∘ α i) (fun i => f ∘ β i) (f ∘ w))
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i))
    (hβ : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i))
    (ht : ∀ p ∈ circleSet α ∩ circleSet β,
      ∃ c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
        c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S ∧
        (∀ x ∈ c.source, o.PreservesAt (Manifold.Orientation.euclidean 2) c x) ∧
        c.target = univ ∧ p ∈ c.source ∧ c p = 0 ∧
        (∀ x ∈ c.source, x ∈ circleSet α ↔ c x 1 = 0) ∧
        ∀ x ∈ c.source, x ∈ circleSet β ↔ c x 0 = 0) :
    IsSurfaceDiagram o g k α β w where
  isOfType := Surface.IsOfType.of_homeomorph h.isHeegaardSplitting.isOfType_inter
    ((Homeomorph.setCongr hr.symm).trans hf.toHomeomorph.symm)
  basepoint_pos := h.basepoint_pos
  alpha_isSmoothEmbedding := hα
  beta_isSmoothEmbedding := hβ
  alpha_disjoint i j hij := (disjoint_image_iff hf.injective).1 <| by
    simpa only [range_comp] using h.lower_disjoint hij
  beta_disjoint i j hij := (disjoint_image_iff hf.injective).1 <| by
    simpa only [range_comp] using h.upper_disjoint hij
  transverse := ht
  basepoint_notMem i hi := (h.basepoint_mem i).2 <| by
    rw [circleSet_comp, circleSet_comp, ← image_union]
    exact mem_image_of_mem f hi
  alpha_component := (existsUnique_mem_component_iff hf hr α w).1 h.lower_component
  beta_component := (existsUnique_mem_component_iff hf hr β w).1 h.upper_component

end SharedLemmasB.SurfaceDiagrams
