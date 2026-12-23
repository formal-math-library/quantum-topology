/-
The surface and the curves of a pair of systems that is a Heegaard diagram.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.DiscType
import Canon.Manifold3.HeegaardDiagram

/-!
# Pairs of systems of curves that are Heegaard diagrams

Let two systems of `g` curves on a space `S` be carried, by an embedding of `S` onto a Heegaard
surface of genus `g`, to a Heegaard diagram.  Then `S` is a closed surface of genus `g`, and the
curves of one system are disjoint.  If `S` is a surface, none of them separates it.

## Main results

* `Trisection.isOfType_of_pair`: the surface is closed of genus `g`.
* `Trisection.pairwise_disjoint_of_pair`: the curves of one system are disjoint.
* `Trisection.isConnected_compl_range_of_pair`: no curve separates.
-/

open Set Function Topology

noncomputable section

namespace Trisection

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M] [T2Space M] {g : ℕ}
  {a b : Fin g → Circle → S}

/-- The surface of a Heegaard diagram of genus `g` is closed of genus `g`. -/
theorem isOfType_of_pair (h : ∃ (j : S → M) (H₁ H₂ : Set M), IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
    Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ a i) fun i => j ∘ b i) :
    Surface.IsOfType S g 0 0 := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := h
  obtain ⟨e⟩ := hd.isHeegaardSplitting.nonempty_homeomorph_inter
  exact (Manifold3.isOfType_frontier_handlebody g).of_homeomorph
    (hj.toHomeomorph.trans ((Homeomorph.setCongr hr).trans e)).symm

/-- The curves of the first system of a Heegaard diagram are disjoint. -/
theorem pairwise_disjoint_of_pair (h : ∃ (j : S → M) (H₁ H₂ : Set M), IsEmbedding j ∧
    range j = H₁ ∩ H₂ ∧ Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ a i) fun i => j ∘ b i) :
    Pairwise fun i i' => Disjoint (range (a i)) (range (a i')) := by
  obtain ⟨j, H₁, H₂, hj, -, hd⟩ := h
  intro i i' hii'
  refine (disjoint_image_iff hj.injective).1 ?_
  rw [← range_comp, ← range_comp]
  exact hd.lower_disjoint hii'

/-- An embedded circle of a surface has no interior points. -/
theorem interior_range_circle [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {γ : Circle → S}
    (hγ : IsEmbedding γ) : interior (range γ) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) x
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun w => (invFun γ (c.symm w) : Circle)
  have hr : ∀ w ∈ c.target ∩ c.symm ⁻¹' interior (range γ), γ (invFun γ (c.symm w)) = c.symm w :=
    fun w hw => invFun_eq (mem_range.1 (interior_subset hw.2))
  have hc : ContinuousOn f (c.target ∩ c.symm ⁻¹' interior (range γ)) :=
    continuous_subtype_val.comp_continuousOn (hγ.continuousOn_iff.2
      ((c.continuousOn_symm.mono inter_subset_left).congr hr))
  have hi : InjOn f (c.target ∩ c.symm ⁻¹' interior (range γ)) := fun v hv w hw h =>
    c.symm.injOn hv.1 hw.1 ((hr v hv).symm.trans
      ((congrArg γ (Subtype.ext h)).trans (hr w hw)))
  have ho := Brouwer.isOpen_image_of_injOn_of_finrank_eq (F := ℂ) (by simp)
    (c.isOpen_inter_preimage_symm isOpen_interior) hc hi
  have hs : f '' (c.target ∩ c.symm ⁻¹' interior (range γ)) ⊆
      interior (Metric.sphere (0 : ℂ) 1) :=
    interior_maximal (fun _ ⟨w, _, hw⟩ => hw ▸ (invFun γ (c.symm w)).2) ho
  rw [interior_sphere (0 : ℂ) one_ne_zero] at hs
  refine hs (mem_image_of_mem f ⟨c.map_source (mem_chart_source _ x), ?_⟩)
  rwa [mem_preimage, c.left_inv (mem_chart_source _ x)]

/-- No curve of the first system of a Heegaard diagram separates the surface. -/
theorem isConnected_compl_range_of_pair [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (h : ∃ (j : S → M) (H₁ H₂ : Set M), IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
      Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ a i) fun i => j ∘ b i) (i : Fin g) :
    IsConnected (range (a i))ᶜ := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := h
  have : T2Space S := hj.t2Space
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  have ha : ∀ i, IsEmbedding (a i) := fun i => hj.of_comp_iff.1 (hd.lower_isEmbedding i)
  have hcon : IsConnected (⋃ i, range (a i))ᶜ := by
    have h := hd.lower_connected
    rw [← hr, show range j \ ⋃ i, range (j ∘ a i) = j '' (⋃ i, range (a i))ᶜ by
      simp only [range_comp, ← image_iUnion]
      rw [compl_eq_univ_sdiff, image_sdiff hj.injective, image_univ]] at h
    exact ⟨h.nonempty.of_image, hj.isInducing.isPreconnected_image.1 h.isPreconnected⟩
  have hd : Dense (⋃ i, range (a i))ᶜ := by
    rw [compl_iUnion]
    exact dense_iInter_of_isOpen
      (fun i => (isCompact_range (ha i).continuous).isClosed.isOpen_compl)
      fun i => interior_eq_empty_iff_dense_compl.1 (interior_range_circle (ha i))
  exact hcon.subset_closure (compl_subset_compl.2 (subset_iUnion (fun i => range (a i)) i))
    (hd.closure_eq ▸ subset_univ _)

end Trisection

end
