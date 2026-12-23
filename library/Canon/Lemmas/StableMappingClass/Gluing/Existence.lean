/-
The gluings of the stability theorem exist.
-/
import Canon.StableMappingClass.Stability
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Bordism.GluingSeam
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.BorderedClassification
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.StableMappingClass.BirmanCraggs.BoundaryCircle
import Canon.Lemmas.StableMappingClass.Gluing.GluedCircle

/-!
# Gluing a torus and a disc onto a surface with one boundary circle

The first piece of a gluing of bordisms with empty incoming end lies in the glued bordism as a
closed subsurface off the boundary, and the closure of what it leaves out is the second piece.
The disc followed by `g` handles, glued to one more handle or to the reversed disc, is therefore a
model of the two gluings of the stability theorem, and the classification of oriented surfaces
carries the models to any surfaces of the same types.

## Main results

* `StableMappingClass.isGluingOn_of_isGluing`: a gluing of bordisms is a gluing on.
* `StableMappingClass.exists_isOfType_one_circle`: the surfaces with one boundary circle exist.
* `StableMappingClass.exists_isGluingOn_torus`, `StableMappingClass.exists_isGluingOn_disc`: the
  two gluings exist.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace StableMappingClass

open BordismB BordismB.ClosedOrientedManifold

/-- A point of the zero end of a collar is a limit of points of the collar off it. -/
private theorem mem_closure_collar_off_zero {N W : Type*} [TopologicalSpace N]
    [TopologicalSpace W] {c : EuclideanHalfSpace 1 × N → W} (hc : Continuous c)
    (hi : Injective c) (y : N) :
    c (Manifold.halfLineMk 0, y) ∈ closure (c '' {p | p.1.1 0 = 0})ᶜ := by
  have ht : Tendsto (fun k : ℕ => c (Manifold.halfLineMk (1 / ((k : ℝ) + 1)), y)) atTop
      (𝓝 (c (Manifold.halfLineMk 0, y))) :=
    ((hc.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)).tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun k => ?_)
  rintro ⟨p, hp, he⟩
  obtain rfl := hi he
  have hp' : Manifold.halfLineCoord (Manifold.halfLineMk (1 / ((k : ℝ) + 1))) = 0 := hp
  rw [Manifold.halfLineCoord_mk_of_nonneg (by positivity)] at hp'
  exact absurd hp' (by positivity)

variable {N P : ClosedOrientedManifold 1}
  {W : BordismB (ClosedOrientedManifold.empty 1) N} {E : BordismB N P}
  {X : BordismB (ClosedOrientedManifold.empty 1) P}
  {j₁ : W.carrier → X.carrier} {j₂ : E.carrier → X.carrier}

/-- The first piece of a gluing is included preserving the orientation, at the seam as well. -/
theorem preserves_left_of_isGluing (h : IsGluing W E X j₁ j₂) :
    W.orientation.Preserves X.orientation j₁ := by
  intro w
  by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W w).1 hw
    have hinj := h.injective_mfderiv_left (W.outCollar (Manifold.halfLineMk 0, y))
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) j₁ (W.outCollar (Manifold.halfLineMk 0, y))).toLinearMap
    exact Manifold.Orientation.preservesAt_of_mem_closure (h.contMDiff_left.of_le (by simp) _)
      ⟨hinj, A.surjective_of_injective hinj⟩
      (closure_mono (fun z hz => h.preservesAt_left z hz)
        (mem_closure_collar_off_zero W.isLocalDiffeomorph_outCollar.contMDiff.continuous
          W.injective_outCollar y))
  · exact h.preservesAt_left w hw

/-- With nothing coming in, the image of the first piece misses the boundary. -/
theorem disjoint_range_left_boundary (h : IsGluing W E X j₁ j₂) :
    Disjoint (range j₁) ((𝓡∂ 2).boundary X.carrier) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, rfl⟩ hb
  obtain ⟨hw, hns⟩ := (h.left_mem_boundary_iff w).1 hb
  rw [W.boundary_eq] at hw
  rcases hw with ⟨p, -, -⟩ | hw
  · exact isEmptyElim p.2
  · exact hns hw

/-- What the first piece leaves out of a gluing has the second piece as its closure. -/
theorem closure_compl_range_left (h : IsGluing W E X j₁ j₂) :
    closure (range j₁)ᶜ = range j₂ := by
  refine subset_antisymm (closure_minimal (fun x hx => ?_)
    h.isClosedEmbedding_right.isClosed_range) ?_
  · exact ((h.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂)).resolve_left hx
  · rintro _ ⟨w, rfl⟩
    have hout : ∀ z, z ∉ E.inCollar '' {p | p.1.1 0 = 0} → j₂ z ∈ (range j₁)ᶜ := by
      rintro z hz ⟨u, hu⟩
      obtain ⟨y, -, rfl⟩ := (h.eq_iff u z).1 hu
      exact hz ((IsGluing.mem_inSeam_iff E _).2 ⟨y, rfl⟩)
    by_cases hw : w ∈ E.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff E w).1 hw
      exact map_mem_closure h.continuous_right
        (mem_closure_collar_off_zero E.isLocalDiffeomorph_inCollar.contMDiff.continuous
          E.injective_inCollar y) hout
    · exact subset_closure (hout w hw)

/-- The boundary of a surface with one boundary circle is connected. -/
theorem isConnected_boundary_of_isOfType {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}
    (hS : Surface.IsOfType S g 1 0) : IsConnected ((𝓡∂ 2).boundary S) := by
  have h := (BirmanCraggs.isPathConnected_boundary_of_isOfType hS).isConnected
  rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt,
    ← Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at h

/-- **A gluing of bordisms is a gluing on**, read through diffeomorphisms. -/
theorem isGluingOn_of_isGluing (h : IsGluing W E X j₁ j₂) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
    [IsManifold J ∞ S'] {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation J S'}
    {Ψ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W.carrier} (hΨ : o.Preserves W.orientation Ψ)
    {Φ : X.carrier ≃ₘ^∞⟮𝓡∂ 2, J⟯ S'} (hΦ : X.orientation.Preserves o' Φ)
    (hb : J.boundary S' ⊆ Φ '' (𝓡∂ 2).boundary X.carrier) {g n : ℕ}
    (hE : Surface.IsOfType E.carrier g n 0) (hSb : IsConnected ((𝓡∂ 2).boundary S)) :
    IsGluingOn o o' (Φ ∘ j₁ ∘ Ψ) g n := by
  have hr : range (Φ ∘ j₁ ∘ Ψ) = Φ '' range j₁ := by
    rw [range_comp, (EquivLike.surjective Ψ).range_comp]
  refine isGluingOn_of_disjoint (Φ.toHomeomorph.isClosedEmbedding.comp
      (h.isClosedEmbedding_left.comp Ψ.toHomeomorph.isClosedEmbedding))
    (Φ.contMDiff.comp (h.contMDiff_left.comp Ψ.contMDiff)) (fun x => ?_) hSb ?_ ?_
  · exact Manifold.Orientation.PreservesAt.comp (hΦ _)
      (Manifold.Orientation.PreservesAt.comp (preserves_left_of_isGluing h _) (hΨ x)
        (h.contMDiff_left.mdifferentiable (by simp) _) (Ψ.mdifferentiable (by simp) x))
      (Φ.mdifferentiable (by simp) _)
      ((h.contMDiff_left.comp Ψ.contMDiff).mdifferentiable (by simp) x)
  · rw [hr]
    exact ((disjoint_image_iff Φ.injective).2 (disjoint_range_left_boundary h)).mono_right hb
  · have hc : closure (range (Φ ∘ j₁ ∘ Ψ))ᶜ = range (Φ ∘ j₂) := by
      rw [hr, ← image_compl_eq (EquivLike.bijective Φ), range_comp,
        ← closure_compl_range_left h]
      exact (Φ.toHomeomorph.image_closure _).symm
    exact hE.of_homeomorph ((Φ.toHomeomorph.isClosedEmbedding.comp
      h.isClosedEmbedding_right).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hc.symm))

/-- The empty one-manifold has no circle. -/
theorem card_circles_empty :
    Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
  card_circles_unit

/-- A bordism in a connected class is connected, of the genus of the class, and of the type with
one circle for each circle of its ends. -/
theorem connected_genus_type {M N : ClosedOrientedManifold 1} (W : BordismB M N) {g : ℕ}
    (hc : Hom.compCount (Hom.mk W) = 1) (hg : Hom.genusSum (Hom.mk W) = g) :
    ConnectedSpace W.carrier ∧ (∀ c, genus W c = g) ∧
      Surface.IsOfType W.carrier g (Fintype.card (ConnectedComponents M.carrier) +
        Fintype.card (ConnectedComponents N.carrier)) 0 := by
  rw [Hom.compCount_mk] at hc
  rw [Hom.genusSum_mk] at hg
  have := connectedSpace_of_card_connectedComponents_eq_one W hc
  have hgen : ∀ c, genus W c = g := fun c => by
    rw [← hg]
    exact (Fintype.sum_eq_single c fun c' hc' => (hc' (Subsingleton.elim _ _)).elim).symm
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  refine ⟨this, hgen, ?_⟩
  have h := isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk x)
  rwa [hgen] at h

/-- An oriented surface of each genus with one boundary circle exists: the disc followed by
handles. -/
theorem exists_isOfType_one_circle (g : ℕ) :
    ∃ W : BordismB (ClosedOrientedManifold.empty 1) circle,
      Hom.mk W = ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow g) ∧
        Surface.IsOfType W.carrier g 1 0 := by
  obtain ⟨W, hW⟩ : ∃ W : BordismB (ClosedOrientedManifold.empty 1) circle,
      Hom.mk W = ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow g) :=
    Hom.exists_rep _
  obtain ⟨-, -, ht⟩ := connected_genus_type W (g := g)
    (hW ▸ compCount_mk_disc_comp_handlePow g) (hW ▸ genusSum_mk_disc_comp_handlePow g)
  rw [card_circles_empty, card_circles_circle, Nat.zero_add] at ht
  exact ⟨W, hW, ht⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ}

/-- A surface with one boundary circle is the disc followed by handles. -/
private theorem exists_bordism_piece (hS : Surface.IsOfType S g 1 0) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) circle)
      (Ψ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W.carrier), o.Preserves W.orientation Ψ ∧
      Hom.mk W = ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow g) := by
  obtain ⟨W, hW, ht⟩ := exists_isOfType_one_circle g
  obtain ⟨Ψ, hΨ⟩ := Surface.exists_diffeomorph_of_isOfType_bordered o W.orientation hS ht
  exact ⟨W, Ψ, hΨ, hW⟩

/-- **A torus with two boundary circles can be glued on.** -/
theorem exists_isGluingOn_torus {S₁ : Type} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁]
    (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (hS : Surface.IsOfType S g 1 0)
    (hS₁ : Surface.IsOfType S₁ (g + 1) 1 0) : ∃ e : S → S₁, IsGluingOn o o₁ e 1 2 := by
  obtain ⟨W, Ψ, hΨ, hW⟩ := exists_bordism_piece o hS
  obtain ⟨E, hE⟩ := Hom.exists_rep handle
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing W E
  have hX : Hom.mk X =
      ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow (g + 1)) := by
    rw [handlePow_succ, ← Category.assoc, ← hW, ← hE]
    exact (Hom.comp_eq_of_isComp ⟨W, E, X, j₁, j₂, rfl, rfl, rfl, h⟩).symm
  obtain ⟨-, -, hXt⟩ := connected_genus_type X (g := g + 1)
    (hX ▸ compCount_mk_disc_comp_handlePow (g + 1))
    (hX ▸ genusSum_mk_disc_comp_handlePow (g + 1))
  obtain ⟨-, -, hEt⟩ := connected_genus_type E (g := 1) (hE ▸ compCount_handle)
    (hE ▸ genusSum_handle)
  rw [card_circles_empty, card_circles_circle, Nat.zero_add] at hXt
  rw [card_circles_circle] at hEt
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_bordered X.orientation o₁ hXt hS₁
  exact ⟨_, isGluingOn_of_isGluing h hΨ hΦ (Φ.image_boundary (by simp)).ge hEt
    (isConnected_boundary_of_isOfType hS)⟩

/-- **A disc can be glued on.** -/
theorem exists_isGluingOn_disc {S₀ : Type} [TopologicalSpace S₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀] [IsManifold (𝓡 2) ∞ S₀]
    (o₀ : Manifold.Orientation (𝓡 2) S₀) (hS : Surface.IsOfType S g 1 0)
    (hS₀ : Surface.IsOfType S₀ g 0 0) : ∃ e : S → S₀, IsGluingOn o o₀ e 0 1 := by
  obtain ⟨W, Ψ, hΨ, hW⟩ := exists_bordism_piece o hS
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing W cap
  have hX : Hom.mk X = closedSurface g := by
    unfold closedSurface
    rw [← hW]
    exact (Hom.comp_eq_of_isComp ⟨W, cap, X, j₁, j₂, rfl, rfl, rfl, h⟩).symm
  obtain ⟨hXc, hXg, -⟩ := connected_genus_type X (g := g) (hX ▸ compCount_closedSurface g)
    (hX ▸ genusSum_closedSurface g)
  obtain ⟨-, -, hEt⟩ := connected_genus_type cap (g := 0) compCount_mk_cap genusSum_mk_cap
  rw [card_circles_empty, card_circles_circle, Nat.add_zero] at hEt
  obtain ⟨W₀, e₀, hc₀, hg₀, he₀⟩ := Surface.exists_closedBordism_of_isOfType o₀ hS₀
  obtain ⟨ψ, hψ, -, -⟩ := equiv_of_genus_eq X W₀ fun c c' => (hXg c).trans (hg₀ c').symm
  refine ⟨_, isGluingOn_of_isGluing h hΨ
    (Φ := ψ.trans e₀.symm) (hψ.diffeomorph_trans he₀.diffeomorph_symm) ?_ hEt
    (isConnected_boundary_of_isOfType hS)⟩
  simp [ModelWithCorners.Boundaryless.boundary_eq_empty]

end StableMappingClass
