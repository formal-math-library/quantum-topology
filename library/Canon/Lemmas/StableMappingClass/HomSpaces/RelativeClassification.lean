import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus

/-!
# The classification of surfaces relative to the boundary

Connected bordisms of one genus with empty incoming end are equivalent by diffeomorphisms which
respect the collars.  So an identification of neighbourhoods of the boundaries of two compact
oriented surfaces of one type extends, after shrinking the neighbourhoods, to an orientation
preserving diffeomorphism of the surfaces.

## Main results

* `StableMappingClass.HomSpaces.exists_diffeomorph_eq_near_boundary`
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

variable {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {c : EuclideanHalfSpace 1 × N → W}

omit [ChartedSpace (EuclideanHalfSpace 2) W] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] in
/-- A collar can be cut down into any neighbourhood of its face. -/
theorem exists_range_shrunkCollar_subset [CompactSpace N] (hc : Continuous c) {U : Set W}
    (hU : IsOpen U) (h0 : c '' {p | p.1.1 0 = 0} ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ range (shrunkCollar c δ) ⊆ U := by
  have ho : IsOpen ((fun p : ℝ × N => c (halfLineMk p.1, p.2)) ⁻¹' U) :=
    hU.preimage (hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ (X := N)) ho
    (fun p hp => h0 ⟨_, by
      show halfLineCoord (halfLineMk p.1) = 0
      rw [mem_singleton_iff.1 hp.1, halfLineCoord_mk_of_nonneg le_rfl], rfl⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨δ, hδ, ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨⟨t, y⟩, ht, hty⟩ := shrunkCollar_mem_image c hδ p
  rw [← hty]
  have ht0 : 0 ≤ t.1 0 := t.2
  have hm : (t.1 0, y) ∈ u ×ˢ v := mk_mem_prod (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    exact ht)) (hv trivial)
  have := huv hm
  change c (halfLineMk (t.1 0), y) ∈ U at this
  rwa [show halfLineMk (t.1 0) = t from halfLineMk_coord t] at this

/-- The part of a collar near its face is a neighbourhood of the face. -/
theorem image_collar_mem_nhdsSet (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c)
    {δ : ℝ} (hδ : 0 < δ) : c '' {p | p.1.1 0 < δ} ∈ 𝓝ˢ (c '' {p | p.1.1 0 = 0}) := by
  have ho : IsOpen {p : EuclideanHalfSpace 1 × N | p.1.1 0 < δ} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  exact (hc.isLocalHomeomorph.isOpenMap _ ho).mem_nhdsSet.2
    (image_mono fun p (hp : p.1.1 0 = 0) => show p.1.1 0 < δ by rw [hp]; exact hδ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']

/-- **Classification relative to the boundary.**  An orientation preserving identification of
neighbourhoods of the boundaries of two oriented surfaces of one type agrees near the boundary
with an orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_eq_near_boundary (o : Manifold.Orientation (𝓡∂ 2) S)
    (o' : Manifold.Orientation (𝓡∂ 2) S') {g n : ℕ} (h : Surface.IsOfType S g n 0)
    (h' : Surface.IsOfType S' g n 0) {φ : S → S'} {U : Set S} (hU : IsOpen U)
    (hbU : (𝓡∂ 2).boundary S ⊆ U) (hφ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ φ x)
    (hinj : InjOn φ U) (hb : φ '' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary S')
    (hpres : ∀ x ∈ U, o.PreservesAt o' φ x) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ ∧
      ∀ᶠ x in 𝓝ˢ ((𝓡∂ 2).boundary S), Φ x = φ x := by
  have := h.compactSpace
  have := h.t2Space
  have := h'.compactSpace
  have := h'.t2Space
  obtain ⟨L, V, e, he⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  set c₀ : EuclideanHalfSpace 1 × L.carrier → S := e ∘ V.outCollar with hc₀def
  have hc₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c₀ := fun p =>
    (V.isLocalDiffeomorph_outCollar p).comp (hg := e.isLocalDiffeomorph _)
  have hc₀i : Injective c₀ := e.injective.comp V.injective_outCollar
  have hface : c₀ '' {p | p.1.1 0 = 0} = (𝓡∂ 2).boundary S := by
    rw [← e.isLocalDiffeomorph.image_boundary (by simp) e.surjective, V.boundary_eq,
      eq_empty_of_forall_notMem (s := V.inCollar '' _)
        (fun x ⟨p, _, _⟩ => isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 1).carrier)
          p.2), empty_union, hc₀def, image_comp]
  obtain ⟨δ, hδ, hδU⟩ :=
    exists_range_shrunkCollar_subset hc₀.contMDiff.continuous hU (hface.symm ▸ hbU)
  set c := shrunkCollar c₀ δ with hcdef
  have hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c :=
    isLocalDiffeomorph_shrunkCollar hc₀ hδ
  have hcU : ∀ p, c p ∈ U := fun p => hδU ⟨p, rfl⟩
  have hcface : c '' {p | p.1.1 0 = 0} = (𝓡∂ 2).boundary S := by
    rw [← hface]
    exact image_congr fun p (hp : p.1.1 0 = 0) => shrunkCollar_of_lt hδ (by rw [hp]; positivity)
  have hcrev : (BordismB.halfLine.prod L.orientation).Reverses o c :=
    Orientation.Preserves.shrunkCollar hc₀ (fun p => ((Orientation.preservesAt_neg_neg_iff
      (o := V.orientation) (o' := o) (f := (e : V.carrier → S))).2 (he _)).comp
        (V.reverses_outCollar p) (e.contMDiff.mdifferentiableAt (by simp))
        ((V.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))) hδ
  let B : BordismB (BordismB.ClosedOrientedManifold.empty 1) L :=
    { carrier := S
      orientation := o
      inCollar := fun p => isEmptyElim p.2
      outCollar := c
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
      injective_inCollar := fun p => isEmptyElim p.2
      preserves_inCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_outCollar := hc
      injective_outCollar := injective_shrunkCollar hc₀i hδ
      reverses_outCollar := hcrev
      disjoint_range := disjoint_left.2 fun _ ⟨p, _⟩ _ => isEmptyElim
        (α := (BordismB.ClosedOrientedManifold.empty 1).carrier) p.2
      boundary_eq := by
        rw [eq_empty_of_forall_notMem (s := (fun p => isEmptyElim p.2 :
          EuclideanHalfSpace 1 × (BordismB.ClosedOrientedManifold.empty 1).carrier → S) '' _)
          (fun x ⟨p, _, _⟩ => isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 1).carrier)
            p.2), empty_union, hcface] }
  let B' : BordismB (BordismB.ClosedOrientedManifold.empty 1) L :=
    { carrier := S'
      orientation := o'
      inCollar := fun p => isEmptyElim p.2
      outCollar := φ ∘ c
      isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
      injective_inCollar := fun p => isEmptyElim p.2
      preserves_inCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_outCollar := fun p => (hc p).comp (hg := hφ _ (hcU p))
      injective_outCollar := fun p q hpq =>
        injective_shrunkCollar hc₀i hδ (hinj (hcU p) (hcU q) hpq)
      reverses_outCollar := fun p => (Orientation.preservesAt_neg_neg_iff.2 (hpres _ (hcU p))).comp
        (hcrev p) ((hφ _ (hcU p)).mdifferentiableAt (by simp))
        ((hc p).mdifferentiableAt (by simp))
      disjoint_range := disjoint_left.2 fun _ ⟨p, _⟩ _ => isEmptyElim
        (α := (BordismB.ClosedOrientedManifold.empty 1).carrier) p.2
      boundary_eq := by
        rw [eq_empty_of_forall_notMem (s := (fun p => isEmptyElim p.2 :
          EuclideanHalfSpace 1 × (BordismB.ClosedOrientedManifold.empty 1).carrier → S') '' _)
          (fun x ⟨p, _, _⟩ => isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 1).carrier)
            p.2), empty_union, image_comp, hcface, hb] }
  have : ConnectedSpace B.carrier := h.connectedSpace
  have : ConnectedSpace B'.carrier := h'.connectedSpace
  obtain ⟨Φ, hΦ, -, ε, hε, hΦc⟩ := BordismB.equiv_of_genus_eq B B' fun a a' =>
    ((BordismB.isOfType_carrier_of_connectedSpace B a).genus_unique h).trans
      (h'.genus_unique (BordismB.isOfType_carrier_of_connectedSpace B' a'))
  refine ⟨Φ, hΦ, mem_of_superset (hcface ▸ image_collar_mem_nhdsSet hc hε) ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact hΦc p hp

end StableMappingClass.HomSpaces
