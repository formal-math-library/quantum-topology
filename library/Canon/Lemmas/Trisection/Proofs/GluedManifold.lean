/-
The 4-manifold of a trisection diagram is glued from the diagram.
-/
import Canon.Lemmas.Trisection.Proofs.Glued.BeltCircles
import Canon.Lemmas.Trisection.Proofs.Glued.DiagramOf
import Canon.Lemmas.Trisection.Proofs.Glued.OfDiagram

/-!
# The 4-manifold of a trisection diagram is glued from the diagram

The 4-manifold of a trisection diagram is constructed by gluing: three thickened handlebodies are
attached to the surface thickened by a disc, and three 4-dimensional 1-handlebodies are attached to
the rest of the boundary.  The manifolds constructed in this way are those of which
`Trisection.IsDiagramOf` says that the diagram is one of them.

## Main results

* `Trisection.isDiagramOf_iff_exists_gluing`.
-/

open Set Metric
open scoped Manifold ContDiff Real

namespace Trisection

open HandleCalculus (triangle)
open Manifold3 (smoothHandlebody)

/-- **The 4-manifold of a trisection diagram is the one glued from the diagram.**  `T` is a diagram
of the oriented manifold `X` exactly when `X` is glued, as in the source, from

* the surface `S` of `T` thickened by a disc `D`, the triangle about the unit circle of the plane
  with the sides perpendicular to the three colours (`Φ`, which preserves orientation);
* three copies of the handlebody `H = smoothHandlebody g` thickened by the interval `I = [-1, 1]`
  (`h c`), glued to `S × D` along `∂H × I`: the diffeomorphism `κ c (·, 0)` of `S` and `∂H`, which
  carries the curves of the colour `c` to the belt circles of `H`, identifies `∂H × I` with `S`
  times the side `c` of the triangle;
* three 4-dimensional 1-handlebodies `model (k c)` (`f c`), glued along their boundary to what is
  left of the boundary, `H × {1}` and `H × {-1}` of two successive colours.

The gluing is smooth along the collar `κ c` of `∂H`, and `e c` straightens the corner which it
leaves at a vertex of the triangle.  The diffeomorphism of `S` and `∂H` may reverse orientation:
`H` has a reflection which keeps the belt circles. -/
theorem isDiagramOf_iff_exists_gluing (T : Diagram) (X : Manifold.OrientedManifold.{0} (𝓡 4)) :
    IsDiagramOf T X ↔
      ∃ (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
        (h : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → X.carrier)
        (f : Fin 3 → EuclideanSpace ℝ (Fin 4) → X.carrier)
        (κ : Fin 3 → T.surface.carrier × ℝ → EuclideanSpace ℝ (Fin 3))
        (e : Fin 3 → T.surface.carrier × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)),
        Topology.IsOpenEmbedding Φ ∧ IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ Φ ∧
        (T.surface.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves X.orientation Φ ∧
        Φ '' (univ ×ˢ triangle) ∪ (⋃ c, h c '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1)) ∪
          (⋃ c, f c '' model (T.k c)) = univ ∧
        ∀ c,
          -- the thickened handlebody
          IsLocalDiffeomorphOn ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) ∞ (h c)
            (smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∧
          InjOn (h c) (smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∧
          h c '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∩ Φ '' (univ ×ˢ triangle) =
            h c '' (frontier (smoothHandlebody T.genus) ×ˢ Icc (-1) 1) ∧
          (∀ d, d ≠ c → h c '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1) ∩
            h d '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1) ⊆ Φ '' (univ ×ˢ triangle)) ∧
          -- its boundary and the curves
          IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (κ c) ∧ Function.Injective (κ c) ∧
          (∀ x s, κ c (x, s) ∈ smoothHandlebody T.genus ↔ 0 ≤ s) ∧
          range (fun x => κ c (x, 0)) = frontier (smoothHandlebody T.genus) ∧
          (⋃ i, range fun u => κ c (T.curve c i u, 0)) =
            {q ∈ frontier (smoothHandlebody T.genus) |
              0 < q 1 ∧ ∃ i : Fin T.genus, q 0 = -1 + (2 * (i : ℝ) + 1) / T.genus} ∧
          (∀ x s t, 0 ≤ s → s < 1 → t ∈ Icc (-1) 1 → h c (κ c (x, s), t) =
            Φ (x, polar (1 + s) (2 * π * (c : ℝ) / 3) +
              polar (√3 * t) (2 * π * (c : ℝ) / 3 + π / 2))) ∧
          -- the 1-handlebody
          ContinuousOn (f c) (model (T.k c)) ∧ InjOn (f c) (model (T.k c)) ∧
          f c '' frontier (model (T.k c)) =
            h c '' (smoothHandlebody T.genus ×ˢ {1}) ∪
              h (c + 1) '' (smoothHandlebody T.genus ×ˢ {-1}) ∧
          f c '' model (T.k c) ∩ (Φ '' (univ ×ˢ triangle) ∪
              ⋃ d, h d '' (smoothHandlebody T.genus ×ˢ Icc (-1) 1)) =
            f c '' frontier (model (T.k c)) ∧
          (∀ d, d ≠ c → Disjoint (f c '' model (T.k c)) (f d '' model (T.k d))) ∧
          IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ (f c) (model (T.k c) \ e c '' (univ ×ˢ {0})) ∧
          -- its corner
          IsLocalDiffeomorphOn ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ (e c) (univ ×ˢ halfDisc) ∧
          InjOn (e c) (univ ×ˢ halfDisc) ∧
          (∀ x, ∀ w ∈ halfDisc, e c (x, w) ∈ model (T.k c) ∧
            (e c (x, w) ∈ frontier (model (T.k c)) ↔ w 1 = 0)) ∧
          ∃ ρ > 0, ∀ x r θ, 0 ≤ r → r < ρ → 0 ≤ θ → θ ≤ π → f c (e c (x, polar r θ)) =
            Φ (x, polar 2 (2 * π * (c : ℝ) / 3 + π / 3) +
              polar r (2 * π * (c : ℝ) / 3 + 2 * θ / 3)) := by
  constructor
  · intro hT
    obtain ⟨_, _, h⟩ := HandleCalculus.exists_isDiagramTube hT
    obtain ⟨Φ, h, f, κ, e, G⟩ := h.exists_isGluedFrom
    obtain ⟨ρ, hρ, hcorner⟩ := G.apply_corner
    refine ⟨Φ, h, f, κ, e, G.isOpenEmbedding, G.isLocalDiffeomorph, G.preserves, ?_, fun c =>
      ⟨G.isLocalDiffeomorphOn_handle c, G.injOn_handle c, G.inter_surface c,
        fun d hd => G.inter_handle c d hd.symm, G.isLocalDiffeomorph_collar c, G.injective_collar c,
        G.collar_mem_iff c, G.range_collar c, ?_,
        fun x s t hs hs1 ht => G.attach c x s t hs hs1 (abs_le.2 ht), G.continuousOn_model c,
        G.injOn_model c, G.image_frontier c, G.inter_rest c,
        fun d hd => G.disjoint_model c d hd.symm, G.isLocalDiffeomorphOn_model c,
        G.isLocalDiffeomorphOn_corner c, G.injOn_corner c, G.corner_mem c, ρ, hρ, hcorner c⟩⟩
    · rw [union_assoc, ← iUnion_union_distrib]
      exact G.iUnion_eq
    · obtain ⟨σ, hσ⟩ := G.belt c
      ext q
      simp only [hσ, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨i, h1, h2, h3⟩ => ⟨h1, h3, σ i, h2⟩, fun ⟨h1, h3, i, h2⟩ =>
        ⟨σ.symm i, h1, by rwa [σ.apply_symm_apply], h3⟩⟩
  · rintro ⟨Φ, h, f, κ, e, h1, h2, h3, h4, hc⟩
    choose h5 h6 h8 h7 h10 h11 h12 h13 h14 h9 h15 h16 h17 h18 h19 h20 h21 h22 h23 ρ hρ h24 using hc
    obtain ⟨b, hb⟩ := Finite.exists_min ρ
    exact HandleCalculus.IsGluedFrom.isDiagramOf (Φ := Φ) (h := h) (f := f) (κ := κ) (e := e)
      { isOpenEmbedding := h1
        isLocalDiffeomorph := h2
        preserves := h3
        isLocalDiffeomorphOn_handle := h5
        injOn_handle := h6
        isLocalDiffeomorph_collar := h10
        injective_collar := h11
        collar_mem_iff := h12
        range_collar := h13
        belt := fun c => Manifold3.exists_perm_of_iUnion_range_eq
          (fun i => (h10 c).contMDiff.continuous.comp
            ((T.isSmoothEmbedding c i).isEmbedding.continuous.prodMk continuous_const))
          (fun i j hij => disjoint_left.2 fun _ ⟨u, hu⟩ ⟨v, hv⟩ => disjoint_left.1
            (T.disjoint c hij) ⟨u, rfl⟩ ⟨v, congrArg Prod.fst (h11 c (hv.trans hu.symm))⟩) (h14 c)
        attach := fun c x s t hs hs1 ht => h9 c x s t hs hs1 (abs_le.1 ht)
        continuousOn_model := h15
        injOn_model := h16
        isLocalDiffeomorphOn_model := h20
        isLocalDiffeomorphOn_corner := h21
        injOn_corner := h22
        corner_mem := h23
        apply_corner := ⟨ρ b, hρ b, fun c x r θ hr hr' => h24 c x r θ hr (hr'.trans_le (hb c))⟩
        image_frontier := h17
        inter_surface := h8
        inter_handle := fun c d hcd => h7 c d hcd.symm
        inter_rest := h18
        disjoint_model := fun c d hcd => h19 c d hcd.symm
        iUnion_eq := by rwa [iUnion_union_distrib, ← union_assoc] }

end Trisection
