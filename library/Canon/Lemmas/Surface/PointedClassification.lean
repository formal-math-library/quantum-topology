/-
Connected surfaces with one marked boundary point are classified by their type.
-/
import Canon.Lemmas.Bordism.CompactSurfaceDiffeomorph
import Canon.Lemmas.Bordism.GeometricSplit
import Canon.Lemmas.Bordism.MarkedClassification
import Canon.Lemmas.Surface.BorderedClassification

/-!
# Surfaces with one marked boundary point

Two compact connected oriented surfaces of the same genus and with equally many boundary circles,
each with a marked point on its boundary, are diffeomorphic by an orientation-preserving
diffeomorphism that carries the marked point to the marked point: no boundary circle is
distinguished from the others.

## Main results

* `BordismB.ClosedOrientedManifold.exists_diffeomorph_preserves_apply_eq`: the statement for
  closed one-manifolds with one marked point.
* `BordismB.exists_diffeomorph_outEnd_apply_eq`: the statement for bordisms.
* `Surface.exists_diffeomorph_of_isOfType_apply_eq`: the statement for surfaces.
-/

open scoped Manifold ContDiff
open Set Function Module

universe u v

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

/-- **Circles with one marked point.**  Let `L` and `L'` be closed oriented one-manifolds with
equally many circles, `y` a point of `L` and `y'` a point of `L'`.  An orientation-preserving
diffeomorphism from `L` onto `L'` carries `y` to `y'`. -/
theorem exists_diffeomorph_preserves_apply_eq (L L' : ClosedOrientedManifold 1)
    (h : Fintype.card (ConnectedComponents L.carrier) =
      Fintype.card (ConnectedComponents L'.carrier)) (y : L.carrier) (y' : L'.carrier) :
    ∃ g : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier,
      L.orientation.Preserves L'.orientation g ∧ g y = y' := by
  obtain ⟨N, φ, w, hφ, hw⟩ := exists_diffeomorph_sum_circle_of_point L y
  obtain ⟨N', φ', w', hφ', hw'⟩ := exists_diffeomorph_sum_circle_of_point L' y'
  have hN : Fintype.card (ConnectedComponents N.carrier) =
      Fintype.card (ConnectedComponents N'.carrier) := by
    have h1 := Fintype.card_congr φ.toHomeomorph.connectedComponentsEquiv
    have h2 := Fintype.card_congr φ'.toHomeomorph.connectedComponentsEquiv
    have h3 := card_circles_tensorObj N circle
    have h4 := card_circles_tensorObj N' circle
    have h5 := h1.trans h3
    have h6 := h2.trans h4
    omega
  obtain ⟨f, hf⟩ := exists_diffeomorph_preserves_of_card_eq N N' hN
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  obtain ⟨d, hd, -, hdo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 1) (M := circle.carrier) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) (mem_univ w) (mem_univ w')
  refine ⟨(φ.trans (sumCongr f d)).trans φ'.symm,
    preserves_trans (preserves_trans hφ (preserves_sumCongr hf (hdo circle.orientation)))
      hφ'.diffeomorph_symm, ?_⟩
  change φ'.symm (sumCongr f d (φ y)) = y'
  rw [hw]
  change φ'.symm (Sum.inr (d w)) = y'
  rw [hd, ← hw', φ'.symm_apply_apply]

end ClosedOrientedManifold

open ClosedOrientedManifold

variable {L L' : ClosedOrientedManifold 1}

/-- **Connected bordisms with one marked boundary point.**  Let `W` and `W'` be connected
two-dimensional oriented bordisms with empty incoming end, of the same genus and with equally many
boundary circles, and let `y` and `y'` be points of their outgoing ends.  An
orientation-preserving diffeomorphism from `W` onto `W'` carries the boundary point `y` to the
boundary point `y'`. -/
theorem exists_diffeomorph_outEnd_apply_eq
    (W : BordismB (ClosedOrientedManifold.empty 1) L)
    (W' : BordismB (ClosedOrientedManifold.empty 1) L')
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier]
    (hg : ∀ c c', genus W c = genus W' c')
    (hcard : Fintype.card (ConnectedComponents L.carrier) =
      Fintype.card (ConnectedComponents L'.carrier)) (y : L.carrier) (y' : L'.carrier) :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧ ψ (W.outEnd y) = W'.outEnd y' := by
  obtain ⟨g, hgo, hgy⟩ := exists_diffeomorph_preserves_apply_eq L' L hcard.symm y' y
  have : ConnectedSpace (relabelOut W' g hgo).carrier := ‹ConnectedSpace W'.carrier›
  obtain ⟨x'⟩ : Nonempty W'.carrier := inferInstance
  obtain ⟨ψ, hψ, -, ε, hε, hout⟩ := equiv_of_genus_eq W (relabelOut W' g hgo) fun c c'' =>
    (hg c (ConnectedComponents.mk x')).trans
      (genus_relabelOut W' g hgo c'' (ConnectedComponents.mk x')).symm
  have h : ψ (W.outEnd y) = W'.outEnd (g.symm y) :=
    hout (Manifold.halfLineMk 0, y) (((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε)
  exact ⟨ψ, hψ, h.trans (congrArg W'.outEnd (by rw [← hgy, g.symm_apply_apply]))⟩

end BordismB

namespace Surface

/-- **Smooth classification of the compact oriented surfaces with one marked boundary point.**
Let `S` and `S'` be oriented smooth surfaces of the same type `(g, n, 0)` over the half-plane, `x`
a boundary point of `S` and `x'` a boundary point of `S'`.  An orientation-preserving
diffeomorphism from `S` onto `S'` carries `x` to `x'`. -/
theorem exists_diffeomorph_of_isOfType_apply_eq
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S]
    {S' : Type v} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
    [IsManifold (𝓡∂ 2) ∞ S']
    (o : Manifold.Orientation (𝓡∂ 2) S) (o' : Manifold.Orientation (𝓡∂ 2) S') {g n : ℕ}
    (h : IsOfType S g n 0) (h' : IsOfType S' g n 0)
    {x : S} {x' : S'} (hx : x ∈ (𝓡∂ 2).boundary S) (hx' : x' ∈ (𝓡∂ 2).boundary S') :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ ∧ Φ x = x' := by
  have := h.compactSpace
  have := h.t2Space
  have := h'.compactSpace
  have := h'.t2Space
  obtain ⟨L, W, e, he⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  obtain ⟨L', W', e', he'⟩ := BordismB.exists_bordism_diffeomorph_of_compact o'
  have hW : IsOfType ((𝓡∂ 2).interior W.carrier) g 0 n := by
    simpa using (h.of_homeomorph e.toHomeomorph.symm).interior (𝓡∂ 2) (by simp)
  have hW' : IsOfType ((𝓡∂ 2).interior W'.carrier) g 0 n := by
    simpa using (h'.of_homeomorph e'.toHomeomorph.symm).interior (𝓡∂ 2) (by simp)
  obtain ⟨hc, hg, hn⟩ :=
    BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior W hW (Homeomorph.refl _)
  obtain ⟨hc', hg', hn'⟩ :=
    BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior W' hW'
      (Homeomorph.refl _)
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hb : ∀ {L₀ : BordismB.ClosedOrientedManifold 1}
      (V : BordismB (BordismB.ClosedOrientedManifold.empty 1) L₀),
      (𝓡∂ 2).boundary V.carrier = range V.outEnd := fun V => by
    rw [V.boundary_eq, BordismB.image_outCollar_zero, BordismB.image_inCollar_zero,
      range_eq_empty, empty_union]
    rfl
  obtain ⟨y, hy⟩ : ∃ y, e (W.outEnd y) = x := by
    rw [← e.image_boundary hn0, hb] at hx
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
    exact ⟨y, hy⟩
  obtain ⟨y', hy'⟩ : ∃ y', e' (W'.outEnd y') = x' := by
    rw [← e'.image_boundary hn0, hb] at hx'
    obtain ⟨_, ⟨y', rfl⟩, hy'⟩ := hx'
    exact ⟨y', hy'⟩
  obtain ⟨ψ, hψ, hψy⟩ := BordismB.exists_diffeomorph_outEnd_apply_eq W W'
    (fun c c' => (hg c).trans (hg' c').symm) (Nat.add_left_cancel (hn.trans hn'.symm)) y y'
  refine ⟨(e.symm.trans ψ).trans e',
    (he.diffeomorph_symm.diffeomorph_trans hψ).diffeomorph_trans he', ?_⟩
  change e' (ψ (e.symm x)) = x'
  rw [← hy, e.symm_apply_apply, hψy, hy']

end Surface
