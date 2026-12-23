/-
Removing a returning excursion of a curve system: the free homotopy classes and the points on
the edges.
-/
import Canon.Lemmas.Surface.NormalCurve.Excursion

/-!
# Removing a returning excursion: homotopy classes and points on the edges

The arc which removes a returning excursion of a curve of a curve system
(`Surface.IdealTriangulation.IsCutStructure.exists_excursion_splice`) is in general not homotopic
to the excursion in the surface: the excursion may run round a puncture.  Here the surface is
mapped continuously into a space in which the excursion is homotopic with fixed ends to the arcs
of the face between its two ends, for instance the surface with the puncture filled in.  Then
the new curves are freely homotopic to the old ones in that space, curve by curve, and their
points on the edges are points of the old curves on the edges other than those of the excursion.

## Main statements

* `Surface.comp_spliceCurve`: splicing commutes with composition.
* `Surface.IdealTriangulation.IsCutStructure.exists_excursion_surgery`: removing a returning
  excursion, with the homotopy in a target space.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

/-- The image of a spliced curve under a map is the curve spliced from the images. -/
theorem comp_spliceCurve {X Y : Type*} (ι : X → Y) (a b : ℝ) (γ ν : ℝ → X) :
    ι ∘ spliceCurve a b γ ν = spliceCurve a b (ι ∘ γ) (ι ∘ ν) := by
  funext s
  simp only [spliceCurve_apply, Function.comp_apply]
  split_ifs <;> rfl

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E} {n : ℕ}
  {γ : Fin n → ℝ → S} {i : Fin n} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ}

/-- **Removing a returning excursion, with the homotopy in a target space.**  Let the curves of
a curve system of a smoothly triangulated surface without boundary cross the edges
transversally.  Let the piece `j₁` of a cut curve `γ i` of the system end on the side on which a
later piece `j₂` of the same face starts, less than a period later, and let no point of the
curves lie on this side strictly between the two points.  Let `ι` be a continuous map of the
surface into a space in which the arc of `γ i` from a time of the piece `j₁` to a time of the
piece `j₂` is homotopic with fixed ends to the image of every path of the triangle of the face
between the two points.  Then there is a curve system with the same number of curves which
crosses the edges transversally, each curve freely homotopic to the old one after `ι`, whose
points on the edges are points of the old curves on the edges, the points of `γ i` from the end
of the piece `j₁` to the start of the piece `j₂` excepted. -/
theorem IsCutStructure.exists_excursion_surgery [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) (hγ : IsCurveSystem γ)
    (ht : ∀ j, lam.IsEdgeTransverse (γ j)) (hc : lam.IsCutStructure (γ i) m t f a b y)
    {j₁ j₂ : ℤ} (h12 : j₁ + 1 < j₂) (hm : j₂ ≤ j₁ + m) (hf : f j₂ = f j₁)
    (hab : a j₂ = b j₁)
    (hmid : ∀ x : idealTriangle, (x : Fin 3 → ℝ) (b j₁ + 2) = 0 →
      min (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) < (x : Fin 3 → ℝ) (b j₁ + 1) →
      (x : Fin 3 → ℝ) (b j₁ + 1) < max (y j₁ (t (j₁ + 1)) (b j₁ + 1)) (y j₂ (t j₂) (b j₁ + 1)) →
      lam.faceMap (f j₁) x ∉ ⋃ i', range (γ i'))
    {X : Type*} [TopologicalSpace X] {ι : S → X} (hι : Continuous ι)
    (hG : ∀ s₂ ∈ Ioo (t j₁) (t (j₁ + 1)), ∀ s₃ ∈ Ioo (t j₂) (t (j₂ + 1)),
      ∀ (N : ℝ → Fin 3 → ℝ) (ν : ℝ → S), ContinuousOn N (Icc s₂ s₃) → N s₂ = y j₁ s₂ →
      N s₃ = y j₂ s₃ →
      (∀ s ∈ Icc s₂ s₃, ∃ hs : N s ∈ idealTriangle, ν s = lam.faceMap (f j₁) ⟨N s, hs⟩) →
      ∃ G : ℝ × ℝ → X, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃) ∧
        (∀ s ∈ Icc s₂ s₃, G (0, s) = ι (γ i s)) ∧ (∀ s ∈ Icc s₂ s₃, G (1, s) = ι (ν s)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₂) = ι (γ i s₂)) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, G (u, s₃) = ι (γ i s₃)) :
    ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ j, lam.IsEdgeTransverse (γ' j)) ∧
      (∀ j, LoopHomotopic (ι ∘ γ j) (ι ∘ γ' j)) ∧
      (⋃ j, range (γ' j)) ∩ ⋃ e, lam.edgeSet e ⊆
        ((⋃ j, range (γ j)) ∩ ⋃ e, lam.edgeSet e) \ γ i '' Icc (t (j₁ + 1)) (t j₂) := by
  obtain ⟨s₂, s₃, N, ν, h1, h2, h3, h4, hb, hNc, hN2, hN3, hν, hedge, hsys, htr⟩ :=
    hc.exists_excursion_splice h hγ ht h12 hm hf hab hmid
  have h23 : s₂ < s₃ := h2.trans ((hc.strictMono h12).trans h3)
  refine ⟨Function.update γ i (spliceCurve s₂ s₃ (γ i) ν), hsys, htr, fun j => ?_, ?_⟩
  · -- the free homotopy, in the target space
    by_cases hj : j = i
    · rw [hj, Function.update_self, comp_spliceCurve]
      exact loopHomotopic_spliceCurve (hι.comp (hγ.contMDiff i).continuous)
        ((hγ.periodic i).comp ι) h23.le hb (hG s₂ ⟨h1, h2⟩ s₃ ⟨h3, h4⟩ N ν hNc hN2 hN3 hν)
    · rw [Function.update_of_ne hj]
      exact LoopHomotopic.refl (hι.comp (hγ.contMDiff j).continuous)
        ((hγ.periodic j).comp ι)
  · -- the points on the edges
    refine (iUnion_range_update_spliceCurve_inter_subset hγ.eq_imp i
      (Z := ⋃ e, lam.edgeSet e) (fun s hs hmem => by
        obtain ⟨e, he⟩ := mem_iUnion.1 hmem
        exact hedge s hs e he)).trans ?_
    exact sdiff_subset_sdiff_right
      (image_mono fun s hs => ⟨h2.trans_le hs.1, hs.2.trans_lt h3⟩)

end IdealTriangulation

end Surface
