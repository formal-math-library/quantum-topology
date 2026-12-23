/-
Framed points with centres on the zero section: all arcs into the zero section.
-/
import Canon.Lemmas.Skein.Relative.Shear.Centres
import Canon.Lemmas.Skein.Relative.Shear.StandardArc

/-!
# Moving the framed points into the zero section

Let `p : W → F`, `s : F → W` be a bundle of intervals with zero section over a surface `F` with
boundary, and let `ξ` be a system of framed points on the boundary of the `3`-manifold `W` whose
centres lie on the zero section over the boundary of `F`.  An orientation-preserving
diffeomorphism of `W` moves sub-arcs of all the arcs around their centres into the zero section
over the boundary of `F`, fixing the centres, and it carries every framing of the zero section
over a smooth relative multicurve of `F` to a set of bands which is joined by an isotopy of
bands to a framing of the same set.

This is the induction over the arcs of `Skein.exists_diffeomorph_standard_of_forall_arc` applied
to the diffeomorphism of one arc, `Skein.exists_diffeomorph_standard_arc`.

## Main results

* `Skein.exists_diffeomorph_standard_of_centres`: the statement above.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Framed points into the zero section.**  Let `ξ` be a system of framed points on the
boundary of the total space `W`, of dimension `3`, of a bundle of intervals with zero section
`s` over a surface `F`, with all centres on the zero section over the boundary of `F`.  There
are numbers `0 < δ i ≤ 1` and an orientation-preserving diffeomorphism `Θ` of `W` fixing the
centres such that the arcs `t ↦ Θ (ξ i (δ i * t))` are framed points lying in the zero section
over the boundary of `F`, and such that for every smooth relative multicurve `C` of `F` whose
end points are the points under the centres, the image under `Θ` of a framing of `s '' C` with
the framed points `t ↦ ξ i (δ i * t)` is joined by an isotopy of bands to a framing of
`s '' C`. -/
theorem exists_diffeomorph_standard_of_centres (hI : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I W) {p : W → F} {s : F → W}
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) (hc : ∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) :
    ∃ (δ : Fin k → ℝ) (Θ : W ≃ₘ⟮I, I⟯ W), (∀ i, 0 < δ i ∧ δ i ≤ 1) ∧ o.Preserves o Θ ∧
      (∀ i, Θ (ξ i 0) = ξ i 0) ∧
      IsFramedPoints I univ (fun i t => Θ (ξ i (δ i * t))) ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i (δ i * t)) ∈ s '' (𝓡∂ 2).boundary F) ∧
      ∀ (C : Set F) (L : Set W),
        Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
        Directed.IsRelFramingOf I univ (fun i t => ξ i (δ i * t)) L (s '' C) →
        ∃ L', Directed.IsRelFramingOf I univ (fun i t => Θ (ξ i (δ i * t))) L' (s '' C) ∧
          Directed.RelBandIsotopic I univ (fun i t => Θ (ξ i (δ i * t))) (Θ '' L) L' := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨δ, Θ, hδ, hΘ, hcen, hfr, hstd, hK⟩ :=
    exists_diffeomorph_standard_of_forall_arc o (S := s '' (𝓡∂ 2).boundary F)
      (𝒦 := {K | ∃ C, Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C ∧ K = s '' C})
      hξ (fun ξ' hξ' hcen' i => by
        obtain ⟨δ, hδ0, hδ1, Θ, hΘ, hfix, hcen, hstd, hC⟩ :=
          exists_diffeomorph_standard_arc o hps hξ' i (by rw [hcen' i]; exact hc i)
        refine ⟨δ, hδ0, hδ1, Θ, hΘ, hfix, hcen, hstd, ?_⟩
        rintro K ⟨C, hCm, rfl⟩
        have hP : {x : F | ∃ j, s x = ξ' j 0} = {x : F | ∃ j, s x = ξ j 0} := by
          simp only [hcen']
        obtain ⟨Ξ, h1, h2, h3, h4⟩ := hC C (hP ▸ hCm)
        exact ⟨Ξ, h1, h2, h3, by rintro _ ⟨y, hy, rfl⟩; exact h4 y hy⟩)
  exact ⟨δ, Θ, hδ, hΘ, hcen, hfr, hstd, fun C L hC hL => hK _ ⟨C, hC, rfl⟩ L hL⟩

end Skein
