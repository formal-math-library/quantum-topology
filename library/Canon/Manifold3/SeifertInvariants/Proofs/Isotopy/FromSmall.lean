/-
Uniqueness of Seifert fibrations up to isotopy, from a common exceptional fibre in the small case.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Cases
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CommonTube
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Main
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Recognition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.SweepOut

/-!
# Uniqueness from the small case

The excluded symbols are recognised, the large case is proved, and a small fibration is isotopic
to every other as soon as some exceptional fibre of each image of it under a positive
homeomorphism is isotopic to one of its own, since fibrations with one fibre in common up to
isotopy are isotopic.

## Main results

* `Manifold3.SeifertFibration.isotopicTo_of_map`
* `Manifold3.SeifertFibration.isotopicTo_of_small_inputs`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertFibration

/-- Fibrations are isotopic when their images under a homeomorphism are. -/
theorem isotopicTo_of_map {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N)
    {S S' : SeifertFibration M} (h : (S.map e).IsotopicTo (S'.map e)) : S.IsotopicTo S' := by
  obtain ⟨g, hg, hfib⟩ := h
  refine isotopicTo_of_isotopicThrough
    (SeifertIsotopy.isotopicThrough_conj e (Homeomorph.mem_isotopicToOne.1 hg)) fun x y => ?_
  have h : S.fibres (e.symm (e x)) (e.symm (e y)) ↔ _ := hfib (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply] at h
  exact h

/-- **Uniqueness up to isotopy from the small case.** -/
theorem isotopicTo_of_small_inputs {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (hexcl : ∀ (S : SeifertFibration M) (J : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded)
    (hcore : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oN : Manifold.Orientation (𝓡 3) N), ¬HasExceptionalSymbol oN →
      ∀ (S : SeifertFibration N) (I : SeifertSymbol), I.IsNormalised → S.HasInvariants oN I →
        I.IsSmallBase → ¬I.IsIsotopyExcluded →
        ∀ f : N ≃ₜ N, oN.HomeomorphPreserves oN f → ∃ V W : S.FibredTube, V.α = W.α ∧
          ∃ k : N ≃ₜ N, Homeomorph.IsotopicThrough ⊤ k 1 ∧ k '' (f '' V.core) = W.core)
    (S S' : SeifertFibration M) : S.IsotopicTo S' := by
  refine isotopicTo_of_cases o hexcl (fun S S' I I' hI hS _ hs hI' hS' _ =>
    isotopicTo_of_not_isSmallBase o hexcl S S' I I' hI hS hs hI' hS') ?_ S S'
  intro hX S S' I hI hS hsmall he
  obtain ⟨N, _, _, _, _, _, _, oN, e, he'⟩ := SeifertIsotopy.exists_smoothModel o
  have hfib : ∀ (R : SeifertFibration M) (x y : M),
      R.fibres x y ↔ (R.map e).fibres (e x) (e y) := fun R x y => by
    show _ ↔ R.fibres (e.symm (e x)) (e.symm (e y))
    simp
  have hXN := not_hasExceptionalSymbol_of_homeomorph he' hX
  refine isotopicTo_of_map e ?_
  have hSN : (S.map e).HasInvariants oN I := hS.of_homeomorph e (hfib S) he'
  obtain ⟨f, hf, hff⟩ :=
    exists_fibrewise_homeomorph_of_not_exceptional hXN (S.map e) (S'.map e)
  obtain ⟨V, W, -, k, hk, himg⟩ := hcore N oN hXN _ I hI hSN hsmall he f hf
  refine SeifertIsotopy.isotopicTo_of_isotopic_core hSN he W (V.map f hff)
    (h := k⁻¹) (by simpa using hk.inv) ?_
  rw [FibredTube.core_map, ← himg, image_image]
  simp

end Manifold3.SeifertFibration

end
