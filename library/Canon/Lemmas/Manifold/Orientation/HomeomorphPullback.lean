/-
An orientation carried back along a homeomorphism.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Pullback

/-!
# A space homeomorphic to an oriented manifold

The smooth structure and the orientation of a manifold are carried back along a homeomorphism,
which becomes an orientation-preserving diffeomorphism
(`Homeomorph.exists_orientation_pullback`).
-/

open scoped Manifold ContDiff

noncomputable section

universe u v w

/-- A space homeomorphic to an oriented smooth manifold is an oriented smooth manifold, with the
charts and the orientation pulled back, and the homeomorphism is an orientation-preserving
diffeomorphism. -/
theorem Homeomorph.exists_orientation_pullback {E H : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) {M' : Type w} [TopologicalSpace M'] (e : M' ≃ₜ M) :
    ∃ (_ : ChartedSpace H M') (_ : IsManifold I ∞ M') (o' : Manifold.Orientation I M')
      (Φ : M' ≃ₘ^∞⟮I, I⟯ M), (∀ x, Φ x = e x) ∧ o'.Preserves o Φ := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I ∞
  let Φ : M' ≃ₘ^∞⟮I, I⟯ M := e.diffeomorphPullback I ∞
  exact ⟨inferInstance, inferInstance,
    o.comap Φ (Φ.contMDiff.of_le (by simp))
      fun x => (Φ.isLocalDiffeomorph x).bijective_mfderiv (by simp),
    Φ, fun _ => rfl, Manifold.Orientation.preserves_comap o Φ _ _⟩

end
