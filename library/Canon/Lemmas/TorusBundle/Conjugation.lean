import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold3.TorusBundle

/-!
# Torus bundles of conjugate monodromies

An oriented manifold that is the torus bundle `M_A` is also the torus bundle of every conjugate of
`A` in `SL(2, ℤ)`: precompose the projection with the automorphism of the conjugating matrix.
Two oriented manifolds that are `M_A` differ by an orientation-preserving diffeomorphism.
-/

open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Manifold3

/-- The automorphism of a product of matrices is the composite of the two automorphisms. -/
theorem toHomeomorph_torusAutomorphism_mul (A B : SL(2, ℤ)) :
    (torusAutomorphism (A * B)).toHomeomorph =
      (torusAutomorphism A).toHomeomorph * (torusAutomorphism B).toHomeomorph := by
  ext1 x
  change Torus.linMap _ _ _ _ x = Torus.linMap _ _ _ _ (Torus.linMap _ _ _ _ x)
  rw [Torus.linMap_comp]
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The torus bundle of a matrix is the torus bundle of each of its conjugates in `SL(2, ℤ)`,
with the same orientation. -/
theorem IsTorusBundle.conj {A : SL(2, ℤ)} (h : IsTorusBundle A o) (P : SL(2, ℤ)) :
    IsTorusBundle (P * A * P⁻¹) o := by
  obtain ⟨q, hq⟩ := h
  let g := torusAutomorphism P
  have hg : g.toHomeomorph * (torusAutomorphism A⁻¹).toHomeomorph * g.toHomeomorph⁻¹ =
      (torusAutomorphism (P * A * P⁻¹)⁻¹).toHomeomorph := by
    rw [mul_inv_eq_iff_eq_mul, ← toHomeomorph_torusAutomorphism_mul,
      ← toHomeomorph_torusAutomorphism_mul]
    congr 2
    group
  let G := g.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have hsymm : Surface.torusOrientation.Preserves Surface.torusOrientation g.symm := by
    refine Surface.preserves_torusOrientation_linMap ?_
    have hd := P.det_coe
    rw [Matrix.det_fin_two] at hd
    linarith
  have hid : realLine.Preserves realLine (id : ℝ → ℝ) := fun t =>
    Manifold.Orientation.preservesAt_id _ t
  refine ⟨q ∘ G, isMappingTorusMap_iff.2 ⟨?_, fun a => ?_, fun a => ?_⟩⟩
  · rw [← hg]
    exact hq.isPresentation.conj g.toHomeomorph
  · exact IsLocalDiffeomorphAt.comp (K := I) (P := M) (G.isLocalDiffeomorph a)
      (hq.isLocalDiffeomorph (G a))
  · exact Manifold.Orientation.PreservesAt.comp (hq.preserves (G a))
      (Manifold.Orientation.PreservesAt.prodMap (f := g.symm) (g := id) (hsymm a.1) (hid a.2)
        (g.symm.mdifferentiable (by simp) _) mdifferentiableAt_id)
      (hq.mdifferentiableAt _) (G.mdifferentiable (by simp) _)

end Manifold3
