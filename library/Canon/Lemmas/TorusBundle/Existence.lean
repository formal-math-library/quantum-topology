import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold3.TorusBundle

/-!
# Torus bundles as closed oriented 3-manifolds

The topological mapping torus of an orientation-preserving diffeomorphism of a closed oriented
manifold has a smooth structure and an orientation for which it is the oriented mapping torus;
charted over Euclidean space it is a closed oriented manifold.  In particular every matrix of
`SL(2, ℤ)` has a closed oriented 3-manifold as its torus bundle.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold3

variable {E₂ H₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂} [J.Boundaryless]
  {S : Type} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S] [CompactSpace S]
  [T2Space S]

/-- An orientation-preserving diffeomorphism of a closed oriented manifold of dimension `d` has a
closed oriented manifold of dimension `d + 1` as its mapping torus. -/
theorem exists_closedOrientedManifold_isMappingTorus {d : ℕ} (hd : finrank ℝ E₂ = d)
    (oS : Manifold.Orientation J S) {f : S ≃ₘ^∞⟮J, J⟯ S} (hf : oS.Preserves oS f) :
    ∃ M : BordismB.ClosedOrientedManifold (d + 1), IsMappingTorus oS f M.orientation := by
  obtain ⟨o, ho, -⟩ := MappingTorusB.existsUnique_orientation oS f hf
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
  have hmk : IsMappingTorusMap oS f o (MappingTorusB.mk f.toHomeomorph) :=
    ⟨⟨Homeomorph.refl _, rfl⟩, MappingTorusB.isLocalDiffeomorph_mk f, ho⟩
  obtain ⟨M', _, _, hM', ⟨Φ⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace (J.prod 𝓘(ℝ, ℝ))
    (show finrank ℝ (E₂ × ℝ) = d + 1 by rw [finrank_prod, finrank_self, hd]) ∞
    (MappingTorusB f.toHomeomorph)
  obtain ⟨o', ho', -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) o Φ
  have : CompactSpace M' := Φ.toHomeomorph.compactSpace
  have : T2Space M' := Φ.toHomeomorph.t2Space
  exact ⟨{ carrier := M', orientation := o' }, _, hmk.comp_diffeomorph Φ ho'⟩

/-- Every matrix of `SL(2, ℤ)` has a closed oriented 3-manifold as its torus bundle. -/
theorem exists_isTorusBundle (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ M : BordismB.ClosedOrientedManifold 3, IsTorusBundle A M.orientation :=
  exists_closedOrientedManifold_isMappingTorus (d := 2) (by simp) Surface.torusOrientation
    (f := torusAutomorphism A⁻¹)
    (Surface.preserves_torusOrientation_linMap (by
      have h := (Matrix.det_fin_two ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ)).symm.trans A⁻¹.det_coe
      omega))

end Manifold3
