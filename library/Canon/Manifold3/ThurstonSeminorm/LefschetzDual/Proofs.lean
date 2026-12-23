/-
The two descriptions of the surfaces dual to a first cohomology class: proof.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.DualSurface
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.LefschetzDualSmooth
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.OfHasChiMinus
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.Proofs.ChiMinus
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Dual surfaces and the Thurston norm

The compact orientable surfaces that are fibres of circle maps inducing a class of degree one of a
compact connected oriented topological 3-manifold are the properly embedded surfaces whose
fundamental class is Poincaré–Lefschetz dual to it, so that both give the same Thurston norm, and it
is finite.
-/

open AlgebraicTopology Checks.HomologicalDual Manifold3 Set TopManifold

namespace ComparisonTheorems.ThurstonNorm

/-- **Dual surfaces and the Thurston norm**: in a compact connected oriented 3-manifold the compact
orientable surfaces that are fibres of circle maps inducing `φ` are the properly embedded surfaces
whose fundamental class, for a suitable orientation, is `φ ∩ [M, ∂M]`.

Route: the manifold gets a smooth structure by Moise's theorem, `exists_smoothStructure_halfSpace`,
and an orientation of its tangent spaces, `exists_orientation_isHomologicalDualSurface_iff`.  There
the two kinds of surfaces agree by `isDualSurface_iff_isHomologicalDual`: a two-sided surface is
collapsed onto a circle along its collar, as Pontryagin and Thom do, and a class of degree one is
determined by its dual.  The complexities agree by the classification of compact surfaces, in
`hasChiMinus_negEulerCharacteristic` and `of_hasChiMinus`, and the norm is finite by Sard's theorem
for a smooth map to the circle, `thurstonNormOfHom_ne_top_of_compact`. -/
theorem isFibreDualSurface_iff_and_thurstonNormOfHom_eq_proved {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : IsTopologicalManifold 3 M)
    (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ) (x₀ : M) (φ : IntegralFirstCohomology M x₀) :
    (∀ S : Set M, IsFibreDualSurface φ S ↔ IsHomologicalDualSurface μ φ S) ∧
      (∃ n : ℕ, thurstonNormOfHom φ = n ∧ homologicalNorm μ φ = n) ∧
      (IsFibreDualSurface φ ∅ ↔ φ = 1) ∧ (IsHomologicalDualSurface μ φ ∅ ↔ φ = 1) := by
  have := hM.t2Space
  obtain ⟨_, _⟩ := exists_smoothStructure_halfSpace hM
  obtain ⟨o, ho⟩ := exists_orientation_isHomologicalDualSurface_iff μ
  have key : ∀ S : Set M, IsFibreDualSurface φ S ↔ IsHomologicalDualSurface μ φ S := by
    refine fun S => ⟨fun ⟨_, hS, ⟨ν⟩, h⟩ => ?_, fun h => ?_⟩
    · exact (ho x₀ φ S).2 ((isDualSurface_iff_isHomologicalDual o
        (hasChiMinus_negEulerCharacteristic hS ν)).1 h)
    · obtain ⟨hSc, hSp, -, ν, -⟩ := id h
      have := isCompact_iff_compactSpace.1 hSc
      have hS := isTopologicalManifold_of_isProperSubmanifold hM hSp
      exact ⟨this, hS, ⟨ν⟩, (isDualSurface_iff_isHomologicalDual o
        (hasChiMinus_negEulerCharacteristic hS ν)).2 ((ho x₀ φ S).1 h)⟩
  have h0 : IsFibreDualSurface φ ∅ ↔ φ = 1 := by
    rw [← isDualSurface_empty_iff]
    have hc : Surface.HasChiMinus (∅ : Set M) 0 :=
      ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun i => i.elim0,
        Set.ext fun x => x.2.elim, fun j => j.elim0, by simp⟩
    obtain ⟨h1, h2, h3, -⟩ := of_hasChiMinus hc
    exact ⟨fun h => h.2.2.2, fun h => ⟨h1, h2, h3, h⟩⟩
  have hn : thurstonNormOfHom φ = homologicalNorm μ φ := by
    refine le_antisymm (le_iInf fun S => le_iInf fun h => ?_)
      (le_iInf fun S => le_iInf fun c => le_iInf fun hd => le_iInf fun hc => ?_)
    · obtain ⟨_, hS, ⟨ν⟩, hd⟩ := (key S).2 h
      exact iInf_le_of_le S (iInf_le_of_le _ (iInf_le_of_le hd
        (iInf_le _ (hasChiMinus_negEulerCharacteristic hS ν))))
    · obtain ⟨h1, h2, h3, rfl⟩ := of_hasChiMinus hc
      exact iInf_le_of_le S (iInf_le _ ((key S).1 ⟨h1, h2, h3, hd⟩))
  obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o φ)
  exact ⟨key, ⟨n, hn'.symm, hn ▸ hn'.symm⟩, h0, (key ∅).symm.trans h0⟩

end ComparisonTheorems.ThurstonNorm
