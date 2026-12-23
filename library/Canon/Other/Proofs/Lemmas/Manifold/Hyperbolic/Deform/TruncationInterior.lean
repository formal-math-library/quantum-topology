import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingExists
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusped

/-!
# The interior and the fillings of a truncation

Stretching the collars of the cusps identifies the interior of a horoball truncation with the
quotient, homotopically to the inclusion. Fillings exist for all primitive coefficients.

## Main results

* `Canon.IsHoroballTruncationBy.exists_interior_homeomorph`
* `Canon.IsHoroballTruncationBy.exists_isDehnFillingWithPrimitiveCoefficients`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {ι M : Type*} [Finite ι] [TopologicalSpace M]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}

/-- The interior of a truncation is homeomorphic to the quotient, homotopically to the
inclusion. -/
theorem IsHoroballTruncationBy.exists_interior_homeomorph
    (H : IsHoroballTruncationBy Γ g h a b j e) :
    ∃ φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3,
      (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
        ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩ := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨c, hcs, hct, hcj⟩ := H.exists_coreInclusion hE
  obtain ⟨-, hint, -⟩ := H.isManifold_and_manifoldInterior_eq hE
  obtain ⟨Φ, hΦ⟩ := exists_openCore_homeomorph hE
  let ψ : manifoldInterior 3 M ≃ₜ openCore h E :=
    (Homeomorph.setCongr (hint.trans hcs.symm)).trans
      (c.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hct))
  refine ⟨ψ.trans Φ, ?_⟩
  have key := hΦ.comp (ContinuousMap.Homotopic.refl (ψ : C(manifoldInterior 3 M, openCore h E)))
  have hincl : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(openCore h E, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).comp
        (ψ : C(manifoldInterior 3 M, openCore h E)) =
      ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩ := by
    ext x
    show c x = j x
    rw [hcj]
  rw [hincl] at key
  exact key

/-- Every family of primitive coefficients has a filling of a truncation. -/
theorem IsHoroballTruncationBy.exists_isDehnFillingWithPrimitiveCoefficients {M : Type}
    {ι : Type} [Finite ι] [TopologicalSpace M] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
    {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
    (H : IsHoroballTruncationBy Γ g h a b j e) (d : ι → PrimitiveSurgeryCoefficient) :
    ∃ (N : Type) (_ : TopologicalSpace N), IsDehnFillingWithPrimitiveCoefficients e d N := by
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have := H.isEmbedding.t2Space
  have := H.compactSpace
  obtain ⟨N, i, -, -, hN⟩ := exists_isDehnFilling_family
    (e := fun i : {i : ι // (d i).isSome} => e i.1)
    (Continuous.isClosedEmbedding
      (continuous_sigma fun i => H.isEmbedding_torus.continuous.comp
        (continuous_sigmaMk (i := i.1)))
      fun ⟨i, x⟩ ⟨k, y⟩ hxy => by
        have h1 := H.isEmbedding_torus.injective (a₁ := ⟨i.1, x⟩) (a₂ := ⟨k.1, y⟩) hxy
        obtain rfl : i = k := Subtype.ext (congrArg Sigma.fst h1)
        exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)).isEmbedding
    fun i => ((d i.1).get i.2).2
  exact ⟨N, i, hN⟩

end Canon

end
