import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.Trivial

/-!
# Trivialisations lift along thickenings

A section of a torsor is the same as a trivialisation.  For a smooth group the functions on a
torsor are smooth over the base, so sections, and with them trivialisations, lift along
surjections of bases with nilpotent kernel.

## Main results

* `HopfAlgebra.AffineTorsor.exists_hom_unit_of_section`: the trivialisation of a section.
-/

noncomputable section

open RightComodule WithConv

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra _root_.HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]

/-- A section of a torsor gives the trivialisation whose point carries it to the identity. -/
theorem exists_hom_unit_of_section (U : AffineTorsor k H B) (s : U.A →ₐ[B] B) :
    ∃ φ : Hom (Algebra.ofId k B) (unit k H) U,
      U.isAlgebraCoaction.act (U.baseMap.comp (s.restrictScalars k))
        (homPoint φ : WithConv (H →ₐ[k] U.A)) = AlgHom.id k U.A := by
  set hP := U.isAlgebraCoaction
  set x : U.A →ₐ[k] U.A := U.baseMap.comp (s.restrictScalars k)
  have hx : ∀ b, x (algebraMap B U.A b) = AlgHom.id k U.A (algebraMap B U.A b) := fun b ↦ by
    show algebraMap B U.A (s (algebraMap B U.A b)) = _
    rw [s.commutes]
    rfl
  let γ := U.isTorsor.translation x (AlgHom.id k U.A) hx
  have hγ : hP.act x γ = AlgHom.id k U.A := U.isTorsor.act_translation x _ hx
  let L : U.A →ₐ[k] TensorProduct k U.A H := Algebra.TensorProduct.includeLeft
  have hρx : hP.algHom.comp x = L.comp x := AlgHom.ext fun a ↦
    mem_invariants.mp (U.isTorsor.isInvariantOver _)
  have hcov : toConv (hP.algHom.comp γ.ofConv) =
      toConv (L.comp γ.ofConv) * toConv Algebra.TensorProduct.includeRight := by
    refine (U.isTorsor.existsUnique_act_eq (L.comp x) hP.algHom fun b ↦ ?_).unique ?_ ?_
    · show L (x (algebraMap B U.A b)) = _
      rw [hx]
      exact (mem_invariants.mp (U.isTorsor.isInvariantOver b)).symm
    · rw [← hρx, ← hP.comp_act, hγ, AlgHom.comp_id]
    · rw [← hP.act_act, ← hP.comp_act, hγ, AlgHom.comp_id]
      exact hP.algHom_eq_act.symm
  refine ⟨⟨γ.ofConv, (hP.isEquivariant_self_iff _).2 (Units.ext hcov), fun c ↦ ?_⟩, hγ⟩
  exact (γ.ofConv.commutes c).trans (IsScalarTower.algebraMap_apply k B U.A c)

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor
