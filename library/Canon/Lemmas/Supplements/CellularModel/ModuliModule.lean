/-
Chains on moduli spaces of surfaces as modules over those of open surfaces.
-/
import Canon.ChainFactorization.DGModule
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Laws
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenSurfaces
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Comparison

/-!
# The modules of surfaces with outgoing circles

The chains on the moduli spaces of surfaces with incoming open and any outgoing boundaries are a
contravariant functor on the category of chains of open surfaces, which are glued to the incoming
boundaries.  Circles may only be outgoing here, as in Costello's bimodule of open-closed surfaces.

## Main definitions

* `Supplements.CellularModel.moduliModule`: the functor.
-/

open CategoryTheory ChainFactorization FurtherNotions StatementNotions.OpenModuli
open StatementNotions.OpenModuli.OrientedCategory (ChainCategory)

universe u

noncomputable section

namespace Supplements.CellularModel

variable (K : Type u) [Field K] (d : ℤ) {L : Type u}

/-- Gluing of chains of open surfaces to the incoming boundaries of surfaces with circles. -/
def precompose (α α' : OpenBoundary L) (β : OpenClosedBoundary L) :
    ((surfaceCategory L).hom α α').Chains K d →ₗ[K]
      SurfaceChains (OpenClosedModuli.det K d α'.1 β) →ₗ[K]
        SurfaceChains (OpenClosedModuli.det K d α.1 β) :=
  (OpenClosedModuli.comp K d α.1 α'.1 β).flip ∘ₗ (SurfaceChains.equiv K d α α').symm.toLinearMap

/-- The chains on the moduli spaces of surfaces with the outgoing boundaries `β`, as a module over
the chains of open surfaces. -/
def moduliModule [CharZero K] (β : OpenClosedBoundary L) :
    ContravariantFunctor.{u, u, u, u} K (ChainCategory (surfaceCategory L) K d) where
  obj α := (moduliComplex K α.boundary.1 β).obj (OpenClosedModuli.det K d α.boundary.1 β)
  deg α := (moduliComplex K α.boundary.1 β).deg (OpenClosedModuli.det K d α.boundary.1 β)
  decomposition α :=
    (moduliComplex K α.boundary.1 β).decomposition (OpenClosedModuli.det K d α.boundary.1 β)
  d α := (moduliComplex K α.boundary.1 β).d (OpenClosedModuli.det K d α.boundary.1 β)
  d_mem := (moduliComplex K _ β).d_mem
  d_d := (moduliComplex K _ β).d_d
  act {α α'} := precompose K d α.boundary α'.boundary β
  act_mem {α α' p q φ _} hφ hx := by
    rw [add_comm]
    refine OpenClosedModuli.comp_mem hx (SurfaceChains.mem_ofDegree_iff.2 ?_)
    exact (congrArg (· ∈ OrientedSimplicialSet.ofDegree K d _ p)
      ((SurfaceChains.equiv K d α.boundary α'.boundary).apply_symm_apply φ)).mpr hφ
  d_act φ x hx := (OpenClosedModuli.boundary_comp hx _).trans (congrArg
    (_ + _ • OpenClosedModuli.comp K d _ _ β x ·) (SurfaceChains.equiv_symm_boundary φ).symm)
  act_id {α} x := (congrArg (OpenClosedModuli.comp K d α.boundary.1 α.boundary.1 β x)
    ((SurfaceChains.equiv_symm_stripChain K d α.boundary α.boundary (.refl _)).trans
      (OpenClosedModuli.thin_open K d _).symm)).trans (OpenClosedModuli.comp_thin_refl x)
  act_comp φ ψ x := (congrArg (OpenClosedModuli.comp K d _ _ β x)
    ((SurfaceChains.equiv_symm_cross_comp ψ φ).trans
      (LinearMap.congr_fun₂ (OpenClosedModuli.comp_open K d _ _ _) _ _).symm)).trans
        (OpenClosedModuli.comp_assoc _ _ _).symm

end Supplements.CellularModel
