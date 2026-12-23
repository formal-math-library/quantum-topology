/-
Capping circles respects the composition with open surfaces.
-/
import Canon.Lemmas.Supplements.CellularModel.ModuliModule
import Canon.Lemmas.FurtherNotions.CircleCapping.CapDegree
import Canon.Lemmas.FurtherNotions.CircleCapping.CappingExists
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.CapHomology
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OpenChains

/-!
# Capping the outgoing circles of surfaces as a map of modules

An annulus with an open boundary is glued to each outgoing circle of a surface.  This respects the
composition with open surfaces at the incoming boundaries.

## Main results

* `Supplements.CellularModel.exists_hom_capSummand`: the quasi-isomorphism of modules.
-/

open CategoryTheory ChainFactorization DerivedExtension FurtherNotions FurtherNotions.CircleCapping
  StatementNotions.OpenModuli
open OpenClosedModuli (OrientedFamily classEquiv openMap)

universe u

namespace Supplements.CellularModel

variable {K : Type u} [Field K] {d : ℤ} {L : Type u}

/-- Composition of classes of open surfaces. -/
theorem mapChains_openMap_cross {α β γ : OpenBoundary L}
    (y : ((OpenClosedModuli.surfaceCategory L).hom β.1 γ.1).Chains K d)
    (x : ((OpenClosedModuli.surfaceCategory L).hom α.1 β.1).Chains K d) :
    (openMap α γ).mapChains K d
        (((OpenClosedModuli.surfaceCategory L).comp α.1 β.1 γ.1).cross K d y x) =
      ((surfaceCategory L).comp α β γ).cross K d ((openMap β γ).mapChains K d y)
        ((openMap α β).mapChains K d x) := by
  obtain ⟨y, rfl⟩ := (classEquiv K d β.1 γ.1).surjective y
  obtain ⟨x, rfl⟩ := (classEquiv K d α.1 β.1).surjective x
  refine Eq.trans (congrArg _ ((OpenClosedModuli.classEquiv_comp y x).symm.trans
    (congrArg _ (LinearMap.congr_fun₂ (OpenClosedModuli.comp_open K d α β γ) y x)))) ?_
  exact (OpenClosedModuli.equiv_open K d _).symm.trans ((SurfaceChains.equiv_comp y x).trans
    (congrArg₂ (fun y x => ((surfaceCategory L).comp α β γ).cross K d y x)
      (OpenClosedModuli.equiv_open K d y) (OpenClosedModuli.equiv_open K d x)))

variable {β : OpenClosedBoundary L} {β' : OpenBoundary L}

/-- Capping the outgoing circles respects the composition with open surfaces. -/
theorem capChains_precompose {α α' : OpenBoundary L} (a : OrientedFamily β β'.1 0)
    (φ : ((surfaceCategory L).hom α α').Chains K d)
    (x : SurfaceChains (OpenClosedModuli.det K d α'.1 β)) :
    (openMap α β').mapChains K d
        (((OpenClosedModuli.surfaceCategory L).comp α.1 β β'.1).cross K d
          (OrientedSimplicialSet.chain K d
            (X := (OpenClosedModuli.surfaceCategory L).hom β β'.1) a.cls)
          (classEquiv K d α.1 β (precompose K d α α' β φ x))) =
      ((surfaceCategory L).comp α α' β').cross K d
        ((openMap α' β').mapChains K d
          (((OpenClosedModuli.surfaceCategory L).comp α'.1 β β'.1).cross K d
            (OrientedSimplicialSet.chain K d
              (X := (OpenClosedModuli.surfaceCategory L).hom β β'.1) a.cls)
            (classEquiv K d α'.1 β x))) φ := by
  have h := OpenClosedModuli.equiv_open K d ((SurfaceChains.equiv K d α α').symm φ)
  rw [LinearEquiv.apply_symm_apply] at h
  refine Eq.trans (congrArg (fun y => (openMap α β').mapChains K d
    (((OpenClosedModuli.surfaceCategory L).comp α.1 β β'.1).cross K d
      (OrientedSimplicialSet.chain K d
        (X := (OpenClosedModuli.surfaceCategory L).hom β β'.1) a.cls) y))
    (OpenClosedModuli.classEquiv_comp _ _)) ?_
  refine Eq.trans (congrArg ((openMap α β').mapChains K d)
    (OpenClosedModuli.OrientedCategory.comp_cross_assoc _ _ _ _).symm) ?_
  refine (mapChains_openMap_cross _ _).trans ?_
  exact congrArg _ h.symm

variable (K d) in
/-- **Capping the outgoing circles** of surfaces is a quasi-isomorphism of modules over the chains
of open surfaces. -/
theorem exists_hom_capSummand [CharZero K]
    (e : Fin β.numClosed ⊕ Fin β.numOpen ≃ Fin β'.1.numOpen)
    (hc : ∀ k, β'.1.src (e (.inl k)) = β'.1.tgt (e (.inl k)))
    (hs : ∀ k, β'.1.src (e (.inr k)) = β.src k) (ht : ∀ k, β'.1.tgt (e (.inr k)) = β.tgt k) :
    ∃ g : ContravariantFunctor.Hom (moduliModule K d β)
        (shiftFunctor (capSummand e K d).functor (β.numClosed * d)),
      ∀ α, IsHomologyIso ((moduliModule K d β).d α)
        ((shiftFunctor (capSummand e K d).functor (β.numClosed * d)).d α) (g.app α) := by
  obtain ⟨A, f, hA⟩ := exists_isCapping e hc hs ht
  obtain ⟨o⟩ := OpenClosedModuli.nonempty_orientation A
  let a : OrientedFamily β β'.1 0 := ⟨A, o⟩
  have hk : d * a.1.degree = -(β.numClosed * d) := by
    rw [IsCapping.degree_eq hA]
    ring
  choose r hr hr' using fun α : OpenBoundary L => IsCapping.exists_isHomologyIso (a := a) (K := K)
    (γ := α) (d := d) (k := β.numClosed * d) hA ⟨-(β.numClosed * d), by rw [hk]; ring⟩
  have hE (α : OpenBoundary L) : IsHomologyIso
      ((moduliComplex K α.1 β).d (OpenClosedModuli.det K d α.1 β))
      (OrientedSimplicialSet.boundary K d _) (classEquiv K d α.1 β).toLinearMap :=
    .of_bijective (LinearMap.ext OpenClosedModuli.classEquiv_boundary)
      (classEquiv K d α.1 β).bijective
  refine ⟨⟨fun α => r α.boundary ∘ₗ (classEquiv K d α.boundary.1 β).toLinearMap,
    fun {α n x} hx => ?_, fun {α} => LinearMap.congr_fun ((hE α.boundary).comp (hr' α.boundary)).1,
    fun φ x => Subtype.ext ((hr _ _).trans ((capChains_precompose a φ x).trans ?_))⟩,
    fun α => (hE α.boundary).comp (hr' α.boundary)⟩
  · have h := ((OpenClosedModuli.surfaceCategory L).comp α.boundary.1 β β'.1).cross_mem
      (OrientedSimplicialSet.chain_mem (K := K) (d := d) a.cls)
      (OpenClosedModuli.mem_ofDegree_iff.1 hx)
    rw [OpenClosedModuli.OrientedFamily.degree_cls, hk, Nat.cast_zero, zero_add,
      neg_add_eq_sub] at h
    show (r α.boundary (classEquiv K d α.boundary.1 β x)).1 ∈
      ((surfaceCategory L).hom α.boundary β').ofDegree K d (n - β.numClosed * d)
    rw [hr]
    exact OrientedSimplicialSet.Hom.mapChains_mem _ h
  · exact congrArg (fun y => ((surfaceCategory L).comp _ _ β').cross K d y φ) (hr _ _).symm

end Supplements.CellularModel
