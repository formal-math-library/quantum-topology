import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.SpectralMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RegularCohomology

/-!
# The hypercohomology of a shifted Weil complex

A shift of a Weil complex shifts the degrees of its hypercohomology and does not change the weights.

## Main results

* `WebsterWilliamson.nonempty_shift_weightCohomology_iso`: the parts of a given weight.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack StatementNotions.WebsterWilliamson.Edge

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

/-- Two shifts of a Weil complex are one shift of its image in the derived category. -/
def shiftHypercohomologyIso (j d : ℤ) :
    shiftFunctor (WeilComplex S F ℓ) d ⋙ DerivedCategory.Plus.ι ⋙ shiftFunctor _ j ≅
      DerivedCategory.Plus.ι ⋙ shiftFunctor _ (j + d) :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.ι.commShiftIso d) (shiftFunctor _ j) ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι
      (shiftFunctorAdd' _ d j (j + d) (add_comm _ _)).symm

variable {S F ℓ}

/-- The hypercohomology of a shifted Weil complex. -/
def shiftHypercohomologyEquiv (j d : ℤ) (E : WeilComplex S F ℓ) :
    RegularCohomology K (E⟦d⟧) j ≃ₗ[K] RegularCohomology K E (j + d) :=
  LinearEquiv.baseChange _ _ _ _
    (Linear.homCongr ℤ_[ℓ] (Iso.refl _) ((shiftHypercohomologyIso S F ℓ j d).app E))

theorem shiftHypercohomologyEquiv_frobenius (j d : ℤ) (E : WeilComplex S F ℓ)
    (x : RegularCohomology K (E⟦d⟧) j) :
    shiftHypercohomologyEquiv K j d E (cohomologyFrobenius K _ _ x) =
      cohomologyFrobenius K _ _ (shiftHypercohomologyEquiv K j d E x) := by
  have h : (shiftHypercohomologyEquiv K j d E).toLinearMap ∘ₗ cohomologyFrobenius K _ _ =
      cohomologyFrobenius K _ _ ∘ₗ (shiftHypercohomologyEquiv K j d E).toLinearMap := by
    ext
    simp [shiftHypercohomologyEquiv, cohomologyFrobenius, Linear.homCongr_apply]
  exact congr($h x)

theorem shiftHypercohomologyEquiv_map (j d : ℤ) {E E' : WeilComplex S F ℓ} (f : E ⟶ E')
    (x : RegularCohomology K (E⟦d⟧) j) :
    shiftHypercohomologyEquiv K j d E' (regularMap K ((shiftFunctor _ d).map f) j x) =
      regularMap K f (j + d) (shiftHypercohomologyEquiv K j d E x) := by
  have h : (shiftHypercohomologyEquiv K j d E').toLinearMap ∘ₗ
      regularMap K ((shiftFunctor _ d).map f) j = regularMap K f _ ∘ₗ
        (shiftHypercohomologyEquiv K j d E).toLinearMap := by
    ext y
    simpa [shiftHypercohomologyEquiv, regularMap, Linear.homCongr_apply] using!
      congr((1 : K) ⊗ₜ[ℤ_[ℓ]] (y ≫ $((shiftHypercohomologyIso S F ℓ j d).hom.naturality f)))
  exact congr($h x)

variable [CharZero K]

theorem map_weightSubmodule_shift (j v d : ℤ) (E : WeilComplex S F ℓ) :
    (regularPart K (E⟦d⟧) j v).map (shiftHypercohomologyEquiv K j d E).toLinearMap =
      regularPart K E (j + d) v := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (map_mem_spectralPart _
    (shiftHypercohomologyEquiv_frobenius K j d E))) fun x hx ↦
      ⟨(shiftHypercohomologyEquiv K j d E).symm x, map_mem_spectralPart _
        (f := (shiftHypercohomologyEquiv K j d E).symm.toLinearMap) (fun y ↦ ?_) x hx,
        LinearEquiv.apply_symm_apply _ _⟩
  refine (LinearEquiv.symm_apply_eq _).2 ((congrArg _ ?_).trans
    (shiftHypercohomologyEquiv_frobenius K j d E _).symm)
  exact (LinearEquiv.apply_symm_apply _ _).symm

variable (S F ℓ)

/-- The weights of the hypercohomology of a shifted Weil complex. -/
theorem nonempty_shift_weightCohomology_iso (j v d : ℤ) :
    Nonempty (shiftFunctor (WeilComplex S F ℓ) d ⋙ regularWeightCohomology S F ℓ K j v ≅
      regularWeightCohomology S F ℓ K (j + d) v) := by
  refine ⟨NatIso.ofComponents
    (fun E ↦ (LinearEquiv.ofSubmodules _ _ _ (map_weightSubmodule_shift K j v d E)).toModuleIso)
    fun {E E'} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun (x : regularPart K (E⟦d⟧) j v) ↦ ?_⟩
  exact Subtype.ext (shiftHypercohomologyEquiv_map K j d f x.1)

end WebsterWilliamson
