import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ZeroLocus
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.SectionNilpotence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartHomology
import Canon.Lemmas.SatakeTheory.Unique.Cobar.Proofs.AbsoluteLimits

/-!
# Nilpotent endomorphisms of coherent sheaves

On a zero locus coherent sheaves are compact among the ind-coherent ones, which are sections over
the affines smooth over it.  So an endomorphism of some degree of a coherent sheaf is nilpotent if
its values at these affines are.

## Main results

* `SatakeTheory.MainEquivalence.exists_shiftedPow_eq_zero_of_smoothPoints`: the statement.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat SSet DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A bijective linear map is bijective on symmetric algebras. -/
private theorem bijective_symmetricAlgebra_lift {R M M' : Type*} [CommRing R] [AddCommMonoid M]
    [AddCommMonoid M'] [Module R M] [Module R M'] {f : M →ₗ[R] M'} (hf : Function.Bijective f) :
    Function.Bijective (SymmetricAlgebra.lift (SymmetricAlgebra.ι R M' ∘ₗ f)) := by
  obtain ⟨e, rfl⟩ : ∃ e : M ≃ₗ[R] M', e.toLinearMap = f :=
    ⟨LinearEquiv.ofBijective f hf, LinearMap.ext fun _ => rfl⟩
  have h₁ : (SymmetricAlgebra.lift (SymmetricAlgebra.ι R M ∘ₗ e.symm.toLinearMap)).comp
      (SymmetricAlgebra.lift (SymmetricAlgebra.ι R M' ∘ₗ e.toLinearMap)) = AlgHom.id R _ := by
    ext x
    simp
  have h₂ : (SymmetricAlgebra.lift (SymmetricAlgebra.ι R M' ∘ₗ e.toLinearMap)).comp
      (SymmetricAlgebra.lift (SymmetricAlgebra.ι R M ∘ₗ e.symm.toLinearMap)) = AlgHom.id R _ := by
    ext x
    simp
  exact Function.bijective_iff_has_inverse.2
    ⟨SymmetricAlgebra.lift (SymmetricAlgebra.ι R M ∘ₗ e.symm.toLinearMap),
      fun x => DFunLike.congr_fun h₁ x, fun x => DFunLike.congr_fun h₂ x⟩

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- A map of supported coherent sheaves whose value at an affine is zero has zero value there among
the ind-coherent sheaves. -/
theorem map_eq_zero_of_underlyingEvaluation {N : SupportCondition Y} {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    {h : i ≫ q = supportedModulesProj Y N} {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hi : IsIndCompletion.{u} (fibreMap i h y))
    (hF : IsStableCategory (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}))
    (hZ : IsStableCategory (InfinityCat.fibre q y : SSet.{u + 1}))
    (hC : IsStableCategory (supportedCoherent Y N : SSet.{u + 1}))
    (hS : IsStableCategory
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}))
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i))
    {ev : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) ⟶
      (InfinityCat.fibre q y : SSet.{u + 1})}
    (hev : ev ≫ (InfinityCat.fibre q y).ι =
      coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y)
    {a b : StableHomotopy hC} {f : a ⟶ b}
    (hf : (StableHomotopy.map (isStableCategory_qcoh Y) isStableCategory_underlying_modProj
      (underlyingEvaluation Y y.1)).map ((StableHomotopy.map hC (isStableCategory_qcoh Y)
        (supportedCoherent Y N).ι).map f) = 0) :
    (StableHomotopy.map hS hZ ev).map ((StableHomotopy.map hC hS Θ).map f) = 0 := by
  have hU := isStableCategory_underlying_modProj (v := (dgPoints.algebra Y).app _ y.1)
  have := hU.quasicategory
  have := hF.quasicategory
  have := hZ.quasicategory
  obtain ⟨j, hj, hjι⟩ := exists_isFullInclusion_supportedModulesFibre N y
  have hr : supportedRestrictionAt N y ≫ j =
      (supportedCoherent Y N).ι ≫ underlyingEvaluation Y y.1 := by
    rw [← cancel_mono (underlying _).ι, ← cancel_mono (DerivedGeometry.Mod _).ι]
    simp only [Category.assoc]
    rw [hjι]
    exact (supportedRestrictionAt_module N y).trans (Category.assoc _ _ _)
  have hfac : Θ ≫ ev = supportedRestrictionAt N y ≫ fibreMap i h y := by
    rw [← cancel_mono (InfinityCat.fibre q y).ι, Category.assoc, Category.assoc, hev,
      InfinityCat.fibreMap, Subcomplex.lift_ι]
    exact coCartesianSectionsEval_of_restriction_eq N y hΘ
  have hjf := isFullyFaithful_of_isFullInclusion hj
  have : (StableHomotopy.map hF hU j).Faithful :=
    faithful_mapHomotopyCategory_of_isFullyFaithful hjf.toQuasicategory
  have : (StableHomotopy.map hF hU j).Full :=
    full_mapHomotopyCategory_of_isFullyFaithful hjf.toQuasicategory
  have : (StableHomotopy.map hF hZ (fibreMap i h y)).Full :=
    full_mapHomotopyCategory_of_isFullyFaithful hi.choose_spec.choose_spec.2.1
  have e₁ : StableHomotopy.map hC (isStableCategory_qcoh Y) (supportedCoherent Y N).ι ⋙
      StableHomotopy.map (isStableCategory_qcoh Y) hU (underlyingEvaluation Y y.1) =
        StableHomotopy.map hC hF (supportedRestrictionAt N y) ⋙ StableHomotopy.map hF hU j := by
    rw [← StableHomotopy.map_comp, ← StableHomotopy.map_comp, hr]
  have e₂ : StableHomotopy.map hC hS Θ ⋙ StableHomotopy.map hS hZ ev =
      StableHomotopy.map hC hF (supportedRestrictionAt N y) ⋙
        StableHomotopy.map hF hZ (fibreMap i h y) := by
    rw [← StableHomotopy.map_comp, ← StableHomotopy.map_comp, hfac]
  have h₁ : (StableHomotopy.map hC hF (supportedRestrictionAt N y)).map f = 0 :=
    (StableHomotopy.map hF hU j).map_injective
      ((e₁ ▸ hf : (StableHomotopy.map hC hF (supportedRestrictionAt N y) ⋙
        StableHomotopy.map hF hU j).map f = 0).trans
          ((StableHomotopy.map hF hU j).map_zero _ _).symm)
  have h₂ : (StableHomotopy.map hC hF (supportedRestrictionAt N y) ⋙
      StableHomotopy.map hF hZ (fibreMap i h y)).map f = 0 := by
    rw [Functor.comp_map, h₁, Functor.map_zero]
  rw [← e₂] at h₂
  exact h₂

/-- Endomorphisms of a supported coherent sheaf whose values at all affines are nilpotent are
nilpotent, if the sections of a fibrewise Ind-completion are an Ind-completion. -/
theorem exists_shiftedPow_eq_zero_of_isIndCompletion {N : SupportCondition Y} {Z : SSet.{u + 1}}
    [Quasicategory (smoothPoints Y : SSet.{u + 1})]
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    (hst : ∀ y, IsStableCategory
      (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}))
    (hex : ∀ {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : Edge s t), ∃ G,
      IsAssociatedFunctor (supportedModulesProj Y N) f G ∧ SSet.IsRightExact G)
    (hC : IsStableCategory (supportedCoherent Y N : SSet.{u + 1}))
    (hι : SSet.IsRightExact (supportedCoherent Y N).ι)
    (hS : IsStableCategory
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}))
    (hSc : SSet.IsCocomplete.{u}
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}))
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i))
    (hind : IsIndCompletion.{u} Θ) (x : StableHomotopy hC) {m : ℤ}
    (φ : ShiftedHom ((StableHomotopy.map hC (isStableCategory_qcoh Y) (supportedCoherent Y N).ι).obj
      x) ((StableHomotopy.map hC (isStableCategory_qcoh Y) (supportedCoherent Y N).ι).obj x) m)
    (h : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, ∃ n,
      (StableHomotopy.map (isStableCategory_qcoh Y) isStableCategory_underlying_modProj
        (underlyingEvaluation Y y.1)).map (shiftedPow φ n) = 0) :
    ∃ n, shiftedPow φ n = 0 := by
  have hQ := isStableCategory_qcoh Y
  have := hQ.quasicategory
  have := hC.quasicategory
  have := hS.quasicategory
  have hsmall := exists_small_equivalence_supportedModules Y N
  have hZ := fun y => (hi.isStableCategory_isPresentable_fibre hst hsmall y).1
  have hΘr : SSet.IsRightExact Θ := hind.isRightExact fun L _ =>
    hasColimitsOfShape_of_isCocomplete hSc fun _ => Countable.toSmall _
  let ev (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) ⟶
        (InfinityCat.fibre q y : SSet.{u + 1}) :=
    Subcomplex.lift (coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y)
      (InfinityCat.range_le_fibre _ _ _ ((coCartesianSectionsEval_comp q _ y).trans
        (lift_fst _ _)))
  obtain ⟨h', hfib⟩ := hi.2.2.2.1
  obtain ⟨_, _, -, hff, hc, -⟩ := hind
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hC hQ hι
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hC hS hΘr
  have hιf : InfinityCat.IsFullyFaithful (supportedCoherent Y N).ι :=
    isFullyFaithful_of_isFullInclusion (SSet.isFullInclusion_infinityCat_fullSubcomplex _)
  have : (StableHomotopy.map hC hQ (supportedCoherent Y N).ι).Full :=
    full_mapHomotopyCategory_of_isFullyFaithful hιf.toQuasicategory
  have : (StableHomotopy.map hC hS Θ).Faithful :=
    faithful_mapHomotopyCategory_of_isFullyFaithful hff
  have hx : Triangulated.CompactThick.factorsFiniteSums.{u} (StableHomotopy hS)
      ((StableHomotopy.map hC hS Θ).obj x) :=
    (CoarseFunctor.Vanishing.factorsFiniteSums_iff_isCardinalCompact hSc _).2 (hc _)
  refine exists_shiftedPow_eq_zero_of_faithful
    (StableHomotopy.map hC hQ (supportedCoherent Y N).ι) (StableHomotopy.map hC hS Θ)
    (fun y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ =>
      StableHomotopy.map hQ isStableCategory_underlying_modProj (underlyingEvaluation Y y.1))
    (fun y => StableHomotopy.map hS (hZ y) (ev y))
    (fun y a b f hf => map_eq_zero_of_underlyingEvaluation (hfib y) (hst y) (hZ y) hC hS hΘ
      (Subcomplex.lift_ι _ _) hf) (fun ψ hψ => ?_) φ h
  exact exists_shiftedPow_eq_zero_of_sections hi hst hsmall hex hS hZ ev
    (fun _ => Subcomplex.lift_ι _ _) hx ψ hψ

/-- **Endomorphisms of coherent sheaves** on a zero locus are nilpotent if their values at all
affines smooth over it are. -/
theorem exists_shiftedPow_eq_zero_of_smoothPoints (hY : IsZeroLocusStack Y)
    {N : SupportCondition Y} (hN : IsConicalSupportCondition Y N)
    {M : StableHomotopy (isStableCategory_qcoh Y)}
    (hM : ∃ x ∈ (supportedCoherent Y N).obj (op ⦋0⦌), hoObj x = M) {m : ℤ}
    (φ : ShiftedHom M M m)
    (h : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, ∃ n,
      (StableHomotopy.map (isStableCategory_qcoh Y) isStableCategory_underlying_modProj
        (underlyingEvaluation Y y.1)).map (shiftedPow φ n) = 0) :
    ∃ n, shiftedPow φ n = 0 := by
  obtain ⟨x, hx, rfl⟩ := hM
  have hqs := hY.isQuasiSmoothStack
  have hco := noetherian_isCoherent_smoothPoints hqs
  have hrel := fun (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1) hφ =>
    tangentClassMap_bijective_of_smoothPoints Y (finiteType_zeroHomology_smoothPoints hqs.2.1)
      hqs.isQuasiSmoothAlgebra f φ hφ
  have hnoeth := fun y => (hco y).1
  have hfin := fun y m => (hco y).2.2 m
  obtain ⟨Z, q, i, hi⟩ := exists_isFibrewiseIndCompletion_supportedModules Y N hN hnoeth hfin hrel
  obtain ⟨Θ, hΘ, hind⟩ := hY.exists_isIndCompletion N hN Z q i hi
  have := quasicategory_dgAlgebra k
  have := quasicategory_smoothPoints Y
  obtain ⟨hC, hι, -⟩ := isStableCategory_isExact_supportedCoherent (N := N)
    (isStableCategory_qcoh Y) (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange Y).2.2 hnoeth
  have hS := isStableCategory_indSections hi hN hnoeth hfin hrel
  have := hS.quasicategory
  exact exists_shiftedPow_eq_zero_of_isIndCompletion hi
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre (N := N) (y := y))
    (fun f =>
      let ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
      ⟨G, hG, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hG⟩) hC hι hS
    (isCocomplete_of_hasColimitsOfShape fun L hL =>
      hasColimitsOfShape_indSections hi hN hnoeth hfin hrel hL) hΘ hind (hoObj ⟨x, hx⟩) φ h

end SatakeTheory.MainEquivalence

end
