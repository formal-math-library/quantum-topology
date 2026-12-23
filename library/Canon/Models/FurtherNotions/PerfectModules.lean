import Canon.DerivedGeometry.SimplicialPerfectStack
import Canon.Lemmas.Algebra.Homology.DerivedCategory.CompactDimension
import Canon.Lemmas.Algebra.Homology.DerivedCategory.CompactHomology
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SmallHom
import Canon.Lemmas.RingTheory.ExactZeroDivisors
import Canon.Models.FurtherTheory.SimplicialModules.PerfectModules
import Canon.Models.FurtherTheorems.PerfectStacks.CompactModules
import Canon.Models.FurtherNotions.PerfectStack

/-!
# Perfect modules over ordinary algebras

The modules over an ordinary algebra `R`, as a constant simplicial one, are the complexes of
`R`-modules, localised at the quasi-isomorphisms.  The perfect ones are the complexes that are
compact in the derived category.

## Main definitions and results

* `Supplements.PerfectModules.ofComplex R`: the complexes of `R`-modules as modules over the
  constant simplicial algebra, with `isLocalizationAt_ofComplex`.
* `isPerfectModule_ofComplex_iff`: a complex is perfect exactly when it is compact in the derived
  category.
* `isPerfectModule_iff_finite_homology`: over a field the perfect complexes are those with finite
  total homology.
* `isPerfectModule_single_iff`: over a noetherian algebra a finitely generated module is perfect
  exactly when it has finite projective dimension.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.FurtherTheory DerivedGeometry.SimplicialModuleTuple
  FurtherTheorems.PerfectStacks FurtherNotions Triangulated.CompactThick
open scoped Cardinal

noncomputable section

namespace Supplements.PerfectModules

variable {k : Type u} [CommRing k]

/-- An ordinary algebra as a vertex of the nerve of simplicial algebras. -/
abbrev constVertex (R : CommAlgCat.{u} k) :
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌ :=
  nerveEquiv.symm ((constAlgebras k).obj R)

/-- The infinity-category of modules over an ordinary algebra. -/
abbrev modules (R : CommAlgCat.{u} k) : SSet.{u + 1} :=
  underlying (familyFibreProj (simplicialModuleFamilyProj k) (constVertex R))

/-- The fibre of the family over an algebra and one position is its infinity-category of modules. -/
def memberIso (R : CommAlgCat.{u} k) :
    (fibre (simplicialModuleFamilyProj k) (fibreVertex ((constAlgebras k).obj R)) : SSet.{u + 1}) ≅
      modules R :=
  eqToIso (congrArg (fun s => (fibre (simplicialModuleFamilyProj k) s : SSet.{u + 1}))
      (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl) : _ =
        (lift (SSet.const (constVertex R)) (𝟙 NFin.{u + 1})).app (op ⦋0⦌) (NFin.pt.{u + 1} 1))) ≪≫
    (fibreIsoOfIsPullback (isPullback_familyFibre (simplicialModuleFamilyProj k) (constVertex R))
      (NFin.pt.{u + 1} 1)).symm

/-- The complexes of modules over an ordinary algebra, as modules over the constant simplicial
algebra. -/
def ofComplex (R : CommAlgCat.{u} k) :
    nerve (CochainComplex (ModuleCat.{u} R) ℤ) ⟶ modules R :=
  moduleUnit R ≫ (memberIso R).hom

/-- The modules over an ordinary algebra are the complexes localised at the quasi-isomorphisms. -/
theorem isLocalizationAt_ofComplex (R : CommAlgCat.{u} k) :
    IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} R)
      (ComplexShape.up ℤ))) (ofComplex R) := by
  have := quasicategory_fibreVertex ((constAlgebras k).obj R)
  have : Quasicategory (modules R) := quasicategory_of_iso (memberIso R)
  exact isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_moduleUnit R)
    (isEquivalence_of_isIso (memberIso R).hom)

/-- A complex as a module over a constant simplicial algebra. -/
abbrev mk {R : CommAlgCat.{u} k} (K : CochainComplex (ModuleCat.{u} R) ℤ) : (modules R) _⦋0⦌ :=
  (ofComplex R).app _ (nerveEquiv.symm K)

/-- **A complex of modules is perfect exactly when it is compact in the derived category.** -/
theorem isPerfectModule_mk_iff {R : CommAlgCat.{u} k} [HasDerivedCategory.{u} (ModuleCat.{u} R)]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) : IsPerfectModule (constVertex R) (mk K) ↔
      factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R)) (DerivedCategory.Q.obj K) := by
  refine (FurtherNotions.isDualisable_iff_isPerfectModule _ _).symm.trans ?_
  refine ((_root_.FurtherTheory.SimplicialModules.compactlyGenerated_algebraModules
    ((constAlgebras k).obj R)).2 _).symm.trans ?_
  have := quasicategory_fibreVertex ((constAlgebras k).obj R)
  refine ((isEquivalence_of_isIso (memberIso R).hom).isCardinalCompact_iff _ _).trans
    (isCardinalCompact_iff_of_moduleHo (eqToIso ?_))
  exact congrArg (fun H => H.obj K) (nerveToHo_comp_moduleUnit R)

section

variable {R : Type u} [CommRing R] [Algebra k R] [IsNoetherianRing R]

/-- **Over a regular noetherian algebra the perfect complexes are those with finite homology**, in
finitely many degrees. -/
theorem isPerfectModule_iff_finite_homology {d : ℕ}
    (hR : ∀ (M : ModuleCat.{u} R) [Module.Finite R M], HasProjectiveDimensionLT M d)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsPerfectModule (constVertex (CommAlgCat.of k R)) (mk K) ↔
      (∀ n, Module.Finite R (K.homology n)) ∧
        ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → K.ExactAt n := by
  let _ : HasDerivedCategory.{u} (ModuleCat.{u} R) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  refine (isPerfectModule_mk_iff (R := CommAlgCat.of k R) K).trans
    ((DerivedCategory.factorsFiniteSums_iff_noetherianHomology hR).trans (and_congr ?_ ?_))
  · refine forall_congr' fun n => ?_
    let e := ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app K).toLinearEquiv
    have h : IsNoetherian R (K.homology n) ↔ Module.Finite R (K.homology n) :=
      ⟨fun _ => inferInstance, fun _ => inferInstance⟩
    exact (LinearEquiv.isNoetherian_iff e).trans h
  · have h (n : ℤ) : Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
        (DerivedCategory.Q.obj K)) ↔ K.ExactAt n :=
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app K).isZero_iff.trans
        (K.exactAt_iff_isZero_homology n).symm
    simp only [h]
    refine ⟨fun ⟨N, hN⟩ => ⟨N.toNat, fun n hn => hN n ?_⟩, fun ⟨N, hN⟩ => ⟨N, fun n hn => hN n ?_⟩⟩
    · grind
    · grind

/-- **A finitely generated module over a noetherian algebra is perfect exactly when its projective
dimension is finite.** -/
theorem isPerfectModule_single_iff (M : ModuleCat.{u} R) [Module.Finite R M] :
    IsPerfectModule (constVertex (CommAlgCat.of k R))
        (mk ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj M)) ↔
      ∃ n, HasProjectiveDimensionLT M n := by
  let _ : HasDerivedCategory.{u} (ModuleCat.{u} R) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  refine (isPerfectModule_mk_iff (R := CommAlgCat.of k R) _).trans ?_
  let e := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app M
  let P := factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
  have : P.IsStableUnderRetracts := ⟨fun r hY J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (r.r ≫ f)
    exact ⟨s, by simpa using congrArg (r.i ≫ ·) hs⟩⟩
  refine ⟨fun h => DerivedCategory.exists_hasProjectiveDimensionLT (P.prop_of_iso e.symm h),
    fun ⟨n, hn⟩ => P.prop_of_iso e ?_⟩
  exact DerivedCategory.prop_single_of_hasProjectiveDimensionLT P
    DerivedCategory.factorsFiniteSums_free n M (hasProjectiveDimensionLT_of_ge M n _ n.le_succ)

end

/-- Over a field the perfect complexes are those with finite homology, in finitely many degrees. -/
theorem isPerfectModule_iff_finite_homology_of_field {F : Type u} [Field F] [Algebra k F]
    (K : CochainComplex (ModuleCat.{u} F) ℤ) :
    IsPerfectModule (constVertex (CommAlgCat.of k F)) (mk K) ↔
      (∀ n, Module.Finite F (K.homology n)) ∧
        ∃ N : ℕ, ∀ n : ℤ, N < n.natAbs → K.ExactAt n :=
  isPerfectModule_iff_finite_homology (d := 1) (fun M _ => by
    have := (IsProjective.iff_projective (R := F) M).1 inferInstance
    exact projective_iff_hasProjectiveDimensionLT_one.1 this) K

/-- **A finitely generated module need not be perfect**: the integers modulo two are no perfect
module over the integers modulo four. -/
theorem not_isPerfectModule_zmod_two :
    ¬ IsPerfectModule (constVertex (CommAlgCat.of (ZMod 4) (ZMod 4)))
      (mk ((HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})))) := fun h => by
  obtain ⟨n, hn⟩ := (isPerfectModule_single_iff _).1 h
  have h₂ : ∀ a : ZMod 4, a * 2 = 0 ↔ ∃ b, a = 2 * b := by decide
  have h₄ : ¬ ∃ b : ZMod 4, 2 = 2 * 2 * b := by decide
  exact ExactZeroDivisors.not_hasProjectiveDimensionLT h₂ h₂ h₄ h₄ n
    (hasProjectiveDimensionLT_of_ge _ n _ n.le_succ)

/-- The modules over a simplicial algebra form a stable infinity-category. -/
theorem isStableCategory_members
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) : IsStableCategory
      (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) := by
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨hqc, e, hl, -⟩ := _root_.FurtherTheory.SimplicialModules.exists_isLocalizationAt_member B
  exact _root_.FurtherTheory.SimplicialModules.isStableCategory_totalQuasiIsos_localisation
    (D := ⟨_, hqc⟩) (isLocalizationAt_nerveMap_fibreResolution_comp B hl)

/-- **Infinite colimits of perfect modules need not be perfect.** -/
theorem exists_isColimitCocone_not_isPerfectModule (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) (K : SSet.{u + 1})
      (h : K ⊗ Δ[1] ⟶
        (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}))
      (M : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌),
      IsColimitCocone h M ∧ (∀ i, IsPerfectModule A ((ι₀ ≫ h).app _ i)) ∧
        ¬ IsPerfectModule A M := by
  have : Nontrivial (CommAlgCat.of k k) := inferInstanceAs (Nontrivial k)
  obtain ⟨M, -, hM⟩ := _root_.FurtherTheory.SimplicialModules.exists_not_isDualisable_algebraModules
    (CommAlgCat.of k k)
  obtain ⟨⟨_, -, -, S, -, hS, hgen⟩, hc⟩ :=
    _root_.FurtherTheory.SimplicialModules.compactlyGenerated_algebraModules
      ((constAlgebras k).obj (CommAlgCat.of k k))
  obtain ⟨K, -, p, c, -, hp, hcol, rfl⟩ := hgen M
  refine ⟨_, K, _, _, isColimitCocone_of_sset hcol, fun i => ?_, fun h =>
    hM ((FurtherNotions.isDualisable_iff_isPerfectModule _ _).2 h)⟩
  rw [ι₀_coconeCylinder]
  exact (FurtherNotions.isDualisable_iff_isPerfectModule _ _).1 ((hc _).1 (hS _ (hp i)))

/-- **A module with a perfect retract need not be perfect**: zero is a retract of every module. -/
theorem exists_retract_not_isPerfectModule (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
      (M N : (underlying (familyFibreProj (simplicialModuleFamilyProj k) A) : SSet.{u + 1}) _⦋0⦌),
      Nonempty (Retract (hoObj N) (hoObj M)) ∧ IsPerfectModule A N ∧ ¬ IsPerfectModule A M := by
  obtain ⟨A, K, h, M, -, -, hM⟩ := exists_isColimitCocone_not_isPerfectModule k
  have hst := isStableCategory_members A
  have := hst.quasicategory
  obtain ⟨N, hN⟩ := hst.exists_zero
  have hz := isZero_hoObj hN
  have hr : ∀ x, Retract (hoObj N) x := fun x => ⟨hz.to_ x, hz.from_ x, hz.eq_of_src _ _⟩
  refine ⟨A, M, N, ⟨hr _⟩, fun Q hQ hU => ?_, hM⟩
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨_, _, _, h1⟩ := _root_.FurtherTheory.SimplicialModules.exists_isLocalizationAt_member B
  exact hQ.2.2 (hr _) (hU _ h1)

end Supplements.PerfectModules

end
