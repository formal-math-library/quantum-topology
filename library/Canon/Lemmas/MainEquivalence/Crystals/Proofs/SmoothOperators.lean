import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.MainEquivalence.Crystals.NoetherianHomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothVanishing
import Canon.Lemmas.SatakeTheory.DModuleFoundations.OperatorSheaf
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentCompact

/-!
# Modules over the operators of a smooth algebra

Modules over the differential operators of a smooth algebra over a field of characteristic zero are
the D-modules on its spectrum, and the finitely generated ones are the coherent ones.  So the
operators form a noetherian ring, and finitely generated modules over them are compact in the
derived category.  The algebra need not have coordinates.

## Main results

* `SatakeTheory.MainEquivalence.exists_dModule_equivalence`: the D-modules on the spectrum.
* `SatakeTheory.MainEquivalence.isNoetherianRing_operators`: the operators are noetherian.
* `SatakeTheory.MainEquivalence.factorsFiniteSums_of_homology`: a complex with the cohomology of a
  compact one in some degrees, and none in the others, is compact.
-/

universe v w u u'

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ClassicalLanglands DerivedGeometry DerivedCategory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.DifferentialOperatorSheafTests (specOver)
open DerivedGeometry.SmoothCrystals (openSections openOperatorsEquiv)

namespace SatakeTheory.MainEquivalence

/-- A ring is noetherian if its modules are the objects of a category in which the finitely
generated ones are closed under subobjects. -/
theorem isNoetherianRing_of_equivalence {C : Type u'} [Category.{v} C] {R : Type u} [Ring R]
    (F : C ⥤ ModuleCat.{u} R) [F.IsEquivalence] {S : ObjectProperty C} [S.IsClosedUnderSubobjects]
    (hF : ∀ M, S M ↔ Module.Finite R (F.obj M)) : IsNoetherianRing R := by
  refine isNoetherianRing_iff.2 ⟨fun N => ?_⟩
  let i : ModuleCat.of R N ⟶ ModuleCat.of R R := ModuleCat.ofHom N.subtype
  have : Mono i := (ModuleCat.mono_iff_injective i).2 N.injective_subtype
  let e := F.objObjPreimageIso (ModuleCat.of R N)
  let d := F.objObjPreimageIso (ModuleCat.of R R)
  let j := F.preimage (e.hom ≫ i ≫ d.inv)
  have : Mono j := F.mono_of_mono_map (by rw [F.map_preimage]; infer_instance)
  have := (hF _).1 (S.prop_of_mono j ((hF _).2 (Module.Finite.equiv d.symm.toLinearEquiv)))
  exact Module.Finite.iff_fg.1 (Module.Finite.equiv e.toLinearEquiv)

/-- Such a category belongs to every ring isomorphic to a given one. -/
theorem exists_equivalence_of_ringEquiv {C : Type u'} [Category.{v} C] {R S : Type u} [Ring R]
    [Ring S] (e : R ≃+* S) (F : C ⥤ ModuleCat.{u} S) [F.IsEquivalence] {P : ObjectProperty C}
    (hF : ∀ M, P M ↔ Module.Finite S (F.obj M)) :
    ∃ G : C ⥤ ModuleCat.{u} R, G.IsEquivalence ∧ ∀ M, P M ↔ Module.Finite R (G.obj M) := by
  let U : ModuleCat.{u} S ⥤ ModuleCat.{u} R := ModuleCat.restrictScalars e.toRingHom
  refine ⟨F ⋙ U, inferInstance, fun M => (hF M).trans ⟨fun _ => ?_,
    fun (_ : Module.Finite R (U.obj (F.obj M))) => ?_⟩⟩
  · exact .of_surjective (σ := e.symm.toRingHom) (P := U.obj (F.obj M)) ⟨AddHom.id (F.obj M),
      fun r m => congrArg (fun s : S => s • (show F.obj M from m)) (e.apply_symm_apply r).symm⟩
        Function.surjective_id
  · exact .of_surjective (σ := e.toRingHom) (M := U.obj (F.obj M)) ⟨AddHom.id (F.obj M),
      fun _ _ => rfl⟩ Function.surjective_id

attribute [local instance] sectionsAlgebra

/-- On an affine scheme the coherent D-modules are those with finitely generated sections. -/
theorem coherentDModules_iff_finite {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] (hX : IsAffineOpen (⊤ : X.left.Opens))
    (M : DModule X) : coherentDModules X M ↔
      Module.Finite (differentialOperators k Γ(X.left, ⊤)) ((openSections hX).obj M) := by
  refine ⟨fun h => finite_openSections h hX, fun h => ⟨M.property, fun x => ⟨⊤, trivial, hX, ?_⟩⟩⟩
  let τ := (openOperatorsEquiv hX).symm.toRingEquiv.toRingHom
  exact Module.Finite.of_surjective (σ := τ) (⟨AddHom.id _, fun _ _ => rfl⟩ :
    (openSections hX).obj M →ₛₗ[τ] dSections M.obj ⊤) Function.surjective_id

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]

/-- The spectrum of a smooth algebra is smooth. -/
theorem smooth_specOver : Smooth (specOver k A).hom :=
  HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›)

attribute [local instance] smooth_specOver

variable [CharZero k]

/-- **Modules over the operators of a smooth algebra** are the D-modules on its spectrum, and the
finitely generated ones are the coherent ones. -/
theorem exists_dModule_equivalence :
    ∃ F : DModule (specOver k A) ⥤ ModuleCat.{u} (differentialOperators k A), F.IsEquivalence ∧
      ∀ M, coherentDModules _ M ↔ Module.Finite (differentialOperators k A) (F.obj M) := by
  have : (specOver k A).left.IsSeparated := inferInstanceAs (Spec (CommRingCat.of A)).IsSeparated
  have hX : IsAffineOpen (⊤ : (specOver k A).left.Opens) :=
    isAffineOpen_top (Spec (CommRingCat.of A))
  have := CoarseFunctor.isEquivalence_openSections hX
  exact exists_equivalence_of_ringEquiv
    (differentialOperatorsEquiv (functionsOnSpec k A)).toRingEquiv (openSections hX)
      (coherentDModules_iff_finite hX)

variable {k A}

/-- **The operators of a smooth algebra are noetherian.** -/
theorem isNoetherianRing_operators : IsNoetherianRing (differentialOperators k A) := by
  obtain ⟨F, _, hF⟩ := exists_dModule_equivalence k A
  exact isNoetherianRing_of_equivalence F hF

variable [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k A))]

/-- **Finitely generated modules over the operators of a smooth algebra are compact.** -/
theorem factorsFiniteSums_single_operators (M : ModuleCat.{u} (differentialOperators k A))
    [Module.Finite (differentialOperators k A) M] :
    factorsFiniteSums.{u} _ ((singleFunctor _ 0).obj M) := by
  have : (specOver k A).left.IsSeparated := inferInstanceAs (Spec (CommRingCat.of A)).IsSeparated
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherian (specOver k A).left :=
    inferInstanceAs (IsNoetherian (Spec (CommRingCat.of A)))
  obtain ⟨F, _, hF⟩ := exists_dModule_equivalence k A
  have : F.Additive := Functor.additive_of_preserves_binary_products _
  let := HasDerivedCategory.standard (DModule (specOver k A))
  have : F.mapDerivedCategory.asEquivalence.inverse.Additive :=
    Functor.additive_of_preserves_binary_products _
  let e := F.objObjPreimageIso M
  have h := factorsFiniteSums_single_of_isCoherentDModule
    ((hF _).2 (Module.Finite.equiv e.symm.toLinearEquiv))
  exact (factorsFiniteSums.{u} _).prop_of_iso ((F.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (singleFunctor _ 0).mapIso e)
      (Triangulated.factorsFiniteSums_obj F.mapDerivedCategory.asEquivalence.toAdjunction h)

/-- **A complex with the cohomology of a compact one** in some degrees, and none in the others, is
compact. -/
theorem factorsFiniteSums_of_homology
    {K T : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    (hK : factorsFiniteSums.{u} _ K) (h : ∀ n, IsZero ((homologyFunctor _ n).obj T) ∨
      Nonempty ((homologyFunctor _ n).obj K ≅ (homologyFunctor _ n).obj T)) :
    factorsFiniteSums.{u} _ T := by
  have := isNoetherianRing_operators (k := k) (A := A)
  obtain ⟨hfin, N, hN⟩ := noetherianHomology_of_factorsFiniteSums hK
  have hT (n : ℤ) (hn : N < |n|) : IsZero ((homologyFunctor _ n).obj T) :=
    (h n).elim id fun ⟨e⟩ => (hN n hn).of_iso e.symm
  refine FurtherTheory.prop_of_bounded _ ⟨⟨-N, (isGE_iff _ _).2 fun i hi => hT i ?_⟩, N,
    (isLE_iff _ _).2 fun i hi => hT i ?_⟩ fun p => ?_
  · exact lt_abs.2 (.inr (by lia))
  · exact lt_abs.2 (.inl hi)
  · have : Module.Finite (differentialOperators k A) ((homologyFunctor (ModuleCat _) p).obj T) :=
      (h p).elim (fun h => have := ModuleCat.subsingleton_of_isZero h; inferInstance)
        fun ⟨e⟩ => have := hfin p; Module.Finite.equiv e.toLinearEquiv
    exact factorsFiniteSums_single_operators _

end SatakeTheory.MainEquivalence
