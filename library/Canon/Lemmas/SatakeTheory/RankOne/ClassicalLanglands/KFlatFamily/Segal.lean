import Canon.Lemmas.DerivedGeometry.SchemeFibreSlice
import Canon.Lemmas.InfinityCat.SymmetricMonoidalLocalization
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelSegal

/-!
# The simplices over a scheme form a symmetric monoidal infinity-category

In a family of derived categories of quasi-coherent sheaves the simplices over a scheme are the
base change of the family to the pointed finite sets.  Their fibre over `n` points is the
localisation of `n`-tuples of K-flat complexes and transport along `ρ^j` takes the `j`-th entry, so
they form a symmetric monoidal infinity-category.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isSymmetricMonoidal_schemeFibreProj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

variable {E : SSet.{u + 1}} {q : E ⟶ operatorBase P} {L : nerve (KFlatTuple P) ⟶ E}

instance respectsIso_kFlatTupleQuasiIso (Y : Scheme.{u}) (n : ℕ) :
    (kFlatTupleQuasiIso Y n).RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf i => MorphismProperty.RespectsIso.precomp (kFlatQuasiIso Y) (e.hom i) _ (hf i))
    (fun e _ hf i => MorphismProperty.RespectsIso.postcomp (kFlatQuasiIso Y) (e.hom i) _ (hf i))

/-- **Segal's conditions.** In a family of derived categories of quasi-coherent sheaves the
simplices over a scheme form a symmetric monoidal infinity-category. -/
theorem IsDerivedQCohFamily.isSymmetricMonoidal_schemeFibreProj (h : IsDerivedQCohFamily P L q)
    (X : P.FullSubcategory) : IsSymmetricMonoidal (schemeFibreProj q X) := by
  have : Quasicategory E := h.isLocalization.1
  have hq := h.isCoCartesianFibration
  have sq := isPullback_schemeFibreProj q X
  have hq' := hq.of_isPullback sq
  have := hq.1
  have := hq'.1
  choose c hc hcι using fun n => exists_isIso_toPointsFibre q X n
  refine isSymmetricMonoidal_of_fibre_localizations
    (F := fun n => Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) hq'
    (kFlatTupleQuasiIso X.obj.left)
    (fun n => (nerveMap (KFlatTuple.tupleFunctor X n) ≫
      fibreLift h.comp_proj ((op X, FinPtd.of n) : _ × FinPtd.{u + 1})) ≫ c n)
    (fun n => ?_) (fun n a => Functor.pi' fun _ : Fin 1 => Pi.eval _ a) (fun n => ?_)
    (fun n K K' f => ?_) (fun n a => ?_)
  · exact isLocalizationAt_comp_of_isEquivalence (h.isLocalizationAt_tupleFunctor X n)
      (isEquivalence_of_isIso (c n))
  · exact
      { faithful := ⟨fun h => funext fun a => congrFun (congrFun h a) 0⟩
        full := ⟨fun f => ⟨fun a => f a 0, funext fun a => funext fun b => by
          obtain rfl := Fin.fin_one_eq_zero b
          rfl⟩⟩
        essSurj := ⟨fun Y => ⟨fun a => Y a 0, ⟨eqToIso (funext fun a => funext fun b =>
          congrArg (Y a) (Fin.fin_one_eq_zero b).symm)⟩⟩⟩ }
  · exact ⟨fun h a _ => h a, fun h a => h a 0⟩
  · let η : KFlatTuple.tupleFunctor (P := P) X n ⋙ Functor.Fiber.fiberInclusion ⟶
        (Pi.eval (fun _ : Fin n => (isKFlatQuasicoherent X.obj.left).FullSubcategory) a ⋙
          KFlatTuple.fibreFunctor X) ⋙ Functor.Fiber.fiberInclusion :=
      KFlatTuple.slotTrans X n a
    let φ : ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of 1) :=
      (𝟙 (op X), FinPtd.rho.{u + 1} n a)
    have hη : ∀ K, (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian φ (η.app K) :=
      fun K => KFlatTuple.isStronglyCocartesian_slot K a
    let g : Δ[1] ⟶ NFin.{u + 1} := SSet.yonedaEquiv.symm (NFin.rho.{u + 1} n a).edge
    have hh : (InfinityCat.nerveHomotopy η ≫ L) ≫ q = (snd _ _ ≫ g) ≫ operatorSlice X := by
      rw [Category.assoc, h.comp_proj, Category.assoc,
        nerveHomotopy_comp_nerveMap η _ φ (transformationFunctor_comp_of_isHomLift η fun K =>
          (hη K).toIsHomLift)]
      refine congrArg (snd _ _ ≫ ·) ((Equiv.symm_apply_eq _).2 ?_)
      rw [SSet.yonedaEquiv_comp]
      refine Eq.trans ?_ (congrArg ((operatorSlice X).app _) (Equiv.apply_symm_apply _ _).symm)
      exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    refine ⟨sq.lift _ _ hh, ⟨sq.lift_snd _ _ hh, fun k => ?_⟩, ?_, ?_⟩
    · obtain ⟨K, rfl⟩ := nerveEquiv.symm.surjective k
      refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst, ← Category.assoc,
        SSet.yonedaEquiv_comp, component_nerveHomotopy]
      have := hη K
      exact isCoCartesianEdge_app_mk₁ (fun A _ f => KFlatTuple.exists_isStronglyCocartesian A f)
        KFlatTuple.isStableVertical_verticalQuasiIso h.comp_proj
        h.isLocalizationAt_verticalQuasiIso _
        (InfinityCat.isStronglyCocartesian_map_self φ (η.app K))
    · refine (cancel_mono (schemeFibre q X).ι).1 ?_
      rw [Category.assoc, sq.lift_fst, ι₀_nerveHomotopy_assoc]
      simp only [Category.assoc, hcι]
      rfl
    · refine (cancel_mono (schemeFibre q X).ι).1 ?_
      rw [Category.assoc, sq.lift_fst, ι₁_nerveHomotopy_assoc]
      simp only [Category.assoc, hcι]
      rfl

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
