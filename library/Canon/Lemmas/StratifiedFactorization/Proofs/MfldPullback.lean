import Canon.Bridge.Proofs.InfinityCat.Presheaves.FatSliceSmallness
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictedYoneda
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictedYonedaDensity
import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftSifted
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.InfinityCat.LocalObjects.CoconeEdges
import Canon.Lemmas.InfinityCat.LocalObjects.UliftOrth
import Canon.Lemmas.InfinityCat.Stable.UliftFullInclusion
import Canon.Lemmas.InfinityCat.Transport.UliftOverSlice
import Canon.Lemmas.InfinityCat.UliftEquivalenceOver
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FullInclusions
import Canon.Lemmas.StratifiedFactorization.BasicsSlice
import Canon.Lemmas.StratifiedFactorization.ForgetRightFibration
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# `Mfld(B)` is a pullback of a slice of presheaves

Let the presheaf `F` on the basics classify the category of basics `B`.  A singular manifold `X`
represents a presheaf on the basics, whose value at `U` is the space of embeddings of `U` in `X`;
this functor is the tangent classifier.  The slice of presheaves over `F`, pulled back along it, is
equivalent to `Mfld(B)` over the singular manifolds.  As the fibres of `B` need not be small, the
presheaves take values in the spaces of the next universe.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Section 1.

## Main results

* `InfinityCat.isOrth_slice_restrictedYoneda`: the pullback is a right extension from the basics.
* `BManifold.exists_isClassifiedBySpaces_toBsc`: every `B` is classified by a presheaf.
* `BManifold.exists_isEquivalenceOver_presheafSlice`: the pullback is equivalent to `Mfld(B)`.
* `BManifold.exists_isEquivalenceOver_smallPresheafSlice`: the same without a larger universe.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SSet Topology Limits InfinityCat InfinityFoundations

universe v w u

noncomputable section

namespace InfinityCat

/-- A right fibration lifts homotopies from the end `1`. -/
theorem IsRightFibration.liftsHomotopiesFromOne {R C : SSet.{u}} {π : R ⟶ C}
    (hπ : IsRightFibration π) : LiftsHomotopiesFromOne π := by
  intro B A H g f hg hf hgf
  obtain ⟨L, hL, hLg, hLf⟩ := exists_homotopy_lift hπ A.ι H g f hg hf hgf.symm
  exact ⟨L, hLg, hLf, hL⟩

/-- The lift of a right fibration to a larger universe is a right fibration. -/
theorem IsRightFibration.ulift {R C : SSet.{u}} {π : R ⟶ C} (hπ : IsRightFibration π) :
    IsRightFibration (SSet.uliftFunctor.{v}.map π) := by
  intro n i hi σ₀ τ h
  have : HasLiftingProperty (Λ[n + 1, i].ι : _ ⟶ (Δ[n + 1] : SSet.{u})) π :=
    (isRightFibration_iff_rlp π).1 hπ _ (rightHornInclusions.mk i hi.ne')
  have : HasLiftingProperty (Λ[n + 1, i].ι : _ ⟶ (Δ[n + 1] : SSet.{max u v}))
      (SSet.uliftFunctor.{v}.map π) :=
    (HasLiftingProperty.iff_of_arrow_iso_left (Ulift.hornArrowIso.{v} i) _).1
      ((Ulift.hasLiftingProperty_map_iff _ π).2 this)
  have sq : CommSq σ₀ Λ[n + 1, i].ι (SSet.uliftFunctor.{v}.map π) τ := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- Maps that lift homotopies from the end `1` are isofibrations over a quasicategory. -/
theorem LiftsHomotopiesFromOne.isIsofibration {R C : SSet.{u}} [Quasicategory C] {π : R ⟶ C}
    (hπ : LiftsHomotopiesFromOne π) : IsIsofibration π := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  exact (isIsofibration_of_isCoCartesianFibration hπ.leftFibrations_op.isCoCartesianFibration).of_op

variable {C D : SSet.{w + 1}} [Quasicategory C] [Quasicategory D] {i : D ⟶ C}
  {y : C ⟶ presheaves.{w} C}

/-- Lifts to the slice over a presheaf on `D` along a restricted Yoneda embedding of `C` extend from
the objects of `D` over `X` to `X`. -/
theorem isOrth_slice_restrictedYoneda (hi : IsFullyFaithful i) (hy : IsYonedaEmbedding y)
    (F : (presheaves.{w} D) _⦋0⦌) {X : C _⦋0⦌} {K : SSet.{w + 1}} {c : K ⊗ Δ[1] ⟶ C}
    (hc : ι₁ ≫ c = SSet.const X) {b : K ⟶ D}
    (sq : IsPullback (altSliceOver.ofCocone c hc) b (altSliceOver.forget _) i) :
    IsOrth (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ _))
      (y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w})) (coneDesc c X hc) (coneBase K) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{w} D) := inferInstance
  have h := isColimitCocone_restrictedYoneda hi hy X sq
  rw [← Category.assoc, altSliceOver.ofCocone_cocone] at h
  have hX : ι₁ ≫ c ≫ y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w} =
      SSet.const ((y ≫ (pre (opFunctor.map i)).app kanComplexNerve.{w}).app _ X) := by
    rw [← Category.assoc, hc, const_comp]
  refine IsOrth.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  rw [coneDesc_comp _ _ _ _ hX]
  exact isOrth_coneBase _ _ h hX F

end InfinityCat

namespace BManifold

open basicsOver

/-- The basics over a singular manifold, in a larger universe, are its slice restricted to the
basics. -/
theorem isPullback_ulift_ofVertex (X : snglrNerve _⦋0⦌) :
    IsPullback (altSliceOver.ofCocone (uliftCylinder.{2} (homotopy (SSet.const X : Δ[0] ⟶ _)))
      (x := (ULift.up X : (SSet.uliftFunctor.{2}.obj snglrNerve) _⦋0⦌)) (by
        rw [ι₁_uliftCylinder, ι₁_homotopy_ofVertex]; rfl)) (SSet.uliftFunctor.{2}.map (toBsc _))
      (altSliceOver.forget _) (SSet.uliftFunctor.{2}.map bscNerveι) := by
  have := altSliceOver.isIso_ofUlift.{2} X
  refine ((isPullback_ofVertex X).map SSet.uliftFunctor.{2}).of_iso (Iso.refl _)
    (asIso (altSliceOver.ofUlift.{2} X)) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · refine altSliceOver.hom_ext_cocone ?_
    refine (altSliceOver.map_ofUlift_cocone X _).trans ?_
    rw [altSliceOver.ofCocone_cocone, Iso.refl_hom, Category.id_comp]
    exact (altSliceOver.ofCocone_cocone _ _).symm
  · simp
  · simp [altSliceOver.ofUlift_forget]
  · simp

/-- Every category of basics is classified by a presheaf of spaces one universe up. -/
theorem exists_isClassifiedBySpaces_toBsc (B : CategoryOfBasics) :
    ∃ F : (presheaves.{1} (SSet.uliftFunctor.{2}.obj bscNerve)) _⦋0⦌, IsClassifiedBySpaces
      (opFunctor.map (SSet.uliftFunctor.{2}.map B.toBsc)) (homOfVertex F) := by
  have : Quasicategory (SSet.uliftFunctor.{2}.obj bscNerve) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have := SSet.JoyalHorn.quasicategory_op (S := SSet.uliftFunctor.{2}.obj bscNerve)
  have : ∀ m, Small.{1} ((SSet.uliftFunctor.{2}.obj B.carrier).op.obj m) := fun m =>
    inferInstanceAs (Small.{1} (ULift _))
  obtain ⟨F, hF⟩ := exists_isClassifiedBySpaces (opFunctor.map (SSet.uliftFunctor.{2}.map B.toBsc))
    (IsRightFibration.ulift B.isRightFibration).liftsHomotopiesFromOne.leftFibrations_op
  exact ⟨homVertexEquiv _ _ F, ((homVertexEquiv _ _).symm_apply_apply F).symm ▸ hF⟩

/-- **`Mfld(B)` is a pullback of the slice of presheaves over `B`.**  Let `y` be a Yoneda embedding
of the singular manifolds, so that `y` followed by restriction to the basics is the tangent
classifier, and let the presheaf `F` on the basics classify `B`.  The slice of presheaves over `F`,
pulled back along the tangent classifier, is equivalent to `Mfld(B)` over the singular manifolds.
Its projection is a right fibration, so this is also the pullback of infinity-categories.  Such `y`
and `F` exist by `InfinityFoundations.exists_isYonedaEmbedding_of_hasSmallSimplices` and
`BManifold.exists_isClassifiedBySpaces_toBsc`. -/
theorem exists_isEquivalenceOver_presheafSlice (B : CategoryOfBasics)
    {y : SSet.uliftFunctor.{2}.obj snglrNerve ⟶
      presheaves.{1} (SSet.uliftFunctor.{2}.obj snglrNerve)} (hy : IsYonedaEmbedding y)
    {F : (presheaves.{1} (SSet.uliftFunctor.{2}.obj bscNerve)) _⦋0⦌}
    (hF : IsClassifiedBySpaces (opFunctor.map (SSet.uliftFunctor.{2}.map B.toBsc))
      (homOfVertex F)) :
    ∃ χ : _ ⟶ SSet.uliftFunctor.{2}.obj (mfld B), IsEquivalenceOver
      (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ _))
        (y ≫ (pre (opFunctor.map (SSet.uliftFunctor.{2}.map bscNerveι))).app kanComplexNerve.{1}))
      (SSet.uliftFunctor.{2}.map (forget B)) χ := by
  let U := SSet.uliftFunctor.{2, 1}
  have : Quasicategory (U.obj snglrNerve) := (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have : Quasicategory (U.obj bscNerve) := (SSet.Ulift.quasicategory_iff _).2 inferInstance
  have : Quasicategory kanComplexNerve.{1} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{1} (U.obj bscNerve)) := inferInstance
  have hi : IsFullInclusion (U.map bscNerveι) := isFullInclusion_bscNerveι.ulift
  let τ := y ≫ (pre (opFunctor.map (U.map bscNerveι))).app kanComplexNerve.{1}
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ presheaves.{1} (U.obj bscNerve))
  have hp : LiftsHomotopiesFromOne (pullback.snd π τ) :=
    (LiftsHomotopiesFromOne.altSliceOver_forget F).of_isPullback (IsPullback.of_hasPullback _ _)
  have hB : LiftsHomotopiesFromOne (forget B) :=
    IsRightFibration.liftsHomotopiesFromOne (forget_isRightFibration B)
  have : ∀ (X : SSet.{1}) m, Small.{1} ((U.obj X).obj m) := fun X m =>
    inferInstanceAs (Small.{1} (ULift _))
  have : ∀ m, Small.{1} ((pullback π τ).obj m) := small_pullback_slice_presheaves F τ
  obtain ⟨E, p, e, he⟩ := SSet.Ulift.exists_iso_over (pullback.snd π τ)
  have hs : IsPullback e.hom (U.map p) (pullback.snd π τ) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  have hp₀ : LiftsHomotopiesFromOne p := (hp.of_isPullback hs).of_ulift
  have sq := IsPullback.of_hasPullback p bscNerveι
  have sq' : IsPullback (U.map (pullback.fst p bscNerveι) ≫ e.hom ≫ pullback.fst π τ)
      (U.map (pullback.snd p bscNerveι)) π (U.map bscNerveι ≫ τ) := by
    have := (sq.map U).paste_horiz (hs.paste_horiz (IsPullback.of_hasPullback π τ))
    rwa [Category.id_comp] at this
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation (hy.comp_restriction hi)
    (hy.comp_restriction hi).2.choose_spec
  obtain ⟨r, hr⟩ := exists_isEquivalenceOver_of_isClassifiedBySpaces
    (isClassifiedBySpaces_op_slice hφ F) hF
  let f := sq'.isoPullback
  have hf : (f.hom ≫ r) ≫ U.map B.toBsc = U.map (pullback.snd p bscNerveι) := by
    rw [Category.assoc, hr.1]
    exact sq'.isoPullback_hom_snd
  have hpB : LiftsHomotopiesFromOne (U.map B.toBsc) :=
    IsRightFibration.liftsHomotopiesFromOne (IsRightFibration.ulift B.isRightFibration)
  have hs' := ((hp.of_isPullback hs).of_isPullback (sq.map U)).isIsofibration
  have := hs'.1
  have := InfinityCat.quasicategory_of_iso f
  have := hp.isIsofibration.1
  have := hpB.isIsofibration.1
  obtain ⟨r₀, -, hr₀⟩ := exists_isEquivalenceOver_of_ulift
    (((isEquivalence_of_isIso f.hom).comp hr.isEquivalence).isEquivalenceOver_of_isIsofibration
      hs' hpB.isIsofibration hf)
  obtain ⟨g, hg, hge⟩ := exists_isEquivalence_forget sq hp₀ hB (fun X =>
    isOrth_coneBase_of_ulift _ _ _ _ (IsOrth.of_isPullback hs (by
      rw [Category.comp_id]
      exact isOrth_slice_restrictedYoneda
        (FurtherTheorems.IntegralTransforms.isFullyFaithful_of_isFullInclusion hi) hy F _
        (isPullback_ulift_ofVertex X)))) hr₀
  refine ⟨e.inv ≫ U.map g, ((isEquivalence_of_isIso e.inv).comp
    (SSet.Ulift.isEquivalence_map hge)).isEquivalenceOver_of_isIsofibration hp.isIsofibration
    (IsRightFibration.liftsHomotopiesFromOne
      (IsRightFibration.ulift (forget_isRightFibration B))).isIsofibration ?_⟩
  rw [Category.assoc, ← Functor.map_comp, hg, Iso.inv_comp_eq, he]

/-- **`Mfld(B)` is a pullback of the slice of presheaves over `B`**, in one universe: here the
presheaf `F` that classifies `B` has small values. -/
theorem exists_isEquivalenceOver_smallPresheafSlice {B : CategoryOfBasics}
    {y : snglrNerve ⟶ presheaves.{0} snglrNerve} (hy : IsYonedaEmbedding y)
    {F : (presheaves.{0} bscNerve) _⦋0⦌}
    (hF : IsClassifiedBySpaces (opFunctor.map B.toBsc) (homOfVertex F)) :
    ∃ χ : _ ⟶ mfld B, IsEquivalenceOver
      (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ _))
        (y ≫ (pre (opFunctor.map bscNerveι)).app kanComplexNerve.{0})) (forget B) χ := by
  have : Quasicategory kanComplexNerve.{0} := quasicategory_kanComplexNerve
  have : Quasicategory (presheaves.{0} bscNerve) := inferInstance
  let τ := y ≫ (pre (opFunctor.map bscNerveι)).app kanComplexNerve.{0}
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm F : Δ[0] ⟶ presheaves.{0} bscNerve)
  have hp : LiftsHomotopiesFromOne (pullback.snd π τ) :=
    (LiftsHomotopiesFromOne.altSliceOver_forget F).of_isPullback (IsPullback.of_hasPullback _ _)
  have hB : LiftsHomotopiesFromOne (forget B) :=
    IsRightFibration.liftsHomotopiesFromOne (forget_isRightFibration B)
  have sq : IsPullback (pullback.lift (pullback.fst π (bscNerveι ≫ τ))
      (pullback.snd _ _ ≫ bscNerveι) (by rw [pullback.condition, Category.assoc]))
      (pullback.snd π (bscNerveι ≫ τ)) (pullback.snd π τ) bscNerveι := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  have hy' := hy.comp_restriction isFullInclusion_bscNerveι
  obtain ⟨φ, -, hφ⟩ := exists_isYonedaEvaluation_of_hasSmallSimplices
    (hasSmallSimplices_simplicialNerve BscInfty) hy' hy'.2.choose_spec
  obtain ⟨r, hr⟩ := exists_isEquivalenceOver_of_isClassifiedBySpaces
    (isClassifiedBySpaces_op_slice hφ F) hF
  obtain ⟨χ, hχ, hχe⟩ := exists_isEquivalence_forget sq hp hB (fun X =>
    isOrth_slice_restrictedYoneda
      (FurtherTheorems.IntegralTransforms.isFullyFaithful_of_isFullInclusion isFullInclusion_bscNerveι)
      hy F (ι₁_homotopy_ofVertex X) (isPullback_ofVertex X)) hr
  exact ⟨χ, hχe.isEquivalenceOver_of_isIsofibration hp.isIsofibration hB.isIsofibration hχ⟩

end BManifold
