import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Fibre.CutClassAbstract
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalFunctions
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorUnit

/-!
# The cut class of a function

Let `s` be a function on a smooth scheme `T` over a field of characteristic zero. Pushing the
extension of `O` by the operators that kill `1` along the logarithmic derivative of `s` gives an
extension of `O` by `O[1/s]`, and tensoring it with a module `K` over the functions a class in
`Ext¹(K, K[1/s])`. It is natural and commutes up to sign with all classes, as localisation is
exact. Followed by `K[1/s] → K ⊗ (O[1/s]/O)` it is the cut of `K` at the zeros of `s`.

## Main definitions

* `LanglandsSatake.localisation`: `K ↦ K[1/s]`.
* `LanglandsSatake.localisationUnit`: `K ⟶ K[1/s]`.
* `LanglandsSatake.localCut`: the class in `Ext¹(K, K[1/s])`.
* `LanglandsSatake.localQuotient`: `O[1/s]/O`.
* `LanglandsSatake.cutTarget`, `LanglandsSatake.cut`: the cut class.

## Main results

* `LanglandsSatake.cut_naturality`
* `LanglandsSatake.localCut_comp_mapExactFunctor`: it commutes with classes.
* `LanglandsSatake.cut_eq`: the cut is the class followed by the quotient.
* `LanglandsSatake.localisationUnit_comp_cutQuotient`: the quotient kills the module.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules Abelian

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

section Formal

variable {C : Type*} [Category C] [Abelian C] (T : C ⥤ C ⥤ C) {A E one : C}
  (v : 𝟭 C ≅ T.flip.obj one) {i : A ⟶ E} {p : E ⟶ one} {w : i ≫ p = 0}

/-- A short exact sequence onto a unit of a bifunctor, in its second argument. -/
theorem shortExact_flip_map (K : C) [(T.obj K).PreservesZeroMorphisms]
    (h : ((ShortComplex.mk i p w).map (T.obj K)).ShortExact)
    (w' : (T.flip.map i).app K ≫ (T.flip.map p ≫ v.inv).app K = 0) :
    (ShortComplex.mk _ _ w').ShortExact :=
  ShortComplex.shortExact_of_iso
    (S₁ := (ShortComplex.mk i p w).map (T.obj K))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (v.symm.app K)
      ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)) h

end Formal

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (s : Γ(X.left, ⊤))

section Extension

/-- The extension of `O` by `O[1/s]`. -/
def localExtension : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  pushout (logLocal s) (augmentationInclusion X)

/-- `O[1/s]` in the extension. -/
def localExtensionInclusion : localFunctions s ⟶ localExtension s :=
  pushout.inl (logLocal s) (augmentationInclusion X)

/-- The extension onto `O`. -/
def localExtensionEvaluation : localExtension s ⟶ structureModule X :=
  pushout.desc 0 (evaluationAtOne X) (by
    rw [comp_zero]; exact (augmentationSequence X).zero.symm)

/-- `0 → O[1/s] → E → O → 0`. -/
def localSequence : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  ShortComplex.mk (localExtensionInclusion s) (localExtensionEvaluation s) (pushout.inl_desc ..)

/-- `0 → O[1/s] → E → O → 0` is short exact. -/
theorem shortExact_localSequence : (localSequence s).ShortExact := by
  have h := augmentationSequence_shortExact X
  have : Mono (augmentationInclusion X) := h.mono_f
  have : Epi (evaluationAtOne X) := h.epi_g
  have : Mono (localSequence s).f :=
    CategoryTheory.Abelian.mono_pushout_of_mono_g (logLocal s) (augmentationInclusion X)
  have : Epi (localSequence s).g :=
    have : Epi (pushout.inr (logLocal s) (augmentationInclusion X) ≫ (localSequence s).g) := by
      rw [show pushout.inr (logLocal s) (augmentationInclusion X) ≫ (localSequence s).g =
        evaluationAtOne X from pushout.inr_desc ..]
      infer_instance
    epi_of_epi (pushout.inr (logLocal s) (augmentationInclusion X)) _
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ ?_) ‹_› ‹_›
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => h.gIsCokernel.desc (CokernelCofork.ofπ (pushout.inr _ _ ≫ g) ?_)) (fun g hg => ?_)
    fun g hg m hm => ?_
  · change augmentationInclusion X ≫ pushout.inr _ _ ≫ g = 0
    rw [← pushout.condition_assoc, show pushout.inl (logLocal s) _ ≫ g = 0 from hg, comp_zero]
  · refine pushout.hom_ext ?_ ?_
    · change pushout.inl _ _ ≫ localExtensionEvaluation s ≫ _ = pushout.inl _ _ ≫ g
      rw [localExtensionEvaluation, pushout.inl_desc_assoc, zero_comp]
      exact hg.symm
    · change pushout.inr _ _ ≫ localExtensionEvaluation s ≫ _ = pushout.inr _ _ ≫ g
      rw [localExtensionEvaluation, pushout.inr_desc_assoc]
      exact Cofork.IsColimit.π_desc h.gIsCokernel
  · refine Cofork.IsColimit.hom_ext h.gIsCokernel ?_
    rw [Cofork.IsColimit.π_desc]
    change evaluationAtOne X ≫ m = pushout.inr _ _ ≫ g
    rw [← hm]
    exact (pushout.inr_desc_assoc 0 (evaluationAtOne X) _ m).symm

/-- The sequence splits on stalks, `O` being free on `1`. -/
theorem exists_stalk_section (x : X.left) :
    ∃ σ : StalkModule X (localSequence s).X₃ x →ₗ[X.left.presheaf.stalk x]
        StalkModule X (localSequence s).X₂ x,
      stalkLinearMap (localSequence s).g x ∘ₗ σ = LinearMap.id := by
  obtain ⟨e, he⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    ((shortExact_localSequence s).map_of_exact (stalkAb (differentialOperatorSheaf X) x)).epi_g
    (stalkOne X x)
  let c := stalkStructureEquiv X x
  refine ⟨LinearMap.toSpanSingleton (X.left.presheaf.stalk x) _
    (show StalkModule X (localSequence s).X₂ x from e) ∘ₗ c.symm.toLinearMap,
    LinearMap.ext fun t => ?_⟩
  refine (map_smul (stalkLinearMap (localSequence s).g x) (c.symm t) _).trans ?_
  refine (congrArg (c.symm t • ·) (show stalkLinearMap (localSequence s).g x
    (show StalkModule X (localSequence s).X₂ x from e) = stalkOne X x from he)).trans ?_
  exact c.apply_symm_apply t

/-- The extension has flat stalks. -/
theorem flat_localExtension (x : X.left) :
    Module.Flat (X.left.presheaf.stalk x) (StalkModule X (localExtension s) x) := by
  have hx := (shortExact_localSequence s).map_of_exact (stalkAb (differentialOperatorSheaf X) x)
  have hinj : Function.Injective (stalkLinearMap (localSequence s).f x) :=
    (AddCommGrpCat.mono_iff_injective _).1 hx.mono_f
  have hsurj : Function.Surjective (stalkLinearMap (localSequence s).g x) :=
    (AddCommGrpCat.epi_iff_surjective _).1 hx.epi_g
  have hex : Function.Exact (stalkLinearMap (localSequence s).f x)
      (stalkLinearMap (localSequence s).g x) :=
    (ShortComplex.ab_exact_iff_function_exact _).1 hx.exact
  obtain ⟨e, -, -⟩ := ((hex.split_tfae hinj hsurj).out 0 2).1 (exists_stalk_section s x)
  have : Module.Flat (X.left.presheaf.stalk x) (StalkModule X (localSequence s).X₁ x) :=
    flat_localFunctions s x
  have : Module.Flat (X.left.presheaf.stalk x) (StalkModule X (localSequence s).X₃ x) :=
    Module.Flat.of_linearEquiv (stalkStructureEquiv X x).symm
  have : Module.Flat (X.left.presheaf.stalk x) (StalkModule X (localSequence s).X₁ x ×
      StalkModule X (localSequence s).X₃ x) := Module.Flat.prod_of_flat
  exact Module.Flat.of_linearEquiv (M := StalkModule X (localSequence s).X₁ x ×
    StalkModule X (localSequence s).X₃ x) e

end Extension

variable [Smooth X.hom]

/-- **`K ↦ K[1/s]`**, the tensor product with `O[1/s]`. -/
def localisation : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (tensorFunctor X).flip.obj (localFunctions s)

/-- The tensor product with the extension. -/
def localisationExtension : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (tensorFunctor X).flip.obj (localExtension s)

instance : (localisation s).Additive :=
  inferInstanceAs ((tensorFunctor X).flip.obj (localFunctions s)).Additive

instance : PreservesFiniteLimits (localisation s) :=
  (exact_tensorFunctor_flip _ (flat_localFunctions s)).1

instance : PreservesFiniteColimits (localisation s) :=
  (exact_tensorFunctor_flip _ (flat_localFunctions s)).2

instance : (localisationExtension s).Additive :=
  inferInstanceAs ((tensorFunctor X).flip.obj (localExtension s)).Additive

instance : PreservesFiniteLimits (localisationExtension s) :=
  (exact_tensorFunctor_flip _ (flat_localExtension s)).1

instance : PreservesFiniteColimits (localisationExtension s) :=
  (exact_tensorFunctor_flip _ (flat_localExtension s)).2

/-- `K ⟶ K[1/s]`. -/
def localisationUnit : 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ⟶ localisation s :=
  (tensorFunctorUnit (X := X)).hom ≫ (tensorFunctor X).flip.map (localFunctionsUnit s)

/-- `K[1/s] ⟶ K ⊗ E`. -/
def localisationInclusion : localisation s ⟶ localisationExtension s :=
  (tensorFunctor X).flip.map (localExtensionInclusion s)

/-- `K ⊗ E ⟶ K`. -/
def localisationEvaluation :
    localisationExtension s ⟶ 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  (tensorFunctor X).flip.map (localExtensionEvaluation s) ≫ (tensorFunctorUnit (X := X)).inv

theorem localisationInclusion_comp (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (localisationInclusion s).app K ≫ (localisationEvaluation s).app K = 0 := by
  change ((tensorFunctor X).obj K).map _ ≫ ((tensorFunctor X).obj K).map _ ≫ _ = 0
  rw [← Functor.map_comp_assoc, show localExtensionInclusion s ≫ localExtensionEvaluation s = 0
    from (localSequence s).zero, Functor.map_zero, zero_comp]

/-- `0 → K[1/s] → K ⊗ E → K → 0` is short exact. -/
theorem shortExact_localisationSequence
    (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (ShortComplex.mk _ _ (localisationInclusion_comp s K)).ShortExact :=
  shortExact_flip_map (tensorFunctor X) (tensorFunctorUnit (X := X))
      (i := localExtensionInclusion s)
    (p := localExtensionEvaluation s) (w := (localSequence s).zero) K
    (shortExact_map_tensorFunctor K (shortExact_localSequence s) (exists_stalk_section s)) _

/-- `O[1/s]/O`. -/
def localQuotient : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  cokernel (localFunctionsUnit s)

/-- `O[1/s] ⟶ O[1/s]/O`. -/
def cutQuotient : localFunctions s ⟶ localQuotient s :=
  cokernel.π _

/-- **`K ↦ K ⊗ (O[1/s]/O)`**, where the cut of `K` takes values. -/
def cutTarget : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (tensorFunctor X).flip.obj (localQuotient s)

/-- `K[1/s] ⟶ K ⊗ (O[1/s]/O)`. -/
def cutProjection : localisation s ⟶ cutTarget s :=
  (tensorFunctor X).flip.map (cutQuotient s)

theorem localisationUnit_comp_cutQuotient
    (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (localisationUnit s).app K ≫ (cutProjection s).app K = 0 := by
  change (_ ≫ ((tensorFunctor X).obj K).map _) ≫ ((tensorFunctor X).obj K).map _ = 0
  rw [Category.assoc, ← Functor.map_comp, cutQuotient, cokernel.condition, Functor.map_zero,
    comp_zero]

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **The class of `s`** in `Ext¹(K, K[1/s])`. -/
def localCut (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Ext.{w} K ((localisation s).obj K) 1 :=
  cutClass (shortExact_localisationSequence s) (𝟙 (localisation s)) K

/-- **The cut class** in `Ext¹(K, K ⊗ (O[1/s]/O))`. -/
def cut (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Ext.{w} K ((cutTarget s).obj K) 1 :=
  cutClass (shortExact_localisationSequence s) (cutProjection s) K

/-- The cut is the class of `s` followed by the quotient. -/
theorem cut_eq (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    cut s K = (localCut s K).comp (Ext.mk₀ ((cutProjection s).app K)) (add_zero 1) := by
  rw [cut, localCut, cutClass, cutClass, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    NatTrans.id_app, Category.id_comp]

/-- The cut is natural. -/
theorem cut_naturality {K K' : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : K ⟶ K') :
    (Ext.mk₀ f).comp (cut s K') (zero_add 1) =
      (cut s K).comp (Ext.mk₀ ((cutTarget s).map f)) (add_zero 1) :=
  cutClass_naturality _ _ f

/-- **The class of `s` commutes with all classes**, up to their degree. -/
theorem localCut_comp_mapExactFunctor
    [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {K K' : SheafOfModules.{u} (differentialOperatorSheaf X)} {q : ℕ} (a : Ext.{w} K K' q) :
    (localCut s K).comp (a.mapExactFunctor (localisation s)) (add_comm 1 q) =
      (-1 : ℤ) ^ q • a.comp (localCut s K') rfl := by
  have h := extClass_mapExactFunctor_comp (F₁ := localisation s) (F₂ := localisationExtension s)
    (F₃ := 𝟭 _) (f := localisationInclusion s) (g := localisationEvaluation s)
    (z := localisationInclusion_comp s) (shortExact_localisationSequence s) a
  rw [mapExactFunctor_id_of_enoughInjectives] at h
  rw [localCut, localCut, cutClass, cutClass, NatTrans.id_app, NatTrans.id_app,
    Ext.comp_mk₀_id, Ext.comp_mk₀_id]
  exact h

end SatakePackage.LanglandsSatake

end
