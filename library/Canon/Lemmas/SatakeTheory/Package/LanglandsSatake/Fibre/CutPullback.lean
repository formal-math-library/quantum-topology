import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.LanglandsSatake.InverseImage.TransferLift
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.OpenExtensionRestrict
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.AugmentationPullback

/-!
# Inverse images of the functions with poles and of their extension

For a morphism `g : Z ⟶ X` of smooth schemes and a function `s` on `X` the inverse image of
`O[1/s]` is `O[1/g^* s]`, and the extension of `O` by `O[1/g^* s]` maps to the inverse image of
that by `O[1/s]`, compatibly with the units and the evaluations: the chain rule carries the
logarithmic derivative of `g^* s` to that of `s`.

## Main definitions

* `LanglandsSatake.localFunctionsPullback`: `g^* O[1/s] ⟶ O[1/g^* s]`, an isomorphism.
* `LanglandsSatake.localExtensionPullback`: the same for the extensions.

## Main results

* `LanglandsSatake.localFunctionsPullback_unit`
* `LanglandsSatake.isIso_localFunctionsPullback`
* `LanglandsSatake.augmentationPullback_logLocal`: the chain rule for `dlog`.
* `LanglandsSatake.localExtensionPullback_inclusion`,
  `LanglandsSatake.localExtensionPullback_evaluation`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands LanglandsStatement SheafOfModules

open scoped TensorProduct

open ClassicalLanglands.DerivedTensor (moduleGerm)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

set_option backward.isDefEq.respectTransparency false

/-- Extension from an open inverts the maps that are bijective on the stalks in it. -/
theorem isIso_extendFromOpen_map_of_stalks {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {D : Opens T}
    {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ x ∈ D, Function.Bijective ((stalkAb R x).map f)) :
    IsIso ((extendFromOpen D R).map f) := by
  let F := SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf _
  have : ∀ W, IsIso ((F.map ((extendFromOpen D R).map f)).app W) := fun W =>
    (ConcreteCategory.isIso_iff_bijective _).2
      (TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective ((toTopSheaf R).map f)
        (D ⊓ W.unop) fun x hx => h x hx.1)
  have : IsIso (F.map ((extendFromOpen D R).map f)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ F

/-- The value, at a section that comes from `u` on `D`, of the map through the extension from `D`
that inverts `u`. -/
theorem unit_inv_map_app_of_eq {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {D : Opens T}
    {M N P : SheafOfModules.{u} R} (u : M ⟶ N) (v : M ⟶ P) [IsIso ((extendFromOpen D R).map u)]
    {A : Opens T} (x : N.val.obj (op A)) (m : M.val.obj (op (D ⊓ A)))
    (h : resHom N (inf_le_right : D ⊓ A ≤ A) x = u.val.app (op (D ⊓ A)) m) :
    ((extendFromOpenUnit D R).app N ≫ inv ((extendFromOpen D R).map u) ≫
        (extendFromOpen D R).map v).val.app (op A) x = v.val.app (op (D ⊓ A)) m := by
  change ((extendFromOpen D R).map v).val.app (op A) ((inv ((extendFromOpen D R).map u)).val.app
    (op A) (resHom N (inf_le_right : D ⊓ A ≤ A) x)) = _
  rw [h]
  exact congrArg (((extendFromOpen D R).map v).val.app (op A))
    (congrArg (fun φ => φ.val.app (op A) m) (IsIso.hom_inv_id ((extendFromOpen D R).map u)))

section Comparison

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {I L J P : C} {l : I ⟶ L} {a : I ⟶ J}
  {i : L ⟶ P} {j : J ⟶ P} {I' L' J' : D} {l' : I' ⟶ L'} {a' : I' ⟶ J'} {p : F.obj L ⟶ L'}
  [IsIso p] {t : J' ⟶ F.obj J}

/-- The maps that give the comparison of two extensions agree. -/
private theorem comparison_condition (hP : l ≫ i = a ≫ j) {r : I' ⟶ F.obj I}
    (hl : r ≫ F.map l ≫ p = l') (ha : r ≫ F.map a = a' ≫ t) :
    l' ≫ inv p ≫ F.map i = a' ≫ t ≫ F.map j := by
  rw [← hl, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, hP, F.map_comp,
    ← Category.assoc, ha, Category.assoc]

/-- The comparison of two extensions commutes with the evaluations. -/
private theorem comparison_evaluation [Preadditive C] [Preadditive D] [F.PreservesZeroMorphisms]
    [HasPushout l' a'] {c : pushout l' a' ⟶ F.obj P} {w : l' ≫ inv p ≫ F.map i = a' ≫ t ≫ F.map j}
    (hc : c = pushout.desc (inv p ≫ F.map i) (t ≫ F.map j) w) {E : C} {q : P ⟶ E} {v : J ⟶ E}
    (hi : i ≫ q = 0) (hj : j ≫ q = v) {E' : D} {q' : pushout l' a' ⟶ E'} {v' : J' ⟶ E'}
    (hi' : pushout.inl l' a' ≫ q' = 0) (hj' : pushout.inr l' a' ≫ q' = v') (e : F.obj E ≅ E')
    (ht : t ≫ F.map v ≫ e.hom = v') : c ≫ F.map q = q' ≫ e.inv := by
  subst hc
  refine pushout.hom_ext ?_ ?_
  · rw [pushout.inl_desc_assoc, Category.assoc, ← F.map_comp, hi, F.map_zero, comp_zero,
      ← Category.assoc, hi', zero_comp]
  · rw [pushout.inr_desc_assoc, Category.assoc, ← F.map_comp, hj, ← Category.assoc, hj', ← ht,
      Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]

omit [IsIso p] in
/-- A map of short exact sequences is invertible when it is on the outer terms. -/
private theorem isIso_of_shortExact_map [Preadditive C] [Preadditive D] [Balanced D]
    [F.PreservesZeroMorphisms] {q : L ⟶ P} {h₀ : l ≫ q = 0} {q' : L' ⟶ J'} {h₀' : l' ≫ q' = 0}
    {S : ShortComplex C} {S' : ShortComplex D} (hS : S = .mk l q h₀) (hS' : S' = .mk l' q' h₀')
    (hex : (S.map F).ShortExact) (hex' : S'.ShortExact) {x : I' ⟶ F.obj I} {y : L' ⟶ F.obj L}
    {z : J' ⟶ F.obj P} [IsIso x] [IsIso z] (hx : l' ≫ y = x ≫ F.map l)
    (hz : y ≫ F.map q = q' ≫ z) : IsIso y := by
  subst hS hS'
  let φ : ShortComplex.mk l' q' h₀' ⟶ (ShortComplex.mk l q h₀).map F :=
    ShortComplex.homMk x y z hx.symm hz
  have : IsIso φ.τ₁ := ‹IsIso x›
  have : IsIso φ.τ₃ := ‹IsIso z›
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hex' hex

end Comparison

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))}

/-- `O ⟶ O[1/s]` is bijective on stalks where `s` is invertible. -/
theorem bijective_stalkAb_map_localFunctionsUnit (s : Γ(X.left, ⊤)) {x : X.left}
    (hx : x ∈ X.left.basicOpen s) :
    Function.Bijective ((stalkAb (differentialOperatorSheaf X) x).map (localFunctionsUnit s)) :=
  bijective_stalkAb_map_of_app (localFunctionsUnit s) (fun W hW =>
    bijective_resHom_of_eq (structureModule X) inf_le_right (inf_eq_right.2 hW)) hx

variable (g : Z ⟶ X) (s : Γ(X.left, ⊤))

/-- The zeros of the inverse image of a function. -/
theorem preimage_basicOpen_appTop :
    g.left ⁻¹ᵁ X.left.basicOpen s = Z.left.basicOpen (g.left.appTop s) :=
  Scheme.preimage_basicOpen_top g.left s

/-- The pullback of a function is the restriction of its pullback to all of `Z`. -/
theorem pullbackSections_top_eq {V : Z.left.Opens} (h : V ≤ g.left ⁻¹ᵁ ⊤) :
    pullbackSections g h s = restrictSections Z le_top (g.left.appTop s) :=
  (restrict_pullbackSections g (le_refl (g.left ⁻¹ᵁ ⊤)) h s).symm.trans
    (congrArg (restrictSections Z h)
      (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE g.left).symm s))

variable [CharZero k] [Smooth X.hom]

/-- Where `g^* s` is invertible `g^* O ⟶ g^* O[1/s]` is invertible on stalks. -/
theorem isIso_extendFromOpen_map_localFunctionsUnit :
    IsIso ((extendFromOpen (Z.left.basicOpen (g.left.appTop s))
      (differentialOperatorSheaf Z)).map
        ((transferBimodule g).sheafTensorOnSheaves.map (localFunctionsUnit s))) :=
  isIso_extendFromOpen_map_of_stalks _ fun z hz => (ConcreteCategory.isIso_iff_bijective _).1
    (isIso_stalkAb_map_transferPullback g (localFunctionsUnit s) z
      (bijective_stalkAb_map_localFunctionsUnit s ((preimage_basicOpen_appTop g s).ge hz)))

/-- **The inverse image of `O[1/s]` in `O[1/g^* s]`.** -/
def localFunctionsPullback :
    transferPullback g (localFunctions s) ⟶ localFunctions (g.left.appTop s) :=
  (extendFromOpenUnit (Z.left.basicOpen (g.left.appTop s)) (differentialOperatorSheaf Z)).app _ ≫
    @inv _ _ _ _ _ (isIso_extendFromOpen_map_localFunctionsUnit g s) ≫
      (extendFromOpen (Z.left.basicOpen (g.left.appTop s)) (differentialOperatorSheaf Z)).map
        (transferPullbackEval g)

/-- It is compatible with the units. -/
theorem localFunctionsPullback_unit :
    (transferBimodule g).sheafTensorOnSheaves.map (localFunctionsUnit s) ≫
        localFunctionsPullback g s =
      transferPullbackEval g ≫ localFunctionsUnit (g.left.appTop s) := by
  let η := extendFromOpenUnit (Z.left.basicOpen (g.left.appTop s)) (differentialOperatorSheaf Z)
  have := isIso_extendFromOpen_map_localFunctionsUnit g s
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (η.naturality _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (η.app _ ≫ ·) ?_).trans
    (η.naturality (transferPullbackEval g)).symm)
  exact @IsIso.hom_inv_id_assoc _ _ _ _ _ (isIso_extendFromOpen_map_localFunctionsUnit g s) _ _

variable [Smooth Z.hom]

/-- The inverse image of `O[1/s]` is `O[1/g^* s]`. -/
theorem isIso_localFunctionsPullback : IsIso (localFunctionsPullback g s) := by
  let s' := g.left.appTop s
  let F := (transferBimodule g).sheafTensorOnSheaves
  refine isIso_of_stalkAb _ fun z => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  let x := g.left z
  let := (g.left.stalkMap z).hom.toAlgebra
  let A := X.left.presheaf.stalk x
  let B := Z.left.presheaf.stalk z
  have hL := isLocalizedModule_stalk_localFunctions s x
  have hL' := isLocalizedModule_stalk_localFunctions s' z
  let ι := (stalkFunctionMap (localFunctionsUnit s) x) ∘ₗ (stalkStructureEquiv X x).toLinearMap
  let ι' := (stalkFunctionMap (localFunctionsUnit s') z) ∘ₗ (stalkStructureEquiv Z z).toLinearMap
  let a := stalkLinearMap (localFunctionsPullback g s) z
  let e := transferPullbackEvalIso g
  let j : B →ₗ[B] StalkModule Z (transferPullback g (localFunctions s)) z :=
    stalkLinearMap (F.map (localFunctionsUnit s)) z ∘ₗ stalkLinearMap e.inv z ∘ₗ
      (stalkStructureEquiv Z z).toLinearMap
  have haj : ∀ b, a (j b) = ι' b := fun b => by
    have h : e.inv ≫ F.map (localFunctionsUnit s) ≫ localFunctionsPullback g s =
        localFunctionsUnit s' := by
      rw [localFunctionsPullback_unit]
      exact e.inv_hom_id_assoc _
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congrArg (stalkAb _ z).map h)
      (stalkStructureEquiv Z z b))
    rw [Functor.map_comp, Functor.map_comp]
    rfl
  let φ := (transferUnit g (localFunctions s)).stalkBaseChange z
  have hφ : Function.Bijective φ := bijective_stalkBaseChange_transferUnit g _ z
  have hgerm : g.left.stalkMap z (cutGerm s x) = cutGerm s' z :=
    Scheme.Hom.germ_stalkMap_apply g.left ⊤ z trivial s
  have hφs : ∀ (n : ℕ) w, φ ((algebraMap A B (cutGerm s x)) ^ n • w) =
      cutGerm s' z ^ n • (show StalkModule Z _ z from φ w) := fun n w => by
    refine (stalkBaseChange_smul g (transferUnit g _) z _ w).trans ?_
    rw [RingHom.algebraMap_toAlgebra]
    exact congrArg (fun c : B => c ^ n • (show StalkModule Z _ z from φ w)) hgerm
  have hunit : ∀ n : ℕ, Function.Bijective fun q : StalkModule Z
      (transferPullback g (localFunctions s)) z => cutGerm s' z ^ n • q := fun n => by
    obtain ⟨v, hv⟩ := IsLocalizedModule.map_units ι
      (⟨cutGerm s x ^ n, n, rfl⟩ : Submonoid.powers (cutGerm s x))
    have hb : Function.Bijective (v.val.lTensor B) :=
      Function.bijective_iff_has_inverse.2 ⟨v.inv.lTensor B,
        fun w => by rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          ← Module.End.mul_eq_comp, v.inv_val, Module.End.one_eq_id, LinearMap.lTensor_id,
          LinearMap.id_apply],
        fun w => by rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
          ← Module.End.mul_eq_comp, v.val_inv, Module.End.one_eq_id, LinearMap.lTensor_id,
          LinearMap.id_apply]⟩
    have hw : ∀ w, v.val.lTensor B w = algebraMap A B (cutGerm s x ^ n) • w := fun w => by
      rw [hv]
      induction w using TensorProduct.induction_on with
      | zero => rw [map_zero, smul_zero]
      | add p q hp hq => rw [map_add, hp, hq, smul_add]
      | tmul b y =>
        rw [LinearMap.lTensor_tmul, Module.algebraMap_end_apply, TensorProduct.tmul_smul,
          algebraMap_smul]
    refine (Function.Bijective.of_comp_iff _ hφ).1 ?_
    exact Eq.mpr (congrArg Function.Bijective
      (funext fun w => ((congrArg φ ((hw w).trans (congrArg (· • w) (map_pow _ _ n)))).trans
        (hφs n w)).symm)) (hφ.comp hb)
  have hsurj : ∀ q : StalkModule Z (transferPullback g (localFunctions s)) z,
      ∃ (n : ℕ) (b : B), cutGerm s' z ^ n • q = j b := fun q => by
    obtain ⟨w, rfl⟩ := hφ.2 q
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by rw [map_zero, map_zero, smul_zero]⟩
    | add p q hp hq =>
      obtain ⟨n, b, hb⟩ := hp
      obtain ⟨m, c, hc⟩ := hq
      refine ⟨n + m, cutGerm s' z ^ m • b + cutGerm s' z ^ n • c, ?_⟩
      rw [map_add, map_add, map_smul, map_smul, ← hb, ← hc, smul_add, smul_smul, smul_smul,
        ← pow_add, ← pow_add, add_comm m n]
    | tmul b y =>
      obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hn⟩ :=
        IsLocalizedModule.surj (Submonoid.powers (cutGerm s x)) ι y
      obtain ⟨c, hc⟩ := (stalkStructureEquiv Z z).surjective
        (stalkLinearMap e.hom z ((transferUnit g (structureModule X)).stalkBaseChange z
          (b ⊗ₜ stalkStructureEquiv X x r)))
      refine ⟨n, c, (hφs n _).symm.trans ?_⟩
      rw [← map_pow, algebraMap_smul, ← TensorProduct.tmul_smul, show cutGerm s x ^ n • y = ι r from
          hn]
      refine (stalkAb_map_transferPullback_stalkBaseChange g (localFunctionsUnit s) z
        (b ⊗ₜ stalkStructureEquiv X x r)).symm.trans ?_
      refine congrArg (stalkLinearMap (F.map (localFunctionsUnit s)) z) ?_
      change _ = stalkLinearMap e.inv z (stalkStructureEquiv Z z c)
      rw [hc]
      exact (ConcreteCategory.congr_hom (((stalkAb _ z).map_comp e.hom e.inv).symm.trans
        ((congrArg _ e.hom_inv_id).trans ((stalkAb _ z).map_id _))) _).symm
  refine (⟨(injective_iff_map_eq_zero a).2 fun q hq => ?_, fun y => ?_⟩ : Function.Bijective a)
  · obtain ⟨n, b, hb⟩ := hsurj q
    have h0 : ι' b = 0 := by rw [← haj, ← hb, map_smul, hq, smul_zero]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers (cutGerm s' z)) ι').1 h0
    refine (hunit (m + n)).1 (Eq.trans ?_ (smul_zero _).symm)
    change cutGerm s' z ^ (m + n) • q = 0
    rw [pow_add, mul_smul, hb, ← map_smul]
    exact (congrArg j hm).trans (map_zero j)
  · obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hn⟩ :=
      IsLocalizedModule.surj (Submonoid.powers (cutGerm s' z)) ι' y
    obtain ⟨q, hq⟩ := (hunit n).2 (j r)
    refine ⟨q, IsLocalizedModule.smul_injective ι'
      (⟨_, n, rfl⟩ : Submonoid.powers (cutGerm s' z)) ?_⟩
    change cutGerm s' z ^ n • a q = cutGerm s' z ^ n • y
    exact (map_smul a _ q).symm.trans ((congrArg a hq).trans ((haj r).trans hn.symm))

omit [Smooth Z.hom] in
/-- The value of the comparison on a section `1 ⊗ y`. -/
theorem localFunctionsPullback_transferUnitOn {A : Z.left.Opens} {T : X.left.Opens}
    (h : A ≤ g.left ⁻¹ᵁ T)
    (h' : Z.left.basicOpen (g.left.appTop s) ⊓ A ≤ g.left ⁻¹ᵁ (X.left.basicOpen s ⊓ T))
    (y : (localFunctions s).val.obj (op T)) :
    localValue (g.left.appTop s) ((localFunctionsPullback g s).val.app (op A)
        (transferUnitOn g (localFunctions s) h y)) =
      pullbackSections g h' (localValue s y) := by
  have := isIso_extendFromOpen_map_localFunctionsUnit g s
  let y' : DSections (structureModule X) (X.left.basicOpen s ⊓ T) := localValue s y
  have e : resHom (transferPullback g (localFunctions s))
        (inf_le_right : Z.left.basicOpen (g.left.appTop s) ⊓ A ≤ A)
        (transferUnitOn g (localFunctions s) h y) =
      ((transferBimodule g).sheafTensorOnSheaves.map (localFunctionsUnit s)).val.app
        (op (Z.left.basicOpen (g.left.appTop s) ⊓ A))
        (transferUnitOn g (structureModule X) h' y') := by
    refine (restrict_transferUnitOn g (localFunctions s) h inf_le_right y).trans ?_
    refine (transferUnitOn_restrict g (localFunctions s) h' inf_le_right y).symm.trans ?_
    exact (transferPullback_map_transferUnitOn g (localFunctionsUnit s) h' y').symm
  exact (unit_inv_map_app_of_eq _ (transferPullbackEval g) _ _ e).trans
    (transferPullbackEval_transferUnitOn g h' y')

/-- **The chain rule for the logarithmic derivative.** -/
theorem augmentationPullback_logLocal :
    augmentationPullback g ≫ (transferBimodule g).sheafTensorOnSheaves.map (logLocal s) ≫
        localFunctionsPullback g s =
      logLocal (g.left.appTop s) := by
  let s' := g.left.appTop s
  have : IsIso (sectionsSupportedInι (augmentationIdeal Z) ⊤) := isIso_of_stalkAb _ fun x =>
    isIso_stalkAb_sectionsSupportedInι (augmentationIdeal Z) (U := ⊤) (x := x) trivial
  refine (cancel_epi (sectionsSupportedInι (augmentationIdeal Z) ⊤)).1
    (augmentation_hom_ext fun z _ => ?_)
  obtain ⟨T, hxT, -, hT, n, ⟨c⟩⟩ :=
    exists_coordinateSystem_le (Y := X) (show g.left z ∈ (⊤ : X.left.Opens) from trivial)
  refine ⟨g.left ⁻¹ᵁ T, hxT, fun A hA h _ v hv => ?_⟩
  let Φ := differentialFrameOn X hT c
  have hop : ∀ l, IsVectorField (Φ.op l) := fun l W =>
    isVectorField_restrictOperators_op hT c (le_refl T) l W
  let G := (transferBimodule g).sheafTensorOnSheaves.map (logLocal s) ≫ localFunctionsPullback g s
  refine Eq.trans (congrArg (G.val.app (op A)) (augmentationPullback_vectorField g hT c h hv)) ?_
  refine (map_sum (G.val.app (op A)).hom _ _).trans ?_
  refine eq_of_restrict_affine (W := Z.left.basicOpen s' ⊓ A) fun V hV => ?_
  change restrictSections Z hV (localValue s' _) =
    restrictSections Z hV (localValue s' ((logLocal s').val.app (op A)
      (⟨v, mem_augmentationSections_of_isVectorField hv⟩ : augmentationSections Z A)))
  rw [restrict_logLocal]
  let D := X.left.basicOpen s
  have hD : IsAffineOpen (D ⊓ T) := by
    rw [show D ⊓ T = X.left.basicOpen (restrictSections X (le_top : T ≤ ⊤) s) from
      ((inf_comm _ _).trans (X.left.basicOpen_res s (homOfLE (le_top : T ≤ ⊤)).op).symm)]
    exact hT.basicOpen _
  let V₀ : X.left.affineOpens := ⟨D ⊓ T, hD⟩
  have h' : Z.left.basicOpen s' ⊓ A ≤ g.left ⁻¹ᵁ (D ⊓ T) := fun _ hy =>
    ⟨(preimage_basicOpen_appTop g s).ge hy.1, h hy.2⟩
  let ρ := pullbackSections g (hV.trans h')
  let sT := restrictSections X (le_top : T ≤ ⊤) s
  let u := cutUnit s' (hV.trans inf_le_left)
  have hu : ρ (cutUnit s (le_refl (D ⊓ T) |>.trans inf_le_left) : Γ(X.left, D ⊓ T)) = u :=
    (pullbackSections_restrict g (hV.trans h') le_top s).symm.trans
      (pullbackSections_top_eq g s _)
  have hlog : ∀ l, ρ (localValue s ((logLocal s).val.app (op T)
        (⟨Φ.op l, mem_augmentationSections_of_isVectorField (hop l)⟩ : augmentationSections X T))) =
      ↑u⁻¹ * restrictSections Z hV (restrictSections Z inf_le_right
        (pullbackSections g h (c.deriv l sT))) := fun l => by
    refine (congrArg ρ ((restrictSections_self X _ _).symm.trans
      ((restrict_logLocal s
        (⟨Φ.op l, mem_augmentationSections_of_isVectorField (hop l)⟩ : augmentationSections X T)
        V₀ le_rfl).trans (logDerivative_of_leibniz _ _
        fun a b => hop l ⟨D ⊓ T, inf_le_right⟩ a b)))).trans ?_
    rw [map_mul, show ρ (↑(cutUnit s ((le_refl (D ⊓ T)).trans inf_le_left))⁻¹ : Γ(X.left, D ⊓ T)) =
      ↑u⁻¹ from congrArg (fun w : Γ(Z.left, V.1)ˣ => (↑w⁻¹ : Γ(Z.left, V.1)))
        (show Units.map ρ.toRingHom.toMonoidHom _ = u from Units.ext hu)]
    refine congrArg ((↑u⁻¹ : Γ(Z.left, V.1)) * ·) ?_
    refine (congrArg ρ ((congrArg _ (restrictSections_restrictSections X le_top inf_le_right s).symm
      ).trans ((Φ.op l).2.1 ⟨T, le_rfl⟩ ⟨D ⊓ T, inf_le_right⟩ inf_le_right sT).symm)).trans ?_
    rw [restrict_pullbackSections, restrict_pullbackSections, differentialFrameOn_op_apply]
    exact (pullbackSections_restrict g _ inf_le_right _).symm
  have hL : restrictSections Z hV (localValue s' (∑ l, G.val.app (op A) (functionSMul
      (transferPullback g (augmentationIdeal X))
          (v.1 ⟨A, le_rfl⟩ (pullbackSections g h (c.coord l)))
      (transferUnitOn g (augmentationIdeal X) h
        (⟨Φ.op l, mem_augmentationSections_of_isVectorField (hop l)⟩ :
          augmentationSections X T))))) =
      ↑u⁻¹ * restrictSections Z hV (restrictSections Z inf_le_right
        (∑ l, v.1 ⟨A, le_rfl⟩ (pullbackSections g h (c.coord l)) *
          pullbackSections g h (c.deriv l sT))) := by
    simp only [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, mul_left_comm]
    refine (congrArg (fun q => restrictSections Z hV (localValue s' q))
      ((G.val.app (op A)).hom.map_smul _ _)).trans ?_
    refine (congrArg (restrictSections Z hV)
      (functionOperator_smul_localFunctions s' _ _)).trans ((map_mul _ _ _).trans ?_)
    refine congrArg (restrictSections Z hV (restrictSections Z inf_le_right _) * ·) ?_
    refine Eq.trans ?_ (hlog l)
    refine (congrArg (fun q => restrictSections Z hV (localValue s'
      ((localFunctionsPullback g s).val.app (op A) q)))
        (transferPullback_map_transferUnitOn g (logLocal s) h _)).trans ?_
    rw [localFunctionsPullback_transferUnitOn g s h h']
    exact restrict_pullbackSections g h' hV _
  refine hL.trans (Eq.trans ?_ (logDerivative_of_leibniz u
    (operatorAt v V (hV.trans inf_le_right)) fun a b => hv ⟨V.1, hV.trans inf_le_right⟩ a b).symm)
  refine congrArg ((↑u⁻¹ : Γ(Z.left, V.1)) * ·) ?_
  rw [← vectorField_pullbackSections g c h hv sT, restrictSections_restrictSections]
  refine (v.2.1 ⟨A, le_rfl⟩ ⟨V.1, hV.trans inf_le_right⟩ (hV.trans inf_le_right) _).trans
    (congrArg _ ?_)
  rw [restrict_pullbackSections]
  exact (pullbackSections_restrict g _ le_top s).symm.trans (pullbackSections_top_eq g s _)

private theorem localExtensionComparison_condition :
    logLocal (g.left.appTop s) ≫ @inv _ _ _ _ _ (isIso_localFunctionsPullback g s) ≫
        (transferBimodule g).sheafTensorOnSheaves.map (localExtensionInclusion s) =
      augmentationInclusion Z ≫ oneTensorOne g ≫ (transferBimodule g).sheafTensorOnSheaves.map
        (pushout.inr (logLocal s) (augmentationInclusion X)) :=
  have := isIso_localFunctionsPullback g s
  comparison_condition _ (i := localExtensionInclusion s) pushout.condition
    (augmentationPullback_logLocal g s) (augmentationPullback_comp g)

/-- The extension upstairs in the inverse image of the one downstairs. -/
def localExtensionComparison :
    localExtension (g.left.appTop s) ⟶ transferPullback g (localExtension s) :=
  pushout.desc
    (@inv _ _ _ _ _ (isIso_localFunctionsPullback g s) ≫
      (transferBimodule g).sheafTensorOnSheaves.map (localExtensionInclusion s))
    (oneTensorOne g ≫ (transferBimodule g).sheafTensorOnSheaves.map
      (pushout.inr (logLocal s) (augmentationInclusion X)))
    (localExtensionComparison_condition g s)

theorem localExtensionInclusion_comp_comparison :
    localExtensionInclusion (g.left.appTop s) ≫ localExtensionComparison g s =
      @inv _ _ _ _ _ (isIso_localFunctionsPullback g s) ≫
        (transferBimodule g).sheafTensorOnSheaves.map (localExtensionInclusion s) :=
  pushout.inl_desc _ _ _

theorem localExtensionComparison_comp_evaluation :
    localExtensionComparison g s ≫
        (transferBimodule g).sheafTensorOnSheaves.map (localExtensionEvaluation s) =
      localExtensionEvaluation (g.left.appTop s) ≫ (transferPullbackEvalIso g).inv :=
  have := isIso_localFunctionsPullback g s
  comparison_evaluation _ (w := localExtensionComparison_condition g s) rfl (localSequence s).zero
    (pushout.inr_desc ..) (localSequence _).zero (pushout.inr_desc ..) (transferPullbackEvalIso g)
    (oneTensorOne_evaluationAtOne g)

/-- The comparison of the extensions is invertible. -/
theorem isIso_localExtensionComparison : IsIso (localExtensionComparison g s) :=
  have := isIso_localFunctionsPullback g s
  isIso_of_shortExact_map _ (S := localSequence s) (S' := localSequence (g.left.appTop s)) rfl rfl
    (shortExact_map_transferPullback g (shortExact_localSequence s) (exists_stalk_section s))
    (shortExact_localSequence _) (localExtensionInclusion_comp_comparison g s)
    (localExtensionComparison_comp_evaluation g s)

/-- **The inverse image of the extension by `O[1/s]` is that by `O[1/g^* s]`.** -/
def localExtensionPullback :
    transferPullback g (localExtension s) ⟶ localExtension (g.left.appTop s) :=
  @inv _ _ _ _ _ (isIso_localExtensionComparison g s)

/-- It is compatible with the inclusions. -/
theorem localExtensionPullback_inclusion :
    (transferBimodule g).sheafTensorOnSheaves.map (localExtensionInclusion s) ≫
        localExtensionPullback g s =
      localFunctionsPullback g s ≫ localExtensionInclusion (g.left.appTop s) := by
  have := isIso_localFunctionsPullback g s
  have := isIso_localExtensionComparison g s
  rw [localExtensionPullback, IsIso.comp_inv_eq, Category.assoc,
    localExtensionInclusion_comp_comparison, IsIso.hom_inv_id_assoc]

/-- It is compatible with the evaluations. -/
theorem localExtensionPullback_evaluation :
    localExtensionPullback g s ≫ localExtensionEvaluation (g.left.appTop s) =
      (transferBimodule g).sheafTensorOnSheaves.map (localExtensionEvaluation s) ≫
        transferPullbackEval g := by
  have := isIso_localExtensionComparison g s
  rw [localExtensionPullback, IsIso.inv_comp_eq, ← Category.assoc,
    localExtensionComparison_comp_evaluation, Category.assoc]
  exact ((congrArg (localExtensionEvaluation _ ≫ ·)
    (transferPullbackEvalIso g).inv_hom_id).trans (Category.comp_id _)).symm

end SatakePackage.LanglandsSatake

end
