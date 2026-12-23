import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionMap

/-!
# Inverse images in degree zero of maps, of the functions and of locally split sequences

For a morphism `f : X ⟶ Y` of schemes over a field of characteristic zero with `Y` smooth, the
functor `M ↦ D_{X→Y} ⊗ f⁻¹M` is base change on stalks, naturally in `M`. So it takes the functions
to the functions, by evaluation, and keeps a short exact sequence short exact if its last map has
at every stalk a section linear over the functions.

## Main definitions

* `LanglandsSatake.transferPullbackEval`: the evaluation `D_{X→Y} ⊗ f⁻¹O_Y ⟶ O_X`.
* `LanglandsSatake.transferPullbackEvalIso`: it, as an isomorphism.

## Main results

* `LanglandsSatake.transferPullback_map_transferTensorSection`: the value of an inverse image of a
  map on a section `t ⊗ m`.
* `LanglandsSatake.isIso_transferPullbackEval`: the evaluation is invertible.
* `LanglandsSatake.shortExact_map_transferPullback`: exactness on locally split sequences.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

section General

variable {A B : TopCat.{u}} {g : A ⟶ B} {S : Sheaf (Opens.grothendieckTopology A) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology B) RingCat.{u}} (T : RelativeBimodule g S.obj R.obj)

/-- The inverse image of a map on the section given by an elementary tensor. -/
theorem sheafTensor_map_tensorSection_tmul {M N : SheafOfModules.{u} R} (h : M ⟶ N)
    {W : Opens A} (V : RelativeBimodule.Nhds g W) (t : T.carrier.obj (op W))
    (m : M.val.obj (op V.1)) :
    (T.sheafTensorOnSheaves.map h).val.app (op W) (T.tensorSection M W (T.tmul V t m)) =
      T.tensorSection N W (T.tmul V t (h.val.app (op V.1) m)) :=
  (T.sheafTensor_map_tensorSection h _).trans
    (congrArg (T.tensorSection N W) (T.tensorMapApp_tmul h.val V t m))

/-- The map out of the sheaf `T ⊗ M` given by a map of presheaves. -/
def sheafTensorHom {M : SheafOfModules.{u} R} {N : SheafOfModules.{u} S}
    (φ : T.tensor.obj M.val ⟶ N.val) : T.sheafTensorOnSheaves.obj M ⟶ N :=
  (PresheafOfModules.sheafification (𝟙 S.obj)).map φ ≫
    (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit.app N

/-- It has the values of the map of presheaves. -/
theorem sheafTensorHom_app {M : SheafOfModules.{u} R} {N : SheafOfModules.{u} S}
    (φ : T.tensor.obj M.val ⟶ N.val) {W : Opens A} (z : T.TensorObj M.val W) :
    (sheafTensorHom T φ).val.app (op W) (T.tensorSection M W z) = φ.app (op W) z := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)
  have h₁ := congrArg (fun ψ => ψ.app (op W) z) (adj.unit.naturality φ)
  have h₂ := congrArg (fun ψ => ψ.app (op W) (φ.app (op W) z)) (adj.right_triangle_components N)
  exact (congrArg ((adj.counit.app N).val.app (op W)) h₁.symm).trans h₂

end General

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

section Stalk

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (h : M ⟶ N) (y : Y.left)

/-- The map on stalks of a map of D-modules, linear over the functions near the point. -/
def stalkFunctionMap :
    StalkModule Y M y →ₗ[Y.left.presheaf.stalk y] StalkModule Y N y where
  toFun s := (stalkAb (differentialOperatorSheaf Y) y).map h s
  map_add' _ _ := map_add _ _ _
  map_smul' r s := by
    obtain ⟨U₁, hU₁, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.left.presheaf r
    obtain ⟨U₂, hU₂, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf s
    let U := U₁ ⊓ U₂
    have hy : y ∈ U := ⟨hU₁, hU₂⟩
    rw [← TopCat.Presheaf.germ_res_apply Y.left.presheaf (homOfLE (inf_le_left : U ≤ U₁)) y hy a,
      ← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_right : U ≤ U₂)) y hy m]
    refine Eq.trans (b := (stalkAb (differentialOperatorSheaf Y) y).map h (stalkGerm M U y hy
      (functionSMul M (restrictSections Y (inf_le_left : U ≤ U₁) a)
        (restrictDSection M (inf_le_right : U ≤ U₂) m)))) ?_ ?_
    · refine congrArg _ (Eq.trans ?_ (moduleGerm_smul Y M y hy _ _).symm)
      exact congrArg (fun P : OperatorStalk Y y => P • (show StalkModule Y M y from
        TopCat.Presheaf.germ M.val.presheaf U y hy
          (restrictDSection M (inf_le_right : U ≤ U₂) m))) (stalkCoeff_germ Y y hy _)
    · refine (stalkAb_map_stalkGerm h U y hy _).trans ?_
      refine (congrArg (stalkGerm N U y hy) ((h.val.app (op U)).hom.map_smul _ _)).trans ?_
      refine (moduleGerm_smul Y N y hy _ _).trans ?_
      exact congrArg₂ (fun (P : OperatorStalk Y y) q => P • q) (stalkCoeff_germ Y y hy _).symm
        (stalkAb_map_stalkGerm h U y hy _).symm

end Stalk

section Structure

variable (X) (x : X.left)

/-- The germ of the function `1` in the stalk of the D-module of functions. -/
def stalkOne : StalkModule X (structureModule X) x :=
  moduleGerm X (structureModule X) x (V := ⊤) trivial (1 : Γ(X.left, ⊤))

theorem stalkCoeff_smul_stalkOne {V : X.left.Opens} (hx : x ∈ V) (a : Γ(X.left, V)) :
    stalkCoeff X x (X.left.presheaf.germ V x hx a) • stalkOne X x =
      moduleGerm X (structureModule X) x hx a := by
  rw [stalkCoeff_germ, stalkOne, ← moduleGerm_restrict X (structureModule X) x (V := ⊤) trivial
    (le_top : V ≤ ⊤) hx (1 : Γ(X.left, ⊤))]
  refine (moduleGerm_smul X (structureModule X) x hx _ _).symm.trans (congrArg _ ?_)
  show restrictSections X le_rfl a * restrictSections X le_top (1 : Γ(X.left, ⊤)) = a
  rw [map_one, mul_one, restrictSections_self]

theorem bijective_stalkCoeff_smul_stalkOne :
    Function.Bijective fun b : X.left.presheaf.stalk x => stalkCoeff X x b • stalkOne X x := by
  constructor
  · intro b b' hb
    obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf b
    obtain ⟨U', hU', a', rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf b'
    have he : moduleGerm X (structureModule X) x hU a =
        moduleGerm X (structureModule X) x hU' a' :=
      (stalkCoeff_smul_stalkOne X x hU a).symm.trans
        (hb.trans (stalkCoeff_smul_stalkOne X x hU' a'))
    obtain ⟨W, hxW, i, j, hij⟩ :=
      TopCat.Presheaf.germ_eq (structureModule X).val.presheaf x hU hU' a a' he
    refine (TopCat.Presheaf.germ_res_apply X.left.presheaf i x hxW a).symm.trans ?_
    refine Eq.trans ?_ (TopCat.Presheaf.germ_res_apply X.left.presheaf j x hxW a')
    exact congrArg _ hij
  · intro t
    obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq (structureModule X).val.presheaf t
    exact ⟨X.left.presheaf.germ U x hU a, stalkCoeff_smul_stalkOne X x hU a⟩

/-- The stalk of the D-module of functions is the ring of functions near the point. -/
def stalkStructureEquiv :
    X.left.presheaf.stalk x ≃ₗ[X.left.presheaf.stalk x] StalkModule X (structureModule X) x :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (stalkOne X x))
    (bijective_stalkCoeff_smul_stalkOne X x)

end Structure

variable (f : X ⟶ Y)

section Sections

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (h : M ⟶ N)

/-- The inverse image of a map takes `t ⊗ m` to `t ⊗ h m`. -/
theorem transferPullback_map_transferTensorSection {W : X.left.Opens} {V : Y.left.Opens}
    (hW : W ≤ f.left ⁻¹ᵁ V) (t : (functionSetting f).operators W) (m : DSections M V) :
    ((transferBimodule f).sheafTensorOnSheaves.map h).val.app (op W)
        (transferTensorSection f M hW t m) =
      transferTensorSection f N hW t (h.val.app (op V) m) :=
  sheafTensor_map_tensorSection_tmul (transferBimodule f) h ⟨V, hW⟩ t m

theorem transferPullback_map_transferUnitOn {W : X.left.Opens} {V : Y.left.Opens}
    (hW : W ≤ f.left ⁻¹ᵁ V) (m : DSections M V) :
    ((transferBimodule f).sheafTensorOnSheaves.map h).val.app (op W)
        (transferUnitOn f M hW m) = transferUnitOn f N hW (h.val.app (op V) m) :=
  transferPullback_map_transferTensorSection f h hW _ m

end Sections

/-- The evaluation of `D_{X→Y} ⊗ f⁻¹O_Y` in `O_X`. -/
def transferPullbackEval : transferPullback f (structureModule Y) ⟶ structureModule X :=
  sheafTensorHom (transferBimodule f) (transferEvalHom f)

/-- On `1 ⊗ a` the evaluation is the pullback of `a`. -/
theorem transferPullbackEval_transferUnitOn {W : X.left.Opens} {V : Y.left.Opens}
    (hW : W ≤ f.left ⁻¹ᵁ V) (a : Γ(Y.left, V)) :
    (transferPullbackEval f).val.app (op W) (transferUnitOn f (structureModule Y) hW a) =
      pullbackSections f hW a :=
  (sheafTensorHom_app (transferBimodule f) (transferEvalHom f) ((transferBimodule f).tmul
    (M := (structureModule Y).val) ⟨V, hW⟩ (pullbackOperator f W) a)).trans
      (transferEval_tmul f ⟨V, hW⟩ (pullbackOperator f W) a)

variable [CharZero k] [Smooth Y.hom]

section BaseChange

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (h : M ⟶ N) (x : X.left)

/-- On stalks the inverse image of a map is its base change. -/
theorem stalkAb_map_transferPullback_stalkBaseChange :
    letI := (f.left.stalkMap x).hom.toAlgebra
    ∀ w : X.left.presheaf.stalk x ⊗[Y.left.presheaf.stalk (f.left x)]
        StalkModule Y M (f.left x),
      (stalkAb (differentialOperatorSheaf X) x).map
          ((transferBimodule f).sheafTensorOnSheaves.map h)
          ((transferUnit f M).stalkBaseChange x w) =
        (transferUnit f N).stalkBaseChange x ((stalkFunctionMap h (f.left x)).lTensor _ w) := by
  intro w
  let := (f.left.stalkMap x).hom.toAlgebra
  induction w using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact map_zero ((stalkAb (differentialOperatorSheaf X) x).map
      ((transferBimodule f).sheafTensorOnSheaves.map h)).hom
  | add a b ha hb =>
    simp only [map_add]
    exact (map_add ((stalkAb (differentialOperatorSheaf X) x).map
      ((transferBimodule f).sheafTensorOnSheaves.map h)).hom _ _).trans (congrArg₂ (· + ·) ha hb)
  | tmul b y =>
    obtain ⟨U₁, hU₁, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf b
    obtain ⟨V, hV, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
    let W : X.left.Opens := U₁ ⊓ f.left ⁻¹ᵁ V
    have hx : x ∈ W := ⟨hU₁, hV⟩
    rw [← TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (inf_le_left : W ≤ U₁)) x hx s,
      LinearMap.lTensor_tmul]
    have hsec : ∀ (L : SheafOfModules.{u} (differentialOperatorSheaf Y)) (l : DSections L V),
        (transferUnit f L).stalkHom x (TopCat.Presheaf.germ L.val.presheaf V (f.left x) hV l) =
          moduleGerm X (transferPullback f L) x hx (transferUnitOn f L inf_le_right l) :=
      fun L l => ((transferUnit f L).stalkHom_germ x hV l).trans
        ((moduleGerm_restrict X (transferPullback f L) x (V := f.left ⁻¹ᵁ V) hV
          (inf_le_right : W ≤ _) hx _).symm.trans (congrArg _
            (restrict_transferUnitOn f L le_rfl inf_le_right l)))
    have hM : stalkFunctionMap h (f.left x)
          (TopCat.Presheaf.germ M.val.presheaf V (f.left x) hV m) =
        TopCat.Presheaf.germ N.val.presheaf V (f.left x) hV (h.val.app (op V) m) :=
      stalkAb_map_stalkGerm h V (f.left x) hV m
    rw [DModuleMap.stalkBaseChange_tmul, DModuleMap.stalkBaseChange_tmul, hM, stalkCoeff_germ]
    refine (congrArg _ ((congrArg (operatorGerm X x hx _ • ·) (hsec M m)).trans
      (moduleGerm_smul X (transferPullback f M) x hx _ _).symm)).trans ?_
    refine Eq.trans ?_ ((congrArg (operatorGerm X x hx _ • ·) (hsec N _)).trans
      (moduleGerm_smul X (transferPullback f N) x hx _ _).symm).symm
    refine (stalkAb_map_stalkGerm _ W x hx _).trans (congrArg (moduleGerm X _ x hx) ?_)
    refine
      ((((transferBimodule f).sheafTensorOnSheaves.map h).val.app (op W)).hom.map_smul _ _).trans
      ?_
    exact congrArg _ (transferPullback_map_transferUnitOn f h inf_le_right m)

/-- If a map is bijective on the stalk at `f x`, so is its inverse image on the stalk at `x`. -/
theorem isIso_stalkAb_map_transferPullback
    (hh : Function.Bijective (stalkFunctionMap h (f.left x))) :
    IsIso ((stalkAb (differentialOperatorSheaf X) x).map
      ((transferBimodule f).sheafTensorOnSheaves.map h)) := by
  let := (f.left.stalkMap x).hom.toAlgebra
  rw [ConcreteCategory.isIso_iff_bijective]
  have hN := bijective_stalkBaseChange_transferUnit f N x
  have hM := bijective_stalkBaseChange_transferUnit f M x
  have hl : Function.Bijective
      ((stalkFunctionMap h (f.left x)).lTensor (X.left.presheaf.stalk x)) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Y.left.presheaf.stalk (f.left x)) _)
      (LinearEquiv.ofBijective _ hh)).bijective
  refine (Function.Bijective.of_comp_iff _ hM).1 ?_
  exact Eq.mpr (congrArg Function.Bijective
    (funext (stalkAb_map_transferPullback_stalkBaseChange f h x))) (hN.comp hl)

/-- If a map has at the stalk at `f x` a left inverse linear over the functions, its inverse image
is injective on the stalk at `x`. -/
theorem injective_stalkAb_map_transferPullback
    (r : StalkModule Y N (f.left x) →ₗ[Y.left.presheaf.stalk (f.left x)]
      StalkModule Y M (f.left x)) (hr : r ∘ₗ stalkFunctionMap h (f.left x) = LinearMap.id) :
    Function.Injective ((stalkAb (differentialOperatorSheaf X) x).map
      ((transferBimodule f).sheafTensorOnSheaves.map h)) := by
  let := (f.left.stalkMap x).hom.toAlgebra
  intro a b hab
  obtain ⟨a, rfl⟩ := (bijective_stalkBaseChange_transferUnit f M x).2 a
  obtain ⟨b, rfl⟩ := (bijective_stalkBaseChange_transferUnit f M x).2 b
  rw [stalkAb_map_transferPullback_stalkBaseChange, stalkAb_map_transferPullback_stalkBaseChange]
    at hab
  have hi : Function.LeftInverse (r.lTensor (X.left.presheaf.stalk x))
      ((stalkFunctionMap h (f.left x)).lTensor _) := fun w => by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
      LinearMap.id_apply]
  exact congrArg _ (hi.injective ((bijective_stalkBaseChange_transferUnit f N x).1 hab))

end BaseChange

/-- **Evaluation identifies `D_{X→Y} ⊗ f⁻¹O_Y` with `O_X`.** -/
theorem isIso_transferPullbackEval : IsIso (transferPullbackEval f) := by
  refine isIso_of_stalkAb _ fun x => ?_
  let := (f.left.stalkMap x).hom.toAlgebra
  rw [ConcreteCategory.isIso_iff_bijective]
  refine (Function.Bijective.of_comp_iff _
    (bijective_stalkBaseChange_transferUnit f (structureModule Y) x)).1 ?_
  have hone : ((stalkAb (differentialOperatorSheaf X) x).map (transferPullbackEval f))
      ((transferUnit f (structureModule Y)).stalkHom x (stalkOne Y (f.left x))) = stalkOne X x := by
    refine (congrArg _ ((transferUnit f (structureModule Y)).stalkHom_germ x (U := ⊤) trivial
      _)).trans ?_
    refine (stalkAb_map_stalkGerm _ (f.left ⁻¹ᵁ ⊤) x trivial _).trans ?_
    refine congrArg (moduleGerm X (structureModule X) x (V := ⊤) trivial) ?_
    exact (transferPullbackEval_transferUnitOn f le_rfl (1 : Γ(Y.left, ⊤))).trans
      (map_one (pullbackSections f (le_refl (f.left ⁻¹ᵁ ⊤))))
  let e : X.left.presheaf.stalk x ≃ X.left.presheaf.stalk x ⊗[Y.left.presheaf.stalk (f.left x)]
      StalkModule Y (structureModule Y) (f.left x) :=
    ((TensorProduct.rid _ _).symm.trans (TensorProduct.congr (LinearEquiv.refl _ _)
      (stalkStructureEquiv Y (f.left x)))).toEquiv
  refine (Function.Bijective.of_comp_iff _ e.bijective).1 ?_
  refine Eq.mpr (congrArg Function.Bijective (funext fun b => ?_))
    (bijective_stalkCoeff_smul_stalkOne X x)
  show (stalkAb _ x).map (transferPullbackEval f) ((transferUnit f _).stalkBaseChange x (e b)) = _
  have he : e b = b ⊗ₜ[Y.left.presheaf.stalk (f.left x)] stalkOne Y (f.left x) := by
    simp [e, stalkStructureEquiv]
    exact congrArg _ (LinearMap.toSpanSingleton_apply_one _ _ _)
  rw [he, DModuleMap.stalkBaseChange_tmul]
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf b
  obtain ⟨W, hW, t, ht⟩ := TopCat.Presheaf.exists_germ_eq
    (transferPullback f (structureModule Y)).val.presheaf
    ((transferUnit f (structureModule Y)).stalkHom x (stalkOne Y (f.left x)))
  have hUW : x ∈ U ⊓ W := ⟨hU, hW⟩
  rw [← hone, ← ht, stalkCoeff_germ, ← operatorGerm_restrict X x hU (inf_le_left : U ⊓ W ≤ U)
    hUW, ← TopCat.Presheaf.germ_res_apply (transferPullback f (structureModule Y)).val.presheaf
    (homOfLE (inf_le_right : U ⊓ W ≤ W)) x hUW t]
  refine (congrArg _ (moduleGerm_smul X _ x hUW _ _).symm).trans ?_
  refine (stalkAb_map_stalkGerm _ (U ⊓ W) x hUW _).trans ?_
  refine (congrArg _ (((transferPullbackEval f).val.app (op (U ⊓ W))).hom.map_smul _ _)).trans ?_
  refine (moduleGerm_smul X _ x hUW _ _).trans ?_
  exact congrArg _ (stalkAb_map_stalkGerm (transferPullbackEval f) (U ⊓ W) x hUW _).symm

/-- The inverse image of the functions in degree zero is the functions. -/
def transferPullbackEvalIso : transferPullback f (structureModule Y) ≅ structureModule X :=
  @asIso _ _ _ _ (transferPullbackEval f) (isIso_transferPullbackEval f)

/-- **The inverse image keeps short exact a sequence whose last map has at every stalk a section
linear over the functions.** -/
theorem shortExact_map_transferPullback {S : ShortComplex (SheafOfModules.{u}
      (differentialOperatorSheaf Y))} (hS : S.ShortExact)
    (hs : ∀ y, ∃ s : StalkModule Y S.X₃ y →ₗ[Y.left.presheaf.stalk y] StalkModule Y S.X₂ y,
      stalkFunctionMap S.g y ∘ₗ s = LinearMap.id) :
    (S.map (transferBimodule f).sheafTensorOnSheaves).ShortExact := by
  let F := (transferBimodule f).sheafTensorOnSheaves
  have hm : Mono (F.map S.f) := by
    refine Preadditive.mono_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => ?_
    obtain ⟨s, hs⟩ := hs (f.left x)
    have hx := hS.map_of_exact (stalkAb (differentialOperatorSheaf Y) (f.left x))
    have hinj : Function.Injective (stalkFunctionMap S.f (f.left x)) :=
      (AddCommGrpCat.mono_iff_injective _).1 hx.mono_f
    have hex : Function.Exact (stalkFunctionMap S.f (f.left x)) (stalkFunctionMap S.g (f.left x)) :=
      (ShortComplex.ab_exact_iff_function_exact _).1 hx.exact
    obtain ⟨l, hl⟩ := ((hex.split_tfae hinj
      (Function.RightInverse.surjective (g := s) fun t => LinearMap.congr_fun hs t)).out 0 1).1
      (show ∃ l, stalkFunctionMap S.g (f.left x) ∘ₗ l = LinearMap.id from ⟨s, hs⟩)
    have hi := injective_stalkAb_map_transferPullback f S.f x l hl
    have := (AddCommGrpCat.mono_iff_injective ((stalkAb (differentialOperatorSheaf X) x).map
      (F.map S.f))).2 hi
    rw [Functor.map_zero, ← cancel_mono ((stalkAb (differentialOperatorSheaf X) x).map (F.map S.f)),
      zero_comp, ← Functor.map_comp, hg, Functor.map_zero]
  have := hS.epi_g
  have : F.IsLeftAdjoint := (transferBimodule f).sheafTensorAdjunction.isLeftAdjoint
  have : PreservesFiniteColimits F := inferInstance
  exact ShortComplex.ShortExact.mk' (hS.exact.map_of_epi_of_preservesCokernel F inferInstance
    inferInstance) hm (inferInstanceAs (Epi (F.map S.g)))

end SatakePackage.LanglandsSatake
