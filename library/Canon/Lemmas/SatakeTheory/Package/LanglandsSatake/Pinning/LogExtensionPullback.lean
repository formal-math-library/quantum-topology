import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Locality
import Canon.Lemmas.LanglandsSatake.Pinning.SupportedGlue
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.ChernClass.FrameSplitting
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.AugmentationPullback

/-!
# The inverse image of the logarithmic extension of a line bundle

Let `f : X ⟶ Y` be a morphism of smooth schemes, `L` and `L'` line bundles on `Y` and `X` and
`φ : L ⟶ f_* L'` a map that takes frames to frames. Then the logarithmic extension of `L` stays
exact under inverse image, and that of `L'` maps to it: over the preimage of an open with a frame
both are split, and the transitions correspond by the chain rule for `dlog`.

## Main results

* `LanglandsSatake.shortExact_map_logSequence`: exactness.
* `LanglandsSatake.exists_logSequence_hom`: the map of the extensions.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands SatakePackage.ClassicalLanglands LanglandsStatement SheafOfModules

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom]

/-- **The inverse image keeps the logarithmic extension of a line bundle short exact.** -/
theorem shortExact_map_logSequence {L : Y.left.Modules} (hL : HasFrames L) :
    ((logSequence Y L).map (transferBimodule f).sheafTensorOnSheaves).ShortExact := by
  refine shortExact_map_transferPullback f (logSequence_shortExact Y L hL) fun y => ?_
  obtain ⟨U, hy, e, he⟩ := hL y
  have hι : Function.Bijective
      (stalkFunctionMap (sectionsSupportedInι (augmentationIdeal Y) U) y) :=
    (ConcreteCategory.isIso_iff_bijective _).1
      (isIso_stalkAb_sectionsSupportedInι (augmentationIdeal Y) hy)
  refine ⟨stalkFunctionMap (frameSplitting he) y ∘ₗ (LinearEquiv.ofBijective _ hι).symm.toLinearMap,
    LinearMap.ext fun t => ?_⟩
  obtain ⟨s, rfl⟩ := (LinearEquiv.ofBijective _ hι).surjective t
  show stalkFunctionMap (logExtensionToAugmentation Y L) y (stalkFunctionMap (frameSplitting he) y
    ((LinearEquiv.ofBijective _ hι).symm ((LinearEquiv.ofBijective _ hι) s))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (ConcreteCategory.congr_hom (((stalkAb (differentialOperatorSheaf Y) y).map_comp
    (frameSplitting he) (logExtensionToAugmentation Y L)).symm.trans
      (congrArg _ (frameSplitting_comp he))) s)

section Supported

variable (U : Y.left.Opens)

theorem isIso_stalkAb_map_sectionsSupportedInι {x : X.left} (hx : x ∈ f.left ⁻¹ᵁ U) :
    IsIso ((stalkAb (differentialOperatorSheaf X) x).map
      ((transferBimodule f).sheafTensorOnSheaves.map
        (sectionsSupportedInι (augmentationIdeal Y) U))) :=
  isIso_stalkAb_map_transferPullback f _ x ((ConcreteCategory.isIso_iff_bijective _).1
    (isIso_stalkAb_sectionsSupportedInι (augmentationIdeal Y) (U := U) (x := f.left x) hx))

instance mono_map_sectionsSupportedInι : Mono ((transferBimodule f).sheafTensorOnSheaves.map
    (sectionsSupportedInι (augmentationIdeal Y) U)) := by
  refine Preadditive.mono_of_cancel_zero _ fun g hg => hom_ext_stalkAb fun x => ?_
  have : Mono ((stalkAb (differentialOperatorSheaf X) x).map
      ((transferBimodule f).sheafTensorOnSheaves.map
        (sectionsSupportedInι (augmentationIdeal Y) U))) := by
    by_cases hx : x ∈ f.left ⁻¹ᵁ U
    · have := isIso_stalkAb_map_sectionsSupportedInι f U hx
      infer_instance
    · have :
          Subsingleton (StalkModule Y (sectionsSupportedIn (augmentationIdeal Y) U) (f.left x)) :=
        AddCommGrpCat.subsingleton_of_isZero
          (isZero_stalkAb_sectionsSupportedIn (augmentationIdeal Y) (U := U) (x := f.left x) hx)
      exact (AddCommGrpCat.mono_iff_injective _).2 (injective_stalkAb_map_transferPullback f _ x 0
        (LinearMap.ext fun _ => Subsingleton.elim _ _))
  rw [Functor.map_zero, ← cancel_mono ((stalkAb (differentialOperatorSheaf X) x).map
    ((transferBimodule f).sheafTensorOnSheaves.map
      (sectionsSupportedInι (augmentationIdeal Y) U))), zero_comp, ← Functor.map_comp, hg,
    Functor.map_zero]

variable {W : X.left.Opens} (hW : W ≤ f.left ⁻¹ᵁ U)

include hW in
theorem isIso_sectionsSupportedInMap_map_ι : IsIso (sectionsSupportedInMap
    ((transferBimodule f).sheafTensorOnSheaves.map
      (sectionsSupportedInι (augmentationIdeal Y) U)) W) :=
  isIso_sectionsSupportedInMap_of_stalks _ fun _ hx =>
    isIso_stalkAb_map_sectionsSupportedInι f U (hW hx)

/-- The chain rule map on the operators supported in an open over `U`, with values in the inverse
image of those supported in `U`. -/
def supportedPullback : sectionsSupportedIn (augmentationIdeal X) W ⟶
    transferPullback f (sectionsSupportedIn (augmentationIdeal Y) U) :=
  sectionsSupportedInMap (augmentationPullback f) _ ≫
    @inv _ _ _ _ _ (isIso_sectionsSupportedInMap_map_ι f U hW) ≫ sectionsSupportedInι _ _

theorem supportedPullback_comp :
    supportedPullback f U hW ≫ (transferBimodule f).sheafTensorOnSheaves.map
        (sectionsSupportedInι (augmentationIdeal Y) U) =
      sectionsSupportedInι (augmentationIdeal X) W ≫ augmentationPullback f := by
  have := isIso_sectionsSupportedInMap_map_ι f U hW
  rw [supportedPullback, Category.assoc, Category.assoc, ← sectionsSupportedInMap_ι,
    IsIso.inv_hom_id_assoc, sectionsSupportedInMap_ι]

/-- The chain rule map on smaller opens. -/
theorem commSq_supportedPullback {V : Y.left.Opens} (h : U ≤ V) {W' : X.left.Opens} (h' : W ≤ W')
    (hV : W' ≤ f.left ⁻¹ᵁ V) :
    CommSq (sectionsSupportedInOfLE (augmentationIdeal X) h') (supportedPullback f U hW)
      (supportedPullback f V hV) ((transferBimodule f).sheafTensorOnSheaves.map
        (sectionsSupportedInOfLE (augmentationIdeal Y) h)) := ⟨by
  rw [← cancel_mono ((transferBimodule f).sheafTensorOnSheaves.map
    (sectionsSupportedInι (augmentationIdeal Y) V)), Category.assoc, supportedPullback_comp,
    ← Category.assoc, sectionsSupportedInOfLE_ι, Category.assoc, ← Functor.map_comp,
    sectionsSupportedInOfLE_ι, supportedPullback_comp]⟩

/-- The chain rule for the operators supported in an open: `z l` is the `l`-th coordinate vector
field of a chart below. -/
theorem supportedPullback_vectorField {T : Y.left.Opens} (hT : IsAffineOpen T) {n : ℕ}
    (c : CoordinateSystem k Γ(Y.left, T) (Fin n)) {A : X.left.Opens}
    (h : A ≤ f.left ⁻¹ᵁ T) (hA : A ≤ W) {v : differentialOperatorsOn X A}
    (hv : IsVectorField v) {z : Fin n → DSections (sectionsSupportedIn (augmentationIdeal Y) U) T}
    (hz : ∀ l, (sectionsSupportedInι (augmentationIdeal Y) U).val.app (op T) (z l) =
      (⟨(differentialFrameOn Y hT c).op l, mem_augmentationSections_of_isVectorField
        fun V => isVectorField_restrictOperators_op hT c (le_refl T) l V⟩ :
          augmentationSections Y T)) :
    (supportedPullback f U hW).val.app (op A) (vectorFieldSection hA hv) =
      ∑ l, functionSMul (transferPullback f (sectionsSupportedIn (augmentationIdeal Y) U))
        (v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l)))
        (transferUnitOn f (sectionsSupportedIn (augmentationIdeal Y) U) h (z l)) := by
  let j := (transferBimodule f).sheafTensorOnSheaves.map
    (sectionsSupportedInι (augmentationIdeal Y) U)
  refine app_injective_of_mono j A ?_
  refine (congrArg (fun ψ : sectionsSupportedIn (augmentationIdeal X) W ⟶
      transferPullback f (augmentationIdeal Y) => ψ.val.app (op A) (vectorFieldSection hA hv))
    (supportedPullback_comp f U hW)).trans ?_
  refine (augmentationPullback_vectorField f hT c h hv).trans ?_
  refine Eq.trans ?_ (map_sum (j.val.app (op A)).hom _ _).symm
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Eq.trans ?_ ((j.val.app (op A)).hom.map_smul
    (mulOn X A (v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l))))
    (transferUnitOn f (sectionsSupportedIn (augmentationIdeal Y) U) h (z l))).symm
  exact congrArg (functionSMul (transferPullback f (augmentationIdeal Y))
      (v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l))))
    ((congrArg (transferUnitOn f (augmentationIdeal Y) h) (hz l).symm).trans
      (transferPullback_map_transferUnitOn f (sectionsSupportedInι (augmentationIdeal Y) U) h
        (z l)).symm)

omit [CharZero k] [Smooth Y.hom] in
/-- The values in the functions of a combination of pulled back sections. -/
theorem map_eval_sum {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (t : M ⟶ structureModule Y) {T : Y.left.Opens} {A : X.left.Opens} (h : A ≤ f.left ⁻¹ᵁ T) {n : ℕ}
    (a : Fin n → Γ(X.left, A)) (z : Fin n → DSections M T) :
    ((transferBimodule f).sheafTensorOnSheaves.map t ≫ transferPullbackEval f).val.app (op A)
        (∑ l, functionSMul (transferPullback f M) (a l) (transferUnitOn f M h (z l))) =
      (∑ l, a l * pullbackSections f h (t.val.app (op T) (z l)) : Γ(X.left, A)) := by
  let E := (transferBimodule f).sheafTensorOnSheaves.map t ≫ transferPullbackEval f
  refine (map_sum (E.val.app (op A)).hom _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
  refine ((E.val.app (op A)).hom.map_smul _ _).trans ?_
  have hE : E.val.app (op A) (transferUnitOn f M h (z l)) =
      pullbackSections f h (t.val.app (op T) (z l)) :=
    (congrArg ((transferPullbackEval f).val.app (op A))
      (transferPullback_map_transferUnitOn f t h (z l))).trans
        (transferPullbackEval_transferUnitOn f h _)
  refine (congrArg _ hE).trans ?_
  exact congrArg (· * pullbackSections f h (t.val.app (op T) (z l)))
      (restrictSections_self X _ (a l))

/-- The values in the functions of the chain rule map, followed by a map `t`. -/
theorem eval_supportedPullback_vectorField {T : Y.left.Opens} (hT : IsAffineOpen T) {n : ℕ}
    (c : CoordinateSystem k Γ(Y.left, T) (Fin n)) (hTU : T ≤ U) {A : X.left.Opens}
    (h : A ≤ f.left ⁻¹ᵁ T) (hA : A ≤ W) {v : differentialOperatorsOn X A} (hv : IsVectorField v)
    {t : sectionsSupportedIn (augmentationIdeal Y) U ⟶ structureModule Y}
    {b : Fin n → Γ(Y.left, T)} (hb : ∀ l, t.val.app (op T)
      (vectorFieldSection hTU (v := (differentialFrameOn Y hT c).op l) fun V =>
        isVectorField_restrictOperators_op hT c (le_refl T) l V) = b l) :
    ((supportedPullback f U hW ≫ (transferBimodule f).sheafTensorOnSheaves.map t) ≫
        (transferPullbackEvalIso f).hom).val.app (op A) (vectorFieldSection hA hv) =
      ∑ l, (v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l)) : Γ(X.left, A)) *
        pullbackSections f h (b l) := by
  let z : Fin n → DSections (sectionsSupportedIn (augmentationIdeal Y) U) T := fun l =>
    vectorFieldSection hTU (v := (differentialFrameOn Y hT c).op l) fun V =>
      isVectorField_restrictOperators_op hT c (le_refl T) l V
  refine ((congrArg (((transferBimodule f).sheafTensorOnSheaves.map t ≫
    transferPullbackEval f).val.app (op A)) (supportedPullback_vectorField f U hW hT c h hA hv
      (z := z) fun l => rfl)).trans (map_eval_sum f t h _ z)).trans ?_
  exact Finset.sum_congr rfl fun l _ => congrArg (fun x : Γ(Y.left, T) =>
    (v.1 ⟨A, le_rfl⟩ (pullbackSections f h (c.coord l)) : Γ(X.left, A)) * pullbackSections f h x)
    (hb l)

end Supported

variable {L : Y.left.Modules} {L' : X.left.Modules}
  (φ : L ⟶ (Scheme.Modules.pushforward f.left).obj L')

omit [Smooth Y.hom] [CharZero k] in
/-- A change of frame below gives the change of frame above by the pulled back function. -/
theorem map_frame_eq_smul {U V T : Y.left.Opens} {eU : Γ(L, U)} {eV : Γ(L, V)} (hTU : T ≤ U)
    (hTV : T ≤ V) (g : Γ(Y.left, T))
    (hg : L.presheaf.map (homOfLE hTV).op eV = g • L.presheaf.map (homOfLE hTU).op eU)
    {A : X.left.Opens} (h : A ≤ f.left ⁻¹ᵁ T) (hAU : A ≤ f.left ⁻¹ᵁ U) (hAV : A ≤ f.left ⁻¹ᵁ V) :
    L'.presheaf.map (homOfLE hAV).op (φ.app V eV) =
      pullbackSections f h g • L'.presheaf.map (homOfLE hAU).op (φ.app U eU) := by
  have hnat : ∀ {W : Y.left.Opens} (hT : T ≤ W) (hA : A ≤ f.left ⁻¹ᵁ W) (z : Γ(L, W)),
      L'.presheaf.map (homOfLE hA).op (φ.app W z) =
        L'.presheaf.map (homOfLE h).op (φ.app T (L.presheaf.map (homOfLE hT).op z)) := by
    intro W hT hA z
    refine Eq.trans ?_ (congrArg (L'.presheaf.map (homOfLE h).op)
      (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hT).op) z)).symm
    exact (map_map_sections ((Opens.map f.left.base).map (homOfLE hT)).le h (φ.app W z)).symm
  rw [hnat hTV hAV eV, hnat hTU hAU eU, hg]
  refine (congrArg (L'.presheaf.map (homOfLE h).op) (Scheme.Modules.Hom.app_smul φ g _)).trans ?_
  refine (Scheme.Modules.map_smul L' (homOfLE h) ((f.left.app T).hom g) _).trans ?_
  rfl

variable [Smooth X.hom]

omit [Smooth Y.hom] [Smooth X.hom] in
/-- On a vector field the transition of two frames is the logarithmic derivative. -/
theorem frameTransition_vectorField (hL' : HasFrames L') {U V : X.left.Opens} {e : Γ(L', U)}
    {e' : Γ(L', V)} (he : IsFrame L' e) (he' : IsFrame L' e') {T : X.left.Opens}
    (hT : IsAffineOpen T) (hTle : T ≤ U ⊓ V) (g : Γ(X.left, T)ˣ)
    (hg : L'.presheaf.map (homOfLE (hTle.trans inf_le_right)).op e' =
      (g : Γ(X.left, T)) • L'.presheaf.map (homOfLE (hTle.trans inf_le_left)).op e)
    {v : differentialOperatorsOn X T} (hv : IsVectorField v) :
    (frameTransition he hL' he').val.app (op T) (vectorFieldSection hTle hv) =
      (↑g⁻¹ : Γ(X.left, T)) * v.1 ⟨T, le_rfl⟩ (g : Γ(X.left, T)) := by
  obtain ⟨W, rfl⟩ : ∃ W : X.left.affineOpens, W.1 = T := ⟨⟨T, hT⟩, rfl⟩
  exact (frameTransition_app he hL' he' W hTle g hg _).trans
    (logDerivative_of_leibniz g _ fun p q => hv ⟨W.1, le_rfl⟩ p q)

/-- **The transition of two frames pulls back to that of their images.** -/
theorem supportedPullback_frameTransition (hL : HasFrames L) (hL' : HasFrames L')
    {U V : Y.left.Opens} {eU : Γ(L, U)} {eV : Γ(L, V)} (heU : IsFrame L eU) (heV : IsFrame L eV)
    {U' V' : X.left.Opens} (hU' : U' ≤ f.left ⁻¹ᵁ U) (hV' : V' ≤ f.left ⁻¹ᵁ V) {eU' : Γ(L', U')}
    {eV' : Γ(L', V')} (hU : L'.presheaf.map (homOfLE hU').op (φ.app U eU) = eU')
    (hV : L'.presheaf.map (homOfLE hV').op (φ.app V eV) = eV') (heU' : IsFrame L' eU')
    (heV' : IsFrame L' eV') :
    CommSq (supportedPullback f _ (by exact fun _ h => ⟨hU' h.1, hV' h.2⟩))
      (frameTransition heU' hL' heV')
      ((transferBimodule f).sheafTensorOnSheaves.map (frameTransition heU hL heV))
      (transferPullbackEvalIso f).inv := by
  subst hU hV
  refine ⟨(Iso.eq_comp_inv _).2 ?_⟩
  refine augmentation_hom_ext fun x hx => ?_
  obtain ⟨T, hxT, hTle, hT, n, ⟨c⟩⟩ :=
    exists_coordinateSystem_le (Y := Y) (show f.left x ∈ U ⊓ V from ⟨hU' hx.1, hV' hx.2⟩)
  refine ⟨f.left ⁻¹ᵁ T, hxT, fun A hA h hAW v hv => ?_⟩
  obtain ⟨g, hg⟩ := IsFrame.exists_unit (heU.map (hTle.trans inf_le_left))
    (heV.map (hTle.trans inf_le_right))
  let g' : Γ(X.left, A)ˣ := Units.map (pullbackSections f h : Γ(Y.left, T) →* Γ(X.left, A)) g
  have hg' := map_frame_eq_smul f φ (hTle.trans inf_le_left) (hTle.trans inf_le_right)
    (g : Γ(Y.left, T)) hg h (fun _ hy => hU' (hAW hy).1) (fun _ hy => hV' (hAW hy).2)
  have hg'' := (map_map_sections hV' (hAW.trans inf_le_right) (φ.app V eV)).trans
    (hg'.trans (congrArg (pullbackSections f h (g : Γ(Y.left, T)) • ·)
      (map_map_sections hU' (hAW.trans inf_le_left) (φ.app U eU)).symm))
  have hb := fun l => (frameTransition_vectorField hL heU heV hT hTle g hg (fun W =>
    isVectorField_restrictOperators_op hT c (le_refl T) l W)).trans
      (congrArg ((↑g⁻¹ : Γ(Y.left, T)) * ·) (differentialFrameOn_op_apply Y hT c l _))
  refine (eval_supportedPullback_vectorField f _ (by exact fun _ h => ⟨hU' h.1, hV' h.2⟩) hT c
    (by exact hTle) h hAW hv (t := frameTransition heU hL heV) hb).trans ?_
  refine Eq.trans ?_ (frameTransition_vectorField hL' heU' heV' hA hAW g' hg'' hv).symm
  refine Eq.trans ?_ (congrArg ((↑g'⁻¹ : Γ(X.left, A)) * ·)
    (vectorField_pullbackSections f c h hv (g : Γ(Y.left, T)))).symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  exact mul_left_comm (G := Γ(X.left, A)) _ _ _

section Transition

variable {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D] [Preadditive D]

/-- The map `t` is the transition between `a` and `b`: followed by `c` it is their difference on
`S`. -/
def IsTransition {S S₁ S₂ O E : C} (t : S ⟶ O) (c : O ⟶ E) (i : S ⟶ S₁) (a : S₁ ⟶ E) (j : S ⟶ S₂)
    (b : S₂ ⟶ E) : Prop :=
  t ≫ c = i ≫ a - j ≫ b

theorem isTransition_of_eq {S S₁ S₂ O E : C} {t : S ⟶ O} {c : O ⟶ E} {i : S ⟶ S₁} {a : S₁ ⟶ E}
    {j : S ⟶ S₂} {b : S₂ ⟶ E} (h : t ≫ c = i ≫ a - j ≫ b) : IsTransition t c i a j b :=
  h

/-- The transition of two lifts along the image of a functor. -/
theorem IsTransition.map (F : C ⥤ D) [F.Additive] {P P₁ P₂ O' : D} {S S₁ S₂ E O : C}
    {p : P ⟶ F.obj S} {i : S ⟶ S₁} {j : S ⟶ S₂} {a : S₁ ⟶ E} {b : S₂ ⟶ E} {l₁ : P ⟶ P₁}
    {p₁ : P₁ ⟶ F.obj S₁} {l₂ : P ⟶ P₂} {p₂ : P₂ ⟶ F.obj S₂} {t : S ⟶ O} {c : O ⟶ E}
    (h : IsTransition t c i a j b) (h₁ : CommSq l₁ p p₁ (F.map i)) (h₂ : CommSq l₂ p p₂ (F.map j))
    {t' : P ⟶ O'} {e : O' ⟶ F.obj O} (ht : CommSq p t' (F.map t) e) :
    IsTransition t' (e ≫ F.map c) l₁ (p₁ ≫ F.map a) l₂ (p₂ ≫ F.map b) := by
  rw [IsTransition, reassoc_of% h₁.w, reassoc_of% h₂.w, ← Preadditive.comp_sub, ← F.map_comp,
    ← F.map_comp, ← F.map_sub, ← h, F.map_comp, reassoc_of% ht.w]

end Transition

/-- **The lifts at two frames differ by their transition, upstairs as downstairs.** -/
theorem isTransition_supportedPullback (hL : HasFrames L) (hL' : HasFrames L')
    {U V : Y.left.Opens} {eU : Γ(L, U)} {eV : Γ(L, V)} (heU : IsFrame L eU) (heV : IsFrame L eV)
    {U' V' : X.left.Opens} (hU' : U' ≤ f.left ⁻¹ᵁ U) (hV' : V' ≤ f.left ⁻¹ᵁ V) {eU' : Γ(L', U')}
    {eV' : Γ(L', V')} (hU : L'.presheaf.map (homOfLE hU').op (φ.app U eU) = eU')
    (hV : L'.presheaf.map (homOfLE hV').op (φ.app V eV) = eV') (heU' : IsFrame L' eU')
    (heV' : IsFrame L' eV') :
    IsTransition (frameTransition heU' hL' heV') ((transferPullbackEvalIso f).inv ≫
        (transferBimodule f).sheafTensorOnSheaves.map (functionsToLogExtension Y L))
      (sectionsSupportedInOfLE (augmentationIdeal X) inf_le_left)
      (supportedPullback f U hU' ≫
        (transferBimodule f).sheafTensorOnSheaves.map (frameSplitting heU))
      (sectionsSupportedInOfLE (augmentationIdeal X) inf_le_right)
      (supportedPullback f V hV' ≫
        (transferBimodule f).sheafTensorOnSheaves.map (frameSplitting heV)) :=
  (isTransition_of_eq (frameTransition_comp heU hL heV)).map _
    (by exact commSq_supportedPullback f _ _ (by exact inf_le_left) (by exact inf_le_left) _)
    (by exact commSq_supportedPullback f _ _ (by exact inf_le_right) (by exact inf_le_right) _)
    (supportedPullback_frameTransition f φ hL hL' heU heV hU' hV' hU hV heU' heV')

section Glue

variable {Z : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {O E A T Q : SheafOfModules.{u} R} {fn : O ⟶ E} {pr : E ⟶ A} {ι : Type u} {W : ι → Opens Z}

/-- **A map out of an extension that splits over the opens of a cover**, from its values on the
sub and lifts of the quotient over these opens whose differences are those of the splittings. -/
theorem exists_hom_of_splittings (h0 : fn ≫ pr = 0) (hS : (ShortComplex.mk fn pr h0).ShortExact)
    (hW : ∀ x, ∃ i, x ∈ W i) (s : ∀ i, sectionsSupportedIn A (W i) ⟶ E)
    (hs : ∀ i, s i ≫ pr = sectionsSupportedInι A (W i)) {o : O ⟶ T} {q : T ⟶ Q} (hoq : o ≫ q = 0)
    {α : A ⟶ Q} (l : ∀ i, sectionsSupportedIn A (W i) ⟶ T)
    (hl : ∀ i, CommSq (l i) (sectionsSupportedInι A (W i)) q α)
    (t : ∀ i j, sectionsSupportedIn A (W i ⊓ W j) ⟶ O)
    (ht : ∀ i j, IsTransition (t i j) fn (sectionsSupportedInOfLE A inf_le_left) (s i)
      (sectionsSupportedInOfLE A inf_le_right) (s j))
    (htl : ∀ i j, IsTransition (t i j) o (sectionsSupportedInOfLE A inf_le_left) (l i)
      (sectionsSupportedInOfLE A inf_le_right) (l j)) :
    ∃ G : E ⟶ T, fn ≫ G = o ∧ G ≫ q = pr ≫ α := by
  have : Mono fn := hS.mono_f
  have ht' : ∀ i j, t i j ≫ fn = sectionsSupportedInOfLE A inf_le_left ≫ s i -
    sectionsSupportedInOfLE A inf_le_right ≫ s j := ht
  let m : ∀ V : Opens Z, sectionsSupportedIn E V ⟶ sectionsSupportedIn A V :=
    sectionsSupportedInMap pr
  have hm : ∀ V, m V ≫ sectionsSupportedInι A V = sectionsSupportedInι E V ≫ pr :=
    sectionsSupportedInMap_ι pr
  have hr : ∀ i, ∃ r : sectionsSupportedIn E (W i) ⟶ O,
      r ≫ fn = sectionsSupportedInι E (W i) - m (W i) ≫ s i := fun i =>
    ⟨hS.exact.lift _ (by
      show (_ - _) ≫ pr = 0
      rw [Preadditive.sub_comp, Category.assoc, hs, hm, sub_self]), hS.exact.lift_f _ _⟩
  choose r hr using hr
  have key : ∀ i j, sectionsSupportedInOfLE E (inf_le_left : W i ⊓ W j ≤ W i) ≫
      (r i ≫ o + m (W i) ≫ l i) = sectionsSupportedInOfLE E (inf_le_right : W i ⊓ W j ≤ W j) ≫
        (r j ≫ o + m (W j) ≫ l j) := by
    intro i j
    have hi : sectionsSupportedInOfLE E (inf_le_left : W i ⊓ W j ≤ W i) ≫ m (W i) =
      m (W i ⊓ W j) ≫ sectionsSupportedInOfLE A inf_le_left := rfl
    have hj : sectionsSupportedInOfLE E (inf_le_right : W i ⊓ W j ≤ W j) ≫ m (W j) =
      m (W i ⊓ W j) ≫ sectionsSupportedInOfLE A inf_le_right := rfl
    have h : sectionsSupportedInOfLE E (inf_le_left : W i ⊓ W j ≤ W i) ≫ r i -
        sectionsSupportedInOfLE E (inf_le_right : W i ⊓ W j ≤ W j) ≫ r j =
          -(m (W i ⊓ W j) ≫ t i j) := by
      refine (cancel_mono fn).1 ?_
      simp only [Preadditive.sub_comp, Preadditive.neg_comp, Category.assoc, hr, ht',
        Preadditive.comp_sub, sectionsSupportedInOfLE_ι, reassoc_of% hi, reassoc_of% hj]
      abel
    rw [← sub_eq_zero, Preadditive.comp_add, Preadditive.comp_add, reassoc_of% hi, reassoc_of% hj,
      add_sub_add_comm, ← Category.assoc, ← Category.assoc (sectionsSupportedInOfLE E _) (r j),
      ← Preadditive.sub_comp, ← Preadditive.comp_sub, h, ← (htl i j : _ = _), Preadditive.neg_comp,
          Category.assoc,
      neg_add_cancel]
  obtain ⟨G, hG⟩ := exists_hom_of_sectionsSupportedIn W hW _ key
  refine ⟨G, hom_ext_sectionsSupportedIn W hW fun i => ?_,
    hom_ext_sectionsSupportedIn W hW fun i => ?_⟩
  · have hE : sectionsSupportedInMap fn (W i) ≫ m (W i) = 0 := by
      refine (cancel_mono (sectionsSupportedInι _ _)).1 ?_
      rw [Category.assoc, hm, ← Category.assoc, sectionsSupportedInMap_ι, Category.assoc, h0,
        comp_zero, zero_comp]
    have hr1 : sectionsSupportedInMap fn (W i) ≫ r i = sectionsSupportedInι O (W i) := by
      refine (cancel_mono fn).1 ?_
      rw [Category.assoc, hr, Preadditive.comp_sub, ← Category.assoc _ _ (s i), hE, zero_comp,
        sub_zero, sectionsSupportedInMap_ι]
    rw [← Category.assoc, ← sectionsSupportedInMap_ι, Category.assoc, hG, Preadditive.comp_add,
      ← Category.assoc, hr1, ← Category.assoc _ _ (l i), hE, zero_comp, add_zero]
  · rw [← Category.assoc, hG, Preadditive.add_comp, Category.assoc, hoq, comp_zero, zero_add,
      Category.assoc, (hl i).w, ← Category.assoc, hm, Category.assoc]

end Glue

/-- **The logarithmic extension upstairs maps to the inverse image of the one downstairs.** -/
theorem exists_logSequence_hom (hL : HasFrames L) (hL' : HasFrames L')
    (hφ : ∀ (U : Y.left.Opens) (e : Γ(L, U)), IsFrame L e →
      IsFrame L' (V := f.left ⁻¹ᵁ U) (φ.app U e)) :
    ∃ G : logExtension X L' ⟶ transferPullback f (logExtension Y L),
      functionsToLogExtension X L' ≫ G = (transferPullbackEvalIso f).inv ≫
          (transferBimodule f).sheafTensorOnSheaves.map (functionsToLogExtension Y L) ∧
        G ≫ (transferBimodule f).sheafTensorOnSheaves.map (logExtensionToAugmentation Y L) =
          logExtensionToAugmentation X L' ≫ augmentationPullback f := by
  have hfr : ∀ c : Frame L ⊤, IsFrame L' (V := f.left ⁻¹ᵁ c.support.1)
    (φ.app c.support.1 c.vec) := fun c => hφ _ _ c.isFrame
  have map_self : ∀ {V : X.left.Opens} (e : Γ(L', V)),
      L'.presheaf.map (homOfLE (le_refl V)).op e = e := fun {V} e =>
    ConcreteCategory.congr_hom (L'.presheaf.map_id (op V)) e
  have h0 : functionsToLogExtension X L' ≫ logExtensionToAugmentation X L' = 0 :=
    (logSequence X L').zero
  have h0' : functionsToLogExtension Y L ≫ logExtensionToAugmentation Y L = 0 :=
    (logSequence Y L).zero
  have hq : ((transferPullbackEvalIso f).inv ≫ (transferBimodule f).sheafTensorOnSheaves.map
      (functionsToLogExtension Y L)) ≫ (transferBimodule f).sheafTensorOnSheaves.map
        (logExtensionToAugmentation Y L) = 0 := by
    rw [Category.assoc, ← Functor.map_comp, h0', Functor.map_zero, comp_zero]
  have hl : ∀ c : Frame L ⊤, CommSq (supportedPullback f c.support.1 le_rfl ≫
      (transferBimodule f).sheafTensorOnSheaves.map (frameSplitting c.isFrame))
        (sectionsSupportedInι (augmentationIdeal X) (f.left ⁻¹ᵁ c.support.1))
        ((transferBimodule f).sheafTensorOnSheaves.map (logExtensionToAugmentation Y L))
        (augmentationPullback f) := fun c => ⟨by
    rw [Category.assoc, ← Functor.map_comp, frameSplitting_comp, supportedPullback_comp]⟩
  exact exists_hom_of_splittings h0 (logSequence_shortExact X L' hL')
    (fun x => hL.exists_frame (U := ⊤) (x := f.left x) trivial)
    (fun c => frameSplitting (hfr c)) (fun c => frameSplitting_comp (hfr c)) hq _ hl
    (fun c d => frameTransition (hfr c) hL' (hfr d))
    (fun c d => isTransition_of_eq (frameTransition_comp (hfr c) hL' (hfr d)))
    fun c d => isTransition_supportedPullback f φ hL hL' c.isFrame d.isFrame le_rfl le_rfl
      (map_self _) (map_self _) (hfr c) (hfr d)

end SatakePackage.LanglandsSatake

end
