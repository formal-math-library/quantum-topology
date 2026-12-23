import Canon.Lemmas.ClassicalLanglands.DerivedTensor.OverInverseImage
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.BimoduleConstants
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionPairing
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorPairPullback

/-!
# The two lifts to modules over `A` and `f⁻¹R`

Let `T` be an `(A, f⁻¹R)`-bimodule on which the constants act alike from the two sides. Tensoring
with it over the second action of a module with two actions of `R`, and homomorphisms out of it
for the first action of a module with two actions of `A`, both give modules with commuting
actions of `A` and `f⁻¹R`. A map between such values is a pairing of two copies of `T` with the
one module into the other. When `T` is flat, the first lift is exact and the second keeps
K-injective complexes.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.liftTensor`, `ClassicalLanglands.RelativeBimodule.liftHom`
* `ClassicalLanglands.RelativeBimodule.pairingOfHom`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite LanglandsStatement

universe u

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands _root_.ClassicalLanglands.RelativeBimodule

open SatakePackage

section Complexes

/-- Being K-injective only depends on the value of a functor, however it is written. -/
theorem isKInjective_congr {𝒜 ℬ : Type*} [Category* ℬ] [Abelian ℬ]
    {o o' : 𝒜 → CochainComplex ℬ ℤ} {I : 𝒜} (hI : (o I).IsKInjective) (h : o = o') :
    (o' I).IsKInjective :=
  h ▸ hI

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [HasZeroMorphisms 𝒜]
  [HasZeroMorphisms ℬ] [HasZeroMorphisms 𝒞] {F : 𝒜 ⥤ 𝒞} {G : ℬ ⥤ 𝒞} [F.PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] {J : CochainComplex 𝒜 ℤ} {I : CochainComplex ℬ ℤ}
  (g : (onComplexes F).obj J ⟶ (onComplexes G).obj I)

/-- A component of a map between images of complexes. -/
def component (q : ℤ) : F.obj (J.X q) ⟶ G.obj (I.X q) :=
  g.f q

theorem component_comm (p q : ℤ) :
    component g p ≫ G.map (I.d p q) = F.map (J.d p q) ≫ component g q :=
  g.comm p q

end Complexes

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f A.obj R.obj) {hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf}

/-- Tensor products with a relative bimodule are local along the map. -/
theorem isLocalAlong_sheafTensorOnSheaves_along : IsLocalAlong f T.sheafTensorOnSheaves :=
  (isStalkLocalAlong_sheafTensor T).isLocalAlong

instance : T.sheafTensorOnSheaves.Additive := T.sheafTensorHomAdjunction.left_adjoint_additive

/-- The section `t ⊗ x` of the tensor product. -/
def unitPair {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (M : SheafOfModules.{u} R) :
    T.carrier.obj (op U) →+ M.val.obj (op V) →+
      (T.sheafTensorOnSheaves.obj M).val.obj (op U) :=
  AddMonoidHom.flip (AddMonoidHom.mk'
    (fun x => ((show T.homSections (T.sheafTensorOnSheaves.obj M).val V from
      (T.sheafTensorHomAdjunction.unit.app M).val.app (op V) x).1 ⟨U, h⟩).toAddMonoidHom)
    fun x y => AddMonoidHom.ext fun t => congrArg
      (fun z : T.homSections (T.sheafTensorOnSheaves.obj M).val V => z.1 ⟨U, h⟩ t)
      (((T.sheafTensorHomAdjunction.unit.app M).val.app (op V)).hom.map_add x y))

section Pair

variable {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) {M N : SheafOfModules.{u} R}
  (t : T.carrier.obj (op U)) (x : M.val.obj (op V))

/-- It is linear in the bimodule. -/
theorem unitPair_smul (s : A.obj.obj (op U)) :
    T.unitPair h M (s • t) x = s • T.unitPair h M t x :=
  ((show T.homSections (T.sheafTensorOnSheaves.obj M).val V from
    (T.sheafTensorHomAdjunction.unit.app M).val.app (op V) x).1 ⟨U, h⟩).map_smul s t

/-- It is balanced. -/
theorem unitPair_act (r : R.obj.obj (op V)) :
    T.unitPair h M (T.act h (MulOpposite.op r) t) x = T.unitPair h M t (r • x) :=
  (congrArg (fun z : T.homSections (T.sheafTensorOnSheaves.obj M).val V => z.1 ⟨U, h⟩ t)
    (((T.sheafTensorHomAdjunction.unit.app M).val.app (op V)).hom.map_smul r x)).symm

/-- It commutes with restriction on the source. -/
theorem unitPair_res {U' : Opens X} (i : U' ⟶ U) :
    (T.sheafTensorOnSheaves.obj M).val.map i.op (T.unitPair h M t x) =
      T.unitPair (i.le.trans h) M (T.res i t) x :=
  ((show T.homSections (T.sheafTensorOnSheaves.obj M).val V from
    (T.sheafTensorHomAdjunction.unit.app M).val.app (op V) x).2 ⟨U, h⟩
      ⟨U', i.le.trans h⟩ i t).symm

/-- It only sees the restriction of a section on the target. -/
theorem unitPair_map {V' : Opens Y} (j : V' ≤ V) (h' : U ≤ (Opens.map f).obj V') :
    T.unitPair h' M t (resHom M j x) =
      T.unitPair (h'.trans ((Opens.map f).map (homOfLE j)).le) M t x :=
  congrArg (fun z : T.homSections (T.sheafTensorOnSheaves.obj M).val V' => z.1 ⟨U, h'⟩ t)
    (PresheafOfModules.naturality_apply (T.sheafTensorHomAdjunction.unit.app M).val
      (homOfLE j).op x)

/-- It is natural. -/
theorem unitPair_natural (g : M ⟶ N) :
    (T.sheafTensorOnSheaves.map g).val.app (op U) (T.unitPair h M t x) =
      T.unitPair h N t (g.val.app (op V) x) :=
  (congrArg (fun φ : M ⟶ T.sheafHom.obj (T.sheafTensorOnSheaves.obj N) =>
    (show T.homSections (T.sheafTensorOnSheaves.obj N).val V from φ.val.app (op V) x).1 ⟨U, h⟩ t)
      (T.sheafTensorHomAdjunction.unit.naturality g)).symm

variable {P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- A commuting action acts on the second factor. -/
theorem mapEnd_unitPair (a : CommutingAction P M) (p : P.obj.obj (op V)) :
    a.mapEnd T.isLocalAlong_sheafTensorOnSheaves_along h p (T.unitPair h M t x) =
      T.unitPair h M t (a.act V p x) := by
  refine (T.isLocalAlong_sheafTensorOnSheaves_along.unitEquiv h M).injective ?_
  refine (a.unitEquiv_mapEnd T.isLocalAlong_sheafTensorOnSheaves_along h p _).trans ?_
  refine (congrArg ((T.sheafTensorOnSheaves.map (a.extendEnd p)).val.app (op U))
    (T.unitPair_natural h t x ((extendFromOpenUnit V R).app M))).trans ?_
  refine (T.unitPair_natural h t _ (a.extendEnd p)).trans ?_
  refine Eq.trans ?_ (T.unitPair_natural h t (a.act V p x) ((extendFromOpenUnit V R).app M)).symm
  refine congrArg (T.unitPair h ((extendFromOpen V R).obj M) t) ?_
  exact (a.map_act (inf_le_left : V ⊓ V ≤ V) p x).symm

end Pair

section Action

variable {P : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {B : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T₁ : RelativeBimodule (𝟙 X) A.obj B.obj) {N : SheafOfModules.{u} A}

/-- The action carried to the homomorphisms acts on their values. -/
theorem map_sheafHom_act_apply (a : CommutingAction P N) {U : Opens X} (p : P.obj.obj (op U))
    (ξ : T₁.homSections N.val U) (t : T₁.carrier.obj (op U)) :
    (show T₁.homSections N.val U from (a.map T₁.isLocalAlong_sheafHom).act U p ξ).1 ⟨U, le_rfl⟩ t =
      a.act U p (ξ.1 ⟨U, le_rfl⟩ t) := by
  have e := a.unitEquiv_mapEnd T₁.isLocalAlong_sheafHom (U := U) (V := U) (le_refl U) p ξ
  have e' : ((extendFromOpenUnit U A).app N).val.app (op U)
        ((show T₁.homSections N.val U from (a.map T₁.isLocalAlong_sheafHom).act U p ξ).1
          ⟨U, le_rfl⟩ t) =
      (a.extendEnd p).val.app (op U) (((extendFromOpenUnit U A).app N).val.app (op U)
        (ξ.1 ⟨U, le_rfl⟩ t)) :=
    congrArg (fun z : T₁.homSections ((extendFromOpen U A).obj N).val U => z.1 ⟨U, le_rfl⟩ t) e
  refine (bijective_extendFromOpenUnit_app (R := A) (M := N) (le_refl U)).1 ?_
  exact e'.trans (a.map_act (inf_le_left : U ⊓ U ≤ U) p _).symm

end Action

variable {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  (hc : (T.overInverseImage hT).HasConstants γ (α.pullback f))

include hc in
/-- The constants act alike from the two sides of `T`. -/
theorem act_constant {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V) (c : K)
    (t : T.carrier.obj (op U)) :
    T.act h (MulOpposite.op (α.toRingHom V c)) t = γ.toRingHom U c • t := by
  refine (T.overInverseImage_act_toGerms hT (U := U) (W := U) le_rfl h _ t).symm.trans ?_
  rw [α.toGerms_toRingHom]
  exact hc (U := U) (V := U) le_rfl c t

include hc in
/-- Tensoring with `T` takes constants to constants. -/
theorem preserved_sheafTensorOnSheaves : α.Preserved γ T.sheafTensorOnSheaves :=
  CentralConstants.Preserved.leftAdjoint (fun c N =>
    SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
      LinearMap.ext fun (ξ : T.homSections N.val V.unop) => T.homSections_ext fun U t =>
        ((ξ.1 U).map_smul (γ.toRingHom U.1 c) t).symm.trans
          (congrArg (ξ.1 U) (T.act_constant @hc U.2 c t).symm)) T.sheafTensorHomAdjunction

section Tensor

variable {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ ψ₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ ψ : R ⟶ E}
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ ψ₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hψ : ψ.hom = ψ₀ ≫ toE)

/-- `T ⊗ -` over the second action, with the first one carried along. -/
def liftTensor : SheafOfModules.{u} E ⥤ SheafOfModules.{u} (pairSheaf γ (α.pullback f)) :=
  h.symm.pullbackFunctor hψ hφ (isTensorPair_pairPresheaf γ (α.pullback f))
    (φ' := pairFirst γ (α.pullback f)) (π' := pairSecond γ (α.pullback f)) rfl rfl
    T.isLocalAlong_sheafTensorOnSheaves_along (T.preserved_sheafTensorOnSheaves @hc)

instance : (T.liftTensor @hc h hφ hψ).Additive := IsTensorPair.pullbackFunctor_additive ..

/-- It lifts the tensor product over the second action. -/
def liftTensorIso :
    T.liftTensor @hc h hφ hψ ⋙ SheafOfModules.restrictScalars (pairFirst γ (α.pullback f)) ≅
      SheafOfModules.restrictScalars ψ ⋙ T.sheafTensorOnSheaves :=
  IsTensorPair.pullbackFunctorIso ..

include hc h hφ hψ in
/-- With `T` flat, the lift is exact. -/
theorem preservesHomology_liftTensor (hflat : T.IsStalkFlat) :
    (T.liftTensor @hc h hφ hψ).PreservesHomology :=
  have := hflat.preservesHomology_sheafTensorOnSheaves
  IsTensorPair.preservesHomology_pullbackFunctor ..

variable {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) (N : SheafOfModules.{u} E)

/-- The section `t ⊗ x` of the lift. -/
def liftPair : T.carrier.obj (op U) →+ N.val.obj (op V) →+
    ((T.liftTensor @hc h hφ hψ).obj N).val.obj (op U) :=
  T.unitPair hU ((SheafOfModules.restrictScalars ψ).obj N)

theorem liftPair_smul (s : A.obj.obj (op U)) (t : T.carrier.obj (op U)) (x : N.val.obj (op V)) :
    T.liftPair @hc h hφ hψ hU N (s • t) x =
      (pairFirst γ (α.pullback f)).hom.app (op U) s • T.liftPair @hc h hφ hψ hU N t x :=
  (T.unitPair_smul hU (M := (SheafOfModules.restrictScalars ψ).obj N) t x s).trans
    ((isTensorPair_pairPresheaf γ (α.pullback f)).liftModule_smul_left _ _
      (φ := pairFirst γ (α.pullback f)) rfl U s _).symm

theorem liftPair_act (r : R.obj.obj (op V)) (t : T.carrier.obj (op U)) (x : N.val.obj (op V)) :
    T.liftPair @hc h hφ hψ hU N (T.act hU (MulOpposite.op r) t) x =
      T.liftPair @hc h hφ hψ hU N t (ψ.hom.app (op V) r • x) :=
  T.unitPair_act hU (M := (SheafOfModules.restrictScalars ψ).obj N) t x r

theorem liftPair_second (r : R.obj.obj (op V)) (t : T.carrier.obj (op U)) (x : N.val.obj (op V)) :
    T.liftPair @hc h hφ hψ hU N t (φ.hom.app (op V) r • x) =
      (pairSecond γ (α.pullback f)).hom.app (op U) (toGerms hU r) •
        T.liftPair @hc h hφ hψ hU N t x := by
  refine Eq.trans ?_ ((isTensorPair_pairPresheaf γ (α.pullback f)).liftModule_smul_right
    ((h.symm.moduleAction hψ hφ N).pullback T.isLocalAlong_sheafTensorOnSheaves_along)
    ((h.symm.hasConstants_moduleAction hψ hφ N).pullback T.isLocalAlong_sheafTensorOnSheaves_along
      (T.preserved_sheafTensorOnSheaves @hc))
    (toE := toPairSheaf γ (α.pullback f)) (π := pairSecond γ (α.pullback f)) rfl U
    (toGerms hU r) (T.unitPair hU ((SheafOfModules.restrictScalars ψ).obj N) t x)).symm
  refine Eq.trans ?_ ((h.symm.moduleAction hψ hφ N).pullback_act_toGerms
    T.isLocalAlong_sheafTensorOnSheaves_along hU r
    (T.unitPair hU ((SheafOfModules.restrictScalars ψ).obj N) t x)).symm
  exact (T.mapEnd_unitPair hU (M := (SheafOfModules.restrictScalars ψ).obj N) t x
    (h.symm.moduleAction hψ hφ N) r).symm

theorem liftPair_res {U' : Opens X} (i : U' ⟶ U) (t : T.carrier.obj (op U))
    (x : N.val.obj (op V)) :
    ((T.liftTensor @hc h hφ hψ).obj N).val.map i.op (T.liftPair @hc h hφ hψ hU N t x) =
      T.liftPair @hc h hφ hψ (i.le.trans hU) N (T.res i t) x :=
  T.unitPair_res hU (M := (SheafOfModules.restrictScalars ψ).obj N) t x i

theorem liftPair_natural {N' : SheafOfModules.{u} E} (g : N ⟶ N') (t : T.carrier.obj (op U))
    (x : N.val.obj (op V)) :
    ((T.liftTensor @hc h hφ hψ).map g).val.app (op U) (T.liftPair @hc h hφ hψ hU N t x) =
      T.liftPair @hc h hφ hψ hU N' t (g.val.app (op V) x) :=
  T.unitPair_natural hU (M := (SheafOfModules.restrictScalars ψ).obj N)
    (N := (SheafOfModules.restrictScalars ψ).obj N') t x
    ((SheafOfModules.restrictScalars ψ).map g)

end Tensor

section Hom

variable {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀ ψ₀ : A.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ ψ : A ⟶ E}
  (h : IsTensorPair γ.toRingHom γ.toRingHom φ₀ ψ₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hψ : ψ.hom = ψ₀ ≫ toE)

/-- `Hom(T, -)` for the first action, with the second one carried along. -/
def liftHom : SheafOfModules.{u} E ⥤ SheafOfModules.{u} (pairSheaf γ (α.pullback f)) :=
  h.liftFunctor hφ hψ (isTensorPair_pairPresheaf γ (α.pullback f)).symm
    (φ' := pairSecond γ (α.pullback f)) (π' := pairFirst γ (α.pullback f)) rfl rfl
    (T.overInverseImage hT).isLocalAlong_sheafHom
    fun N => (h.hasConstants_moduleAction hφ hψ N).map
      (T.overInverseImage hT).isLocalAlong_sheafHom hc.preserved_sheafHom

instance : (T.liftHom @hc h hφ hψ).Additive := IsTensorPair.liftFunctor_additive ..

/-- The lift is local. -/
theorem isLocalAlong_liftHom : IsLocalAlong (𝟙 X) (T.liftHom @hc h hφ hψ) := fun _ _ g V hg W hW =>
  (T.overInverseImage hT).isLocalAlong_sheafHom ((SheafOfModules.restrictScalars φ).map g) V hg W hW

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE]

/-- With `T` flat, the lift keeps K-injective complexes. -/
theorem isKInjective_onComplexes_liftHom (hflat : T.IsStalkFlat)
    (I : CochainComplex (SheafOfModules.{u} E) ℤ) [I.IsKInjective] :
    ((onComplexes (T.liftHom @hc h hφ hψ)).obj I).IsKInjective :=
  have := (IsStalkFlat.overInverseImage hT hflat).preservesFiniteLimits_sheafTensorOnSheaves
  isKInjective_congr (o' := (onComplexes (T.liftHom @hc h hφ hψ)).obj)
    ((isTensorPair_pairPresheaf γ (α.pullback f)).symm.isKInjective_map_liftFunctor
      (φ := pairSecond γ (α.pullback f)) (π := pairFirst γ (α.pullback f)) rfl rfl h hφ hψ
      (T.overInverseImage hT).isLocalAlong_sheafTensorOnSheaves
      (fun N => ((isTensorPair_pairPresheaf γ (α.pullback f)).symm.hasConstants_moduleAction
        (φ := pairSecond γ (α.pullback f)) (π := pairFirst γ (α.pullback f)) rfl rfl N).map
          (T.overInverseImage hT).isLocalAlong_sheafTensorOnSheaves hc.preserved_sheafTensor)
      (T.overInverseImage hT).isLocalAlong_sheafHom
      (fun N => (h.hasConstants_moduleAction hφ hψ N).map
        (T.overInverseImage hT).isLocalAlong_sheafHom hc.preserved_sheafHom)
      (T.overInverseImage hT).sheafTensorAdjunction I) rfl

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE]

variable {U : Opens X} (N : SheafOfModules.{u} E)

/-- The value of a section of the lift at a section of `T`. -/
def liftEval : ((T.liftHom @hc h hφ hψ).obj N).val.obj (op U) →+
    T.carrier.obj (op U) →+ N.val.obj (op U) :=
  AddMonoidHom.mk'
    (fun ξ => ((show (T.overInverseImage hT).homSections
      ((SheafOfModules.restrictScalars φ).obj N).val U from ξ).1 ⟨U, le_rfl⟩).toAddMonoidHom)
    fun _ _ => rfl

variable (ξ : ((T.liftHom @hc h hφ hψ).obj N).val.obj (op U)) (t : T.carrier.obj (op U))

theorem liftEval_smul_section (s : A.obj.obj (op U)) :
    T.liftEval @hc h hφ hψ N ξ (s • t) = φ.hom.app (op U) s • T.liftEval @hc h hφ hψ N ξ t :=
  ((show (T.overInverseImage hT).homSections
    ((SheafOfModules.restrictScalars φ).obj N).val U from ξ).1 ⟨U, le_rfl⟩).map_smul s t

theorem liftEval_second {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) (r : R.obj.obj (op V)) :
    T.liftEval @hc h hφ hψ N ((pairSecond γ (α.pullback f)).hom.app (op U) (toGerms hU r) • ξ) t =
      T.liftEval @hc h hφ hψ N ξ (T.act hU (MulOpposite.op r) t) := by
  refine (congrArg (fun z => T.liftEval @hc h hφ hψ N z t)
    ((isTensorPair_pairPresheaf γ (α.pullback f)).symm.liftModule_smul_left _ _
      (φ := pairSecond γ (α.pullback f)) rfl U (toGerms hU r) ξ)).trans ?_
  exact congrArg (T.liftEval @hc h hφ hψ N ξ)
    (T.overInverseImage_act_toGerms hT (U := U) (W := U) le_rfl hU r t)

theorem liftEval_first (s : A.obj.obj (op U)) :
    T.liftEval @hc h hφ hψ N ((pairFirst γ (α.pullback f)).hom.app (op U) s • ξ) t =
      ψ.hom.app (op U) s • T.liftEval @hc h hφ hψ N ξ t := by
  refine (congrArg (fun z => T.liftEval @hc h hφ hψ N z t)
    ((isTensorPair_pairPresheaf γ (α.pullback f)).symm.liftModule_smul_right _ _
      (π := pairFirst γ (α.pullback f)) rfl U s ξ)).trans ?_
  exact (T.overInverseImage hT).map_sheafHom_act_apply (h.moduleAction hφ hψ N) s
    (show (T.overInverseImage hT).homSections
      ((SheafOfModules.restrictScalars φ).obj N).val U from ξ) t

theorem liftEval_res {U' : Opens X} (i : U' ⟶ U) :
    restrictSection N i.le (T.liftEval @hc h hφ hψ N ξ t) =
      T.liftEval @hc h hφ hψ N (((T.liftHom @hc h hφ hψ).obj N).val.map i.op ξ) (T.res i t) :=
  ((show (T.overInverseImage hT).homSections
    ((SheafOfModules.restrictScalars φ).obj N).val U from ξ).2 ⟨U, le_rfl⟩ ⟨U', i.le⟩ i t).symm

theorem liftEval_natural {N' : SheafOfModules.{u} E} (g : N ⟶ N') :
    g.val.app (op U) (T.liftEval @hc h hφ hψ N ξ t) =
      T.liftEval @hc h hφ hψ N' (((T.liftHom @hc h hφ hψ).map g).val.app (op U) ξ) t :=
  rfl

end Hom

section Pairing

variable {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ ψ₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ ψ : R ⟶ E}
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ ψ₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hψ : ψ.hom = ψ₀ ≫ toE)
  {Q' : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀' ψ₀' : A.obj ⟶ Q'} {toE' : Q' ⟶ E'.obj} {φ' ψ' : A ⟶ E'}
  (h' : IsTensorPair γ.toRingHom γ.toRingHom φ₀' ψ₀')
  (hφ' : φ'.hom = φ₀' ≫ toE') (hψ' : ψ'.hom = ψ₀' ≫ toE')

section Value

variable {N N₁ : SheafOfModules.{u} E} {N' N₁' : SheafOfModules.{u} E'}
  (m : (T.liftTensor @hc h hφ hψ).obj N ⟶ (T.liftHom @hc h' hφ' hψ').obj N')

/-- The value of `m y` at a section of `T`. -/
def evalHom (U : Opens X) : ((T.liftTensor @hc h hφ hψ).obj N).val.obj (op U) →+
    T.carrier.obj (op U) →+ N'.val.obj (op U) :=
  (T.liftEval @hc h' hφ' hψ' N').comp (m.val.app (op U)).hom.toAddMonoidHom

/-- The value of `m (t ⊗ x)` at `t'`. -/
def pairingApp {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) :
    T.carrier.obj (op U) →+ T.carrier.obj (op U) →+ N.val.obj (op V) →+ N'.val.obj (op U) :=
  AddMonoidHom.mk'
    (fun t' => (AddMonoidHom.compHom
      (((T.evalHom @hc h hφ hψ h' hφ' hψ' m U).flip) t')).comp (T.liftPair @hc h hφ hψ hU N))
    fun a b => AddMonoidHom.ext fun t => AddMonoidHom.ext fun x =>
      map_add (T.evalHom @hc h hφ hψ h' hφ' hψ' m U (T.liftPair @hc h hφ hψ hU N t x)) a b

variable {U U' : Opens X} {V V' : Opens Y} (hU : U ≤ (Opens.map f).obj V)
  (t' t : T.carrier.obj (op U)) (x : N.val.obj (op V))

theorem pairingApp_apply : T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU t' t x =
    T.liftEval @hc h' hφ' hψ' N' (m.val.app (op U) (T.liftPair @hc h hφ hψ hU N t x)) t' :=
  rfl

theorem pairingApp_smul_right (s : A.obj.obj (op U)) :
    T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU t' (s • t) x =
      ψ'.hom.app (op U) s • T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU t' t x := by
  rw [pairingApp_apply, pairingApp_apply, T.liftPair_smul @hc h hφ hψ hU N s t x]
  exact (congrArg (fun z => T.liftEval @hc h' hφ' hψ' N' z t')
    ((m.val.app (op U)).hom.map_smul _ _)).trans (T.liftEval_first @hc h' hφ' hψ' N' _ t' s)

theorem pairingApp_act_left (r : R.obj.obj (op V)) :
    T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU (T.act hU (MulOpposite.op r) t') t x =
      T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU t' t (φ.hom.app (op V) r • x) := by
  rw [pairingApp_apply, pairingApp_apply, T.liftPair_second @hc h hφ hψ hU N r t x]
  exact ((congrArg (fun z => T.liftEval @hc h' hφ' hψ' N' z t')
    ((m.val.app (op U)).hom.map_smul _ _)).trans
      (T.liftEval_second @hc h' hφ' hψ' N' _ t' hU r)).symm

theorem pairingApp_act_right (r : R.obj.obj (op V)) :
    T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU t' (T.act hU (MulOpposite.op r) t) x =
      T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU t' t (ψ.hom.app (op V) r • x) := by
  rw [pairingApp_apply, pairingApp_apply, T.liftPair_act @hc h hφ hψ hU N r t x]

theorem pairingApp_res (i : U' ⟶ U) :
    restrictSection N' i.le (T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU t' t x) =
      T.pairingApp @hc h hφ hψ h' hφ' hψ' m (i.le.trans hU) (T.res i t') (T.res i t) x := by
  rw [pairingApp_apply, pairingApp_apply, ← T.liftPair_res @hc h hφ hψ hU N i t x]
  exact (T.liftEval_res @hc h' hφ' hψ' N' _ t' i).trans
    (congrArg (fun z => T.liftEval @hc h' hφ' hψ' N' z (T.res i t'))
      (PresheafOfModules.naturality_apply m.val i.op _).symm)

theorem pairingApp_map (j : V' ≤ V) (hU' : U ≤ (Opens.map f).obj V') :
    T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU' t' t (restrictSection N j x) =
      T.pairingApp @hc h hφ hψ h' hφ' hψ' m (hU'.trans ((Opens.map f).map (homOfLE j)).le) t' t
        x := by
  rw [pairingApp_apply, pairingApp_apply]
  exact congrArg (fun z => T.liftEval @hc h' hφ' hψ' N' (m.val.app (op U) z) t')
    (T.unitPair_map (M := (SheafOfModules.restrictScalars ψ).obj N) t x j hU')

theorem pairingApp_natural {m₁ : (T.liftTensor @hc h hφ hψ).obj N₁ ⟶
      (T.liftHom @hc h' hφ' hψ').obj N₁'} {c : N ⟶ N₁} {d : N' ⟶ N₁'}
    (e : m ≫ (T.liftHom @hc h' hφ' hψ').map d = (T.liftTensor @hc h hφ hψ).map c ≫ m₁) :
    d.val.app (op U) (T.pairingApp @hc h hφ hψ h' hφ' hψ' m hU t' t x) =
      T.pairingApp @hc h hφ hψ h' hφ' hψ' m₁ hU t' t (c.val.app (op V) x) := by
  rw [pairingApp_apply, pairingApp_apply, ← T.liftPair_natural @hc h hφ hψ hU N c t x]
  exact (T.liftEval_natural @hc h' hφ' hψ' N' _ t' d).trans
    (congrArg (fun z => T.liftEval @hc h' hφ' hψ' N₁' z t')
      (congrArg (fun m => m.val.app (op U) (T.liftPair @hc h hφ hψ hU N t x)) e))

end Value

variable {J : CochainComplex (SheafOfModules.{u} E) ℤ}
  {I : CochainComplex (SheafOfModules.{u} E') ℤ}
  (g : (onComplexes (T.liftTensor @hc h hφ hψ)).obj J ⟶
    (onComplexes (T.liftHom @hc h' hφ' hψ')).obj I)

/-- **A map between the lifts is a pairing.** -/
def pairingOfHom : T.TensorPairing φ ψ φ' ψ' J I where
  app q _ _ hU := T.pairingApp @hc h hφ hψ h' hφ' hψ' (component g q) hU
  app_smul_left _ _ _ _ s t' _ _ := T.liftEval_smul_section @hc h' hφ' hψ' _ _ t' s
  app_smul_right q _ _ hU s t' t x :=
    T.pairingApp_smul_right @hc h hφ hψ h' hφ' hψ' (component g q) hU t' t x s
  app_act_left q _ _ hU r t' t x :=
    T.pairingApp_act_left @hc h hφ hψ h' hφ' hψ' (component g q) hU t' t x r
  app_act_right q _ _ hU r t' t x :=
    T.pairingApp_act_right @hc h hφ hψ h' hφ' hψ' (component g q) hU t' t x r
  app_res q _ _ _ i hU t' t x := T.pairingApp_res @hc h hφ hψ h' hφ' hψ' (component g q) hU t' t x i
  app_map q _ _ _ j hU t' t x := T.pairingApp_map @hc h hφ hψ h' hφ' hψ' (component g q) t' t x j hU
  app_d q q' _ _ hU t' t x :=
    T.pairingApp_natural @hc h hφ hψ h' hφ' hψ' (component g q) hU t' t x (component_comm g q q')

end Pairing

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
