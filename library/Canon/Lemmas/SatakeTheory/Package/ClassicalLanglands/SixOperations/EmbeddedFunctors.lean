import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddedActions
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorPairFunctor

/-!
# Modules with two actions and closed embeddings

Let `(S, P)` be a tensor pair into `E` on `Y` and `(f⁻¹S, f⁻¹P)` one into `E'` on `X`. Inverse and
direct image along `f` lift to modules over `E` and `E'`; for a closed embedding the maps out of
the direct image of a module annihilated by equations of `X` are those into the inverse image, so
a left adjoint with such values composed with the direct image is a left adjoint.

## Main definitions

* `ClassicalLanglands.IsTensorPair.inverseImageFunctor`,
  `ClassicalLanglands.IsTensorPair.directImageFunctor`
* `ClassicalLanglands.IsTensorPair.directImageHomEquiv`
* `ClassicalLanglands.IsTensorPair.embeddedAdjunction`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite SheafOfModules

universe u

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

/-- The inverse image of modules takes constants to constants. -/
theorem preserved_inverseImageModules {X Y : TopCat.{u}} (f : X ⟶ Y)
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {K : Type u} [CommRing K]
    (α : CentralConstants K S) : α.Preserved (α.pullback f) (inverseImageModules f S) := by
  refine CentralConstants.Preserved.leftAdjoint (fun c L => ?_) (inverseImageModulesAdjunction f S)
  exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
    LinearMap.ext fun (x : L.val.obj (op ((Opens.map f).obj V.unop))) =>
      congrArg (fun r : (inverseImageRing f S.obj).obj.obj (op ((Opens.map f).obj V.unop)) =>
        r • x) (α.toGerms_toRingHom (f := f) le_rfl c).symm

namespace IsTensorPair

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {K : Type u} [CommRing K] {α : CentralConstants K S} {β : CentralConstants K P}
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {Q' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {φ₀ : S.obj ⟶ Q} {π₀ : P.obj ⟶ Q}
  {φ₀' : (inverseImageRing f S.obj).obj ⟶ Q'} {π₀' : (inverseImageRing f P.obj).obj ⟶ Q'}
  {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {toE : Q ⟶ E.obj} {toE' : Q' ⟶ E'.obj}
  {φ : S ⟶ E} {π : P ⟶ E} {φ' : inverseImageRing f S.obj ⟶ E'}
  {π' : inverseImageRing f P.obj ⟶ E'}
  (h : IsTensorPair α.toRingHom β.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  (h' : IsTensorPair (α.pullback f).toRingHom (β.pullback f).toRingHom φ₀' π₀')
  (hφ' : φ'.hom = φ₀' ≫ toE') (hπ' : π'.hom = π₀' ≫ toE')

section InverseImage

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE']
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE']

/-- The inverse image of a module with two actions. -/
def inverseImageObj (N : SheafOfModules.{u} E) : SheafOfModules.{u} E' :=
  h'.liftModule ((h.moduleAction hφ hπ N).pullback (isLocalAlong_inverseImageModules f S))
    ((h.hasConstants_moduleAction hφ hπ N).pullback _ (preserved_inverseImageModules f α)) toE'

theorem isHom_inverseImage_map {A B : SheafOfModules.{u} E} (g : A ⟶ B) :
    ((h.moduleAction hφ hπ A).pullback (isLocalAlong_inverseImageModules f S)).IsHom
      ((h.moduleAction hφ hπ B).pullback (isLocalAlong_inverseImageModules f S))
      ((inverseImageModules f S).map ((SheafOfModules.restrictScalars φ).map g)) :=
  CommutingAction.isHom_of_toGerms _ fun _ _ i p x =>
    (congrArg _ ((h.moduleAction hφ hπ A).pullback_act_toGerms _ i p x)).trans
      (((h.isHom_restrictScalars_map hφ hπ g).map_mapEnd _ i p x).trans
        ((h.moduleAction hφ hπ B).pullback_act_toGerms _ i p _).symm)

/-- The inverse image, lifted to modules with two actions. -/
def inverseImageFunctor : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E' where
  obj := h.inverseImageObj hφ hπ h' (toE' := toE')
  map g := h'.liftMap hφ' hπ' _ _ _ (h.isHom_inverseImage_map hφ hπ g)
  map_id N := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun x => congrArg (fun g => g.val.app U x)
      ((SheafOfModules.restrictScalars φ ⋙ inverseImageModules f S).map_id N)
  map_comp g g' := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => congrArg (fun ψ => ψ.val.app U x)
      ((SheafOfModules.restrictScalars φ ⋙ inverseImageModules f S).map_comp g g')

/-- The module of the first action of a lifted value. -/
def inverseImageObjIso (N : SheafOfModules.{u} E) :
    (SheafOfModules.restrictScalars φ').obj (h.inverseImageObj hφ hπ h' (toE' := toE') N) ≅
      (inverseImageModules f S).obj ((SheafOfModules.restrictScalars φ).obj N) :=
  h'.liftModuleIso hφ' _ _

instance inverseImageFunctor_additive : (h.inverseImageFunctor hφ hπ h' hφ' hπ').Additive where
  map_add {_ _ g g'} := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => congrArg (fun ψ => ψ.val.app U x)
      ((SheafOfModules.restrictScalars φ ⋙ inverseImageModules f S).map_add (f := g) (g := g'))

/-- It lifts the inverse image. -/
def inverseImageFunctorIso :
    h.inverseImageFunctor hφ hπ h' hφ' hπ' ⋙ SheafOfModules.restrictScalars φ' ≅
      SheafOfModules.restrictScalars φ ⋙ inverseImageModules f S :=
  NatIso.ofComponents
    (fun N => h.inverseImageObjIso hφ hπ h' hφ' N)
    fun _ => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem isHom_inverseImageFunctorIso_hom (N : SheafOfModules.{u} E) :
    (h'.moduleAction hφ' hπ' ((h.inverseImageFunctor hφ hπ h' hφ' hπ').obj N)).IsHom
      ((h.moduleAction hφ hπ N).pullback (isLocalAlong_inverseImageModules f S))
      ((h.inverseImageFunctorIso hφ hπ h' hφ' hπ').hom.app N) :=
  h'.isHom_liftModuleIso_hom hφ' hπ' _ _

theorem isHom_inverseImageFunctorIso_inv (N : SheafOfModules.{u} E) :
    ((h.moduleAction hφ hπ N).pullback (isLocalAlong_inverseImageModules f S)).IsHom
      (h'.moduleAction hφ' hπ' ((h.inverseImageFunctor hφ hπ h' hφ' hπ').obj N))
      ((h.inverseImageFunctorIso hφ hπ h' hφ' hπ').inv.app N) :=
  h'.isHom_liftModuleIso_inv hφ' hπ' _ _

end InverseImage

section DirectImage

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]

/-- The direct image of a module with two actions. -/
def directImageObj (N : SheafOfModules.{u} E') : SheafOfModules.{u} E :=
  h.liftModule (h'.moduleAction hφ' hπ' N).pushforward
    (h'.hasConstants_moduleAction hφ' hπ' N).pushforward toE

/-- The direct image, lifted to modules with two actions. -/
def directImageFunctor : SheafOfModules.{u} E' ⥤ SheafOfModules.{u} E where
  obj := h.directImageObj h' hφ' hπ' (toE := toE)
  map g := h.liftMap hφ hπ _ _ _ (h'.isHom_restrictScalars_map hφ' hπ' g).pushforward
  map_id _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  map_comp _ _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

instance directImageFunctor_additive : (h.directImageFunctor hφ hπ h' hφ' hπ').Additive where
  map_add := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The module of the first action of a lifted value. -/
def directImageObjIso (N : SheafOfModules.{u} E') :
    (SheafOfModules.restrictScalars φ).obj (h.directImageObj h' hφ' hπ' (toE := toE) N) ≅
      (inverseImagePushforward f S).obj ((SheafOfModules.restrictScalars φ').obj N) :=
  h.liftModuleIso hφ _ _

/-- It lifts the direct image. -/
def directImageFunctorIso :
    h.directImageFunctor hφ hπ h' hφ' hπ' ⋙ SheafOfModules.restrictScalars φ ≅
      SheafOfModules.restrictScalars φ' ⋙ inverseImagePushforward f S :=
  NatIso.ofComponents
    (fun N => h.directImageObjIso hφ h' hφ' hπ' N)
    fun _ => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem isHom_directImageFunctorIso_hom (N : SheafOfModules.{u} E') :
    (h.moduleAction hφ hπ ((h.directImageFunctor hφ hπ h' hφ' hπ').obj N)).IsHom
      (h'.moduleAction hφ' hπ' N).pushforward
      ((h.directImageFunctorIso hφ hπ h' hφ' hπ').hom.app N) :=
  h.isHom_liftModuleIso_hom hφ hπ _ _

theorem isHom_directImageFunctorIso_inv (N : SheafOfModules.{u} E') :
    (h'.moduleAction hφ' hπ' N).pushforward.IsHom
      (h.moduleAction hφ hπ ((h.directImageFunctor hφ hπ h' hφ' hπ').obj N))
      ((h.directImageFunctorIso hφ hπ h' hφ' hπ').inv.app N) :=
  h.isHom_liftModuleIso_inv hφ hπ _ _

end DirectImage

section OfIsHom

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] {A B : SheafOfModules.{u} E}
  (g : (SheafOfModules.restrictScalars φ).obj A ⟶ (SheafOfModules.restrictScalars φ).obj B)
  (hg : (h.moduleAction hφ hπ A).IsHom (h.moduleAction hφ hπ B) g)

theorem restrictScalars_map_ofIsHom :
    (SheafOfModules.restrictScalars φ).map (h.ofIsHom hφ hπ g hg) = g :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

theorem ofIsHom_eq {a : A ⟶ B} (e : g = (SheafOfModules.restrictScalars φ).map a) :
    h.ofIsHom hφ hπ g hg = a :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
    fun x => congrArg (fun ψ => ψ.val.app U x) e))

end OfIsHom

/-- A bijection between sets of maps, with both objects replaced by isomorphic ones. -/
theorem comp_symm_eq_of_iso {C D : Type*} [Category* C] [Category* D] {A A' B : C} {M M' N : D}
    (e : (A ⟶ B) ≃ (M ⟶ N)) (i : A' ≅ A) (j : M' ≅ N) {a : A' ⟶ B} {b : M ⟶ M'}
    (hb : b = e (i.inv ≫ a) ≫ j.inv) : i.hom ≫ e.symm (b ≫ j.hom) = a := by
  simp [hb]

/-- A bijection between sets of maps, with both objects replaced by isomorphic ones. -/
theorem apply_comp_eq_of_iso {C D : Type*} [Category* C] [Category* D] {A A' B : C} {M M' N : D}
    (e : (A ⟶ B) ≃ (M ⟶ N)) (i : A' ≅ A) (j : M' ≅ N) {a : A' ⟶ B} {b : M ⟶ M'}
    (ha : a = i.hom ≫ e.symm (b ≫ j.hom)) : e (i.inv ≫ a) ≫ j.inv = b := by
  simp [ha]

section Adjunction

variable [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE']
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE']
  (hf : Topology.IsClosedEmbedding f)

theorem isHom_pushforwardRestrict_comp {N : SheafOfModules.{u} E'} {M : SheafOfModules.{u} E}
    (g : (h.directImageFunctor hφ hπ h' hφ' hπ').obj N ⟶ M) :
    (h'.moduleAction hφ' hπ' N).IsHom
      (h'.moduleAction hφ' hπ' ((h.inverseImageFunctor hφ hπ h' hφ' hπ').obj M))
      (pushforwardRestrict hf (((h.directImageFunctorIso hφ hπ h' hφ' hπ').app N).inv ≫
        (SheafOfModules.restrictScalars φ).map g) ≫
      ((h.inverseImageFunctorIso hφ hπ h' hφ' hπ').app M).inv) :=
  (((h'.moduleAction hφ' hπ' N).isHom_pushforwardRestrict_iff hf _ (h.moduleAction hφ hπ M)).2
    ((h.isHom_directImageFunctorIso_inv hφ hπ h' hφ' hπ' N).comp
      (h.isHom_restrictScalars_map hφ hπ g))).comp
    (h.isHom_inverseImageFunctorIso_inv hφ hπ h' hφ' hπ' M)

theorem isHom_comp_homEquiv_symm {N : SheafOfModules.{u} E'}
    (hN : IsAnnihilated ((SheafOfModules.restrictScalars φ').obj N)) {M : SheafOfModules.{u} E}
    (u : N ⟶ (h.inverseImageFunctor hφ hπ h' hφ' hπ').obj M) :
    (h.moduleAction hφ hπ ((h.directImageFunctor hφ hπ h' hφ' hπ').obj N)).IsHom
      (h.moduleAction hφ hπ M)
      (((h.directImageFunctorIso hφ hπ h' hφ' hπ').app N).hom ≫
        (hN.homEquiv ((SheafOfModules.restrictScalars φ).obj M) hf).symm
          ((SheafOfModules.restrictScalars φ').map u ≫
            ((h.inverseImageFunctorIso hφ hπ h' hφ' hπ').app M).hom)) :=
  (h.isHom_directImageFunctorIso_hom hφ hπ h' hφ' hπ' N).comp
    (((h'.moduleAction hφ' hπ' N).isHom_pushforwardRestrict_iff hf _
      (h.moduleAction hφ hπ M)).1 (by
        change CommutingAction.IsHom _ _ (hN.homEquiv ((SheafOfModules.restrictScalars φ).obj M) hf
          ((hN.homEquiv ((SheafOfModules.restrictScalars φ).obj M) hf).symm _))
        rw [Equiv.apply_symm_apply]
        exact (h'.isHom_restrictScalars_map hφ' hπ' u).comp
          (h.isHom_inverseImageFunctorIso_hom hφ hπ h' hφ' hπ' M)))

/-- **Maps out of the direct image of an annihilated module with two actions are maps into the
inverse image.** -/
def directImageHomEquiv (N : SheafOfModules.{u} E')
    (hN : IsAnnihilated ((SheafOfModules.restrictScalars φ').obj N)) (M : SheafOfModules.{u} E) :
    ((h.directImageFunctor hφ hπ h' hφ' hπ').obj N ⟶ M) ≃
      (N ⟶ (h.inverseImageFunctor hφ hπ h' hφ' hπ').obj M) where
  toFun g := h'.ofIsHom hφ' hπ' _ (h.isHom_pushforwardRestrict_comp hφ hπ h' hφ' hπ' hf g)
  invFun u := h.ofIsHom hφ hπ _ (h.isHom_comp_homEquiv_symm hφ hπ h' hφ' hπ' hf hN u)
  left_inv g := h.ofIsHom_eq hφ hπ _ _ (comp_symm_eq_of_iso
    (hN.homEquiv ((SheafOfModules.restrictScalars φ).obj M) hf)
    ((h.directImageFunctorIso hφ hπ h' hφ' hπ').app N)
    ((h.inverseImageFunctorIso hφ hπ h' hφ' hπ').app M)
        (h'.restrictScalars_map_ofIsHom hφ' hπ' _ _))
  right_inv u := h'.ofIsHom_eq hφ' hπ' _ _ (apply_comp_eq_of_iso
    (hN.homEquiv ((SheafOfModules.restrictScalars φ).obj M) hf)
    ((h.directImageFunctorIso hφ hπ h' hφ' hπ').app N)
    ((h.inverseImageFunctorIso hφ hπ h' hφ' hπ').app M) (h.restrictScalars_map_ofIsHom hφ hπ _ _))

variable {hf}

theorem directImageHomEquiv_naturality_left {N N' : SheafOfModules.{u} E'}
    (hN : IsAnnihilated ((SheafOfModules.restrictScalars φ').obj N))
    (hN' : IsAnnihilated ((SheafOfModules.restrictScalars φ').obj N'))
    {M : SheafOfModules.{u} E} (a : N ⟶ N')
    (g : (h.directImageFunctor hφ hπ h' hφ' hπ').obj N' ⟶ M) :
    h.directImageHomEquiv hφ hπ h' hφ' hπ' hf N hN M
        ((h.directImageFunctor hφ hπ h' hφ' hπ').map a ≫ g) =
      a ≫ h.directImageHomEquiv hφ hπ h' hφ' hπ' hf N' hN' M g := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun x => ?_))
  exact congrArg (fun ψ => ψ.val.app U x) (RelativeBimodule.pushforwardRestrict_map hf
    ((SheafOfModules.restrictScalars φ').map a)
    ((h.directImageFunctorIso hφ hπ h' hφ' hπ').inv.app N' ≫
      (SheafOfModules.restrictScalars φ).map g))

theorem directImageHomEquiv_naturality_right {N : SheafOfModules.{u} E'}
    (hN : IsAnnihilated ((SheafOfModules.restrictScalars φ').obj N))
    {M M' : SheafOfModules.{u} E} (g : (h.directImageFunctor hφ hπ h' hφ' hπ').obj N ⟶ M)
    (b : M ⟶ M') :
    h.directImageHomEquiv hφ hπ h' hφ' hπ' hf N hN M' (g ≫ b) =
      h.directImageHomEquiv hφ hπ h' hφ' hπ' hf N hN M g ≫
        (h.inverseImageFunctor hφ hπ h' hφ' hπ').map b := by
  have := isIso_inverseImageModulesAdjunction_counit
    ((SheafOfModules.restrictScalars φ').obj N) hf.isInducing
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun x => ?_))
  exact congrArg (fun ψ => ψ.val.app U x)
    ((congrArg (inv ((inverseImageModulesAdjunction f S).counit.app _) ≫ ·)
      ((inverseImageModules f S).map_comp
        ((h.directImageFunctorIso hφ hπ h' hφ' hπ').inv.app N ≫
          (SheafOfModules.restrictScalars φ).map g)
        ((SheafOfModules.restrictScalars φ).map b))).trans (Category.assoc _ _ _).symm)

variable {C : Type*} [Category C] {L : C ⥤ SheafOfModules.{u} E'}
  {R : SheafOfModules.{u} E' ⥤ C} (adj : L ⊣ R)
  (hL : ∀ N, IsAnnihilated ((SheafOfModules.restrictScalars φ').obj (L.obj N))) (hf)

/-- A left adjoint with annihilated values, followed by the direct image, is a left adjoint. -/
def embeddedAdjunction :
    L ⋙ h.directImageFunctor hφ hπ h' hφ' hπ' ⊣ h.inverseImageFunctor hφ hπ h' hφ' hπ' ⋙ R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N M => (h.directImageHomEquiv hφ hπ h' hφ' hπ' hf (L.obj N) (hL N) M).trans
        (adj.homEquiv N _)
      homEquiv_naturality_left_symm := fun {N N' M} a g => by
        refine (Equiv.symm_apply_eq _).2 ?_
        refine Eq.trans ?_ (congrArg (adj.homEquiv N _)
          (h.directImageHomEquiv_naturality_left hφ hπ h' hφ' hπ' (hL N) (hL N') (L.map a) _)).symm
        refine Eq.trans ?_ (adj.homEquiv_naturality_left a _).symm
        exact (congrArg (a ≫ ·) (((h.directImageHomEquiv hφ hπ h' hφ' hπ' hf (L.obj N') (hL N')
          M).trans (adj.homEquiv N' _)).apply_symm_apply g)).symm
      homEquiv_naturality_right := fun {N M M'} g b => by
        refine Eq.trans ?_ (adj.homEquiv_naturality_right _ _)
        exact congrArg (adj.homEquiv N _)
          (h.directImageHomEquiv_naturality_right hφ hπ h' hφ' hπ' (hL N) g b) }

end Adjunction

end IsTensorPair

end SatakePackage.ClassicalLanglands

end
