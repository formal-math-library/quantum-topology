import Canon.Other.Proofs.Lemmas.Category.Coend.Whiskering
import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.ModPresentable
import Canon.Other.Proofs.Lemmas.Category.Pattern.Modules
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Universal

/-!
# Maps of modules are fixed by the cocones of maps out of free values

When the value of a cocone at one disc is the free module, maps of modules are fixed by the cocones
of maps out of its values. When, in addition, two discs have loops which act on their free values
through copies of the coend algebra whose increasing products cover the algebra, every map of these
cocones comes from a map of modules, as far as it is seen on one disc.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.freeDesc`: the map out of a free module with a given restriction to the generators.
* `Canon.freeJumpLoop`: the endomorphism of a free module on a product moving the first factor.

## Main results

* `Canon.DiscCocone.faithful_homModel_of_free`
* `Canon.DiscCocone.exists_homModel_map_of_loops`
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace Canon

universe w v u uM

attribute [local instance] ModuleActions.linearOpposite

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {a : Mon A} {z z' : A}
  {N N' : (actionMonad a A).Algebra}

/-- The map out of a free module with the given restriction to the generators. -/
def freeDesc (q : z ⟶ N.A) : (freeModule a).obj z ⟶ N :=
  (freeModule a).map q ≫ (freeModuleAdjunction a).counit.app N

/-- The restriction to the generators of a map out of a free module. -/
def freeRestrict (h : (freeModule a).obj z ⟶ N) : z ⟶ N.A :=
  (freeModuleAdjunction a).homEquiv z N h

theorem freeDesc_f (q : z ⟶ N.A) : (freeDesc q).f = a.X ◁ q ≫ moduleAct N := by
  change (((actionMonad a A).free.map q) ≫ (actionMonad a A).adj.counit.app N).f = _
  simp
  rfl

theorem freeDesc_freeRestrict (h : (freeModule a).obj z ⟶ N) : freeDesc (freeRestrict h) = h :=
  ((freeModuleAdjunction a).homEquiv_symm_apply z N _).symm.trans (Equiv.symm_apply_apply _ _)

theorem freeRestrict_freeDesc (q : z ⟶ N.A) : freeRestrict (freeDesc q) = q :=
  (congrArg _ ((freeModuleAdjunction a).homEquiv_symm_apply z N q).symm).trans
    (Equiv.apply_symm_apply _ _)

theorem freeDesc_injective : Function.Injective (freeDesc : (z ⟶ N.A) → _) :=
  Function.LeftInverse.injective freeRestrict_freeDesc

theorem map_freeDesc (r : z' ⟶ z) (q : z ⟶ N.A) :
    (freeModule a).map r ≫ freeDesc q = freeDesc (r ≫ q) := by
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((freeModule a).map_comp r q).symm)

theorem freeDesc_comp (q : z ⟶ N.A) (h : N ⟶ N') : freeDesc q ≫ h = freeDesc (q ≫ h.f) := by
  rw [← freeDesc_freeRestrict (freeDesc q ≫ h)]
  exact congrArg freeDesc (((freeModuleAdjunction a).homEquiv_naturality_right _ h).trans
    (congrArg (· ≫ h.f) (freeRestrict_freeDesc q)))

variable (a) in
/-- The endomorphism of a free module on a product given by moving the first factor, where `J`
says what that does to the factor. -/
def freeJumpLoop (J : ∀ x : A, x ⟶ a.X ⊗ x) (x y : A) :
    (freeModule a).obj (x ⊗ y) ⟶ (freeModule a).obj (x ⊗ y) :=
  freeDesc (N := (freeModule a).obj (x ⊗ y)) (J x ▷ y ≫ (α_ a.X x y).hom)

theorem freeJumpLoop_comp_freeDesc (J : ∀ x : A, x ⟶ a.X ⊗ x) {x y : A} (q : x ⊗ y ⟶ N.A) :
    freeJumpLoop a J x y ≫ freeDesc q =
      freeDesc (J x ▷ y ≫ (α_ a.X x y).hom ≫ a.X ◁ q ≫ moduleAct N) := by
  rw [freeJumpLoop, freeDesc_comp, freeDesc_f]
  exact congrArg freeDesc (Category.assoc _ _ _)

namespace DiscCocone

variable {k : Type w} [CommRing k] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A] {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M} {σ : DiscCocone k A (actionMonad a A).Algebra o}
  {e₁ : DiscEmbeddings o 1}

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] [MonoidalPreadditive A] in
/-- Two objects in two discs are their product in the one around them. -/
theorem merge_zero_eq_update (X : Fin 2 → A) :
    (DiscTuple.merge A 0).obj X =
      (DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj (X 0 ⊗ X 1) := by
  funext i
  fin_cases i
  simp [DiscTuple.merge, DiscTuple.update]

variable (φ : σ.oneDisc e₁ ≅ freeModule a)

/-- The value at two discs in one is the free module on the product. -/
def twoDiscsIso (X : Fin 2 → A) :
    σ.value.obj ((DiscConfiguration.pair 0).precomp e₁) X ≅ (freeModule a).obj (X 0 ⊗ X 1) :=
  DiscValue.fuseAt σ.fuse e₁ X ≪≫ σ.value.cast rfl (merge_zero_eq_update X) ≪≫
    φ.app (X 0 ⊗ X 1)

include φ in
/-- Maps of modules are fixed by the maps out of a free value. -/
theorem faithful_homModel_of_free : (homModel k σ).Faithful := ⟨fun {y y' g g'} h => by
  have hc : (φ.hom.app y.A ≫ freeDesc (N := y) (𝟙 y.A)) ≫ g =
      (φ.hom.app y.A ≫ freeDesc (N := y) (𝟙 y.A)) ≫ g' :=
    congrArg (fun s => modelApp s e₁ ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj y.A)
      (φ.hom.app y.A ≫ freeDesc (N := y) (𝟙 y.A))) h
  simp only [Category.assoc, cancel_epi, freeDesc_comp] at hc
  exact Monad.Algebra.Hom.ext (by simpa using freeDesc_injective hc)⟩

section Component

variable {y y' : (actionMonad a A).Algebra} (t : (homModel k σ).obj y ⟶ (homModel k σ).obj y')

theorem modelApp_cast {r : ℕ} (e : DiscEmbeddings o r) {X X' : Fin r → A} (hX : X = X')
    (u : σ.value.obj e X' ⟶ y) :
    modelApp t e X ((σ.value.cast rfl hX).hom ≫ u) =
      (σ.value.cast rfl hX).hom ≫ modelApp t e X' u := by
  subst hX
  simp only [DiscValue.cast, eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact (Category.id_comp _).symm

theorem modelApp_fuseAt (X : Fin 2 → A)
    (u : σ.value.obj e₁ ((DiscTuple.merge A 0).obj X) ⟶ y) :
    modelApp t _ X ((DiscValue.fuseAt σ.fuse e₁ X).hom ≫ u) =
      (DiscValue.fuseAt σ.fuse e₁ X).hom ≫ modelApp t e₁ _ u := by
  have h := NatTrans.congr_app (NatTrans.congr_app (t.unop.fuse_comm 0) ⟨e₁⟩) X
  exact (congrArg (fun s : (_ : (ModuleCat.{v} k)ᵒᵖ) ⟶ _ => s.unop.hom u) h).symm

/-- A map of cocones of maps out, on the maps out of a free module. -/
def freeApp (z : A) (h : (freeModule a).obj z ⟶ y) : (freeModule a).obj z ⟶ y' :=
  φ.inv.app z ≫ modelApp t e₁ _ (φ.hom.app z ≫ h)

/-- The map of underlying objects which a map of cocones of maps out gives. -/
def underlyingMap : y.A ⟶ y'.A :=
  freeRestrict (freeApp φ t y.A (freeDesc (𝟙 y.A)))

theorem freeApp_map {z z' : A} (r : z' ⟶ z) (h : (freeModule a).obj z ⟶ y) :
    freeApp φ t z' ((freeModule a).map r ≫ h) = (freeModule a).map r ≫ freeApp φ t z h := by
  have h₁ : φ.hom.app z' ≫ (freeModule a).map r ≫ h =
      (σ.oneDisc e₁).map r ≫ φ.hom.app z ≫ h :=
    (φ.hom.naturality_assoc r h).symm
  have h₂ : modelApp t e₁ _ ((σ.oneDisc e₁).map r ≫ φ.hom.app z ≫ h) =
      (σ.oneDisc e₁).map r ≫ modelApp t e₁ _ (φ.hom.app z ≫ h) :=
    (congrArg (fun s : (_ : (ModuleCat.{v} k)ᵒᵖ) ⟶ _ => s.unop.hom (φ.hom.app z ≫ h))
      (((t.unop.app 1).app ⟨e₁⟩).naturality
        ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).map r))).symm
  exact (congrArg (fun u => φ.inv.app z' ≫ u) ((congrArg (modelApp t e₁ _) h₁).trans h₂)).trans
    (φ.inv.naturality_assoc r _).symm

theorem freeApp_freeDesc {z : A} (q : z ⟶ y.A) :
    freeApp φ t z (freeDesc q) = freeDesc (q ≫ underlyingMap φ t) := by
  conv_lhs => rw [← Category.comp_id q, ← map_freeDesc]
  rw [freeApp_map, ← map_freeDesc, underlyingMap, freeDesc_freeRestrict]

theorem modelApp_twoDiscsIso (X : Fin 2 → A) (g : (freeModule a).obj (X 0 ⊗ X 1) ⟶ y) :
    modelApp t _ X ((twoDiscsIso φ X).hom ≫ g) =
      (twoDiscsIso φ X).hom ≫ freeApp φ t _ g := by
  let ψ : (σ.oneDisc e₁).obj (X 0 ⊗ X 1) ⟶ (freeModule a).obj (X 0 ⊗ X 1) := φ.hom.app _
  let ψ' : (freeModule a).obj (X 0 ⊗ X 1) ⟶ (σ.oneDisc e₁).obj (X 0 ⊗ X 1) := φ.inv.app _
  let c : σ.value.obj e₁ ((DiscTuple.merge A 0).obj X) ⟶ (σ.oneDisc e₁).obj (X 0 ⊗ X 1) :=
    (σ.value.cast rfl (merge_zero_eq_update X)).hom
  let f := (DiscValue.fuseAt σ.fuse e₁ X).hom
  let T : ((σ.oneDisc e₁).obj (X 0 ⊗ X 1) ⟶ y) → ((σ.oneDisc e₁).obj (X 0 ⊗ X 1) ⟶ y') :=
    fun v => modelApp t e₁ _ v
  change modelApp t _ X ((f ≫ c ≫ ψ) ≫ g) = (f ≫ c ≫ ψ) ≫ ψ' ≫ T (ψ ≫ g)
  have hψ : ψ ≫ ψ' ≫ T (ψ ≫ g) = T (ψ ≫ g) := Iso.hom_inv_id_app_assoc _ _ _
  simp only [Category.assoc]
  rw [hψ]
  exact (modelApp_fuseAt t X _).trans
    (congrArg (f ≫ ·) (modelApp_cast t e₁ (merge_zero_eq_update X) (ψ ≫ g)))

end Component

variable {n : ℕ} {P : GluingPattern n} {F : CoendAlgebra A} {e : Fin n → (F.toMon ⟶ a)}
  [∀ X : A, (tensorLeft X).IsLeftAdjoint]

include φ in
/-- A map of the cocones of maps out comes, on one disc, from a map of modules, if two discs have
loops which act through the copies. -/
theorem exists_homModel_map_of_loops (ha : IsPatternAlgebra P F a e)
    (J : Fin n → ∀ x : A, x ⟶ a.X ⊗ x)
    (p : Fin n → (FundamentalGroupoid.mk ((DiscConfiguration.pair 0).precomp e₁) ⟶
      FundamentalGroupoid.mk ((DiscConfiguration.pair 0).precomp e₁)))
    (hp : ∀ i X, ((σ.value 2).map (p i)).app X =
      (twoDiscsIso φ X).hom ≫ freeJumpLoop a (J i) (X 0) (X 1) ≫ (twoDiscsIso φ X).inv)
    (hJ : ∀ i (V : A) [HasRightDual V], ∃ (U W : A) (q : U ⊗ W ⟶ 𝟙_ A)
      (s : (Vᘁ : A) ⊗ V ⟶ U ⊗ W),
      s ≫ J i U ▷ W ≫ (α_ a.X U W).hom ≫ a.X ◁ q ≫ (ρ_ a.X).hom = F.ι V ≫ (e i).hom)
    {y y' : (actionMonad a A).Algebra} (t : (homModel k σ).obj y ⟶ (homModel k σ).obj y') :
    ∃ g : y ⟶ y', ∀ z, modelApp ((homModel k σ).map g) e₁
        ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj z) =
      modelApp t e₁ ((DiscTuple.update (fun _ => 𝟙_ A) (0 : Fin 1)).obj z) := by
  have key (i : Fin n) (X : Fin 2 → A) (h : (freeModule a).obj (X 0 ⊗ X 1) ⟶ y) :
      freeApp φ t _ (freeJumpLoop a (J i) (X 0) (X 1) ≫ h) =
        freeJumpLoop a (J i) (X 0) (X 1) ≫ freeApp φ t _ h := by
    rw [← cancel_epi (twoDiscsIso φ X).hom, ← modelApp_twoDiscsIso]
    have hn := congrArg (fun s : (_ : (ModuleCat.{v} k)ᵒᵖ) ⟶ _ => s.unop.hom
        ((twoDiscsIso φ X).hom ≫ h)) (congrArg (fun s => NatTrans.app s X)
      ((t.unop.app 2).naturality (p i)))
    have hP : ((σ.value 2).map (p i)).app X ≫ (twoDiscsIso φ X).hom =
        (twoDiscsIso φ X).hom ≫ freeJumpLoop a (J i) (X 0) (X 1) := by
      rw [hp]
      simp
    rw [← reassoc_of% hP, ← reassoc_of% hP]
    refine hn.symm.trans ?_
    exact congrArg (((σ.value 2).map (p i)).app X ≫ ·) (modelApp_twoDiscsIso φ t X h)
  have loop (i : Fin n) {x x' : A} (q : x ⊗ x' ⟶ y.A) :
      (J i x ▷ x' ≫ (α_ a.X x x').hom ≫ a.X ◁ q ≫ moduleAct y) ≫ underlyingMap φ t =
        J i x ▷ x' ≫ (α_ a.X x x').hom ≫ a.X ◁ (q ≫ underlyingMap φ t) ≫ moduleAct y' := by
    refine freeDesc_injective ?_
    rw [← freeApp_freeDesc, ← freeJumpLoop_comp_freeDesc, ← freeJumpLoop_comp_freeDesc,
      ← freeApp_freeDesc]
    exact key i ![x, x'] (freeDesc q)
  have hcomm (i : Fin n) : (e i).hom ▷ y.A ≫ moduleAct y ≫ underlyingMap φ t =
      F.pt ◁ underlyingMap φ t ≫ (e i).hom ▷ y'.A ≫ moduleAct y' := by
    refine F.isUniversal.whiskerRight_hom_ext y.A fun V _ => ?_
    obtain ⟨U, W, q, s, hs⟩ := hJ i V
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← hs]
    have h := congrArg (s ▷ y.A ≫ (α_ U W y.A).hom ≫ ·)
      (loop i (x := U) (x' := W ⊗ y.A) ((α_ U W y.A).inv ≫ q ▷ y.A ≫ (λ_ y.A).hom))
    simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight,
      MonoidalCategory.whiskerRight_tensor] at h ⊢
    simpa [MonoidalCategory.whiskerLeft_comp, whisker_exchange_assoc] using h
  let G : y ⟶ y' := ⟨underlyingMap φ t, ha.isModuleMap_of_copies hcomm⟩
  have hG : G.f = underlyingMap φ t := rfl
  refine ⟨G, fun z => LinearMap.ext fun u => ?_⟩
  have h := freeApp_freeDesc φ t (freeRestrict (φ.inv.app z ≫ u))
  rw [← hG, ← freeDesc_comp, freeDesc_freeRestrict] at h
  let ψ : (σ.oneDisc e₁).obj z ⟶ (freeModule a).obj z := φ.hom.app z
  let ψ' : (freeModule a).obj z ⟶ (σ.oneDisc e₁).obj z := φ.inv.app z
  let T : ((σ.oneDisc e₁).obj z ⟶ y) → ((σ.oneDisc e₁).obj z ⟶ y') :=
    fun v => modelApp t e₁ _ v
  let u' : (σ.oneDisc e₁).obj z ⟶ y := u
  have h' : ψ' ≫ T (ψ ≫ ψ' ≫ u') = (ψ' ≫ u') ≫ G := h
  have hψ {w : (actionMonad a A).Algebra} (v : (σ.oneDisc e₁).obj z ⟶ w) : ψ ≫ ψ' ≫ v = v :=
    Iso.hom_inv_id_app_assoc _ _ _
  show u' ≫ G = T u'
  rw [← hψ u', Category.assoc, ← h', hψ, hψ]

end DiscCocone

end Canon

end
