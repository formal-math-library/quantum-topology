import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.FullyFaithful
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.Representable

/-!
# Motions of two discs on the value at one disc

A motion of the standard pair of discs to itself acts on the value at one disc of every product of
two objects, naturally in both and in the cocone. When that value is the maps into an object it
gives operations on the maps out of products, which for the maps out of a free module into a module
are the moves of the first factor followed by the action.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.DiscCocone.loopMap`: the action of a motion of two discs at one disc.
* `Canon.DiscCocone.loopOperation`: the operation on maps out of products.

## Main results

* `Canon.DiscCocone.loopOperation_naturality`
* `Canon.DiscCocone.loopOperation_homModel`
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.DiscCocone

universe w v u uE uE' uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {e₁ : DiscEmbeddings o 1}

open ModuleCocone (standard)

section

variable {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {σ σ' : DiscCocone k A E o} (p : standard e₁ 2 ⟶ standard e₁ 2)

variable (σ) in
/-- A motion of the standard pair, on the functor of two entries at one disc. -/
def pairLoop : DiscTuple.tensor A 2 ⋙ σ.oneDisc e₁ ⟶ DiscTuple.tensor A 2 ⋙ σ.oneDisc e₁ :=
  (σ.standardIso e₁ 2).inv ≫ (σ.value 2).map p ≫ (σ.standardIso e₁ 2).hom

variable (σ) in
/-- A motion of the standard pair, at two objects. -/
def pairLoopAt (x y : A) :
    (σ.oneDisc e₁).obj (x ⊗ (y ⊗ 𝟙_ A)) ⟶ (σ.oneDisc e₁).obj (x ⊗ (y ⊗ 𝟙_ A)) :=
  (σ.pairLoop p).app ![x, y]

theorem pairLoopAt_naturality {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    (σ.oneDisc e₁).map (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ A))) ≫ σ.pairLoopAt p x' y' =
      σ.pairLoopAt p x y ≫ (σ.oneDisc e₁).map (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ A))) := by
  let h : (![x, y] : Fin 2 → A) ⟶ ![x', y'] := fun i =>
    Fin.cases (motive := fun i => (![x, y] : Fin 2 → A) i ⟶ (![x', y'] : Fin 2 → A) i) f
      (Fin.cases g fun i => i.elim0) i
  exact (σ.pairLoop p).naturality h

variable (σ) in
/-- A motion of the standard pair, on the value at one disc of a product. -/
def loopMap (x y : A) : (σ.oneDisc e₁).obj (x ⊗ y) ⟶ (σ.oneDisc e₁).obj (x ⊗ y) :=
  (σ.oneDisc e₁).map (x ◁ (ρ_ y).inv) ≫ σ.pairLoopAt p x y ≫
    (σ.oneDisc e₁).map (x ◁ (ρ_ y).hom)

/-- The action of a motion at one disc is natural in the objects. -/
theorem loopMap_naturality {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') :
    (σ.oneDisc e₁).map (f ⊗ₘ g) ≫ σ.loopMap p x' y' =
      σ.loopMap p x y ≫ (σ.oneDisc e₁).map (f ⊗ₘ g) := by
  have h₁ : (f ⊗ₘ g) ≫ x' ◁ (ρ_ y').inv = x ◁ (ρ_ y).inv ≫ (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ A))) := by
    simp [tensorHom_def]
  have h₂ : (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ A))) ≫ x' ◁ (ρ_ y').hom = x ◁ (ρ_ y).hom ≫ (f ⊗ₘ g) := by
    simp [tensorHom_def]
  simp only [loopMap, Category.assoc, ← Functor.map_comp]
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, reassoc_of% pairLoopAt_naturality p f g,
    ← Functor.map_comp, h₂]

/-- Transformations commute with the action of motions at one disc. -/
theorem atOneDisc_loopMap (t : σ.Transformation σ') (x y : A) :
    (t.atOneDisc e₁).app (x ⊗ y) ≫ σ'.loopMap p x y =
      σ.loopMap p x y ≫ (t.atOneDisc e₁).app (x ⊗ y) := by
  have hs := standardIso_naturality e₁ t 2
  have hp : (σ.value 2).map p ≫ (t.app 2).app _ = (t.app 2).app _ ≫ (σ'.value 2).map p :=
    (t.app 2).naturality p
  have h : σ.pairLoop p ≫ Functor.whiskerLeft (DiscTuple.tensor A 2) (t.atOneDisc e₁) =
      Functor.whiskerLeft (DiscTuple.tensor A 2) (t.atOneDisc e₁) ≫ σ'.pairLoop p := by
    simp only [pairLoop, Category.assoc]
    rw [← hs, reassoc_of% hp, ← cancel_epi (σ.standardIso e₁ 2).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% hs, Iso.hom_inv_id_assoc]
  have h' : σ.pairLoopAt p x y ≫ (t.atOneDisc e₁).app (x ⊗ (y ⊗ 𝟙_ A)) =
      (t.atOneDisc e₁).app (x ⊗ (y ⊗ 𝟙_ A)) ≫ σ'.pairLoopAt p x y :=
    congr_app h ![x, y]
  simp only [loopMap, Category.assoc]
  rw [← (t.atOneDisc e₁).naturality_assoc, ← reassoc_of% h', ← (t.atOneDisc e₁).naturality]

variable {E' : Type uE'} [Category.{v} E'] [Preadditive E'] [Linear k E'] (Φ : E ⥤ E')
  [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ]

omit p in
theorem standardIsoOne_postcomp :
    ((σ.postcomp Φ).standardIsoOne e₁).hom =
      Functor.whiskerRight (σ.standardIsoOne e₁).hom Φ := by
  ext X
  exact (Φ.map_comp _ _).symm

omit p in
/-- The comparisons with one disc of a cocone followed by a functor. -/
theorem standardIso_postcomp_two :
    ((σ.postcomp Φ).standardIso e₁ 2).hom = Functor.whiskerRight (σ.standardIso e₁ 2).hom Φ := by
  ext X
  exact ((Φ.map_comp _ _).trans (congrArg (_ ≫ ·) ((Φ.map_comp _ _).trans
    (congrArg (· ≫ _) (congr_app (standardIsoOne_postcomp Φ).symm _))))).symm

/-- Motions act on a cocone followed by a functor through the functor. -/
theorem loopMap_postcomp (x y : A) :
    (σ.postcomp Φ).loopMap p x y = Φ.map (σ.loopMap p x y) := by
  have hh : ((σ.postcomp Φ).standardIso e₁ 2).hom.app ![x, y] =
      Φ.map ((σ.standardIso e₁ 2).hom.app ![x, y]) := congr_app (standardIso_postcomp_two Φ) _
  have h' : (σ.postcomp Φ).pairLoopAt p x y = Φ.map (σ.pairLoopAt p x y) := by
    show ((σ.postcomp Φ).standardIso e₁ 2).inv.app ![x, y] ≫
        Φ.map (((σ.value 2).map p).app ![x, y]) ≫
          ((σ.postcomp Φ).standardIso e₁ 2).hom.app ![x, y] =
      Φ.map ((σ.standardIso e₁ 2).inv.app ![x, y] ≫ ((σ.value 2).map p).app ![x, y] ≫
        (σ.standardIso e₁ 2).hom.app ![x, y])
    refine (cancel_epi (((σ.postcomp Φ).standardIso e₁ 2).hom.app ![x, y])).1 ?_
    rw [Iso.hom_inv_id_app_assoc, hh]
    exact (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (by simp)).trans (Φ.map_comp _ _))
  rw [loopMap, loopMap, Φ.map_comp, Φ.map_comp, ← h']
  rfl

end

attribute [local instance] ModuleActions.linearOpposite

variable {τ : DiscCocone k A (ModuleCat.{v} k)ᵒᵖ o} {N : A}
  (ψ : τ.oneDisc e₁ ≅ (linearYonedaOp k A).obj (op N))
  (p : standard e₁ 2 ⟶ standard e₁ 2)

/-- The operation of a motion of two discs on the maps out of products, when the value at one disc
is the maps into `N`. -/
def loopOperation (x y : A) : (x ⊗ y ⟶ N) →ₗ[k] (x ⊗ y ⟶ N) :=
  (ψ.inv.app (x ⊗ y) ≫ τ.loopMap p x y ≫ ψ.hom.app (x ⊗ y)).unop.hom

/-- The operations are natural in the objects. -/
theorem loopOperation_naturality {x x' y y' : A} (f : x ⟶ x') (g : y ⟶ y') (q : x' ⊗ y' ⟶ N) :
    loopOperation ψ p x y ((f ⊗ₘ g) ≫ q) = (f ⊗ₘ g) ≫ loopOperation ψ p x' y' q := by
  have h : ((linearYonedaOp k A).obj (op N)).map (f ⊗ₘ g) ≫
      ψ.inv.app _ ≫ τ.loopMap p x' y' ≫ ψ.hom.app _ =
      (ψ.inv.app _ ≫ τ.loopMap p x y ≫ ψ.hom.app _) ≫
        ((linearYonedaOp k A).obj (op N)).map (f ⊗ₘ g) := by
    simp only [Category.assoc]
    rw [ψ.inv.naturality_assoc, reassoc_of% loopMap_naturality p f g, ψ.hom.naturality]
  have h' := congrArg Quiver.Hom.unop h
  rw [unop_comp, unop_comp (f := ψ.inv.app (x ⊗ y) ≫ τ.loopMap p x y ≫ ψ.hom.app (x ⊗ y))] at h'
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h') q).symm

theorem loopOperation_whiskerRight {x x' : A} (f : x ⟶ x') (y : A) (q : x' ⊗ y ⟶ N) :
    loopOperation ψ p x y (f ▷ y ≫ q) = f ▷ y ≫ loopOperation ψ p x' y q := by
  simpa using loopOperation_naturality ψ p f (𝟙 y) q

theorem loopOperation_whiskerLeft (x : A) {y y' : A} (g : y ⟶ y') (q : x ⊗ y' ⟶ N) :
    loopOperation ψ p x y (x ◁ g ≫ q) = x ◁ g ≫ loopOperation ψ p x y' q := by
  simpa using loopOperation_naturality ψ p (𝟙 x) g q

section Free

variable [MonoidalPreadditive A] [MonoidalLinear k A] {a : Mon A}
  {σ : DiscCocone k A (actionMonad a A).Algebra o} (φ : σ.oneDisc e₁ ≅ freeModule a)
  (m : (actionMonad a A).Algebra)

/-- Maps out of the values at one disc into a module are maps into its object. -/
def homModelOneDiscIso :
    (σ.postcomp ((linearYonedaOp k _).obj (op m))).oneDisc e₁ ≅
      (linearYonedaOp k A).obj (op m.A) :=
  Functor.isoWhiskerRight φ ((linearYonedaOp k _).obj (op m)) ≪≫
    NatIso.ofComponents
      (fun z => (LinearEquiv.toModuleIso
        { toFun := fun q => freeDesc q
          map_add' := fun q q' => Monad.Algebra.Hom.ext (by
            show (freeDesc (q + q')).f = (freeDesc q).f + (freeDesc q').f
            simp only [freeDesc_f, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
            rfl)
          map_smul' := fun c q => Monad.Algebra.Hom.ext (by
            show (freeDesc (c • q)).f = c • (freeDesc q).f
            simp only [freeDesc_f, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
            rfl)
          invFun := freeRestrict
          left_inv := freeRestrict_freeDesc
          right_inv := freeDesc_freeRestrict }).op)
      fun f => Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun q =>
        map_freeDesc f q))

/-- If a motion moves the first of two free factors by `J`, it acts on the maps into a module as `J`
followed by the action. -/
theorem loopOperation_homModel (J : ∀ x : A, x ⟶ a.X ⊗ x) (x y : A)
    (hJ : σ.loopMap p x y ≫ φ.hom.app (x ⊗ y) = φ.hom.app (x ⊗ y) ≫ freeJumpLoop a J x y)
    (q : x ⊗ y ⟶ m.A) :
    loopOperation (homModelOneDiscIso φ m) p x y q =
      J x ▷ y ≫ (α_ a.X x y).hom ≫ a.X ◁ q ≫ moduleAct m := by
  have h₁ : ∀ u : (σ.oneDisc e₁).obj (x ⊗ y) ⟶ m,
      ((σ.postcomp ((linearYonedaOp k _).obj (op m))).loopMap p x y).unop.hom u =
        σ.loopMap p x y ≫ u :=
    fun u => by rw [loopMap_postcomp]; rfl
  refine freeDesc_injective ?_
  show freeDesc (freeRestrict (φ.inv.app (x ⊗ y) ≫
    (((σ.postcomp ((linearYonedaOp k _).obj (op m))).loopMap p x y).unop.hom
      (φ.hom.app (x ⊗ y) ≫ freeDesc q)))) = _
  let u : (σ.oneDisc e₁).obj (x ⊗ y) ⟶ m := φ.hom.app (x ⊗ y) ≫ freeDesc q
  refine ((congrArg (fun w : (σ.oneDisc e₁).obj (x ⊗ y) ⟶ m =>
    freeDesc (freeRestrict (φ.inv.app (x ⊗ y) ≫ w))) (h₁ u))).trans ?_
  rw [freeDesc_freeRestrict]
  show φ.inv.app (x ⊗ y) ≫ σ.loopMap p x y ≫ φ.hom.app (x ⊗ y) ≫ freeDesc q = _
  rw [reassoc_of% hJ, Iso.inv_hom_id_app_assoc, freeJumpLoop_comp_freeDesc]

end Free

end Canon.DiscCocone

end
