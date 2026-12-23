/-
A module functor that is linear but not right exact: the kernel of an operator on the
representations of a monoid.
-/
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.PrTensor.Bimodule
import Canon.TensorCat.BimoduleBalanced
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer

/-!
# The kernel of an operator as a module functor

Vector spaces act on the representations of a monoid `G`: a space `V` sends a representation `X` to
`V ⊗ X`, with `G` acting on the second factor. For an element `g` of `G` the functor that sends `X`
to the kernel of `g` on `X` is linear, and it commutes with this action because tensoring with a
vector space preserves kernels. It does not preserve epimorphisms.

* `Published5.KernelFunctor.leftLinearOfMono`: a subfunctor of a module functor that is stable under
  the action is a module functor.
* `Published5.KernelFunctor.repBimod k G`: the representations of `G` as a bimodule category over
  the vector spaces on the left and the representations of `G` on the right.
* `Published5.KernelFunctor.kernelFunctor k g`, `Published5.KernelFunctor.kernelLeftLinear k g`: the
  functor that sends a representation to the kernel of `g`, and its isomorphisms
  `ker (V ⊗ g) ≅ V ⊗ ker g`.
* `Published5.KernelFunctor.exists_epi_not_epi_map`: for the free monoid on one element `g` this
  functor does not preserve epimorphisms.
-/

namespace Published5.KernelFunctor

open CategoryTheory MonoidalCategory TensorCat PrTensor PrTensorLemmas

open scoped MonoidalLeftAction

open Functor.OplaxLeftLinear

universe u v₁ v₂ v₃ u₁ u₂ u₃

section Subfunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
variable {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- Let `ι : F ⟶ U` be a natural transformation to a module functor such that the morphisms
`c ⊴ₗ ι` are monomorphisms. Isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` that are compatible with those of
`U` make `F` a module functor. -/
@[reducible]
def leftLinearOfMono {F U : M ⥤ N} [U.LeftLinear C] (ι : F ⟶ U)
    (hι : ∀ (c : C) (m : M), Mono (c ⊴ₗ ι.app m))
    (e : ∀ (c : C) (m : M), F.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.obj m)
    (he : ∀ (c : C) (m : M), (e c m).hom ≫ c ⊴ₗ ι.app m = ι.app (c ⊙ₗ m) ≫ δₗ U c m) :
    F.LeftLinear C :=
  leftLinearOfLineator F e
    (fun {c c'} f m => by
      have := hι c' m
      rw [← cancel_mono (c' ⊴ₗ ι.app m), Category.assoc, Category.assoc, he,
        ← MonoidalLeftAction.action_exchange, reassoc_of% (he c m), ι.naturality_assoc]
      simp)
    (fun c {m m'} f => by
      have := hι c m'
      rw [← cancel_mono (c ⊴ₗ ι.app m'), Category.assoc, Category.assoc, he,
        ← MonoidalLeftAction.actionHomRight_comp, ι.naturality, ι.naturality_assoc,
        MonoidalLeftAction.actionHomRight_comp, reassoc_of% (he c m)]
      simp)
    (fun c c' m => by
      have := hι (c ⊗ c') m
      have h : c ⊴ₗ c' ⊴ₗ ι.app m =
          (αₗ c c' (F.obj m)).inv ≫ (c ⊗ c') ⊴ₗ ι.app m ≫ (αₗ c c' (U.obj m)).hom := by simp
      have : Mono (c ⊴ₗ c' ⊴ₗ ι.app m) := by
        rw [h]
        infer_instance
      have h' : (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ c' ⊴ₗ ι.app m =
          (c ⊗ c') ⊴ₗ ι.app m ≫ (αₗ c c' (U.obj m)).hom := by simp
      rw [← cancel_mono (c ⊴ₗ c' ⊴ₗ ι.app m)]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionHomRight_comp, he c' m, MonoidalLeftAction.actionHomRight_comp,
        reassoc_of% (he c (c' ⊙ₗ m)), ι.naturality_assoc, h', reassoc_of% (he (c ⊗ c') m)]
      simp)
    (fun m => by
      have := hι (𝟙_ C) m
      have : Mono (ι.app m) := by
        have h : ι.app m =
            (λₗ (F.obj m)).inv ≫ 𝟙_ C ⊴ₗ ι.app m ≫ (λₗ (U.obj m)).hom := by simp
        rw [h]
        infer_instance
      have h' : (λₗ[C] (F.obj m)).hom ≫ ι.app m = 𝟙_ C ⊴ₗ ι.app m ≫ (λₗ (U.obj m)).hom := by simp
      rw [← cancel_mono (ι.app m), Category.assoc, ι.naturality, h', reassoc_of% (he (𝟙_ C) m)]
      simp)

end Subfunctor

section Rep

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- Vector spaces act on the representations of a monoid `G`: the representation `V ⊙ₗ X` is
`V ⊗ X`, with `G` acting on the second factor. -/
@[reducible]
noncomputable def repLeftAction :
    MonoidalLeftAction (ModuleCat.{u} k) (Action (ModuleCat.{u} k) G) where
  actionObj V X := (trivialFunctor k G).obj V ⊗ X
  actionHomLeft f X := (trivialFunctor k G).map f ▷ X
  actionHomRight V _ _ g := (trivialFunctor k G).obj V ◁ g
  actionHom f g := (trivialFunctor k G).map f ⊗ₘ g
  actionAssocIso V W X := Action.mkIso (α_ V W X.V) fun g => by
    change (𝟙 (V ⊗ W) ⊗ₘ X.ρ g) ≫ (α_ V W X.V).hom = (α_ V W X.V).hom ≫ (𝟙 V ⊗ₘ (𝟙 W ⊗ₘ X.ρ g))
    simp
  actionUnitIso X := Action.mkIso (λ_ X.V) fun g => by
    change (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ X.ρ g) ≫ (λ_ X.V).hom = (λ_ X.V).hom ≫ X.ρ g
    simp
  actionHom_def f g := by ext : 1; exact tensorHom_def f g.hom
  actionHomRight_id V X := by ext : 1; exact MonoidalCategory.whiskerLeft_id V X.V
  id_actionHomLeft V X := by ext : 1; exact MonoidalCategory.id_whiskerRight V X.V
  actionHom_comp f₁ f₂ g₁ g₂ := by
    ext : 1
    exact (tensorHom_comp_tensorHom f₁ g₁.hom f₂ g₂.hom).symm
  actionAssocIso_hom_naturality f g h := by ext : 1; exact associator_naturality f g h.hom
  actionUnitIso_hom_naturality g := by ext : 1; exact (leftUnitor_naturality g.hom).symm
  whiskerLeft_actionHomLeft V _ _ f X := by ext : 1; exact whisker_assoc V f X.V
  whiskerRight_actionHomLeft {V V'} W f X := by
    ext : 1
    change f ▷ W ▷ X.V = (α_ V W X.V).hom ≫ f ▷ (W ⊗ X.V) ≫ (α_ V' W X.V).inv
    simp
  associator_actionHom V₁ V₂ V₃ X := by ext : 1; exact pentagon V₁ V₂ V₃ X.V
  leftUnitor_actionHom V X := by ext : 1; exact leftUnitor_whiskerRight V X.V
  rightUnitor_actionHom V X := by ext : 1; exact (triangle V X.V).symm

/-- The tensor category of vector spaces. -/
@[reducible]
def vectTensCat : TensCat k where
  carrier := ModuleCat.{u} k
  isPrTensor := isPrTensor_moduleCat k

/-- The tensor category of representations of a monoid. -/
@[reducible]
noncomputable def repTensCat : TensCat k where
  carrier := Action (ModuleCat.{u} k) G
  isPrTensor := isPrTensor_action k G

/-- The representations of a monoid as a bimodule category: vector spaces act from the left, and
representations act from the right by the tensor product. -/
@[reducible]
noncomputable def repBimod : BimodCatB (vectTensCat k) (repTensCat k G) where
  carrier := Action (ModuleCat.{u} k) G
  leftAction := repLeftAction k G
  bimodule :=
    letI := repLeftAction k G
    { middleAssocIso V X Y := α_ ((trivialFunctor k G).obj V) X Y
      middleAssocIso_hom_naturality f g h := associator_naturality ((trivialFunctor k G).map f) g h
      pentagon_left V W X Y := by
        ext : 1
        change ((αₗ V W X).hom ▷ Y ≫ (α_ ((trivialFunctor k G).obj V) (W ⊙ₗ X) Y).hom ≫
            (trivialFunctor k G).obj V ◁ (α_ ((trivialFunctor k G).obj W) X Y).hom).hom =
          ((α_ ((trivialFunctor k G).obj (V ⊗ W)) X Y).hom ≫ (αₗ V W (X ⊗ Y)).hom).hom
        simp only [Action.comp_hom, Action.associator_hom_hom, Action.whiskerRight_hom,
          Action.whiskerLeft_hom]
        exact pentagon V W X.V Y.V
      pentagon_right V X Y Z :=
        BimoduleCategory.pentagon_right ((trivialFunctor k G).obj V) X Y Z
      triangle_left X Y := by
        ext : 1
        change ((α_ ((trivialFunctor k G).obj (𝟙_ (ModuleCat.{u} k))) X Y).hom ≫
          (λₗ[ModuleCat.{u} k] (X ⊗ Y)).hom).hom = ((λₗ[ModuleCat.{u} k] X).hom ▷ Y).hom
        simp only [Action.comp_hom, Action.associator_hom_hom, Action.whiskerRight_hom]
        exact (leftUnitor_whiskerRight X.V Y.V).symm
      triangle_right V X := BimoduleCategory.triangle_right ((trivialFunctor k G).obj V) X }
  isLocallyPresentable := isLocallyPresentable_action k G
  leftAction_bilinear :=
    ⟨fun V => (isPrTensor_action k G).isCocontinuousBilinear_curriedTensor.1
        ((trivialFunctor k G).obj V),
      fun X => (isCocontinuousLinear_trivialFunctor k G).comp k
        ((isPrTensor_action k G).isCocontinuousBilinear_curriedTensor.2 X)⟩
  rightAction_bilinear :=
    ⟨(isPrTensor_action k G).isCocontinuousBilinear_curriedTensor.2,
      (isPrTensor_action k G).isCocontinuousBilinear_curriedTensor.1⟩

attribute [local instance] repLeftAction

/-- The functor that forgets the action of `G` commutes with tensoring with vector spaces. -/
@[reducible]
noncomputable def forgetLeftLinear :
    (Action.forget (ModuleCat.{u} k) G).LeftLinear (ModuleCat.{u} k) :=
  leftLinearOfLineator _ (fun V X => Iso.refl (V ⊗ X.V))
    (fun {V W} f X => by
      change f ▷ X.V ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ X.V
      simp)
    (fun V {X Y} f => by
      change V ◁ f.hom ≫ 𝟙 _ = 𝟙 _ ≫ V ◁ f.hom
      simp)
    (fun V W X => by
      change 𝟙 _ ≫ (α_ V W X.V).hom = (α_ V W X.V).hom ≫ 𝟙 _ ≫ V ◁ 𝟙 _
      simp)
    (fun X => by
      change 𝟙 _ ≫ (λ_ X.V).hom = (λ_ X.V).hom
      simp)

attribute [local instance] forgetLeftLinear

variable {G}

/-- The functor that sends a representation of `G` to the kernel of the operator by which the
element `g` acts. -/
def kernelFunctor (g : G) : Action (ModuleCat.{u} k) G ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (LinearMap.ker (X.ρ g).hom)
  map {X Y} f := ModuleCat.ofHom (f.hom.hom.restrict fun x hx => by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.comm g)) x
    change f.hom.hom ((X.ρ g).hom x) = (Y.ρ g).hom (f.hom.hom x) at h
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← h, hx, map_zero])

/-- The inclusion of the kernel of `g` into a representation. -/
def kernelInclusion (g : G) : kernelFunctor k g ⟶ Action.forget (ModuleCat.{u} k) G where
  app X := ModuleCat.ofHom (LinearMap.ker (X.ρ g).hom).subtype

/-- The isomorphism `ker (V ⊗ g) ≅ V ⊗ ker g`. -/
noncomputable def kernelLineator (g : G) (V : ModuleCat.{u} k) (X : Action (ModuleCat.{u} k) G) :
    (kernelFunctor k g).obj (V ⊙ₗ X) ≅ V ⊗ (kernelFunctor k g).obj X :=
  (LinearMap.tensorKerEquiv k V (X.ρ g).hom).symm.toModuleIso

/-- The isomorphism `ker (V ⊗ g) ≅ V ⊗ ker g` is compatible with the inclusions into `V ⊗ X`. -/
theorem kernelLineator_hom_comp (g : G) (V : ModuleCat.{u} k) (X : Action (ModuleCat.{u} k) G) :
    (kernelLineator k g V X).hom ≫ V ◁ (kernelInclusion k g).app X =
      (kernelInclusion k g).app (V ⊙ₗ X) := by
  have h := LinearMap.lTensor_ker_subtype_tensorKerEquiv_symm k V (X.ρ g).hom
  exact ModuleCat.hom_ext (LinearMap.ext h)

/-- The functor that sends a representation to the kernel of `g` is a module functor over the
vector spaces. -/
@[reducible]
noncomputable def kernelLeftLinear (g : G) : (kernelFunctor k g).LeftLinear (ModuleCat.{u} k) :=
  leftLinearOfMono (kernelInclusion k g)
    (fun V X => (ModuleCat.mono_iff_injective _).2 <|
      Module.Flat.lTensor_preserves_injective_linearMap (M := V)
        (LinearMap.ker (X.ρ g).hom).subtype (Submodule.injective_subtype _))
    (kernelLineator k g)
    (fun V X => (kernelLineator_hom_comp k g V X).trans (Category.comp_id _).symm)

/-- The functor that sends a representation to the kernel of `g` is additive. -/
instance additive_kernelFunctor (g : G) : (kernelFunctor k g).Additive where

/-- The functor that sends a representation to the kernel of `g` is linear. -/
instance linear_kernelFunctor (g : G) : (kernelFunctor k g).Linear k where

end Rep

section Powers

variable (k : Type u) [Field k]

/-- The representation of the free monoid on one element that is given by an endomorphism. -/
def powersRep {V : ModuleCat.{u} k} (N : End V) : Action (ModuleCat.{u} k) (Multiplicative ℕ) :=
  ⟨V, powersHom (End V) N⟩

/-- A linear map that commutes with two endomorphisms is a morphism of representations of the free
monoid on one element. -/
def powersRepHom {V W : ModuleCat.{u} k} {N : End V} {N' : End W} (f : V ⟶ W)
    (h : N ≫ f = f ≫ N') : powersRep k N ⟶ powersRep k N' where
  hom := f
  comm n := by
    change (N ^ n.toAdd : End V) ≫ f = f ≫ (N' ^ n.toAdd : End W)
    induction n.toAdd with
    | zero => exact (Category.id_comp f).trans (Category.comp_id f).symm
    | succ n ih =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih, reassoc_of% h]

/-- The functor that sends a representation of the free monoid on one element to the kernel of that
element does not preserve epimorphisms: the Jordan block of size two maps onto its quotient of
dimension one, and this map vanishes on the kernel. -/
theorem exists_epi_not_epi_map :
    ∃ (X Y : Action (ModuleCat.{u} k) (Multiplicative ℕ)) (f : X ⟶ Y),
      Epi f ∧ ¬ Epi ((kernelFunctor k (Multiplicative.ofAdd 1)).map f) := by
  let V : ModuleCat.{u} k := ModuleCat.of k (k × k)
  let W : ModuleCat.{u} k := ModuleCat.of k k
  let N : End V := ModuleCat.ofHom ((LinearMap.inl k k k).comp (LinearMap.snd k k k))
  let p : V ⟶ W := ModuleCat.ofHom (LinearMap.snd k k k)
  have h : N ≫ p = p ≫ (0 : W ⟶ W) := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  refine ⟨powersRep k N, powersRep k (0 : W ⟶ W), powersRepHom k p h, ?_, fun hp => ?_⟩
  · have : Epi p := (ModuleCat.epi_iff_surjective p).2 Prod.snd_surjective
    exact (Action.forget (ModuleCat.{u} k) (Multiplicative ℕ)).epi_of_epi_map this
  · obtain ⟨⟨⟨a, b⟩, hx⟩, hy⟩ := (ModuleCat.epi_iff_surjective _).1 hp
      ⟨(1 : k), by
        change ((0 : End W) ^ 1 : End W).hom 1 = 0
        rw [pow_one]
        rfl⟩
    have hb : b = 0 := by
      change (N ^ 1 : End V).hom (a, b) = 0 at hx
      rw [pow_one] at hx
      exact congrArg Prod.fst hx
    have : b = 1 := congrArg Subtype.val hy
    exact one_ne_zero (this.symm.trans hb)

end Powers

end Published5.KernelFunctor
