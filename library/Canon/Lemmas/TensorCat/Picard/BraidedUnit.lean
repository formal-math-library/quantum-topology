/-
A braided category as a module category over itself, and the product of it with a module
category.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.Picard.BimodClass
import Canon.TensorCat.Picard.ModuleCat
import Canon.TensorCat.TC.Adjunction

/-!
# The unit of the product of module categories over a braided category

The bimodule category that the left action of a braided category `C` on itself induces has the
right action `m ⊙ᵣ x = x ⊗ m`. The braiding makes the identity a bimodule equivalence between it
and the regular bimodule category. Restricting the left unit law along this equivalence presents
`M` as the product `C ⊠_C M` of module categories.

* `TensorCat.SemisimpleModuleCat.selfToRegular C`: the equivalence.
* `TensorCat.SemisimpleModuleCat.selfProduct M`: the product `C ⊠_C M = M`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Coherence

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The braiding `x ⊗ m ≅ m ⊗ x` carries the induced right action to the tensor product: its
compatibility with the associativity constraints. -/
theorem braidingInv_associativity (m x y : A) :
    (β_ m (x ⊗ y)).inv ≫ (α_ m x y).inv =
      ((β_ x y).hom ▷ m ≫ (α_ y x m).hom) ≫ (β_ (x ⊗ m) y).inv ≫ (β_ m x).inv ▷ y := by
  simp [BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv]

/-- The braiding carries the middle associator of the induced bimodule category to the
associator. -/
theorem braidingInv_middle (c m d : A) :
    ((α_ d c m).inv ≫ (β_ c d).inv ▷ m ≫ (α_ c d m).hom) ≫ c ◁ (β_ m d).inv =
      (β_ (c ⊗ m) d).inv ≫ (α_ c m d).hom := by
  simp [BraidedCategory.braiding_tensor_left_inv]

/-- The braiding carries the tensor product to the induced right action: its compatibility with
the associativity constraints. -/
theorem braidingHom_associativity (m x y : A) :
    (β_ m (x ⊗ y)).hom ≫ (β_ x y).hom ▷ m ≫ (α_ y x m).hom =
      (α_ m x y).inv ≫ (β_ (m ⊗ x) y).hom ≫ y ◁ (β_ m x).hom := by
  simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact BraidedCategory.yang_baxter m x y

/-- The balancing `(x ⊗ m) ⊙ n ≅ m ⊙ (x ⊙ n)` commutes with the left action. -/
theorem braidingInv_action {N : Type u} [Category.{v} N] [MonoidalLeftAction A N] (a m x : A)
    (n : N) :
    ((β_ (a ⊗ m) x).inv ⊵ₗ n ≫ (αₗ (a ⊗ m) x n).hom) ≫ (αₗ a m (x ⊙ₗ n)).hom =
      ((α_ x a m).inv ≫ (β_ a x).inv ▷ m ≫ (α_ a x m).hom) ⊵ₗ n ≫ (αₗ a (x ⊗ m) n).hom ≫
        a ⊴ₗ ((β_ m x).inv ⊵ₗ n ≫ (αₗ m x n).hom) := by
  simp only [MonoidalLeftAction.actionHomRight_comp, actionHomRight_assocIso,
    actionHomRight_actionHomLeft, Category.assoc, Iso.hom_inv_id_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  congr 2
  simp [BraidedCategory.braiding_tensor_left_inv]

end Coherence

section Restrict

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M M' : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction C M']
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

attribute [local instance] leftLinearId

omit [Preadditive N] [Linear k N] in
/-- The lineators of an identity functor are identities. -/
theorem μₗ_leftLinearId (c : C) (n : N) : μₗ (𝟭 N) c n = 𝟙 (c ⊙ₗ n) :=
  rfl

/-- A balanced functor on `M' × N` restricted along a right module functor `M ⥤ M'`. -/
def BalancedFunctor.restrictFirst (B : BalancedFunctor k C M' N L) (F : M ⥤ M')
    [F.RightLinear C] (hF : IsRightExactLinear k F) : BalancedFunctor k C M N L where
  functor := F ⋙ B.functor
  isRightExactBilinear :=
    ⟨fun m => B.isRightExactBilinear.1 (F.obj m), fun n => hF.comp (B.isRightExactBilinear.2 n)⟩
  balancing m c n := (B.functor.mapIso (Functor.RightLinear.μᵣIso F m c).symm).app n ≪≫
    B.balancing (F.obj m) c n
  balancing_naturality {m m' c c' n n'} f g h := by
    simpa [BalancedFunctor.restrictBalancing_hom, μₗ_leftLinearId] using
      B.restrictBalancing_naturality F (𝟭 N) f g h
  pentagon m c c' n := by
    simpa [BalancedFunctor.restrictBalancing_hom, μₗ_leftLinearId] using
      B.restrictBalancing_pentagon F (𝟭 N) m c c' n
  triangle m n := by
    simpa [BalancedFunctor.restrictBalancing_hom, μₗ_leftLinearId] using B.restrictBalancing_triangle F (𝟭 N) m n

/-- Restriction along a right module functor, as a functor of balanced functors. -/
def BalancedFunctor.restrictFirstFunctor (F : M ⥤ M') [F.RightLinear C]
    (hF : IsRightExactLinear k F) :
    BalancedFunctor k C M' N L ⥤ BalancedFunctor k C M N L where
  obj B := B.restrictFirst F hF
  map {B B'} η :=
    { natTrans := Functor.whiskerLeft F η.natTrans
      comm := fun m c n => by
        change ((B.functor.map (δᵣ F m c)).app n ≫ (B.balancing (F.obj m) c n).hom) ≫
            (η.natTrans.app (F.obj m)).app (c ⊙ₗ n) =
          (η.natTrans.app (F.obj (m ⊙ᵣ c))).app n ≫
            (B'.functor.map (δᵣ F m c)).app n ≫ (B'.balancing (F.obj m) c n).hom
        rw [Category.assoc, η.comm, ← NatTrans.naturality_app_assoc] }

end Restrict

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k) [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- The identity functor between the two bimodule categories on `C`. -/
def selfFunctor : (self C).toBimod.carrier ⥤ (FinBimodCat.regular C).carrier :=
  𝟭 C.carrier

/-- Its right lineator `x ⊗ m ≅ m ⊗ x` is the inverse braiding. -/
@[reducible]
def selfFunctorRightLinear : (selfFunctor C).RightLinear C.carrier :=
  rightLinearOfLineator (selfFunctor C)
    (fun (m : C.carrier) (x : C.carrier) => (β_ m x).symm)
    (fun (m : C.carrier) _ _ f => (BraidedCategory.braiding_inv_naturality_left f m))
    (fun {m m'} f c => (BraidedCategory.braiding_inv_naturality_right c f))
    (fun (m : C.carrier) (x : C.carrier) (y : C.carrier) => braidingInv_associativity m x y)
    (fun (m : C.carrier) => by
      change (β_ m (𝟙_ C.carrier)).inv ≫ (ρ_ m).hom = (λ_ m).hom
      simp)

/-- The identity of `C`, from the bimodule category induced by the left action to the regular
one, with right lineator `x ⊗ m ≅ m ⊗ x` the inverse braiding. -/
def selfToRegular : (self C).toBimod ⟶ FinBimodCat.regular C where
  toFunctor := selfFunctor C
  leftLinear := leftLinearOfLineator (selfFunctor C)
    (fun c m => Iso.refl ((c : C.carrier) ⊙ₗ (m : C.carrier)))
    (fun f m => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c _ _ f => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun (c : C.carrier) (c' : C.carrier) (m : C.carrier) => by
      change 𝟙 ((c ⊗ c') ⊗ m) ≫ (α_ c c' m).hom = (α_ c c' m).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 (c' ⊗ m)
      simp)
    (fun (m : C.carrier) => by
      change 𝟙 (𝟙_ C.carrier ⊗ m) ≫ (λ_ m).hom = (λ_ m).hom
      simp)
  rightLinear := selfFunctorRightLinear C
  isRightExactLinear := isRightExactLinear_id
  middle (c : C.carrier) (m : C.carrier) (d : C.carrier) := by
    change ((α_ d c m).inv ≫ (β_ c d).inv ▷ m ≫ (α_ c d m).hom) ≫ 𝟙 _ ≫ c ◁ (β_ m d).inv =
      (β_ (c ⊗ m) d).inv ≫ (𝟙 (c ⊗ m)) ▷ d ≫ (α_ c m d).hom
    simp only [id_whiskerRight, Category.id_comp]
    exact braidingInv_middle c m d

/-- The braiding of `C`, as a family of isomorphisms. -/
def selfBraiding (m x : C.carrier) : m ⊗ x ≅ x ⊗ m :=
  β_ m x

/-- The identity functor from the regular bimodule category to the induced one. -/
def toSelfFunctor : (FinBimodCat.regular C).carrier ⥤ (self C).toBimod.carrier :=
  𝟭 C.carrier

/-- Its right lineator `m ⊗ x ≅ x ⊗ m` is the braiding. -/
@[reducible]
def toSelfFunctorRightLinear : (toSelfFunctor C).RightLinear C.carrier :=
  rightLinearOfLineator (toSelfFunctor C)
    (fun m x => selfBraiding C m x)
    (fun (m : C.carrier) _ _ f => BraidedCategory.braiding_naturality_right m f)
    (fun {m m'} f c => BraidedCategory.braiding_naturality_left (C := C.carrier) f c)
    (fun (m : C.carrier) (x : C.carrier) (y : C.carrier) => braidingHom_associativity m x y)
    (fun (m : C.carrier) => by
      change (β_ m (𝟙_ C.carrier)).hom ≫ (λ_ m).hom = (ρ_ m).hom
      simp)

attribute [local instance] selfFunctorRightLinear toSelfFunctorRightLinear

variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] {C}

/-- Restriction along the identity between the two bimodule categories on `C` is an equivalence
of categories of balanced functors. -/
theorem isEquivalence_restrictFirstFunctor (M : SemisimpleModuleCat k C) :
    (BalancedFunctor.restrictFirstFunctor (N := M.toBimod.carrier) (L := L) (selfFunctor C)
      (C := C.carrier) (selfToRegular C).isRightExactLinear).IsEquivalence where
  faithful := ⟨fun {B B'} η η' h => by
    refine BalancedFunctor.Hom.ext ?_
    ext m n
    exact congrArg (fun t => (t.natTrans.app m).app n) h⟩
  full := ⟨fun {B B'} η => by
    let ν : B.functor ⟶ B'.functor := η.natTrans
    refine ⟨{ natTrans := ν, comm := fun m c n => ?_ }, ?_⟩
    · have h := η.comm m c n
      change ((B.functor.map (δᵣ (selfFunctor C) m c)).app n ≫
            (B.balancing ((selfFunctor C).obj m) c n).hom) ≫
            (ν.app ((selfFunctor C).obj m)).app (c ⊙ₗ n) =
          (ν.app ((selfFunctor C).obj (m ⊙ᵣ c))).app n ≫
            (B'.functor.map (δᵣ (selfFunctor C) m c)).app n ≫
              (B'.balancing ((selfFunctor C).obj m) c n).hom at h
      rw [Category.assoc, ← NatTrans.naturality_app_assoc] at h
      exact ((B.functor.mapIso
        (Functor.RightLinear.μᵣIso (selfFunctor C) m c).symm).app n).cancel_iso_hom_left _ _ |>.1 h
    · apply BalancedFunctor.Hom.ext
      rfl⟩
  essSurj := ⟨fun B => ⟨B.restrictFirst (toSelfFunctor C) isRightExactLinear_id,
    ⟨BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
      have key : (toSelfFunctor C).map (δᵣ (selfFunctor C) m c) ≫
          δᵣ (toSelfFunctor C) ((selfFunctor C).obj m) c = 𝟙 _ :=
        (selfBraiding C m c).inv_hom_id
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      change (B.functor.map ((toSelfFunctor C).map (δᵣ (selfFunctor C) m c))).app n ≫
          (B.functor.map (δᵣ (toSelfFunctor C) ((selfFunctor C).obj m) c)).app n ≫
            (B.balancing m c n).hom = (B.balancing m c n).hom
      have e : (B.functor.map ((toSelfFunctor C).map (δᵣ (selfFunctor C) m c))).app n ≫
          (B.functor.map (δᵣ (toSelfFunctor C) ((selfFunctor C).obj m) c)).app n =
            (B.functor.map (𝟙 _)).app n := by
        refine (congrArg (fun t => NatTrans.app t n) (B.functor.map_comp _ _).symm).trans ?_
        exact congrArg (fun t => (B.functor.map t).app n) key
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ (B.balancing m c n).hom)
        (e.trans (congrArg (fun t => NatTrans.app t n) (B.functor.map_id _)))).trans
        (Category.id_comp _)⟩⟩⟩

/-- The product `C ⊠_C M = M` of module categories: the action, with the balancing
`(x ⊗ m) ⊙ n ≅ m ⊙ (x ⊙ n)` given by the inverse braiding, is a composite of the induced
bimodule categories. -/
def selfComposite (M : SemisimpleModuleCat k C) :
    FinBimodCat.Composite (self C).toBimod M.toBimod M.toBimod where
  functor := (FinBimodCat.Composite.leftUnit M.toBimod).functor.restrictFirst (selfFunctor C)
    (selfToRegular C).isRightExactLinear
  isRelativeDeligneProduct :=
    { abelian := M.toBimod.isFiniteAbelian.abelian
      isEquivalence := fun L _ _ _ => by
        have := (FinBimodCat.Composite.leftUnit M.toBimod).isRelativeDeligneProduct.isEquivalence L
        have := isEquivalence_restrictFirstFunctor (L := L) M
        exact Functor.isEquivalence_of_iso
          (F := (FinBimodCat.Composite.leftUnit M.toBimod).functor.postcompFunctor L ⋙
            BalancedFunctor.restrictFirstFunctor (selfFunctor C)
              (selfToRegular C).isRightExactLinear)
          (NatIso.ofComponents
            (fun G => BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
              refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
              exact (G.obj.map_comp _ _).symm)
            (fun {G G'} θ => by
              refine BalancedFunctor.Hom.ext ?_
              exact (Category.comp_id _).trans (Category.id_comp _).symm)) }
  leftLinear n := (FinBimodCat.Composite.leftUnit M.toBimod).leftLinear n
  rightLinear m := (FinBimodCat.Composite.leftUnit M.toBimod).rightLinear ((selfFunctor C).obj m)
  isBimoduleBalanced := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := (FinBimodCat.Composite.leftUnit M.toBimod).isBimoduleBalanced
    refine ⟨fun a m {n n'} g => h₁ a ((selfFunctor C).obj m) g,
      fun {m m'} f n c => h₂ ((selfFunctor C).map f) n c,
      fun a m n c => h₃ a ((selfFunctor C).obj m) n c, fun a m β n => ?_, fun m β n c => ?_⟩
    · exact braidingInv_action (N := M.carrier) (a : C.carrier) (m : C.carrier) β n
    · have e₅ := h₅ ((selfFunctor C).obj m) β n c
      have e₂ := h₂ (δᵣ (selfFunctor C) m β) n c
      refine (Category.assoc _ _ _).trans ((congrArg _ e₅).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₂).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg _ ?_)
      exact (MonoidalRightAction.comp_actionHomLeft _ _ _).symm

/-- The composite `C ⊠_C M = M` is a product of module categories. -/
theorem isModuleComposite_selfComposite (M : SemisimpleModuleCat k C) :
    IsModuleComposite (selfComposite M) := by
  intro m x n
  rfl

variable (C) in
/-- The associator of `C`, as a family of isomorphisms. -/
def selfAssociator (a b c : C.carrier) : (a ⊗ b) ⊗ c ≅ a ⊗ b ⊗ c :=
  α_ a b c

variable (C) in
/-- The associator of `C` is an associativity isomorphism of `C ⊠_C C = C` with itself. -/
def selfAssocIso :
    BimodClass.AssocIso (selfComposite (self C)) (selfComposite (self C))
      (selfComposite (self C)) (selfComposite (self C)) where
  iso a b c := selfAssociator C a b c
  iso_naturality {a₁ a₂} {a₃ a₄} {m m'} f g h := by
    have key : ∀ {x₁ x₂ x₃ x₄ y₁ y₂ : C.carrier} (f : x₁ ⟶ x₂) (g : x₃ ⟶ x₄) (h : y₁ ⟶ y₂),
        (f ▷ x₃ ≫ x₂ ◁ g) ▷ y₁ ≫ (x₂ ⊗ x₄) ◁ h ≫ (α_ x₂ x₄ y₂).hom =
          (α_ x₁ x₃ y₁).hom ≫ f ▷ (x₃ ⊗ y₁) ≫ x₂ ◁ (g ▷ y₁ ≫ x₄ ◁ h) := by
      intro x₁ x₂ x₃ x₄ y₁ y₂ f g h
      simp
    exact key f g h
  iso_balancing_left (m : C.carrier) (b : C.carrier) (n : C.carrier) (x : C.carrier) := by
    change ((β_ m b).inv ▷ n ≫ (α_ m b n).hom) ▷ x ≫ (α_ m (b ⊗ n) x).hom ≫
        m ◁ (α_ b n x).hom =
      (α_ (b ⊗ m) n x).hom ≫ (β_ m b).inv ▷ (n ⊗ x) ≫ (α_ m b (n ⊗ x)).hom
    simp
  iso_balancing_right (m : C.carrier) (n : C.carrier) (g : C.carrier) (x : C.carrier) := by
    change (((α_ m g n).inv ≫ (β_ m g).hom ▷ n) ≫ (α_ g m n).hom) ▷ x ≫
        ((β_ (m ⊗ n) g).inv ▷ x ≫ (α_ (m ⊗ n) g x).hom) ≫ (α_ m n (g ⊗ x)).hom =
      (α_ m (g ⊗ n) x).hom ≫ m ◁ ((β_ n g).inv ▷ x ≫ (α_ n g x).hom)
    simp [BraidedCategory.braiding_tensor_left_inv]
  iso_left (a : C.carrier) (m : C.carrier) (n : C.carrier) (x : C.carrier) := by
    change (α_ a m n).hom ▷ x ≫ (α_ a (m ⊗ n) x).hom ≫ a ◁ (α_ m n x).hom =
      (α_ (a ⊗ m) n x).hom ≫ (α_ a m (n ⊗ x)).hom
    simp
  iso_right (m : C.carrier) (n : C.carrier) (x : C.carrier) (d : C.carrier) := by
    change (((α_ (m ⊗ n) d x).inv ≫ (β_ (m ⊗ n) d).hom ▷ x) ≫ (α_ d (m ⊗ n) x).hom) ≫
        d ◁ (α_ m n x).hom =
      (α_ m n (d ⊗ x)).hom ≫ m ◁ (((α_ n d x).inv ≫ (β_ n d).hom ▷ x) ≫ (α_ d n x).hom) ≫
        (((α_ m d (n ⊗ x)).inv ≫ (β_ m d).hom ▷ (n ⊗ x)) ≫ (α_ d m (n ⊗ x)).hom)
    simp [BraidedCategory.braiding_tensor_left_hom]

end SemisimpleModuleCat

end TensorCat

end
