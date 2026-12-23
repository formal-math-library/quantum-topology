import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Pi

open CategoryTheory Limits TensorProduct

namespace CategoryTheory.GradedVec

variable (k : Type) [Field k] (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]

structure Bichar where
  toFun : A → A → k
  map_add_left : ∀ x x' y, toFun (x + x') y = toFun x y * toFun x' y
  map_add_right : ∀ x y y', toFun x (y + y') = toFun x y * toFun x y'
  map_zero_left : ∀ y, toFun 0 y = 1
  map_zero_right : ∀ x, toFun x 0 = 1

@[nolint unusedArguments]
def GrVec (_β : Bichar k A) : Type 1 := A → FGModuleCat.{0} k

variable {k A}

abbrev tensorFib (X Y : A → FGModuleCat.{0} k) (g : A) : FGModuleCat k :=
  FGModuleCat.of k (∀ a : A, X a ⊗[k] Y (g - a))

abbrev Z0 (g : A) : Type := PLift (g = 0)

abbrev unitFib (g : A) : FGModuleCat.{0} k := FGModuleCat.of k (Z0 g → k)

abbrev tr (X : A → FGModuleCat.{0} k) {a b : A} (h : a = b) : X a →ₗ[k] X b :=
  (eqToHom (congrArg X h)).hom.hom

noncomputable def tensorHomFib {X X' Y Y' : A → FGModuleCat.{0} k} (f : ∀ a, X a ⟶ X' a)
    (f' : ∀ a, Y a ⟶ Y' a) (g : A) : tensorFib X Y g →ₗ[k] tensorFib X' Y' g :=
  LinearMap.pi fun a => TensorProduct.map (f a).hom.hom (f' (g - a)).hom.hom ∘ₗ LinearMap.proj a

noncomputable def assocFib (X Y Z : A → FGModuleCat.{0} k) (g : A) :
    (∀ b : A, tensorFib X Y b ⊗[k] Z (g - b)) →ₗ[k]
      ∀ a : A, X a ⊗[k] tensorFib Y Z (g - a) :=
  LinearMap.pi fun a =>
    (piRight k k (X a) fun c => Y c ⊗[k] Z (g - a - c)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun c =>
      TensorProduct.map LinearMap.id
        (TensorProduct.map (tr Y (add_sub_cancel_left a c)) (tr Z (sub_sub g a c).symm)) ∘ₗ
      (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.proj a) LinearMap.id ∘ₗ LinearMap.proj (a + c)

noncomputable def assocInvFib (X Y Z : A → FGModuleCat.{0} k) (g : A) :
    (∀ a : A, X a ⊗[k] tensorFib Y Z (g - a)) →ₗ[k]
      ∀ b : A, tensorFib X Y b ⊗[k] Z (g - b) :=
  LinearMap.pi fun b => ∑ a : A,
    TensorProduct.map (LinearMap.single k (fun a' => X a' ⊗[k] Y (b - a')) a) LinearMap.id ∘ₗ
      (TensorProduct.assoc k _ _ _).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id
        (TensorProduct.map LinearMap.id (tr Z (sub_sub_sub_cancel_right g b a))) ∘ₗ
      TensorProduct.map LinearMap.id (LinearMap.proj (b - a)) ∘ₗ LinearMap.proj a

noncomputable def leftUnitorFib (X : A → FGModuleCat.{0} k) (g : A) :
    (∀ a : A, (Z0 a → k) ⊗[k] X (g - a)) →ₗ[k] X g :=
  tr X (sub_zero g) ∘ₗ (TensorProduct.lid k _).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj (R := k) (φ := fun _ : Z0 (0 : A) => k) ⟨rfl⟩)
      LinearMap.id ∘ₗ LinearMap.proj 0

noncomputable def leftUnitorInvFib (X : A → FGModuleCat.{0} k) (g : A) :
    X g →ₗ[k] ∀ a : A, (Z0 a → k) ⊗[k] X (g - a) :=
  LinearMap.pi fun (a : A) => if h : a = 0 then
    TensorProduct.map (LinearMap.pi fun _ => LinearMap.id) (tr X (by rw [h, sub_zero])) ∘ₗ
      (TensorProduct.lid k _).symm.toLinearMap
  else 0

noncomputable def rightUnitorFib (X : A → FGModuleCat.{0} k) (g : A) :
    (∀ a : A, X a ⊗[k] (Z0 (g - a) → k)) →ₗ[k] X g :=
  (TensorProduct.rid k _).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (LinearMap.proj (R := k) (φ := fun _ : Z0 (g - g) => k) ⟨sub_self g⟩) ∘ₗ
    LinearMap.proj g

noncomputable def rightUnitorInvFib (X : A → FGModuleCat.{0} k) (g : A) :
    X g →ₗ[k] ∀ a : A, X a ⊗[k] (Z0 (g - a) → k) :=
  LinearMap.pi fun (a : A) => if h : a = g then
    TensorProduct.map (tr X h.symm)
      (LinearMap.pi fun _ => LinearMap.id : k →ₗ[k] (Z0 (g - a) → k)) ∘ₗ
      (TensorProduct.rid k _).symm.toLinearMap
  else 0

abbrev dualObj (X : A → FGModuleCat.{0} k) (a : A) : FGModuleCat.{0} k :=
  FGModuleCat.of k (Module.Dual k (X (-a)))

noncomputable def evFib (X : A → FGModuleCat.{0} k) (g : A) :
    tensorFib X (dualObj X) g →ₗ[k] (Z0 g → k) :=
  LinearMap.pi fun ⟨h⟩ => ∑ a : A, contractRight k (X a) ∘ₗ
    TensorProduct.map LinearMap.id (tr X (by rw [h, zero_sub, neg_neg])).dualMap ∘ₗ
    LinearMap.proj a

noncomputable def coevFib (X : A → FGModuleCat.{0} k) (g : A) :
    (Z0 g → k) →ₗ[k] tensorFib (dualObj X) X g :=
  LinearMap.pi fun (a : A) => if h : g = 0 then
    TensorProduct.map LinearMap.id (tr X (by rw [h, zero_sub])) ∘ₗ
      (TensorProduct.comm k _ _).toLinearMap ∘ₗ coevaluation k (X (-a)) ∘ₗ
      LinearMap.proj ⟨h⟩
  else 0

noncomputable def evRightFib (X : A → FGModuleCat.{0} k) (g : A) :
    tensorFib (dualObj X) X g →ₗ[k] (Z0 g → k) :=
  LinearMap.pi fun ⟨h⟩ => ∑ a : A, contractLeft k (X (-a)) ∘ₗ
    TensorProduct.map LinearMap.id (tr X (by rw [h, zero_sub])) ∘ₗ LinearMap.proj a

noncomputable def coevRightFib (X : A → FGModuleCat.{0} k) (g : A) :
    (Z0 g → k) →ₗ[k] tensorFib X (dualObj X) g :=
  LinearMap.pi fun (a : A) => if h : g = 0 then
    TensorProduct.map LinearMap.id (tr X (by rw [h, zero_sub, neg_neg])).dualMap ∘ₗ
      coevaluation k (X a) ∘ₗ LinearMap.proj ⟨h⟩
  else 0

abbrev simpleObj (x : A) (a : A) : FGModuleCat.{0} k := FGModuleCat.of k (PLift (a = x) → k)

variable {β : Bichar k A}

instance : Category (GrVec k A β) := inferInstanceAs (Category (A → FGModuleCat.{0} k))

abbrev fib (X : GrVec k A β) : A → FGModuleCat.{0} k := X

abbrev homMk {X Y : GrVec k A β} (f : ∀ a, fib X a →ₗ[k] fib Y a) : X ⟶ Y :=
  fun a => FGModuleCat.ofHom (f a)

instance : Preadditive (GrVec k A β) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ a, fib X a ⟶ fib Y a))
  add_comp _ _ _ f g h := funext fun a => Preadditive.add_comp _ _ _ (f a) (g a) (h a)
  comp_add _ _ _ f g h := funext fun a => Preadditive.comp_add _ _ _ (f a) (g a) (h a)

instance : Linear k (GrVec k A β) where
  homModule X Y := Pi.module A (fun a => fib X a ⟶ fib Y a) k
  smul_comp _ _ _ r f g := funext fun a => Linear.smul_comp _ _ _ r (f a) (g a)
  comp_smul _ _ _ f r g := funext fun a => Linear.comp_smul _ _ _ (f a) r (g a)

namespace AbelianAux

abbrev ev (a : A) : GrVec k A β ⥤ FGModuleCat.{0} k := Pi.eval (fun _ : A => FGModuleCat.{0} k) a

omit [Fintype A] [DecidableEq A] in
theorem hasLimitsOfShape (J : Type) [SmallCategory J] [HasLimitsOfShape J (FGModuleCat.{0} k)] :
    HasLimitsOfShape J (GrVec k A β) :=
  ⟨fun F => @pi.hasLimit_of_hasLimit_comp_eval A (fun _ => FGModuleCat.{0} k) _ J _ F
    (fun _ => inferInstance)⟩

omit [Fintype A] [DecidableEq A] in
theorem hasColimitsOfShape (J : Type) [SmallCategory J]
    [HasColimitsOfShape J (FGModuleCat.{0} k)] : HasColimitsOfShape J (GrVec k A β) :=
  ⟨fun F => @pi.hasColimit_of_hasColimit_comp_eval A (fun _ => FGModuleCat.{0} k) _ J _ F
    (fun _ => inferInstance)⟩

omit [Fintype A] [DecidableEq A] in
theorem preservesLimitsOfShape (J : Type) [SmallCategory J]
    [HasLimitsOfShape J (FGModuleCat.{0} k)] (a : A) :
    PreservesLimitsOfShape J (ev (β := β) a) :=
  ⟨fun {F} => preservesLimit_of_preserves_limit_cone
    (@pi.coneOfConeEvalIsLimit A (fun _ => FGModuleCat.{0} k) _ J _ F _
      fun _ => limit.isLimit _)
    (limit.isLimit _)⟩

omit [Fintype A] [DecidableEq A] in
theorem preservesColimitsOfShape (J : Type) [SmallCategory J]
    [HasColimitsOfShape J (FGModuleCat.{0} k)] (a : A) :
    PreservesColimitsOfShape J (ev (β := β) a) :=
  ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone
    (@pi.coconeOfCoconeEvalIsColimit A (fun _ => FGModuleCat.{0} k) _ J _ F _
      fun _ => colimit.isColimit _)
    (colimit.isColimit _)⟩

end AbelianAux

instance hasFiniteProducts : HasFiniteProducts (GrVec k A β) :=
  ⟨fun _ => AbelianAux.hasLimitsOfShape _⟩

instance hasKernels : HasKernels (GrVec k A β) :=
  ⟨fun _ => (AbelianAux.hasLimitsOfShape (k := k) (A := A) (β := β)
    WalkingParallelPair).has_limit _⟩

instance hasCokernels : HasCokernels (GrVec k A β) :=
  ⟨fun _ => (AbelianAux.hasColimitsOfShape (k := k) (A := A) (β := β)
    WalkingParallelPair).has_colimit _⟩

namespace AbelianAux

instance (a : A) : (ev (β := β) a).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

end AbelianAux

attribute [local instance] AbelianAux.preservesLimitsOfShape AbelianAux.preservesColimitsOfShape

instance isIso_coimageImageComparison {X Y : GrVec k A β} (f : X ⟶ Y) :
    IsIso (Abelian.coimageImageComparison f) := by
  refine (isIso_pi_iff (C := fun _ : A => FGModuleCat.{0} k) _).2 fun a => ?_
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Abelian.PreservesCoimageImageComparison.iso (AbelianAux.ev a) f)).2 inferInstance

noncomputable instance : Abelian (GrVec k A β) := Abelian.ofCoimageImageComparisonIsIso

omit [Fintype A] [DecidableEq A] in
theorem hom_ext {X Y : GrVec k A β} {f f' : X ⟶ Y}
    (h : ∀ a, (f a).hom.hom = (f' a).hom.hom) : f = f' :=
  funext fun a => FGModuleCat.hom_ext (h a)

omit [AddCommGroup A] [Fintype A] [DecidableEq A] in
@[simp] theorem tr_self (X : A → FGModuleCat.{0} k) {a : A} (h : a = a) :
    tr X h = LinearMap.id :=
  rfl

omit [AddCommGroup A] [Fintype A] [DecidableEq A] in
theorem tr_tr (X : A → FGModuleCat.{0} k) {a b c : A} (h : a = b) (h' : b = c) (x : X a) :
    tr X h' (tr X h x) = tr X (h.trans h') x := by
  subst h h'; rfl

@[simp] theorem ofHom_hom_hom {M N : Type} [AddCommGroup M] [Module k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Module.Finite k N] (f : M →ₗ[k] N) :
    (FGModuleCat.ofHom f).hom.hom = f := rfl

end CategoryTheory.GradedVec
