import Canon.Other.Proofs.Algebra.MoritaBicategory.TensorBimodule
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The tensor product of the Morita bicategory

The tensor product over `k` of algebras, bimodules and bimodule maps, as a pseudofunctor on
`Alg2 k`. Its comparison cell for composites is the middle-four interchange
`(n ⊗_B m) ⊗ (n' ⊗_{B'} m') ↦ (n ⊗ n') ⊗_{B ⊗ B'} (m ⊗ m')`.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory CategoryTheory.Prod
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A A' B B' C C' : Alg2 k}

/-- Linear maps out of a tensor product of algebras acting on a tensor product of modules agree if
they do on pure tensors. -/
lemma tensor_ext₄ {P Q R S X : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
    [AddCommGroup R] [Module k R] [AddCommGroup S] [Module k S] [AddCommGroup X] [Module k X]
    {φ ψ : P ⊗[k] Q →ₗ[k] R ⊗[k] S →ₗ[k] X}
    (h : ∀ p q r s, φ (p ⊗ₜ q) (r ⊗ₜ s) = ψ (p ⊗ₜ q) (r ⊗ₜ s)) : φ = ψ :=
  TensorProduct.ext' fun p q => TensorProduct.ext' fun r s => h p q r s

/-- The pure tensor of elements of two bimodules in their tensor product. -/
noncomputable def tmk (M : A ⟶ B) (M' : A' ⟶ B') :
    space M →ₗ[k] space M' →ₗ[k] space (tensorBimodule M M') :=
  TensorProduct.mk k (space M) (space M')

/-- To prove a property of all elements of a tensor product of bimodules, it is enough to prove it
for zero, for pure tensors and for sums. -/
lemma tmk_induction {M : A ⟶ B} {M' : A' ⟶ B'} {motive : space (tensorBimodule M M') → Prop}
    (x : space (tensorBimodule M M')) (zero : motive 0) (tmul : ∀ m m', motive (tmk M M' m m'))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x :=
  TensorProduct.induction_on (motive := motive) x zero tmul add

/-- Linear maps out of a tensor product of bimodules agree if they agree on pure tensors. -/
lemma tmk_ext {M : A ⟶ B} {M' : A' ⟶ B'} {X : Type u} [AddCommGroup X] [Module k X]
    {φ ψ : space (tensorBimodule M M') →ₗ[k] X}
    (h : ∀ m m', φ (tmk M M' m m') = ψ (tmk M M' m m')) : φ = ψ :=
  TensorProduct.ext' h

/-- The left action on a pure tensor, factor by factor. -/
@[simp] lemma lact_tmk (M : A ⟶ B) (M' : A' ⟶ B') (b : B) (b' : B') (m : space M)
    (m' : space M') :
    lact (tensorBimodule M M') (b ⊗ₜ b') (tmk M M' m m') =
      tmk M M' (lact M b m) (lact M' b' m') :=
  rfl

/-- The right action on a pure tensor, factor by factor. -/
@[simp] lemma ract_tmk (M : A ⟶ B) (M' : A' ⟶ B') (m : space M) (m' : space M') (a : A)
    (a' : A') :
    ract (tensorBimodule M M') (tmk M M' m m') (a ⊗ₜ a') =
      tmk M M' (ract M m a) (ract M' m' a') :=
  rfl

/-- The tensor product of two bimodule maps. -/
noncomputable def tensorMap {M N : A ⟶ B} {M' N' : A' ⟶ B'} (η : M ⟶ N) (θ : M' ⟶ N') :
    tensorBimodule M M' ⟶ tensorBimodule N N' :=
  homMk (TensorProduct.map (app η) (app θ))
    (fun b x => LinearMap.congr_fun₂
      (f := (lact (tensorBimodule M M')).compr₂ (TensorProduct.map (app η) (app θ)))
      (g := (lact (tensorBimodule N N')).compl₂ (TensorProduct.map (app η) (app θ)))
      (tensor_ext₄ fun p q r s =>
        congrArg₂ (fun y y' => y ⊗ₜ[k] y') (app_lact η p r) (app_lact θ q s)) b x)
    (fun x a => LinearMap.congr_fun₂
      (f := (ract (tensorBimodule M M')).compr₂ (TensorProduct.map (app η) (app θ)))
      (g := (ract (tensorBimodule N N')).comp (TensorProduct.map (app η) (app θ)))
      (tensor_ext₄ fun p q r s =>
        congrArg₂ (fun y y' => y ⊗ₜ[k] y') (app_ract η p r) (app_ract θ q s)) x a)

/-- A tensor product of bimodule maps acts factor by factor. -/
@[simp] lemma app_tensorMap_tmk {M N : A ⟶ B} {M' N' : A' ⟶ B'} (η : M ⟶ N) (θ : M' ⟶ N')
    (m : space M) (m' : space M') :
    app (tensorMap η θ) (tmk M M' m m') = tmk N N' (app η m) (app θ m') :=
  rfl

/-- The identity bimodules of two algebras tensor to the identity bimodule. -/
noncomputable def tensorIdIso (A A' : Alg2 k) :
    tensorBimodule (𝟙 A) (𝟙 A') ≅ 𝟙 (tensorAlg A A') :=
  isoMk (M := tensorBimodule (𝟙 A) (𝟙 A')) (N := 𝟙 (tensorAlg A A'))
    (LinearEquiv.refl k (A ⊗[k] A'))
    (fun b x => LinearMap.congr_fun₂ (f := lact (tensorBimodule (𝟙 A) (𝟙 A')))
      (g := lact (𝟙 (tensorAlg A A'))) (tensor_ext₄ fun (p : A) (q : A') (r : A) (s : A') =>
        (Algebra.TensorProduct.tmul_mul_tmul (R := k) (A := (A : Type u)) (B := (A' : Type u))
          p r q s).symm) b x)
    (fun x a => LinearMap.congr_fun₂ (f := ract (tensorBimodule (𝟙 A) (𝟙 A')))
      (g := ract (𝟙 (tensorAlg A A')))
      (tensor_ext₄ fun (p : A) (q : A') (r : A) (s : A') =>
        (Algebra.TensorProduct.tmul_mul_tmul (R := k) (A := (A : Type u)) (B := (A' : Type u))
          p r q s).symm) x a)

section Interchange

variable (f : A ⟶ B) (g : B ⟶ C) (f' : A' ⟶ B') (g' : B' ⟶ C')

/-- The pure tensor `(n ⊗ n') ⊗ (m ⊗ m')` in the composite of two tensor products of bimodules,
as a map linear in each of `n`, `n'`, `m`, `m'`. -/
noncomputable def interchangeTensor : space g →ₗ[k] space g' →ₗ[k] space f →ₗ[k] space f' →ₗ[k]
    space (tensorBimodule f f' ≫ tensorBimodule g g') :=
  LinearMap.mk₂ k
    (fun n n' => (tmk f f').compr₂ (cmk (tensorBimodule f f') (tensorBimodule g g')
        (tmk g g' n n')))
    (fun n₁ n₂ n' => by ext; simp)
    (fun c n n' => by ext; simp)
    (fun n n₁ n₂ => by ext; simp)
    (fun c n n' => by ext; simp)

/-- The value of `interchangeTensor`. -/
lemma interchangeTensor_apply (n : space g) (n' : space g') (m : space f) (m' : space f') :
    interchangeTensor f g f' g' n n' m m' =
      cmk (tensorBimodule f f') (tensorBimodule g g') (tmk g g' n n') (tmk f f' m m') :=
  rfl

/-- For a pure tensor of the second composite, the first half of the interchange map. -/
noncomputable def interchangeInner : space (f' ≫ g') →ₗ[k] space g →ₗ[k] space f →ₗ[k]
    space (tensorBimodule f f' ≫ tensorBimodule g g') :=
  cdesc (LinearMap.mk₂ k
      (fun n' m' => ((interchangeTensor f g f' g').flip n').compr₂ (LinearMap.applyₗ m'))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp))
    (fun n' b' m' => by
      refine LinearMap.ext fun n => LinearMap.ext fun m => ?_
      show interchangeTensor f g f' g' n (ract g' n' b') m m' =
        interchangeTensor f g f' g' n n' m (lact f' b' m')
      simp only [interchangeTensor_apply]
      have h := cmk_ract (tensorBimodule f f') (tensorBimodule g g') (tmk g g' n n')
        ((1 : B) ⊗ₜ[k] b') (tmk f f' m m')
      rw [ract_tmk, lact_tmk, ract_one, lact_one] at h
      exact h)

/-- The value of `interchangeInner` on a pure tensor. -/
lemma interchangeInner_cmk (n' : space g') (m' : space f') (n : space g) (m : space f) :
    interchangeInner f g f' g' (cmk f' g' n' m') n m =
      cmk (tensorBimodule f f') (tensorBimodule g g') (tmk g g' n n') (tmk f f' m m') := by
  rw [interchangeInner, cdesc_cmk]
  rfl

/-- The interchange map on the first composite, valued in maps on the second. -/
noncomputable def interchangeOuter : space (f ≫ g) →ₗ[k] space (f' ≫ g') →ₗ[k]
    space (tensorBimodule f f' ≫ tensorBimodule g g') :=
  cdesc (f := f) (g := g)
    (LinearMap.mk₂ k (fun n m => (LinearMap.applyₗ m).comp
        ((interchangeInner f g f' g').flip n))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp))
    (fun n b m => cmk_ext f' g' fun n' m' => by
      show interchangeInner f g f' g' (cmk f' g' n' m') (ract g n b) m =
        interchangeInner f g f' g' (cmk f' g' n' m') n (lact f b m)
      simp only [interchangeInner_cmk]
      have h := cmk_ract (tensorBimodule f f') (tensorBimodule g g') (tmk g g' n n')
        (b ⊗ₜ[k] (1 : B')) (tmk f f' m m')
      rw [ract_tmk, lact_tmk, ract_one, lact_one] at h
      exact h)

/-- The middle-four interchange from the tensor product of composites. -/
noncomputable def interchangeHom : space (tensorBimodule (f ≫ g) (f' ≫ g')) →ₗ[k]
    space (tensorBimodule f f' ≫ tensorBimodule g g') :=
  TensorProduct.lift (interchangeOuter f g f' g')

/-- The interchange map regroups pure tensors. -/
lemma interchangeHom_tmk (n : space g) (m : space f) (n' : space g') (m' : space f') :
    interchangeHom f g f' g' (tmk (f ≫ g) (f' ≫ g') (cmk f g n m) (cmk f' g' n' m')) =
      cmk (tensorBimodule f f') (tensorBimodule g g') (tmk g g' n n') (tmk f f' m m') := by
  show interchangeOuter f g f' g' (cmk f g n m) (cmk f' g' n' m') = _
  rw [interchangeOuter, cdesc_cmk]
  exact interchangeInner_cmk f g f' g' n' m' n m

/-- The tensor product of the two pure-tensor maps. -/
noncomputable def cmkTensor : space (tensorBimodule g g') →ₗ[k] space (tensorBimodule f f') →ₗ[k]
    space (tensorBimodule (f ≫ g) (f' ≫ g')) :=
  TensorProduct.map₂ (cmk f g) (cmk f' g')

/-- The value of `cmkTensor` on pure tensors. -/
@[simp] lemma cmkTensor_tmk (n : space g) (m : space f) (n' : space g') (m' : space f') :
    cmkTensor f g f' g' (tmk g g' n n') (tmk f f' m m') =
      tmk (f ≫ g) (f' ≫ g') (cmk f g n m) (cmk f' g' n' m') :=
  rfl

/-- The middle-four interchange to the tensor product of composites. -/
noncomputable def interchangeInv : space (tensorBimodule f f' ≫ tensorBimodule g g') →ₗ[k]
    space (tensorBimodule (f ≫ g) (f' ≫ g')) :=
  cdesc (f := tensorBimodule f f') (g := tensorBimodule g g') (cmkTensor f g f' g')
    (fun x b y => by
      induction x using tmk_induction with
      | zero => simp
      | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul n n' =>
        induction y using tmk_induction with
        | zero => simp
        | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul m m' =>
          induction b using TensorProduct.induction_on with
          | zero => simp
          | add b₁ b₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
          | tmul p p' =>
            exact congrArg₂ (fun z z' => tmk (f ≫ g) (f' ≫ g') z z') (cmk_ract f g n p m)
              (cmk_ract f' g' n' p' m'))

/-- The inverse interchange regroups pure tensors. -/
lemma interchangeInv_cmk (n : space g) (m : space f) (n' : space g') (m' : space f') :
    interchangeInv f g f' g'
        (cmk (tensorBimodule f f') (tensorBimodule g g') (tmk g g' n n') (tmk f f' m m')) =
      tmk (f ≫ g) (f' ≫ g') (cmk f g n m) (cmk f' g' n' m') := by
  rw [interchangeInv, cdesc_cmk, cmkTensor_tmk]

/-- The interchange map commutes with its inverse on one side. -/
lemma interchangeInv_interchangeHom :
    (interchangeInv f g f' g').comp (interchangeHom f g f' g') = LinearMap.id := by
  refine tmk_ext fun x x' => ?_
  induction x using cmk_induction with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul n m =>
    induction x' using cmk_induction with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul n' m' =>
      rw [LinearMap.comp_apply, interchangeHom_tmk, interchangeInv_cmk, LinearMap.id_apply]

/-- The interchange map commutes with its inverse on the other side. -/
lemma interchangeHom_interchangeInv :
    (interchangeHom f g f' g').comp (interchangeInv f g f' g') = LinearMap.id := by
  refine cmk_ext _ _ fun x y => ?_
  induction x using tmk_induction with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul n n' =>
    induction y using tmk_induction with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul m m' =>
      rw [LinearMap.comp_apply, interchangeInv_cmk, interchangeHom_tmk, LinearMap.id_apply]

/-- The inverse interchange is a bijection, the interchange map being its inverse. -/
lemma bijective_interchangeInv : Function.Bijective (interchangeInv f g f' g') :=
  ⟨Function.LeftInverse.injective
      (LinearMap.congr_fun (interchangeHom_interchangeInv f g f' g')),
    Function.RightInverse.surjective
      (LinearMap.congr_fun (interchangeInv_interchangeHom f g f' g'))⟩

/-- The inverse interchange commutes with the left actions on pure tensors. -/
lemma interchangeInv_lact (c : tensorAlg C C') (x : space (tensorBimodule g g'))
    (y : space (tensorBimodule f f')) :
    interchangeInv f g f' g'
        (cmk (tensorBimodule f f') (tensorBimodule g g') (lact (tensorBimodule g g') c x) y) =
      lact (tensorBimodule (f ≫ g) (f' ≫ g')) c
        (interchangeInv f g f' g' (cmk (tensorBimodule f f') (tensorBimodule g g') x y)) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul p p' =>
    induction x using tmk_induction with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul n n' =>
      induction y using tmk_induction with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul m m' =>
        exact (interchangeInv_cmk f g f' g' (lact g p n) m (lact g' p' n') m').trans
          ((congrArg₂ (fun z z' => tmk (f ≫ g) (f' ≫ g') z z') (lact_cmk f g p n m).symm
            (lact_cmk f' g' p' n' m').symm).trans
          (congrArg (lact (tensorBimodule (f ≫ g) (f' ≫ g')) (p ⊗ₜ[k] p'))
            (interchangeInv_cmk f g f' g' n m n' m').symm))

/-- The inverse interchange commutes with the right actions on pure tensors. -/
lemma interchangeInv_ract (x : space (tensorBimodule g g'))
    (y : space (tensorBimodule f f')) (a : tensorAlg A A') :
    interchangeInv f g f' g'
        (cmk (tensorBimodule f f') (tensorBimodule g g') x (ract (tensorBimodule f f') y a)) =
      ract (tensorBimodule (f ≫ g) (f' ≫ g'))
        (interchangeInv f g f' g' (cmk (tensorBimodule f f') (tensorBimodule g g') x y)) a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add c₁ c₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul p p' =>
    induction x using tmk_induction with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul n n' =>
      induction y using tmk_induction with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul m m' =>
        exact (interchangeInv_cmk f g f' g' n (ract f m p) n' (ract f' m' p')).trans
          ((congrArg₂ (fun z z' => tmk (f ≫ g) (f' ≫ g') z z') (ract_cmk f g n m p).symm
            (ract_cmk f' g' n' m' p').symm).trans
          (congrArg (fun z => ract (tensorBimodule (f ≫ g) (f' ≫ g')) z (p ⊗ₜ[k] p'))
            (interchangeInv_cmk f g f' g' n m n' m').symm))

/-- The tensor product of composite bimodules is the composite of the tensor products. -/
noncomputable def interchange :
    tensorBimodule (f ≫ g) (f' ≫ g') ≅ tensorBimodule f f' ≫ tensorBimodule g g' :=
  (isoMk (M := tensorBimodule f f' ≫ tensorBimodule g g')
    (N := tensorBimodule (f ≫ g) (f' ≫ g'))
    (LinearEquiv.ofBijective (interchangeInv f g f' g') (bijective_interchangeInv f g f' g'))
    (comm_lact_of_cmk _ _ _ (interchangeInv_lact f g f' g'))
    (comm_ract_of_cmk _ _ _ (interchangeInv_ract f g f' g'))).symm

/-- The interchange regroups pure tensors. -/
@[simp] lemma app_interchange_hom (n : space g) (m : space f) (n' : space g') (m' : space f') :
    app (interchange f g f' g').hom (tmk (f ≫ g) (f' ≫ g') (cmk f g n m) (cmk f' g' n' m')) =
      cmk (tensorBimodule f f') (tensorBimodule g g') (tmk g g' n n') (tmk f f' m m') :=
  (LinearEquiv.symm_apply_eq (LinearEquiv.ofBijective _ (bijective_interchangeInv f g f' g'))).2
    (interchangeInv_cmk f g f' g' n m n' m').symm

/-- The inverse interchange regroups pure tensors. -/
@[simp] lemma app_interchange_inv (n : space g) (m : space f) (n' : space g') (m' : space f') :
    app (interchange f g f' g').inv
        (cmk (tensorBimodule f f') (tensorBimodule g g') (tmk g g' n n') (tmk f f' m m')) =
      tmk (f ≫ g) (f' ≫ g') (cmk f g n m) (cmk f' g' n' m') :=
  interchangeInv_cmk f g f' g' n m n' m'

/-- Bimodule maps out of a tensor product of composites agree if they do on tensor products of pure
tensors. -/
lemma hom₂_ext_tmk_cmk {N : tensorAlg A A' ⟶ tensorAlg C C'}
    {φ ψ : tensorBimodule (f ≫ g) (f' ≫ g') ⟶ N}
    (h : ∀ n m n' m', app φ (tmk (f ≫ g) (f' ≫ g') (cmk f g n m) (cmk f' g' n' m')) =
      app ψ (tmk (f ≫ g) (f' ≫ g') (cmk f g n m) (cmk f' g' n' m'))) : φ = ψ :=
  hom₂_ext fun x => LinearMap.congr_fun (f := app φ) (g := app ψ) (tmk_ext fun y y' => by
    induction y using cmk_induction with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul n m =>
      induction y' using cmk_induction with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul n' m' => exact h n m n' m') x

end Interchange

section Laws

variable {D D' : Alg2 k}

/-- The tensor product of bimodule maps respects whiskering on the left. -/
lemma tensorMap_whiskerLeft (f : A ⟶ B) (f' : A' ⟶ B') {g h : B ⟶ C} {g' h' : B' ⟶ C'}
    (η : g ⟶ h) (θ : g' ⟶ h') :
    tensorMap (f ◁ η) (f' ◁ θ) = (interchange f g f' g').hom ≫
      tensorBimodule f f' ◁ tensorMap η θ ≫ (interchange f h f' h').inv :=
  hom₂_ext_tmk_cmk _ _ _ _ fun n m n' m' => by simp

/-- The tensor product of bimodule maps respects whiskering on the right. -/
lemma tensorMap_whiskerRight {f g : A ⟶ B} {f' g' : A' ⟶ B'} (η : f ⟶ g) (θ : f' ⟶ g')
    (h : B ⟶ C) (h' : B' ⟶ C') :
    tensorMap (η ▷ h) (θ ▷ h') = (interchange f h f' h').hom ≫
      tensorMap η θ ▷ tensorBimodule h h' ≫ (interchange g h g' h').inv :=
  hom₂_ext_tmk_cmk _ _ _ _ fun n m n' m' => by simp

/-- The tensor product of two associators is the associator, up to interchange. -/
lemma tensorMap_associator (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (f' : A' ⟶ B') (g' : B' ⟶ C')
    (h' : C' ⟶ D') :
    tensorMap (α_ f g h).hom (α_ f' g' h').hom = (interchange (f ≫ g) h (f' ≫ g') h').hom ≫
      (interchange f g f' g').hom ▷ tensorBimodule h h' ≫
        (α_ (tensorBimodule f f') (tensorBimodule g g') (tensorBimodule h h')).hom ≫
          tensorBimodule f f' ◁ (interchange g h g' h').inv ≫
            (interchange f (g ≫ h) f' (g' ≫ h')).inv := by
  refine hom₂_ext_tmk_cmk _ _ _ _ fun n m n' m' => ?_
  induction m using cmk_induction with
  | zero => simp
  | add m₁ m₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul p q =>
    induction m' using cmk_induction with
    | zero => simp
    | add m₁ m₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul p' q' => simp

/-- The tensor product of two left unitors is the left unitor, up to interchange. -/
lemma tensorMap_leftUnitor (f : A ⟶ B) (f' : A' ⟶ B') :
    tensorMap (λ_ f).hom (λ_ f').hom = (interchange (𝟙 A) f (𝟙 A') f').hom ≫
      (tensorIdIso A A').hom ▷ tensorBimodule f f' ≫ (λ_ (tensorBimodule f f')).hom :=
  hom₂_ext_tmk_cmk _ _ _ _ fun n a n' a' => by
    simp only [app_comp, app_tensorMap_tmk, app_interchange_hom, app_whiskerRight_cmk]
    exact (congrArg₂ (fun y y' => tmk f f' y y') (app_leftUnitor_hom_cmk f n a)
      (app_leftUnitor_hom_cmk f' n' a')).trans
      (app_leftUnitor_hom_cmk (tensorBimodule f f') (tmk f f' n n')
        ((a : A) ⊗ₜ[k] (a' : A'))).symm

/-- The tensor product of two right unitors is the right unitor, up to interchange. -/
lemma tensorMap_rightUnitor (f : A ⟶ B) (f' : A' ⟶ B') :
    tensorMap (ρ_ f).hom (ρ_ f').hom = (interchange f (𝟙 B) f' (𝟙 B')).hom ≫
      tensorBimodule f f' ◁ (tensorIdIso B B').hom ≫ (ρ_ (tensorBimodule f f')).hom :=
  hom₂_ext_tmk_cmk _ _ _ _ fun b m b' m' => by
    simp only [app_comp, app_tensorMap_tmk, app_interchange_hom, app_whiskerLeft_cmk]
    exact (congrArg₂ (fun y y' => tmk f f' y y') (app_rightUnitor_hom_cmk f b m)
      (app_rightUnitor_hom_cmk f' b' m')).trans
      (app_rightUnitor_hom_cmk (tensorBimodule f f') ((b : B) ⊗ₜ[k] (b' : B'))
        (tmk f f' m m')).symm

end Laws

/-- The tensor product over `k` as a pseudofunctor: algebras, bimodules and bimodule maps tensor
factor by factor, and composites go to composites by the middle-four interchange.

-/
noncomputable def tensorPseudofunctor : Pseudofunctor (Alg2 k × Alg2 k) (Alg2 k) where
  obj X := tensorAlg X.1 X.2
  map f := tensorBimodule f.1 f.2
  map₂ η := tensorMap η.1 η.2
  map₂_id f := hom₂_ext fun x => by
    induction x using tmk_induction with
    | zero => rw [map_zero, map_zero]
    | tmul m m' => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map₂_comp η θ := hom₂_ext fun x => by
    induction x using tmk_induction with
    | zero => rw [map_zero, map_zero]
    | tmul m m' => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  mapId X := tensorIdIso X.1 X.2
  mapComp f g := interchange f.1 g.1 f.2 g.2
  map₂_whisker_left f _ _ η := tensorMap_whiskerLeft f.1 f.2 η.1 η.2
  map₂_whisker_right η h := tensorMap_whiskerRight η.1 η.2 h.1 h.2
  map₂_associator f g h := tensorMap_associator f.1 g.1 h.1 f.2 g.2 h.2
  map₂_left_unitor f := tensorMap_leftUnitor f.1 f.2
  map₂_right_unitor f := tensorMap_rightUnitor f.1 f.2

end Canon.Alg2
