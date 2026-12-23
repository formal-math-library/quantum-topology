/-
Base change of modules and bimodules over algebras.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Transfer
import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Base change of bimodules

Lemmas only: if an `R`-algebra `C` acts on an `R`-module `P`, then `S ⊗[R] C` acts on `S ⊗[R] P`.

## Main definitions

* `StatementNotions.GenusOne.Extend`: the module `S ⊗[R] P`, with these actions.
-/

open TensorProduct MulOpposite

namespace StatementNotions.GenusOne

/-- The extension of scalars of a module, as a module over the extensions of the algebras that act
on it. -/
def Extend (R S P : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup P] [Module R P] :
    Type _ := S ⊗[R] P

namespace Extend

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] {P N : Type*}
  [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]

instance : AddCommGroup (Extend R S P) := inferInstanceAs (AddCommGroup (S ⊗[R] P))

instance : Module S (Extend R S P) := inferInstanceAs (Module S (S ⊗[R] P))

variable (P) in
/-- The extension of scalars is the tensor product. -/
def toTensor : Extend R S P ≃+ S ⊗[R] P := AddEquiv.refl _

/-- The image of a vector in the extension of scalars. -/
def tmul (s : S) (p : P) : Extend R S P := s ⊗ₜ p

variable {R S} in
theorem induction_on {motive : Extend R S P → Prop} (x : Extend R S P) (zero : motive 0)
    (tmul : ∀ s p, motive (tmul R S s p)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive x :=
  TensorProduct.induction_on x zero tmul add

section Action

variable {C : Type*} [Ring C] [Algebra R C] [Module C P] [IsScalarTower R C P]

variable (P C) in
/-- The action of the extension of an algebra, as an algebra map. -/
def action : S ⊗[R] C →ₐ[S] Module.End S (S ⊗[R] P) :=
  Algebra.TensorProduct.lift (Algebra.ofId S _)
    ((Module.End.baseChangeHom R S P).comp (Algebra.lsmul R R P)) fun s _ => by
      rw [Algebra.ofId_apply]
      exact Algebra.commute_algebraMap_left s _

instance : Module (S ⊗[R] C) (Extend R S P) :=
  Module.compHom (S ⊗[R] P) (action R S P C).toRingHom

variable {S} in
theorem tmul_smul_tmul (s s' : S) (c : C) (p : P) :
    (s ⊗ₜ[R] c) • tmul R S s' p = tmul R S (s * s') (c • p) := by
  change action R S P C (s ⊗ₜ[R] c) (s' ⊗ₜ p) = (s * s') ⊗ₜ (c • p)
  rw [action, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
  rfl

instance : IsScalarTower S (S ⊗[R] C) (Extend R S P) where
  smul_assoc s c x := LinearMap.congr_fun (map_smul (action R S P C) s c) x

end Action

variable {R S}

variable (S) in
/-- The extension of an `R`-linear map. -/
def baseMap (f : P →ₗ[R] N) : Extend R S P →ₗ[S] Extend R S N := f.baseChange S

@[simp]
theorem baseMap_tmul (f : P →ₗ[R] N) (s : S) (p : P) :
    baseMap S f (tmul R S s p) = tmul R S s (f p) := rfl

theorem smul_tmul (s s' : S) (p : P) : s • tmul R S s' p = tmul R S (s * s') p := rfl

theorem add_tmul (s s' : S) (p : P) : tmul R S (s + s') p = tmul R S s p + tmul R S s' p :=
  TensorProduct.add_tmul s s' p

variable (N) in
theorem tmul_zero (s : S) : tmul R S s (0 : N) = 0 := TensorProduct.tmul_zero N s

theorem tmul_add (s : S) (p p' : P) : tmul R S s (p + p') = tmul R S s p + tmul R S s p' :=
  TensorProduct.tmul_add s p p'

theorem tmul_sub (s : S) (p p' : P) : tmul R S s (p - p') = tmul R S s p - tmul R S s p' :=
  TensorProduct.tmul_sub s p p'

theorem tmul_neg (s : S) (p : P) : tmul R S s (-p) = -tmul R S s p := TensorProduct.tmul_neg s p

theorem tmul_sum {ι : Type*} (t : Finset ι) (s : S) (p : ι → P) :
    tmul R S s (∑ i ∈ t, p i) = ∑ i ∈ t, tmul R S s (p i) :=
  TensorProduct.tmul_sum s t p

section Map

variable {C : Type*} [Ring C] [Algebra R C] [Module C P] [IsScalarTower R C P] [Module C N]
  [IsScalarTower R C N]

variable (R S) in
/-- The extension of a linear map. -/
def map (f : P →ₗ[C] N) : Extend R S P →ₗ[S ⊗[R] C] Extend R S N where
  toFun := baseMap S (f.restrictScalars R)
  map_add' := map_add _
  map_smul' c x := by
    induction c with
    | zero => simp
    | add c c' h h' => simp only [add_smul, map_add, h, h', RingHom.id_apply]
    | tmul s c =>
      induction x using Extend.induction_on with
      | zero => simp
      | add x y h h' => simp only [smul_add, map_add, h, h']
      | tmul s' p => simp [tmul_smul_tmul]

@[simp]
theorem map_tmul (f : P →ₗ[C] N) (s : S) (p : P) :
    map R S f (tmul R S s p) = tmul R S s (f p) := rfl

variable (S) in
theorem map_map {Q : Type*} [AddCommGroup Q] [Module R Q] [Module C Q] [IsScalarTower R C Q]
    (g : N →ₗ[C] Q) (f : P →ₗ[C] N) (x : Extend R S P) :
    map R S g (map R S f x) = map R S (g ∘ₗ f) x := by
  induction x using Extend.induction_on with
  | zero => simp
  | add x y h h' => simp only [map_add, h, h']
  | tmul s p => rfl

theorem map_map_congr {N' Q : Type*} [AddCommGroup N'] [Module R N'] [Module C N']
    [IsScalarTower R C N'] [AddCommGroup Q] [Module R Q] [Module C Q] [IsScalarTower R C Q]
    {f : P →ₗ[C] N} {g : N →ₗ[C] Q} {f' : P →ₗ[C] N'} {g' : N' →ₗ[C] Q}
    (h : ∀ p, g (f p) = g' (f' p)) (x : Extend R S P) :
    map R S g (map R S f x) = map R S g' (map R S f' x) := by
  rw [map_map, map_map, LinearMap.ext (f := g ∘ₗ f) (g := g' ∘ₗ f') h]

theorem map_zero_left (x : Extend R S P) : map R S (0 : P →ₗ[C] N) x = 0 := by
  induction x using Extend.induction_on with
  | zero => simp
  | add x y h h' => rw [map_add, h, h', add_zero]
  | tmul s p => exact tmul_zero N s

theorem map_surjective {f : P →ₗ[C] N} (hf : Function.Surjective f) :
    Function.Surjective (map R S f) :=
  LinearMap.lTensor_surjective S (g := f.restrictScalars R) hf

theorem map_injective [Module.Flat R S] {f : P →ₗ[C] N} (hf : Function.Injective f) :
    Function.Injective (map R S f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) (f.restrictScalars R) hf

theorem map_exact [Module.Flat R S] {Q : Type*} [AddCommGroup Q] [Module R Q] [Module C Q]
    [IsScalarTower R C Q] {f : P →ₗ[C] N} {g : N →ₗ[C] Q} (h : Function.Exact f g) :
    Function.Exact (map R S f) (map R S g) :=
  Module.Flat.lTensor_exact S (f := f.restrictScalars R) (g := g.restrictScalars R) h

variable (R S C) in
/-- The extension of an algebra, as a module over itself. -/
def self : Extend R S C ≃ₗ[S ⊗[R] C] S ⊗[R] C :=
  (toTensor R S C).toLinearEquiv fun c x => by
    induction c with
    | zero => rw [zero_smul, zero_smul, map_zero]
    | add c c' h h' => rw [add_smul, add_smul, map_add, h, h']
    | tmul s c =>
      induction x using Extend.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | add x y h h' => rw [smul_add, map_add, map_add, smul_add, h, h']
      | tmul s' p =>
        rw [tmul_smul_tmul]
        exact (Algebra.TensorProduct.tmul_mul_tmul s s' c p).symm

@[simp]
theorem self_tmul (s : S) (c : C) : self R S C (tmul R S s c) = s ⊗ₜ c := rfl

/-- A dual basis of a module gives a dual basis of its extension. -/
theorem sum_dualBasis {ι : Type*} [Fintype ι] {x : ι → P} {f : ι → P →ₗ[C] C}
    (hx : ∀ p, ∑ j, f j p • x j = p) (y : Extend R S P) :
    ∑ j, ((self R S C).toLinearMap ∘ₗ map R S (f j)) y • tmul R S 1 (x j) = y := by
  induction y using Extend.induction_on with
  | zero => simp
  | add y z h h' => simp_all [add_smul, Finset.sum_add_distrib]
  | tmul s p => simp [tmul_smul_tmul, ← tmul_sum, hx]

instance [Module.Finite C P] [Module.Projective C P] :
    Module.Finite (S ⊗[R] C) (Extend R S P) := by
  obtain ⟨n, x, f, hx⟩ := exists_dualBasis C P
  exact (finite_projective_of_dualBasis (sum_dualBasis hx)).1

instance [Module.Finite C P] [Module.Projective C P] :
    Module.Projective (S ⊗[R] C) (Extend R S P) := by
  obtain ⟨n, x, f, hx⟩ := exists_dualBasis C P
  exact (finite_projective_of_dualBasis (sum_dualBasis hx)).2

end Map

section Hom

variable {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Module B P]
  [IsScalarTower R B P] [Module B N] [IsScalarTower R B N]

variable (R) in
/-- A multiple of the extension of a linear map. -/
def smulMap (s : S) (X : HomLeft A B P N) :
    HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (Extend R S N) :=
  LinearMap.comp (s • LinearMap.id) (map R S (LinearMapClass.linearMap X))

theorem smulMap_tmul (s t : S) (X : HomLeft A B P N) (p : P) :
    smulMap R s X (tmul R S t p) = tmul R S (s * t) (X p) := rfl

/-- The extension of linear maps, as an additive map. -/
def homAddHom : Extend R S (HomLeft A B P N) →+
    HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (Extend R S N) :=
  TensorProduct.liftAddHom
    { toFun s :=
        { toFun X := smulMap R s X
          map_zero' := HomLeft.ext fun x => by
            induction x using Extend.induction_on with
            | zero => simp
            | add x y h h' => simp only [map_add, h, h']
            | tmul t p => exact tmul_zero N (s * t)
          map_add' X Y := HomLeft.ext fun x => by
            induction x using Extend.induction_on with
            | zero => simp
            | add x y h h' => simp only [map_add, h, h']
            | tmul t p => exact tmul_add (s * t) (X p) (Y p) }
      map_zero' := AddMonoidHom.ext fun X => HomLeft.ext fun x =>
        zero_smul S (map R S (LinearMapClass.linearMap X) x)
      map_add' s t := AddMonoidHom.ext fun X => HomLeft.ext fun x =>
        add_smul s t (map R S (LinearMapClass.linearMap X) x) }
    fun r s X => HomLeft.ext fun x => by
      induction x using Extend.induction_on with
      | zero => simp
      | add x y h h' => simp only [map_add, h, h']
      | tmul t p => exact (congrArg (· ⊗ₜ X p) (by simp)).trans (TensorProduct.smul_tmul r _ _)

theorem homAddHom_tmul (s t : S) (X : HomLeft A B P N) (p : P) :
    homAddHom (tmul R S s X) (tmul R S t p) = tmul R S (s * t) (X p) := rfl

end Hom

section Bimodule

variable {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Module Aᵐᵒᵖ P]
  [IsScalarTower R Aᵐᵒᵖ P] [Module B P] [IsScalarTower R B P]

variable (R S A) in
/-- The opposite of the extension of an algebra. -/
def opEquiv : (S ⊗[R] A)ᵐᵒᵖ ≃ₐ[S] S ⊗[R] Aᵐᵒᵖ :=
  ((Algebra.TensorProduct.congr (AlgEquiv.toOpposite S S) AlgEquiv.refl).trans
    (Algebra.TensorProduct.opAlgEquiv R S S A)).symm

omit [Module R P] [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P] [AddCommGroup P] in
theorem opEquiv_tmul (s : S) (a : A) : opEquiv R S A (op (s ⊗ₜ a)) = s ⊗ₜ op a := rfl

variable (R S P A) in
/-- The action of the extension of an algebra on the right, as an algebra map. -/
def actionOp : (S ⊗[R] A)ᵐᵒᵖ →ₐ[S] Module.End S (S ⊗[R] P) :=
  (action R S P Aᵐᵒᵖ).comp (opEquiv R S A).toAlgHom

instance : Module (S ⊗[R] A)ᵐᵒᵖ (Extend R S P) :=
  Module.compHom (S ⊗[R] P) (actionOp R S P A).toRingHom

theorem op_tmul_smul_tmul (s s' : S) (a : A) (p : P) :
    op (s ⊗ₜ[R] a) • tmul R S s' p = tmul R S (s * s') (op a • p) :=
  tmul_smul_tmul R s s' (op a) p

instance : IsScalarTower S (S ⊗[R] A)ᵐᵒᵖ (Extend R S P) where
  smul_assoc s a x := LinearMap.congr_fun (map_smul (actionOp R S P A) s a) x

instance [SMulCommClass B Aᵐᵒᵖ P] : SMulCommClass (S ⊗[R] B) (S ⊗[R] A)ᵐᵒᵖ (Extend R S P) where
  smul_comm b a x := by
    induction a using MulOpposite.rec' with | h a => ?_
    induction a with
    | zero => simp
    | add a a' h h' => simp only [op_add, add_smul, smul_add, h, h']
    | tmul s a =>
      induction b with
      | zero => simp
      | add b b' h h' => simp only [add_smul, smul_add, h, h']
      | tmul s' b =>
        induction x using Extend.induction_on with
        | zero => simp
        | add x y h h' => simp only [smul_add, h, h']
        | tmul t p => simp only [tmul_smul_tmul, op_tmul_smul_tmul, mul_left_comm s, smul_comm b]

theorem map_op_smul [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N] [Module B N] [IsScalarTower R B N]
    (f : P →ₗ[B] N) (hf : ∀ (a : A) p, f (op a • p) = op a • f p) (a : S ⊗[R] A)
    (x : Extend R S P) : map R S f (op a • x) = op a • map R S f x := by
  induction a with
  | zero => simp
  | add a a' h h' => simp only [op_add, add_smul, map_add, h, h']
  | tmul s a =>
    induction x using Extend.induction_on with
    | zero => simp
    | add x y h h' => simp only [smul_add, map_add, h, h']
    | tmul t p => simp only [op_tmul_smul_tmul, map_tmul, hf]

variable [SMulCommClass B Aᵐᵒᵖ P] [Module B N] [IsScalarTower R B N]

variable (R S A B P N) in
/-- The extension of linear maps. -/
def homMap : Extend R S (HomLeft A B P N) →ₗ[S ⊗[R] A]
    HomLeft (S ⊗[R] A) (S ⊗[R] B) (Extend R S P) (Extend R S N) where
  __ := homAddHom
  map_smul' a Z := HomLeft.ext fun x => by
    change homAddHom (a • Z) x = homAddHom Z (op a • x)
    induction a with
    | zero => simp
    | add a a' h h' => simp only [op_add, add_smul, map_add, HomLeft.add_apply, h, h']
    | tmul s a =>
      induction Z using Extend.induction_on with
      | zero => simp
      | add Z Z' h h' => simp only [smul_add, map_add, HomLeft.add_apply, h, h']
      | tmul s' X =>
        induction x using Extend.induction_on with
        | zero => simp
        | add x y h h' => simp only [smul_add, map_add, h, h']
        | tmul t p =>
          rw [tmul_smul_tmul, op_tmul_smul_tmul, homAddHom_tmul, homAddHom_tmul, HomLeft.smul_apply,
            mul_left_comm s', mul_assoc]

@[simp]
theorem homMap_tmul (s t : S) (X : HomLeft A B P N) (p : P) :
    homMap R S P N A B (tmul R S s X) (tmul R S t p) = tmul R S (s * t) (X p) := rfl

/-- The extension of a module of linear maps is a module of linear maps. -/
theorem bijective_homMap [Module.Finite B P] [Module.Projective B P] :
    Function.Bijective (homMap R S P N A B) := by
  obtain ⟨n, x, f, hx⟩ : ∃ (n : ℕ) (x : Fin n → P) (f : Fin n → HomLeft A B P B),
    ∀ p, ∑ j, f j p • x j = p := exists_dualBasis B P
  let g : Fin n → N →ₗ[R] HomLeft A B P N := fun j =>
    { toFun q := HomLeft.smulRight (f j) q
      map_add' q q' := HomLeft.ext fun p => smul_add _ q q'
      map_smul' r q := HomLeft.ext fun p => smul_comm _ r q }
  have hg : ∀ j q p, g j q p = f j p • q := fun _ _ _ => rfl
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun Z => ∑ j, baseMap S (g j) (Z (tmul R S 1 (x j))), fun Z => ?_, fun Z => ?_⟩
  · induction Z using Extend.induction_on with
    | zero => simp
    | add Z Z' h h' => simp_all [Finset.sum_add_distrib]
    | tmul s X =>
      simp only [homMap_tmul, baseMap_tmul, ← tmul_sum, mul_one]
      refine congrArg (tmul R S s) (HomLeft.ext fun p => ?_)
      simp [hg, ← map_smul, ← map_sum, hx]
  · refine HomLeft.ext fun y => ?_
    have h : ∀ j q, homMap R S P N A B (baseMap S (g j) q) y =
        self R S B (map R S (LinearMapClass.linearMap (f j)) y) • q := fun j q => by
      induction q using Extend.induction_on with
      | zero => simp
      | add q q' h h' => simp_all
      | tmul s q =>
        induction y using Extend.induction_on with
        | zero => simp
        | add y y' h h' => simp_all [add_smul]
        | tmul t p => simp [hg, tmul_smul_tmul, mul_comm]
    simp only [map_sum, HomLeft.sum_apply, h, ← map_smul]
    exact (map_sum Z _ _).symm.trans (congrArg Z (sum_dualBasis hx y))

end Bimodule

end Extend

end StatementNotions.GenusOne
