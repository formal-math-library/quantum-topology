/-
A commutative separable Frobenius algebra as a Calabi–Yau object of the Morita bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.Lemmas.Morita.CommutativeSerre
import Canon.Lemmas.Morita.Ext
import Mathlib.Algebra.Algebra.Pi

/-!
# Commutative separable Frobenius algebras as Calabi–Yau objects

Let `A` be a commutative `k`-algebra with a linear form `t : A → k` and an element `e ∈ A ⊗ A`
such that `(a ⊗ 1) e = (1 ⊗ a) e`, both contractions of `e` by `t` are `1`, and the product of
the factors of `e` is `1`.  Then the evaluation `A : A ⊗ A → k` and the coevaluation
`A : k → A ⊗ A` are adjoint to each other on both sides, `A` is fully dualizable, and every unit
of `A` gives a trivialisation of the Serre automorphism.

The evaluation is an equivalence only when `a ⊗ 1 = 1 ⊗ a` for all `a`, so the algebra `k^n`, with
`t` the sum of the values, gives Calabi–Yau objects that are not invertible.

## Main definitions

* `Morita.Alg2.FrobeniusForm k A`: the form `t` with the element `e`.
* `Morita.Alg2.FrobeniusForm.evAdjunction`, `Morita.Alg2.FrobeniusForm.coevAdjunction`: the two
  adjunctions.
* `Morita.Alg2.FrobeniusForm.calabiYau F u`: the Calabi–Yau object of a unit `u`.
* `Morita.Alg2.piForm k n`: the form on `Fin n → k`.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita.Alg2

open Bimodule

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- A linear form on a commutative algebra with an inverse element `e` whose two factors
multiply to `1`: a commutative separable Frobenius algebra with trivial handle. -/
structure FrobeniusForm where
  /-- The form. -/
  form : A →ₗ[k] k
  /-- The inverse element. -/
  elem : A ⊗[k] A
  /-- The element is central. -/
  central : ∀ a : A, (a ⊗ₜ[k] (1 : A)) * elem = ((1 : A) ⊗ₜ[k] a) * elem
  /-- The contraction in the second factor is `1`. -/
  contract_right :
    TensorProduct.rid k A (TensorProduct.map LinearMap.id form elem) = 1
  /-- The contraction in the first factor is `1`. -/
  contract_left :
    TensorProduct.lid k A (TensorProduct.map form LinearMap.id elem) = 1
  /-- The product of the two factors is `1`. -/
  mul_elem : Algebra.TensorProduct.lmul' k (S := A) elem = 1


/-- The composite of the evaluation and the coevaluation is `A ⊗ A`. -/
def multEvCoev :
    SplitAlgebraDual.multEv k A ≫ SplitAlgebraDual.multCoev k A ≅
      cospan (C := tensorSq k A) (D := tensorSq k A)
        ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).comp (mulHom k A))
        ((Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).comp (mulHom k A)) :=
  cospanComp (f := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A))
    (g := (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A))
    (fun d => ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).commutes d).trans
      ((Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).commutes d).symm)
    LinearMap.id
    (fun q => LinearMap.congr_fun (g := LinearMap.id)
      (TensorProduct.ext' fun x y => by
        show (x ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] y) = x ⊗ₜ[k] y
        simp) q)
    (fun x y => by
      show Submodule.mkQ _ ((x ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] y)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl)
    (fun _ => rfl) fun _ => rfl

/-- In the composite of the coevaluation and the evaluation a pair has the class of its
product. -/
theorem coevEv_class (x y : A) :
    Submodule.mkQ
        (balancing (cospan (C := of k k) (D := tensorSq k A) (Algebra.ofId k A) (mulHom k A)).str
            (cospan (C := tensorSq k A) (D := of k k) (mulHom k A) (Algebra.ofId k A)).str)
        ((TensorProduct.mk k A A).flip 1 (AlgHom.id k A x * AlgHom.id k A y)) =
      tmul (cospan (C := of k k) (D := tensorSq k A) (Algebra.ofId k A) (mulHom k A)).str
          (cospan (C := tensorSq k A) (D := of k k) (mulHom k A) (Algebra.ofId k A)).str x y :=
  tmul_move (C := of k k) (D := tensorSq k A) (E := of k k) (Algebra.ofId k A) (mulHom k A)
      (mulHom k A) (Algebra.ofId k A) (y ⊗ₜ[k] (1 : A)) (x := x)
    (x' := x * y) (y := 1) (y' := y)
    (by rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one])
    (by rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one, mul_one])

/-- The composite of the coevaluation and the evaluation is `A`. -/
def multCoevEv :
    SplitAlgebraDual.multCoev k A ≫ SplitAlgebraDual.multEv k A ≅ cospan (C := of k k) (D := of k k) (Algebra.ofId k A)
        (Algebra.ofId k A) :=
  cospanComp (C := of k k) (D := tensorSq k A) (E := of k k) (φ := Algebra.ofId k A)
    (ψ := mulHom k A) (φ' := mulHom k A) (ψ' := Algebra.ofId k A)
    (χ := Algebra.ofId k A) (χ' := Algebra.ofId k A) (f := AlgHom.id k A) (g := AlgHom.id k A)
    (fun _ => rfl) ((TensorProduct.mk k A A).flip 1) (fun q => mul_one q) (coevEv_class k A)
    (fun _ => rfl) fun _ => rfl

/-- Multiplication by a unit is an automorphism of the identity 1-cell of `A`. -/
def mulUnit (u : Aˣ) : 𝟙 (of k A) ≅ 𝟙 (of k A) :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap (LinearMap.mulLeft k (u : A)) (LinearMap.mulLeft k ((u⁻¹ : Aˣ) : A))
      (LinearMap.ext fun x => u.mul_inv_cancel_left x)
      (LinearMap.ext fun x => u.inv_mul_cancel_left x))
    ⟨fun a x => mul_left_comm (u : A) a x, fun b x => (mul_assoc (u : A) x b.unop).symm⟩

/-- The left action of `A ⊗ A` on a composite with the evaluation is through the
multiplication. -/
theorem lsmul_multEv_comp {X : Alg2.{u} k} (g : of k k ⟶ X) {c c' : A ⊗[k] A}
    (h : mulHom k A c = mulHom k A c') (z : (SplitAlgebraDual.multEv k A ≫ g).carrier) :
    (SplitAlgebraDual.multEv k A ≫ g).str.lsmul c z = (SplitAlgebraDual.multEv k A ≫ g).str.lsmul c' z := by
  induction z using Tensor.induction_on with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | tmul x y =>
    refine congrArg (fun r => tmul (SplitAlgebraDual.multEv k A).str g.str r y) ?_
    show mulHom k A c * (id x : A) = mulHom k A c' * (id x : A)
    rw [h]
  | add z z' hz hz' =>
    exact ((map_add _ _ _).trans (congrArg₂ (· + ·) hz hz')).trans (map_add _ _ _).symm

/-- If the evaluation is an equivalence, the two factors of `A ⊗ A` agree. -/
theorem tmul_one_eq_one_tmul_of_isEquivalence_multEv (h : IsEquivalence (SplitAlgebraDual.multEv k A)) (a : A) :
    a ⊗ₜ[k] (1 : A) = (1 : A) ⊗ₜ[k] a := by
  obtain ⟨g, ⟨φ⟩, -⟩ := h
  have key : ∀ c : A ⊗[k] A, φ.hom c = (SplitAlgebraDual.multEv k A ≫ g).str.lsmul c (φ.hom (1 : A ⊗[k] A)) :=
    fun c => (congrArg φ.hom (mul_one c).symm).trans (map_lsmul φ.hom c (1 : A ⊗[k] A))
  have hμ : mulHom k A (a ⊗ₜ[k] (1 : A)) = mulHom k A ((1 : A) ⊗ₜ[k] a) := by simp
  have hφ : φ.hom (a ⊗ₜ[k] (1 : A)) = φ.hom ((1 : A) ⊗ₜ[k] a) :=
    (key _).trans ((lsmul_multEv_comp k A g hμ _).trans (key _).symm)
  exact (hom_inv_apply φ _).symm.trans ((congrArg φ.inv hφ).trans (hom_inv_apply φ _))

/-- An adjunction of 1-cells from maps satisfying the two triangle equations. -/
def adjunctionOfTriangles {X Y : Alg2.{u} k} {f : X ⟶ Y} {g : Y ⟶ X} (η : 𝟙 X ⟶ f ≫ g)
    (ε : g ≫ f ⟶ 𝟙 Y)
    (left : η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = (λ_ f).hom)
    (right : g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom = (ρ_ g).hom) : f ⊣ g where
  unit := η
  counit := ε
  left_triangle := by
    rw [← left]
    simp [leftZigzag, bicategoricalComp]
  right_triangle := by
    rw [← right]
    simp [rightZigzag, bicategoricalComp]

variable {k A}

namespace FrobeniusForm

variable (F : FrobeniusForm k A)

/-- Moving an element from the first factor of a multiple of `e` to the second. -/
theorem central_mul (a : A) (z : A ⊗[k] A) :
    (a ⊗ₜ[k] (1 : A)) * (z * F.elem) = ((1 : A) ⊗ₜ[k] a) * (z * F.elem) := by
  rw [mul_left_comm, F.central, mul_left_comm]

/-- The unit of `ev ⊣ coev` on `A ⊗ A`. -/
def evUnit : 𝟙 (tensorSq k A) ⟶ cospan (C := tensorSq k A) (D := tensorSq k A)
    ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).comp (mulHom k A))
    ((Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).comp (mulHom k A)) :=
  BimoduleCat.Hom.mk'
    (LinearMap.mulRight k F.elem ∘ₗ
      ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).comp (mulHom k A)).toLinearMap)
    ⟨fun (c x : A ⊗[k] A) => by
      show ((mulHom k A) (c * x) ⊗ₜ[k] (1 : A)) * F.elem = (mulHom k A c ⊗ₜ[k] (1 : A)) *
          (((mulHom k A) x ⊗ₜ[k] (1 : A)) * F.elem)
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul],
    fun (d : (A ⊗[k] A)ᵐᵒᵖ) (x : A ⊗[k] A) => by
      show ((mulHom k A) (x * d.unop) ⊗ₜ[k] (1 : A)) * F.elem =
        ((mulHom k A) x ⊗ₜ[k] (1 : A)) * F.elem * ((1 : A) ⊗ₜ[k] (mulHom k A) d.unop)
      rw [mul_comm (((mulHom k A) x ⊗ₜ[k] (1 : A)) * F.elem), ← F.central_mul, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul, mul_comm ((mulHom k A) d.unop)]⟩

/-- The counit of `ev ⊣ coev` is the form. -/
def evCounit : cospan (C := of k k) (D := of k k) (Algebra.ofId k A) (Algebra.ofId k A) ⟶ 𝟙
    (of k k) :=
  BimoduleCat.Hom.mk' F.form
    ⟨fun (r : k) (x : A) => by
      show F.form (algebraMap k A r * x) = r * F.form x
      rw [← Algebra.smul_def, map_smul, smul_eq_mul],
    fun (r : kᵐᵒᵖ) (x : A) => by
      show F.form (x * algebraMap k A r.unop) = F.form x * r.unop
      rw [mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]⟩

/-- The unit of `coev ⊣ ev` is the unit of `A`. -/
def coevUnit : 𝟙 (of k k) ⟶ cospan (C := of k k) (D := of k k) (Algebra.ofId k A)
    (Algebra.ofId k A) :=
  BimoduleCat.Hom.mk' (Algebra.linearMap k A)
    ⟨fun (r x : k) => map_mul (algebraMap k A) r x,
      fun (r : kᵐᵒᵖ) (x : k) => map_mul (algebraMap k A) x r.unop⟩

/-- The counit of `coev ⊣ ev` is multiplication by `e`. -/
def coevCounit : cospan (C := tensorSq k A) (D := tensorSq k A)
    ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).comp (mulHom k A))
    ((Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).comp (mulHom k A)) ⟶ 𝟙
        (tensorSq k A) :=
  BimoduleCat.Hom.mk' (LinearMap.mulRight k F.elem)
    ⟨fun (c x : A ⊗[k] A) => by
      show (mulHom k A c ⊗ₜ[k] (1 : A)) * x * F.elem = c * (x * F.elem)
      induction c using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [mul_assoc, Algebra.TensorProduct.lmul'_apply_tmul,
          show (a * b) ⊗ₜ[k] (1 : A) = (a ⊗ₜ[k] (1 : A)) * (b ⊗ₜ[k] (1 : A)) by simp, mul_assoc,
          F.central_mul b x, ← mul_assoc]
        simp
      | add c c' hc hc' => simp only [map_add, TensorProduct.add_tmul, add_mul, hc, hc'],
    fun (d : (A ⊗[k] A)ᵐᵒᵖ) (x : A ⊗[k] A) => by
      show x * ((1 : A) ⊗ₜ[k] (mulHom k A) d.unop) * F.elem = x * F.elem * d.unop
      generalize d.unop = c
      induction c using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [Algebra.TensorProduct.lmul'_apply_tmul,
          show (1 : A) ⊗ₜ[k] (a * b) = ((1 : A) ⊗ₜ[k] a) * ((1 : A) ⊗ₜ[k] b) by simp,
          show a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] b) by simp,
          mul_comm (x * F.elem), mul_comm (a ⊗ₜ[k] (1 : A)), mul_assoc ((1 : A) ⊗ₜ[k] b),
          F.central_mul a x]
        ac_rfl
      | add c c' hc hc' => simp only [map_add, TensorProduct.tmul_add, mul_add, add_mul, hc, hc']⟩

/-- The evaluation is left adjoint to the coevaluation. -/
def evAdjunction : SplitAlgebraDual.multEv k A ⊣ SplitAlgebraDual.multCoev k A :=
  adjunctionOfTriangles k (F.evUnit ≫ (multEvCoev k A).inv) ((multCoevEv k A).hom ≫ F.evCounit)
    (hom₂_ext₂ fun (c : A ⊗[k] A) (x : A) => by
      have key : ∀ z : A ⊗[k] A,
          (ρ_ (SplitAlgebraDual.multEv k A)).hom ((SplitAlgebraDual.multEv k A ◁ ((multCoevEv k A).hom ≫ F.evCounit))
            ((α_ (SplitAlgebraDual.multEv k A) (SplitAlgebraDual.multCoev k A) (SplitAlgebraDual.multEv k A)).hom
              (tmul (SplitAlgebraDual.multEv k A ≫ SplitAlgebraDual.multCoev k A).str (SplitAlgebraDual.multEv k A).str
                ((multEvCoev k A).inv z) x))) =
            TensorProduct.rid k A
              (TensorProduct.map LinearMap.id F.form (z * ((1 : A) ⊗ₜ[k] x))) := fun z => by
        refine LinearMap.congr_fun
          (f := BimoduleCat.Hom.toLinearMap (ρ_ (SplitAlgebraDual.multEv k A)).hom ∘ₗ
            BimoduleCat.Hom.toLinearMap
              (SplitAlgebraDual.multEv k A ◁ ((multCoevEv k A).hom ≫ F.evCounit)) ∘ₗ
            BimoduleCat.Hom.toLinearMap (α_ (SplitAlgebraDual.multEv k A) (SplitAlgebraDual.multCoev k A) (SplitAlgebraDual.multEv k A)).hom ∘ₗ
            (tmul (SplitAlgebraDual.multEv k A ≫ SplitAlgebraDual.multCoev k A).str (SplitAlgebraDual.multEv k A).str).flip x ∘ₗ
            BimoduleCat.Hom.toLinearMap (multEvCoev k A).inv)
          (g := (TensorProduct.rid k A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id F.form ∘ₗ
            LinearMap.mulRight k ((1 : A) ⊗ₜ[k] x))
          (TensorProduct.ext' fun u v => ?_) z
        show u * algebraMap k A (F.form (v * x)) =
          TensorProduct.rid k A (TensorProduct.map LinearMap.id F.form ((u ⊗ₜ[k] v) * (1 ⊗ₜ[k] x)))
        simp [Algebra.smul_def, mul_comm]
      refine (key ((mulHom k A c ⊗ₜ[k] (1 : A)) * F.elem)).trans ?_
      rw [mul_comm _ ((1 : A) ⊗ₜ[k] x), ← F.central_mul, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have h : ∀ z : A ⊗[k] A, ∀ b : A,
          TensorProduct.rid k A (TensorProduct.map LinearMap.id F.form ((b ⊗ₜ[k] (1 : A)) * z)) =
            b * TensorProduct.rid k A (TensorProduct.map LinearMap.id F.form z) := fun z b => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v => simp
        | add z z' hz hz' => simp only [map_add, mul_add, hz, hz']
      rw [h, F.contract_right, mul_one]
      exact mul_comm x (mulHom k A c))
    (hom₂_ext₂ fun (x : A) (c : A ⊗[k] A) => by
      have key : ∀ z : A ⊗[k] A,
          (λ_ (SplitAlgebraDual.multCoev k A)).hom ((((multCoevEv k A).hom ≫ F.evCounit) ▷ SplitAlgebraDual.multCoev k A)
            ((α_ (SplitAlgebraDual.multCoev k A) (SplitAlgebraDual.multEv k A) (SplitAlgebraDual.multCoev k A)).inv
              (tmul (SplitAlgebraDual.multCoev k A).str (SplitAlgebraDual.multEv k A ≫ SplitAlgebraDual.multCoev k A).str x
                ((multEvCoev k A).inv z)))) =
            TensorProduct.lid k A
              (TensorProduct.map F.form LinearMap.id ((x ⊗ₜ[k] (1 : A)) * z)) := fun z => by
        refine LinearMap.congr_fun
          (f := BimoduleCat.Hom.toLinearMap (λ_ (SplitAlgebraDual.multCoev k A)).hom ∘ₗ
            BimoduleCat.Hom.toLinearMap
              (((multCoevEv k A).hom ≫ F.evCounit) ▷ SplitAlgebraDual.multCoev k A) ∘ₗ
            BimoduleCat.Hom.toLinearMap (α_ (SplitAlgebraDual.multCoev k A) (SplitAlgebraDual.multEv k A) (SplitAlgebraDual.multCoev k A)).inv ∘ₗ
            tmul (SplitAlgebraDual.multCoev k A).str (SplitAlgebraDual.multEv k A ≫ SplitAlgebraDual.multCoev k A).str x ∘ₗ
            BimoduleCat.Hom.toLinearMap (multEvCoev k A).inv)
          (g := (TensorProduct.lid k A).toLinearMap ∘ₗ TensorProduct.map F.form LinearMap.id ∘ₗ
            LinearMap.mulLeft k (x ⊗ₜ[k] (1 : A)))
          (TensorProduct.ext' fun u v => ?_) z
        show algebraMap k A (F.form (x * u)) * v =
          TensorProduct.lid k A (TensorProduct.map F.form LinearMap.id ((x ⊗ₜ[k] 1) * (u ⊗ₜ[k] v)))
        simp [Algebra.smul_def]
      refine (key ((mulHom k A c ⊗ₜ[k] (1 : A)) * F.elem)).trans ?_
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, F.central]
      have h : ∀ z : A ⊗[k] A, ∀ b : A,
          TensorProduct.lid k A (TensorProduct.map F.form LinearMap.id (((1 : A) ⊗ₜ[k] b) * z)) =
            b * TensorProduct.lid k A (TensorProduct.map F.form LinearMap.id z) := fun z b => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul u v => simp
        | add z z' hz hz' => simp only [map_add, mul_add, hz, hz']
      rw [h, F.contract_left, mul_one]
      rfl)

/-- The coevaluation is left adjoint to the evaluation. -/
def coevAdjunction : SplitAlgebraDual.multCoev k A ⊣ SplitAlgebraDual.multEv k A :=
  adjunctionOfTriangles k (coevUnit (k := k) (A := A) ≫ (multCoevEv k A).inv)
    ((multEvCoev k A).hom ≫ F.coevCounit)
    (hom₂_ext₂ fun (r : k) (x : A) => by
      show algebraMap k A r * (mulHom k A) (((1 : A) ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] x) * F.elem) =
        algebraMap k A r * x
      rw [map_mul, map_mul, F.mul_elem]
      simp)
    (hom₂_ext₂ fun (x : A) (r : k) => by
      show (mulHom k A) ((x ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] algebraMap k A r) * F.elem) * 1 =
        x * algebraMap k A r
      rw [map_mul, map_mul, F.mul_elem]
      simp)

/-- The class of the evaluation and the coevaluation. -/
inductive EvOrCoev : ∀ ⦃X Y : Alg2.{u} k⦄, (X ⟶ Y) → Prop
  | ev : EvOrCoev (SplitAlgebraDual.multEv k A)
  | coev : EvOrCoev (SplitAlgebraDual.multCoev k A)

/-- The evaluation and the coevaluation have all adjoints: each is left and right adjoint to the
other. -/
theorem hasAllAdjoints_of_evOrCoev (F : FrobeniusForm k A) {X Y : Alg2.{u} k} {g : X ⟶ Y}
    (hg : EvOrCoev (A := A) g) : HasAllAdjoints g := by
  refine ⟨EvOrCoev (A := A), ?_, hg⟩
  rintro X Y g (_ | _)
  · exact ⟨⟨_, .coev, ⟨F.coevAdjunction⟩⟩, _, .coev, ⟨F.evAdjunction⟩⟩
  · exact ⟨⟨_, .ev, ⟨F.evAdjunction⟩⟩, _, .ev, ⟨F.coevAdjunction⟩⟩

/-- The algebra is fully dualizable. -/
theorem isFullyDualizableObject (F : FrobeniusForm k A) :
    (monoidalBicategory k).IsFullyDualizableObject (of k A) :=
  ⟨SplitAlgebraDual.multPair k A, rfl, F.hasAllAdjoints_of_evOrCoev .ev,
    F.hasAllAdjoints_of_evOrCoev .coev⟩

/-- The duality data: the right adjoint of the evaluation is the coevaluation. -/
def adjointDualPair : (symMonBicat k).AdjointDualPair where
  pair := SplitAlgebraDual.multPair k A
  evR := SplitAlgebraDual.multCoev k A
  adj := F.evAdjunction

/-- The Serre automorphism is trivial. -/
def serreIso : F.adjointDualPair.serre ≅ 𝟙 (of k A) :=
  commSerreIso k A

/-- The Calabi–Yau object of a unit: the trivialisation is multiplication by it. -/
def calabiYau (u : Aˣ) : (symMonBicat k).CalabiYauObject where
  dual := F.adjointDualPair
  fullyDualizable := F.isFullyDualizableObject
  triv := F.serreIso ≪≫ mulUnit k A u

/-- Different units give different Calabi–Yau objects. -/
theorem calabiYau_injective : Function.Injective F.calabiYau := fun u v h => by
  have h' : F.serreIso ≪≫ mulUnit k A u = F.serreIso ≪≫ mulUnit k A v := by
    injection h
  have h'' : mulUnit k A u = mulUnit k A v := by
    exact Iso.ext ((Iso.inv_hom_id_assoc F.serreIso _).symm.trans
      ((congrArg (F.serreIso.inv ≫ ·) (congrArg Iso.hom h')).trans (Iso.inv_hom_id_assoc _ _)))
  have h₁ : (u : A) * 1 = (v : A) * 1 := congrArg (fun i => i.hom (1 : A)) h''
  exact Units.ext (by simpa using h₁)

end FrobeniusForm

/-- The algebra `k^n` with the sum of the values. -/
def piForm (k : Type u) [CommRing k] (n : ℕ) : FrobeniusForm k (Fin n → k) where
  form := ∑ i, LinearMap.proj i
  elem := ∑ i, Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k)
  central a := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [SplitAlgebraDual.coord_mul, TensorProduct.smul_tmul]
  contract_right := by
    funext j
    simp [Finset.sum_apply]
  contract_left := by
    funext j
    simp [Finset.sum_apply]
  mul_elem := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]

/-- The evaluation of `k^n` is not an equivalence once `n` is at least two and `k` is not
trivial. -/
theorem not_isEquivalence_multEv_pi {k : Type u} [CommRing k] [Nontrivial k] {n : ℕ}
    {i j : Fin n} (h : i ≠ j) : ¬ IsEquivalence (SplitAlgebraDual.multEv k (Fin n → k)) :=
  fun he => by
  have h' := congrArg
    (fun z => Algebra.TensorProduct.lmul' k (S := k)
      (Algebra.TensorProduct.map (Pi.evalAlgHom k (fun _ => k) i)
        (Pi.evalAlgHom k (fun _ => k) j) z))
    (tmul_one_eq_one_tmul_of_isEquivalence_multEv k (Fin n → k) he (Pi.single i (1 : k)))
  simp [h.symm] at h'

end Morita.Alg2
