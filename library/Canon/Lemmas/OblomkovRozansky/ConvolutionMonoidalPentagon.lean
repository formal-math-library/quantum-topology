/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalAssociator

/-!
# The pentagon for the convolution

An element of an iterated convolution is known by its values at the forms of the forgotten copies;
on these values the associator is the associator of vector spaces times the sign of passing the
generators of one copy by those of another, and both paths of the pentagon give the same sign.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.convolutionConstant`: the convolution of two constant isomorphisms.
* `OblomkovRozansky.associatorConstant_pentagon`: the pentagon.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open MatrixFactorization.EquivariantFactorization (IsConstantMap tensorObj tensorHom)
open scoped TensorProduct

namespace MatrixFactorization.BorelSpace.Projection

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {W U : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W)

/-- The value of invariant forms on the fibre at a set of generators and a point. -/
def fibreEval (V : Finset (Root n 1)) (y : P.fibre.Point) : P.fibreModule ρ →ₗ[ℂ] W where
  toFun w := w.1 V y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A vector times invariant forms is known by the values of the forms, twisted by the parity of
the vector. -/
theorem eq_of_map_fibreEval {τ : U →ₗ[ℂ] U} (hτ : ∀ u, τ (τ u) = u)
    {t t' : U ⊗[ℂ] P.fibreModule ρ}
    (h : ∀ V y, TensorProduct.map (τ ^ V.card) (P.fibreEval ρ V y) t =
      TensorProduct.map (τ ^ V.card) (P.fibreEval ρ V y) t') : t = t' := by
  have key : ∀ (s : U ⊗[ℂ] P.fibreModule ρ) (V : Finset (Root n 1)) (y : P.fibre.Point),
      (P.tensorFibreRightEquiv ρ 1 τ hτ (fun _ _ => rfl) s).1 V y =
        TensorProduct.map (τ ^ V.card) (P.fibreEval ρ V y) s := fun s V y => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u w => rfl
    | add a b ha hb =>
      simp only [map_add, Submodule.coe_add, Pi.add_apply, ha, hb]
  refine (P.tensorFibreRightEquiv ρ 1 τ hτ fun _ _ => rfl).injective
    (Subtype.ext (funext fun V => funext fun y => ?_))
  rw [key, key, h]

end MatrixFactorization.BorelSpace.Projection

/-- The linear algebra of the pentagon: the associator of vector spaces on values, with signs. -/
theorem OblomkovRozansky.pentagon_values {W X Y Z P Q R A B D E H J K L U : Type}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup R] [Module ℂ R] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup J] [Module ℂ J] [AddCommGroup K] [Module ℂ K] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup U] [Module ℂ U] {c₀ c₁ c₂ : ℂ} {sW sW' : W →ₗ[ℂ] W} {sX : X →ₗ[ℂ] X}
    {sP : P →ₗ[ℂ] P} {evP : P →ₗ[ℂ] W ⊗[ℂ] X} {evQ : Q →ₗ[ℂ] Y ⊗[ℂ] Z}
    {evR : R →ₗ[ℂ] X ⊗[ℂ] Y} {evH : H →ₗ[ℂ] X ⊗[ℂ] Q} {evE : E →ₗ[ℂ] R ⊗[ℂ] Z}
    {u₃ : U →ₗ[ℂ] A ⊗[ℂ] Z} {u₂ : A →ₗ[ℂ] P ⊗[ℂ] Y} {b : B →ₗ[ℂ] P ⊗[ℂ] Q}
    {l : L →ₗ[ℂ] W ⊗[ℂ] H} {d : D →ₗ[ℂ] W ⊗[ℂ] R} {j : J →ₗ[ℂ] D ⊗[ℂ] Z}
    {k : K →ₗ[ℂ] W ⊗[ℂ] E} {α₁ : U → B} {α₂ : B → L} {α₃ : A →ₗ[ℂ] D} {α₄ : J → K}
    {α₅ : E →ₗ[ℂ] H} {w₁ : U → J} {w₂ : K → L}
    (h₁ : ∀ u, TensorProduct.map sP evQ (b (α₁ u)) =
      c₁ • TensorProduct.assoc ℂ P Y Z (TensorProduct.map u₂ LinearMap.id (u₃ u)))
    (hP : ∀ p, TensorProduct.map sW sX (evP p) = c₀ • evP (sP p))
    (h₂ : ∀ x, TensorProduct.map sW' evH (l (α₂ x)) =
      c₂ • TensorProduct.assoc ℂ W X Q (TensorProduct.map evP LinearMap.id (b x)))
    (h₃ : ∀ a, TensorProduct.map sW' evR (d (α₃ a)) =
      c₂ • TensorProduct.assoc ℂ W X Y (TensorProduct.map evP LinearMap.id (u₂ a)))
    (h₄ : ∀ y, TensorProduct.map sW evE (k (α₄ y)) =
      c₀ • TensorProduct.assoc ℂ W R Z (TensorProduct.map d LinearMap.id (j y)))
    (h₅ : ∀ e, TensorProduct.map sX evQ (evH (α₅ e)) =
      c₁ • TensorProduct.assoc ℂ X Y Z (TensorProduct.map evR LinearMap.id (evE e)))
    (hj : ∀ u, j (w₁ u) = TensorProduct.map α₃ LinearMap.id (u₃ u))
    (hl : ∀ y, l (w₂ y) = TensorProduct.map LinearMap.id α₅ (k y))
    (hcomm : ∀ w, sW (sW' w) = sW' (sW w)) (u : U) :
    TensorProduct.map sW (TensorProduct.map sX evQ)
        (TensorProduct.map sW' evH (l (α₂ (α₁ u)))) =
      TensorProduct.map sW (TensorProduct.map sX evQ)
        (TensorProduct.map sW' evH (l (w₂ (α₄ (w₁ u))))) := by
  have e₁ : ∀ t : P ⊗[ℂ] Q, TensorProduct.map sW (TensorProduct.map sX evQ)
      (TensorProduct.assoc ℂ W X Q (TensorProduct.map evP LinearMap.id t)) =
        c₀ • TensorProduct.assoc ℂ W X (Y ⊗[ℂ] Z)
          (TensorProduct.map evP LinearMap.id (TensorProduct.map sP evQ t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
      rw [← map_smul, TensorProduct.smul_tmul', ← hP]
      generalize evP p = e
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul w x => rfl
      | add e e' he he' => simp only [TensorProduct.add_tmul, map_add, he, he']
    | add t t' ht ht' => simp only [map_add, smul_add, ht, ht']
  have e₂ : ∀ t : W ⊗[ℂ] E, TensorProduct.map sW (TensorProduct.map sX evQ)
      (TensorProduct.map sW' evH (TensorProduct.map LinearMap.id α₅ t)) =
        c₁ • TensorProduct.map sW' ((TensorProduct.assoc ℂ X Y Z).toLinearMap ∘ₗ
          TensorProduct.map evR LinearMap.id) (TensorProduct.map sW evE t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w e => simp [h₅, hcomm, TensorProduct.tmul_smul]
    | add t t' ht ht' => simp only [map_add, smul_add, ht, ht']
  rw [h₂, map_smul, e₁, h₁, hl, e₂, h₄, hj]
  simp only [map_smul, smul_smul]
  rw [show c₂ * (c₀ * c₁) = c₁ * c₀ * c₂ by ring, mul_smul]
  congr 1
  generalize u₃ u = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    have e₃ : ∀ e : W ⊗[ℂ] R, TensorProduct.map sW' ((TensorProduct.assoc ℂ X Y Z).toLinearMap ∘ₗ
        TensorProduct.map evR LinearMap.id) (TensorProduct.assoc ℂ W R Z (e ⊗ₜ[ℂ] z)) =
          TensorProduct.map LinearMap.id (TensorProduct.assoc ℂ X Y Z).toLinearMap
            (TensorProduct.assoc ℂ W (X ⊗[ℂ] Y) Z (TensorProduct.map sW' evR e ⊗ₜ[ℂ] z)) :=
      fun e => by
        induction e using TensorProduct.induction_on with
        | zero => simp
        | tmul w r => simp
        | add e e' he he' => simp only [TensorProduct.add_tmul, map_add, he, he']
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
    rw [e₃, h₃, ← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    generalize u₂ a = p
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul p y =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.assoc_tmul]
      generalize evP p = e
      induction e using TensorProduct.induction_on with
      | zero => simp
      | tmul w x => rfl
      | add e e' he he' => simp only [TensorProduct.add_tmul, map_add, he, he']
    | add p p' hp hp' => simp only [TensorProduct.add_tmul, map_add, hp, hp']
  | add t t' ht ht' => simp only [map_add, smul_add, ht, ht']

namespace OblomkovRozansky

variable {n : ℕ} {W X X' Y Y' Z : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The convolution of two isomorphisms with constant coefficients. -/
def convolutionConstant (e : ConstantIso X X') (d : ConstantIso Y Y') :
    ConstantIso (convolutionObj X Y) (convolutionObj X' Y') :=
  (proj13 n).pushConstantIso (F := potential n) (F₁ := potential n)
    ((ConstantIso.ofPotentialEq _ (potential_proj_add n)).trans
      (((e.pullback (proj12 n)).tensor (d.pullback (proj23 n))).trans
        (ConstantIso.ofPotentialEq _ (potential_proj_add n)).symm))

theorem convolutionHom_iso_hom (e : ConstantIso X X') (d : ConstantIso Y Y') :
    convolutionHom e.iso.hom d.iso.hom = (convolutionConstant e d).iso.hom := by
  have h₁ := (e.isConstant.pullback (proj12 n)).tensor (d.isConstant.pullback (proj23 n))
  have h₂ : tensorHom ((proj12 n).pullbackMap e.iso.hom) ((proj23 n).pullbackMap d.iso.hom) =
      h₁.hom :=
    (congrArg₂ tensorHom (IsConstantMap.pullbackMap_eq (proj12 n) e.isConstant)
      (IsConstantMap.pullbackMap_eq (proj23 n) d.isConstant)).trans
      (IsConstantMap.tensorHom_eq _ _)
  refine (congrArg (fun f => (proj13 n).pushMap
    ((EquivariantFactorization.ofPotentialEq (potential_proj_add n)).map f)) h₂).trans ?_
  exact ((proj13 n).pushMap_eq (h₁.ofPotentialEq _ _)).trans
    (IsConstantMap.hom_congr _ (convolutionConstant e d).isConstant fun w => rfl)

variable (X Y)

/-- The value of an element of a convolution at a set of generators and a point. -/
def convolutionEval (V : Finset (Root n 1)) (y : (proj13 n).fibre.Point) :
    (convolutionObj X Y).carrier →ₗ[ℂ] X.carrier ⊗[ℂ] Y.carrier :=
  (proj13 n).fibreEval (convolutionKernel X Y).rep V y

variable {X Y}

theorem convolutionEval_convolutionConstant (e : ConstantIso X X') (d : ConstantIso Y Y')
    (V : Finset (Root n 1)) (y : (proj13 n).fibre.Point) (u : (convolutionObj X Y).carrier) :
    convolutionEval X' Y' V y ((convolutionConstant e d).toEquiv u) =
      TensorProduct.map e.toEquiv.toLinearMap d.toEquiv.toLinearMap (convolutionEval X Y V y u) :=
  rfl

theorem convolutionEval_sign_pow (k : ℕ) (V : Finset (Root n 1)) (y : (proj13 n).fibre.Point)
    (u : (convolutionObj X Y).carrier) :
    TensorProduct.map (X.sign ^ k) (Y.sign ^ k) (convolutionEval X Y V y u) =
      (-1 : ℂ) ^ (V.card * k) •
        convolutionEval X Y V y (((convolutionObj X Y).sign ^ k) u) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have h : convolutionEval X Y V y ((convolutionObj X Y).sign u) =
        (-1 : ℂ) ^ V.card • TensorProduct.map X.sign Y.sign (convolutionEval X Y V y u) := rfl
    rw [pow_succ, pow_succ, pow_succ, Module.End.mul_apply, TensorProduct.map_mul,
      Module.End.mul_apply, Nat.mul_succ, pow_add, mul_comm ((-1 : ℂ) ^ (V.card * k)), mul_smul,
      ← ih, h, map_smul, smul_smul, ← mul_pow]
    simp

theorem pullKernelLeft_apply (p : X.carrier ⊗[ℂ] Y.carrier) :
    (pullKernelLeft X Y).toEquiv p = p := by
  induction p using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a b => rfl
  | add a b ha hb => exact (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)

theorem pullKernelRight_apply (p : Y.carrier ⊗[ℂ] Z.carrier) :
    (pullKernelRight Y Z).toEquiv p = p := by
  induction p using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a b => rfl
  | add a b ha hb => exact (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)

/-- The value of the quotient of the left product. -/
theorem leftKernel_apply (V : Finset (Root n 1)) (y : (proj13 n).fibre.Point) :
    (forgetCopy n 3 1).fibreEval (tripleLeft X Y Z).rep V y ∘ₗ
        (leftKernel X Y Z).toEquiv.toLinearMap =
      TensorProduct.map (convolutionEval X Y V y) (LinearMap.id : Z.carrier →ₗ[ℂ] Z.carrier) :=
  TensorProduct.ext' fun _ z =>
    congrArg (fun p : X.carrier ⊗[ℂ] Y.carrier => p ⊗ₜ[ℂ] z) (pullKernelLeft_apply _)

/-- The value of the quotient of the right product. -/
theorem rightKernel_apply (V : Finset (Root n 1)) (y : (proj13 n).fibre.Point) :
    (forgetCopy n 3 2).fibreEval (tripleRight X Y Z).rep V y ∘ₗ
        (rightKernel X Y Z).toEquiv.toLinearMap =
      TensorProduct.map (X.sign ^ V.card) (convolutionEval Y Z V y) :=
  TensorProduct.ext' fun x _ =>
    congrArg (fun p : Y.carrier ⊗[ℂ] Z.carrier => (X.sign ^ V.card) x ⊗ₜ[ℂ] p)
      (pullKernelRight_apply _)

/-- The associator on values. -/
theorem convolutionEval_associatorConstant (V V' : Finset (Root n 1))
    (y y' : (proj13 n).fibre.Point) (u : (convolutionObj (convolutionObj X Y) Z).carrier) :
    TensorProduct.map (X.sign ^ V'.card) (convolutionEval Y Z V' y')
        (convolutionEval X (convolutionObj Y Z) V y ((associatorConstant X Y Z).toEquiv u)) =
      (-1 : ℂ) ^ (V.card * V'.card) • TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier
        (TensorProduct.map (convolutionEval X Y V y) LinearMap.id
          (convolutionEval (convolutionObj X Y) Z V' y' u)) := by
  rw [← rightKernel_apply, ← leftKernel_apply, ← map_smul]
  refine (congrArg (fun w => ((w.1 V y)).1 V' y')
    (((proj13 n).pushConstantIso (F := potential n) (F₁ := potential n)
      (rightKernel X Y Z)).toEquiv.apply_symm_apply _)).trans ?_
  rfl

/-- Two vectors, times values of invariant forms, are known by twisted evaluation. -/
theorem eq_of_map_map_convolutionEval {t t' : W.carrier ⊗[ℂ] (X.carrier ⊗[ℂ]
      (convolutionObj Y Z).carrier)}
    (h : ∀ (C : Finset (Root n 1)) (c : (proj13 n).fibre.Point),
      TensorProduct.map (W.sign ^ C.card)
          (TensorProduct.map (X.sign ^ C.card) (convolutionEval Y Z C c)) t =
        TensorProduct.map (W.sign ^ C.card)
          (TensorProduct.map (X.sign ^ C.card) (convolutionEval Y Z C c)) t') : t = t' := by
  let e := TensorProduct.assoc ℂ W.carrier X.carrier (convolutionObj Y Z).carrier
  have key : ∀ (k : ℕ) (C : Finset (Root n 1)) (c : (proj13 n).fibre.Point)
      (s : W.carrier ⊗[ℂ] (X.carrier ⊗[ℂ] (convolutionObj Y Z).carrier)),
      TensorProduct.map ((TensorProduct.map W.sign X.sign) ^ k) (convolutionEval Y Z C c)
          (e.symm s) =
        (TensorProduct.assoc ℂ W.carrier X.carrier (Y.carrier ⊗[ℂ] Z.carrier)).symm
          (TensorProduct.map (W.sign ^ k)
            (TensorProduct.map (X.sign ^ k) (convolutionEval Y Z C c)) s) := fun k C c s => by
    rw [TensorProduct.map_pow]
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul w p =>
      induction p using TensorProduct.induction_on with
      | zero => simp
      | tmul x q => rfl
      | add p p' hp hp' => simp only [TensorProduct.tmul_add, map_add, hp, hp']
    | add a b ha hb => simp only [map_add, ha, hb]
  refine e.symm.injective ((proj13 n).eq_of_map_fibreEval (convolutionKernel Y Z).rep
    (τ := TensorProduct.map W.sign X.sign) (EquivariantFactorization.tensorSign_tensorSign W X)
    fun C c => ?_)
  exact (key _ C c t).trans ((congrArg _ (h C c)).trans (key _ C c t').symm)

/-- **The pentagon.** -/
theorem associatorConstant_pentagon
    (u : (convolutionObj (convolutionObj (convolutionObj W X) Y) Z).carrier) :
    (associatorConstant W X (convolutionObj Y Z)).toEquiv
        ((associatorConstant (convolutionObj W X) Y Z).toEquiv u) =
      (convolutionConstant (ConstantIso.refl W) (associatorConstant X Y Z)).toEquiv
        ((associatorConstant W (convolutionObj X Y) Z).toEquiv
          ((convolutionConstant (associatorConstant W X Y) (ConstantIso.refl Z)).toEquiv u)) := by
  refine Subtype.ext (funext fun A => funext fun a => ?_)
  refine (proj13 n).eq_of_map_fibreEval (convolutionKernel X (convolutionObj Y Z)).rep
    (τ := W.sign) W.sign_sign fun B b => ?_
  refine eq_of_map_map_convolutionEval fun C c => ?_
  exact pentagon_values (u₃ := convolutionEval (convolutionObj (convolutionObj W X) Y) Z C c)
    (u₂ := convolutionEval (convolutionObj W X) Y B b)
    (b := convolutionEval (convolutionObj W X) (convolutionObj Y Z) B b)
    (l := convolutionEval W (convolutionObj X (convolutionObj Y Z)) A a)
    (d := convolutionEval W (convolutionObj X Y) A a)
    (j := convolutionEval (convolutionObj W (convolutionObj X Y)) Z C c)
    (k := convolutionEval W (convolutionObj (convolutionObj X Y) Z) A a)
    (α₁ := (associatorConstant (convolutionObj W X) Y Z).toEquiv)
    (α₂ := (associatorConstant W X (convolutionObj Y Z)).toEquiv)
    (α₃ := (associatorConstant W X Y).toEquiv.toLinearMap)
    (α₄ := (associatorConstant W (convolutionObj X Y) Z).toEquiv)
    (α₅ := (associatorConstant X Y Z).toEquiv.toLinearMap)
    (w₁ := (convolutionConstant (associatorConstant W X Y) (ConstantIso.refl Z)).toEquiv)
    (w₂ := (convolutionConstant (ConstantIso.refl W) (associatorConstant X Y Z)).toEquiv)
    (c₀ := (-1 : ℂ) ^ (A.card * C.card)) (c₁ := (-1 : ℂ) ^ (B.card * C.card))
    (c₂ := (-1 : ℂ) ^ (A.card * B.card)) (sP := (convolutionObj W X).sign ^ C.card)
    (evP := convolutionEval W X A a) (evR := convolutionEval X Y B b)
    (evE := convolutionEval (convolutionObj X Y) Z C c)
    (fun u => convolutionEval_associatorConstant B C b c u)
    (fun p => convolutionEval_sign_pow C.card A a p)
    (fun x => convolutionEval_associatorConstant A B a b x)
    (fun v => convolutionEval_associatorConstant A B a b v)
    (fun v => convolutionEval_associatorConstant A C a c v)
    (fun v => convolutionEval_associatorConstant B C b c v)
    (fun u => convolutionEval_convolutionConstant _ _ C c u)
    (fun v => convolutionEval_convolutionConstant _ _ A a v)
    (fun w => by rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply]) u

end OblomkovRozansky
