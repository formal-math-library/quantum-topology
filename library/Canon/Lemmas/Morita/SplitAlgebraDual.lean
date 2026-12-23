/-
Full dualizability data for the split algebras `k × ⋯ × k` in the Morita bicategory.
-/
import Canon.Morita.SymmetricMonoidal
import Canon.Lemmas.Morita.Names
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Mathlib.Algebra.Algebra.Pi

/-!
# The split algebra `k × ⋯ × k` is self-dual in the Morita bicategory

Let `k` be a commutative ring and `R` a commutative `k`-algebra. The multiplication of `R` makes
`R` an `(R ⊗ R, k)`-bimodule, the evaluation, and a `(k, R ⊗ R)`-bimodule, the coevaluation; they
form a dual pair of `R` with itself. The adjunctions between the two bimodules of a commutative
separable Frobenius algebra, such as `R = Fin n → k`, are in `Canon.Lemmas.Morita.FrobeniusDual`.

For `n ≥ 2` and `k` without zero divisors no algebra is an inverse of this object up to Morita
equivalence, because a coordinate idempotent would give an idempotent of `k` other than `0`
and `1`.

## Main definitions

* `Morita.Alg2.SplitAlgebraDual.multPair`: the dual pair of a commutative algebra with itself.

## Main statements

* `Morita.Alg2.SplitAlgebraDual.isEmpty_split_tensor_equivalence`: the split algebra on two or more factors is
  not invertible.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct

namespace Morita

namespace Alg2

open Bimodule

namespace SplitAlgebraDual

variable {k : Type u} [CommRing k]

/-! ### Linear maps into a commutative algebra that respect both actions -/

/-- A linear map from the bimodule `M` to a commutative algebra `R` that turns the left action
into multiplication through `φ` and the right action into multiplication through `ψ`. -/
structure HomOver {A B : Alg2.{u} k} (M : A ⟶ B) {R : Type u} [CommRing R] [Algebra k R]
    (φ : A.carrier →ₐ[k] R) (ψ : B.carrier →ₐ[k] R) where
  /-- The underlying linear map. -/
  map : M.carrier →ₗ[k] R
  map_left : ∀ a m, map (M.str.lsmul a m) = φ a * map m
  map_right : ∀ b m, map (M.str.rsmul (op b) m) = map m * ψ b

namespace HomOver

variable {A B C A' B' : Alg2.{u} k} {R : Type u} [CommRing R] [Algebra k R]
  {φ : A.carrier →ₐ[k] R} {ψ : B.carrier →ₐ[k] R} {χ : C.carrier →ₐ[k] R}
  {φ' : A'.carrier →ₐ[k] R} {ψ' : B'.carrier →ₐ[k] R}

/-- The product of two such maps on a relative tensor product. -/
def comp {M : A ⟶ B} {N : B ⟶ C} (f : HomOver M φ ψ) (g : HomOver N ψ χ) :
    HomOver (M ≫ N) φ χ where
  map := Tensor.lift ((LinearMap.mul k R).compl₁₂ f.map g.map) fun b x y => by
    show f.map _ * g.map y = f.map x * g.map _
    rw [f.map_right, g.map_left, mul_assoc]
  map_left a m := by
    induction m using Tensor.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, mul_add]
    | tmul x y =>
      show f.map (M.str.lsmul a x) * g.map y = φ a * (f.map x * g.map y)
      rw [f.map_left, mul_assoc]
  map_right c m := by
    induction m using Tensor.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, add_mul]
    | tmul x y =>
      show f.map x * g.map (N.str.rsmul (op c) y) = f.map x * g.map y * χ c
      rw [g.map_right, mul_assoc]

/-- The product of two such maps on a tensor product over `k`. -/
def tensor {M : A ⟶ B} {M' : A' ⟶ B'} (f : HomOver M φ ψ) (g : HomOver M' φ' ψ') :
    HomOver (tensorHom M M') (Algebra.TensorProduct.productMap φ φ')
      (Algebra.TensorProduct.productMap ψ ψ') where
  map := LinearMap.mul' k R ∘ₗ TensorProduct.map f.map g.map
  map_left a m := by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add, mul_add]
    | tmul x y =>
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' =>
        rw [map_add, LinearMap.add_apply, map_add, ha, ha', map_add, add_mul]
      | tmul a a' =>
        show f.map (M.str.lsmul a x) * g.map (M'.str.lsmul a' y) =
          φ a * φ' a' * (f.map x * g.map y)
        rw [f.map_left, g.map_left]
        ring
  map_right b m := by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add, add_mul]
    | tmul x y =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add b b' hb hb' =>
        rw [op_add, map_add, LinearMap.add_apply, map_add, hb, hb', map_add, mul_add]
      | tmul b b' =>
        show f.map (M.str.rsmul (op b) x) * g.map (M'.str.rsmul (op b') y) =
          f.map x * g.map y * (ψ b * ψ' b')
        rw [f.map_right, g.map_right]
        ring

/-- The map of the companion of an isomorphism of algebras. -/
def companion (e : A.carrier ≃ₐ[k] B.carrier) (φ : A.carrier →ₐ[k] R) (ψ : B.carrier →ₐ[k] R)
    (h : φ.comp e.symm.toAlgHom = ψ) : HomOver (Alg2.companion e) φ ψ where
  map := φ.toLinearMap
  map_left a (m : A.carrier) := map_mul φ a m
  map_right b (m : A.carrier) := by
    show φ (m * e.symm b) = φ m * ψ b
    rw [map_mul, ← h]
    rfl

/-- The map of an identity bimodule. -/
def id (φ : A.carrier →ₐ[k] R) : HomOver (𝟙 A) φ φ where
  map := φ.toLinearMap
  map_left a (m : A.carrier) := map_mul φ a m
  map_right b (m : A.carrier) := map_mul φ m b

end HomOver

/-- An endomorphism 1-cell of a commutative algebra with a map to the algebra over the two
identities is isomorphic to the identity, as soon as the map sends an element `g` to `1` and
each named element is the corresponding multiple of `g`. -/
def isoIdOfHomOver {R : Type u} [CommRing R] [Algebra k R] {M : of k R ⟶ of k R} [Names M]
    (f : HomOver M (AlgHom.id k R) (AlgHom.id k R)) (g : M.carrier) (hg : f.map g = 1)
    (h : ∀ i, M.str.lsmul (f.map (Names.gen i)) g = Names.gen i) : M ≅ 𝟙 (of k R) :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap f.map (M.str.lsmul.toLinearMap.flip g)
      (LinearMap.ext fun (r : R) => by
        show f.map (M.str.lsmul r g) = r
        rw [f.map_left, hg, mul_one]
        rfl)
      (LinearMap.ext fun x => by
        show M.str.lsmul (f.map x) g = x
        refine Names.induction (M := M) (motive := fun x => M.str.lsmul (f.map x) g = x)
          (by simp) (fun x y hx hy => ?_) (fun a i => ?_) x
        · rw [map_add, map_add, LinearMap.add_apply, hx, hy]
        · rw [f.map_left, map_mul, Module.End.mul_apply, h]
          rfl))
    ⟨f.map_left, fun b x => f.map_right b.unop x⟩

/-- An element passes along a relative tensor product: if `x'` is `x · b` and `b · y` is `y'`,
then `x' ⊗ y = x ⊗ y'`. -/
theorem tmul_pass {A B C : Alg2.{u} k} {M : A ⟶ B} {N : B ⟶ C} (b : B.carrier)
    {x x' : M.carrier} {y y' : N.carrier} (hx : x' = M.str.rsmul (op b) x)
    (hy : N.str.lsmul b y = y') : tmul M.str N.str x' y = tmul M.str N.str x y' := by
  rw [hx, tmul_rsmul, hy]

/-! ### The dual pair of a commutative algebra with itself -/

section CommAlgebra

variable (k) (R : Type u) [CommRing R] [Algebra k R]

/-- The evaluation: `R` as an `(R ⊗ R, k)`-bimodule, through the multiplication. -/
def multEv : of k (R ⊗[k] R) ⟶ of k k :=
  BimoduleCat.of ((Bimodule.regular k R).restrict (Algebra.TensorProduct.lmul' k)
    (AlgHom.op (Algebra.ofId k R)))

/-- The coevaluation: `R` as a `(k, R ⊗ R)`-bimodule, through the multiplication. -/
def multCoev : of k k ⟶ of k (R ⊗[k] R) :=
  BimoduleCat.of ((Bimodule.regular k R).restrict (Algebra.ofId k R)
    (AlgHom.op (Algebra.TensorProduct.lmul' k)))

/-- The identity of `R` on the evaluation. -/
def HomOver.multEv : HomOver (multEv k R)
    (Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R)) (Algebra.ofId k R) where
  map := LinearMap.id
  map_left _ _ := rfl
  map_right _ _ := rfl

/-- The identity of `R` on the coevaluation. -/
def HomOver.multCoev : HomOver (multCoev k R) (Algebra.ofId k R)
    (Algebra.TensorProduct.productMap (AlgHom.id k R) (AlgHom.id k R)) where
  map := LinearMap.id
  map_left _ _ := rfl
  map_right _ _ := rfl

/-- The five factors of the left cusp composite, bracketed to the right. -/
abbrev leftCusp : of k R ⟶ of k R :=
  (companion (A := of k R) (B := of k (R ⊗[k] k)) (Algebra.TensorProduct.rid k k R).symm) ≫
    tensorHom (𝟙 (of k R)) (multCoev k R) ≫
      companion (A := of k (R ⊗[k] (R ⊗[k] R))) (B := of k ((R ⊗[k] R) ⊗[k] R))
          (Algebra.TensorProduct.assoc k k k R R R).symm ≫
        tensorHom (multEv k R) (𝟙 (of k R)) ≫
          companion (A := of k (k ⊗[k] R)) (B := of k R) (Algebra.TensorProduct.lid k R)

/-- The five factors of the right cusp composite, bracketed to the right. -/
abbrev rightCusp : of k R ⟶ of k R :=
  (companion (A := of k R) (B := of k (k ⊗[k] R)) (Algebra.TensorProduct.lid k R).symm) ≫
    tensorHom (multCoev k R) (𝟙 (of k R)) ≫
      companion (A := of k ((R ⊗[k] R) ⊗[k] R)) (B := of k (R ⊗[k] (R ⊗[k] R)))
          (Algebra.TensorProduct.assoc k k k R R R) ≫
        tensorHom (𝟙 (of k R)) (multEv k R) ≫
          companion (A := of k (R ⊗[k] k)) (B := of k R) (Algebra.TensorProduct.rid k k R)

@[reducible]
instance namesMultEv : Names (multEv k R) :=
  Names.all _

@[reducible]
instance namesMultCoev : Names (multCoev k R) :=
  Names.all _

/-- The marked generator of the companion of an isomorphism of algebras. -/
@[reducible]
def namesOne {A B : Alg2.{u} k} (e : A.carrier ≃ₐ[k] B.carrier) : Names (companion e) :=
  Names.marked (1 : A.carrier) fun x => ⟨x, @mul_one A.carrier _ x⟩

attribute [local instance] namesOne

/-- The named elements of the left cusp composite. -/
@[reducible]
instance namesLeftCusp : Names (leftCusp k R) :=
  @namesComp _ _ _ _ _ _ _ (namesOne k _) (@namesComp _ _ _ _ _ _ _
    (namesTensorHom _ _) (@namesComp _ _ _ _ _ _ _ (namesOne k _) (@namesComp _ _ _ _ _ _ _
      (namesTensorHom _ _) (namesOne k _))))

/-- The named elements of the right cusp composite. -/
@[reducible]
instance namesRightCusp : Names (rightCusp k R) :=
  @namesComp _ _ _ _ _ _ _ (namesOne k _) (@namesComp _ _ _ _ _ _ _
    (namesTensorHom _ _) (@namesComp _ _ _ _ _ _ _ (namesOne k _) (@namesComp _ _ _ _ _ _ _
      (namesTensorHom _ _) (namesOne k _))))

open Algebra.TensorProduct in
/-- The product of all entries, on the left cusp composite. -/
def HomOver.leftCusp : HomOver (leftCusp k R) (AlgHom.id k R) (AlgHom.id k R) :=
  (HomOver.companion (A := of k R) (B := of k (R ⊗[k] k)) _ (AlgHom.id k R)
      (productMap (AlgHom.id k R) (Algebra.ofId k R)) (by ext; simp)).comp <|
    ((HomOver.id (A := of k R) (AlgHom.id k R)).tensor (HomOver.multCoev k R)).comp <|
      (HomOver.companion (A := of k (R ⊗[k] (R ⊗[k] R))) (B := of k ((R ⊗[k] R) ⊗[k] R)) _ _
          (productMap (productMap (AlgHom.id k R) (AlgHom.id k R)) (AlgHom.id k R))
          (by ext <;> simp [Algebra.TensorProduct.one_def])).comp <|
        ((HomOver.multEv k R).tensor (HomOver.id (A := of k R) (AlgHom.id k R))).comp <|
          HomOver.companion (A := of k (k ⊗[k] R)) (B := of k R) _ _ (AlgHom.id k R)
            (by ext; simp)

open Algebra.TensorProduct in
/-- The product of all entries, on the right cusp composite. -/
def HomOver.rightCusp : HomOver (rightCusp k R) (AlgHom.id k R) (AlgHom.id k R) :=
  (HomOver.companion (A := of k R) (B := of k (k ⊗[k] R)) _ (AlgHom.id k R)
      (productMap (Algebra.ofId k R) (AlgHom.id k R)) (by ext; simp)).comp <|
    ((HomOver.multCoev k R).tensor (HomOver.id (A := of k R) (AlgHom.id k R))).comp <|
      (HomOver.companion (A := of k ((R ⊗[k] R) ⊗[k] R)) (B := of k (R ⊗[k] (R ⊗[k] R))) _ _
          (productMap (AlgHom.id k R) (productMap (AlgHom.id k R) (AlgHom.id k R)))
          (by ext <;> simp [Algebra.TensorProduct.one_def])).comp <|
        ((HomOver.id (A := of k R) (AlgHom.id k R)).tensor (HomOver.multEv k R)).comp <|
          HomOver.companion (A := of k (R ⊗[k] k)) (B := of k R) _ _ (AlgHom.id k R)
            (by ext; simp)

/-- The element of the left cusp composite with entries `1`, `1 ⊗ w`, `1`, `u ⊗ 1` and `1`. -/
def leftCuspElt (w u : R) : (leftCusp k R).carrier :=
  tmul _ _ (1 : R) (tmul _ _ ((1 : R) ⊗ₜ[k] w) (tmul _ _ (1 : R ⊗[k] (R ⊗[k] R))
    (tmul _ _ (u ⊗ₜ[k] (1 : R)) (1 : k ⊗[k] R))))

/-- The element of the right cusp composite with entries `1`, `w ⊗ 1`, `1`, `1 ⊗ u` and `1`. -/
def rightCuspElt (w u : R) : (rightCusp k R).carrier :=
  tmul _ _ (1 : R) (tmul _ _ (w ⊗ₜ[k] (1 : R)) (tmul _ _ (1 : (R ⊗[k] R) ⊗[k] R)
    (tmul _ _ ((1 : R) ⊗ₜ[k] u) (1 : R ⊗[k] k))))

theorem leftCuspElt_eq (w u : R) :
    (leftCusp k R).str.lsmul (w * u) (leftCuspElt k R 1 1) = leftCuspElt k R w u := by
  -- the five factors, with the equalities that pass an element along
  let c₁ := companion (A := of k R) (B := of k (R ⊗[k] k))
    (Algebra.TensorProduct.rid k k R).symm
  let c₂ := tensorHom (𝟙 (of k R)) (multCoev k R)
  let c₃ := companion (A := of k (R ⊗[k] (R ⊗[k] R))) (B := of k ((R ⊗[k] R) ⊗[k] R))
    (Algebra.TensorProduct.assoc k k k R R R).symm
  let c₄ := tensorHom (multEv k R) (𝟙 (of k R))
  let c₅ := companion (A := of k (k ⊗[k] R)) (B := of k R) (Algebra.TensorProduct.lid k R)
  have h₁ (z : R) : c₁.str.lsmul z (1 : R) = c₁.str.rsmul (op (z ⊗ₜ[k] (1 : k))) (1 : R) := by
    show z * 1 = 1 * Algebra.TensorProduct.rid k k R (z ⊗ₜ[k] (1 : k))
    simp
  have h₂ (z : R) : c₂.str.lsmul (z ⊗ₜ[k] (1 : k)) ((1 : R) ⊗ₜ[k] (1 : R)) =
      c₂.str.rsmul (op (z ⊗ₜ[k] ((1 : R) ⊗ₜ[k] (1 : R)))) ((1 : R) ⊗ₜ[k] (1 : R)) := by
    show (z * 1) ⊗ₜ[k] (algebraMap k R 1 * 1) =
      (1 * z) ⊗ₜ[k] (1 * Algebra.TensorProduct.lmul' k ((1 : R) ⊗ₜ[k] (1 : R)))
    simp
  have h₂' (x : R) : (1 : R) ⊗ₜ[k] x =
      c₂.str.rsmul (op ((1 : R) ⊗ₜ[k] (x ⊗ₜ[k] (1 : R)))) ((1 : R) ⊗ₜ[k] (1 : R)) := by
    show _ = ((1 : R) * 1) ⊗ₜ[k] (1 * Algebra.TensorProduct.lmul' k (x ⊗ₜ[k] (1 : R)))
    simp
  have h₃ (x y z : R) : c₃.str.lsmul (x ⊗ₜ[k] (y ⊗ₜ[k] z)) (1 : R ⊗[k] (R ⊗[k] R)) =
      c₃.str.rsmul (op ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) (1 : R ⊗[k] (R ⊗[k] R)) := by
    show x ⊗ₜ[k] (y ⊗ₜ[k] z) * 1 =
      1 * Algebra.TensorProduct.assoc k k k R R R ((x ⊗ₜ[k] y) ⊗ₜ[k] z)
    simp
  have h₄ (x y v : R) : c₄.str.lsmul ((x ⊗ₜ[k] y) ⊗ₜ[k] (1 : R)) (v ⊗ₜ[k] (1 : R)) =
      (x * y * v) ⊗ₜ[k] (1 : R) := by
    show (Algebra.TensorProduct.lmul' k (x ⊗ₜ[k] y) * v) ⊗ₜ[k] ((1 : R) * 1) = _
    simp
  -- move `w` to the evaluation
  have hw : leftCuspElt k R w u = leftCuspElt k R 1 (w * u) :=
    congrArg (tmul c₁.str (c₂ ≫ c₃ ≫ c₄ ≫ c₅).str (1 : R))
      (tmul_pass (M := c₂) (N := c₃ ≫ c₄ ≫ c₅) _ (h₂' w)
        (tmul_pass (M := c₃) (N := c₄ ≫ c₅) _ (h₃ 1 w 1)
          (congrArg (fun t => tmul c₄.str c₅.str t (1 : k ⊗[k] R))
            ((h₄ 1 w u).trans (by rw [one_mul])))))
  -- move an element from the front to the evaluation
  have hz (z : R) : (leftCusp k R).str.lsmul z (leftCuspElt k R 1 1) = leftCuspElt k R 1 z :=
    tmul_pass (M := c₁) (N := c₂ ≫ c₃ ≫ c₄ ≫ c₅) _ (h₁ z)
      (tmul_pass (M := c₂) (N := c₃ ≫ c₄ ≫ c₅) _ (h₂ z)
        (tmul_pass (M := c₃) (N := c₄ ≫ c₅) _ (h₃ z 1 1)
          (congrArg (fun t => tmul c₄.str c₅.str t (1 : k ⊗[k] R))
            ((h₄ z 1 1).trans (by rw [mul_one, mul_one])))))
  rw [hw, hz]

theorem rightCuspElt_eq (w u : R) :
    (rightCusp k R).str.lsmul (w * u) (rightCuspElt k R 1 1) = rightCuspElt k R w u := by
  -- the five factors, with the equalities that pass an element along
  let c₁ := companion (A := of k R) (B := of k (k ⊗[k] R))
    (Algebra.TensorProduct.lid k R).symm
  let c₂ := tensorHom (multCoev k R) (𝟙 (of k R))
  let c₃ := companion (A := of k ((R ⊗[k] R) ⊗[k] R)) (B := of k (R ⊗[k] (R ⊗[k] R)))
    (Algebra.TensorProduct.assoc k k k R R R)
  let c₄ := tensorHom (𝟙 (of k R)) (multEv k R)
  let c₅ := companion (A := of k (R ⊗[k] k)) (B := of k R) (Algebra.TensorProduct.rid k k R)
  have h₁ (z : R) : c₁.str.lsmul z (1 : R) = c₁.str.rsmul (op ((1 : k) ⊗ₜ[k] z)) (1 : R) := by
    show z * 1 = 1 * Algebra.TensorProduct.lid k R ((1 : k) ⊗ₜ[k] z)
    simp
  have h₂ (z : R) : c₂.str.lsmul ((1 : k) ⊗ₜ[k] z) ((1 : R) ⊗ₜ[k] (1 : R)) =
      c₂.str.rsmul (op (((1 : R) ⊗ₜ[k] (1 : R)) ⊗ₜ[k] z)) ((1 : R) ⊗ₜ[k] (1 : R)) := by
    show (algebraMap k R 1 * 1) ⊗ₜ[k] (z * 1) =
      (1 * Algebra.TensorProduct.lmul' k ((1 : R) ⊗ₜ[k] (1 : R))) ⊗ₜ[k] (1 * z)
    simp
  have h₂' (x : R) : x ⊗ₜ[k] (1 : R) =
      c₂.str.rsmul (op (((1 : R) ⊗ₜ[k] x) ⊗ₜ[k] (1 : R))) ((1 : R) ⊗ₜ[k] (1 : R)) := by
    show _ = ((1 : R) * Algebra.TensorProduct.lmul' k ((1 : R) ⊗ₜ[k] x)) ⊗ₜ[k] ((1 : R) * 1)
    simp
  have h₃ (x y z : R) : c₃.str.lsmul ((x ⊗ₜ[k] y) ⊗ₜ[k] z) (1 : (R ⊗[k] R) ⊗[k] R) =
      c₃.str.rsmul (op (x ⊗ₜ[k] (y ⊗ₜ[k] z))) (1 : (R ⊗[k] R) ⊗[k] R) := by
    show (x ⊗ₜ[k] y) ⊗ₜ[k] z * 1 =
      1 * (Algebra.TensorProduct.assoc k k k R R R).symm (x ⊗ₜ[k] (y ⊗ₜ[k] z))
    simp
  have h₄ (x y v : R) : c₄.str.lsmul ((1 : R) ⊗ₜ[k] (x ⊗ₜ[k] y)) ((1 : R) ⊗ₜ[k] v) =
      (1 : R) ⊗ₜ[k] (x * y * v) := by
    show ((1 : R) * 1) ⊗ₜ[k] (Algebra.TensorProduct.lmul' k (x ⊗ₜ[k] y) * v) = _
    simp
  -- move `w` to the evaluation
  have hw : rightCuspElt k R w u = rightCuspElt k R 1 (w * u) :=
    congrArg (tmul c₁.str (c₂ ≫ c₃ ≫ c₄ ≫ c₅).str (1 : R))
      (tmul_pass (M := c₂) (N := c₃ ≫ c₄ ≫ c₅) _ (h₂' w)
        (tmul_pass (M := c₃) (N := c₄ ≫ c₅) _ (h₃ 1 w 1)
          (congrArg (fun t => tmul c₄.str c₅.str t (1 : R ⊗[k] k))
            ((h₄ w 1 u).trans (by rw [mul_one])))))
  -- move an element from the front to the evaluation
  have hz (z : R) : (rightCusp k R).str.lsmul z (rightCuspElt k R 1 1) =
      rightCuspElt k R 1 z :=
    tmul_pass (M := c₁) (N := c₂ ≫ c₃ ≫ c₄ ≫ c₅) _ (h₁ z)
      (tmul_pass (M := c₂) (N := c₃ ≫ c₄ ≫ c₅) _ (h₂ z)
        (tmul_pass (M := c₃) (N := c₄ ≫ c₅) _ (h₃ 1 1 z)
          (congrArg (fun t => tmul c₄.str c₅.str t (1 : R ⊗[k] k))
            ((h₄ 1 z 1).trans (by rw [one_mul, mul_one])))))
  rw [hw, hz]

open Algebra.TensorProduct in
theorem map_leftCuspElt (w u : R) :
    (HomOver.leftCusp k R).map (leftCuspElt k R w u) = w * u := by
  show AlgHom.id k R (1 : R) * ((AlgHom.id k R (1 : R) * w) *
    (productMap (AlgHom.id k R) (productMap (AlgHom.id k R) (AlgHom.id k R))
        (1 : R ⊗[k] (R ⊗[k] R)) *
      ((u * AlgHom.id k R (1 : R)) *
        productMap (Algebra.ofId k R) (AlgHom.id k R) (1 : k ⊗[k] R)))) = w * u
  simp only [map_one, one_mul, mul_one]

open Algebra.TensorProduct in
theorem map_rightCuspElt (w u : R) :
    (HomOver.rightCusp k R).map (rightCuspElt k R w u) = w * u := by
  show AlgHom.id k R (1 : R) * ((w * AlgHom.id k R (1 : R)) *
    (productMap (productMap (AlgHom.id k R) (AlgHom.id k R)) (AlgHom.id k R)
        (1 : (R ⊗[k] R) ⊗[k] R) *
      ((AlgHom.id k R (1 : R) * u) *
        productMap (AlgHom.id k R) (Algebra.ofId k R) (1 : R ⊗[k] k)))) = w * u
  simp only [map_one, one_mul, mul_one]

/-- The left cusp composite is isomorphic to the identity of `R`. -/
def leftCuspIso : leftCusp k R ≅ 𝟙 (of k R) :=
  isoIdOfHomOver (HomOver.leftCusp k R) (leftCuspElt k R 1 1)
    ((map_leftCuspElt k R 1 1).trans (mul_one 1)) (by
      rintro ⟨⟨⟩, ⟨⟨⟩, w⟩, ⟨⟩, ⟨u, ⟨⟩⟩, ⟨⟩⟩
      exact (congrArg (fun t => (leftCusp k R).str.lsmul t (leftCuspElt k R 1 1))
        (map_leftCuspElt k R w u)).trans (leftCuspElt_eq k R w u))

/-- The right cusp composite is isomorphic to the identity of `R`. -/
def rightCuspIso : rightCusp k R ≅ 𝟙 (of k R) :=
  isoIdOfHomOver (HomOver.rightCusp k R) (rightCuspElt k R 1 1)
    ((map_rightCuspElt k R 1 1).trans (mul_one 1)) (by
      rintro ⟨⟨⟩, ⟨w, ⟨⟩⟩, ⟨⟩, ⟨⟨⟩, u⟩, ⟨⟩⟩
      exact (congrArg (fun t => (rightCusp k R).str.lsmul t (rightCuspElt k R 1 1))
        (map_rightCuspElt k R w u)).trans (rightCuspElt_eq k R w u))

/-- A commutative algebra is dual to itself, by its multiplication. -/
def multPair : (monoidalBicategory k).DualPair where
  left := of k R
  right := of k R
  ev := multEv k R
  coev := multCoev k R
  cuspLeft := leftCuspIso k R
  cuspRight := rightCuspIso k R

end CommAlgebra

/-! ### The split algebra `Fin n → k` -/

section Split

variable (k) (n : ℕ)

/-- The coordinate idempotent of the split algebra. -/
abbrev coord (i : Fin n) : Fin n → k :=
  Pi.single i 1

/-- The algebra `Fin n → k` as an object of the Morita bicategory. -/
abbrev split : Alg2.{u} k :=
  of k (Fin n → k)

variable {k n}

theorem coord_mul (i : Fin n) (x : Fin n → k) : x * coord k n i = x i • coord k n i := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

end Split

/-! ### The split algebra is not invertible -/

/-- Whiskering by a 1-cell with an inverse up to isomorphism loses no 2-cell. -/
theorem whiskerLeft_cancel {B : Type*} [Bicategory B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a}
    (ε : g ≫ f ≅ 𝟙 b) {h h' : b ⟶ c} {η θ : h ⟶ h'} (e : f ◁ η = f ◁ θ) : η = θ := by
  have h₁ : 𝟙 b ◁ η = 𝟙 b ◁ θ := by
    rw [← cancel_epi (ε.hom ▷ h), ← whisker_exchange, ← whisker_exchange, comp_whiskerLeft,
      comp_whiskerLeft, e]
  simpa [id_whiskerLeft] using h₁

/-- Whiskering on the right by a 1-cell with an inverse up to isomorphism loses no 2-cell. -/
theorem whiskerRight_cancel {B : Type*} [Bicategory B] {a b c : B} {f : b ⟶ c} {g : c ⟶ b}
    (η' : f ≫ g ≅ 𝟙 b) {h h' : a ⟶ b} {η θ : h ⟶ h'} (e : η ▷ f = θ ▷ f) : η = θ := by
  have h₁ : η ▷ 𝟙 b = θ ▷ 𝟙 b := by
    rw [← cancel_epi (h ◁ η'.hom), whisker_exchange, whisker_exchange, whiskerRight_comp,
      whiskerRight_comp, e]
  simpa [whiskerRight_id] using h₁

/-- The endomorphism of the identity of `a` that an endomorphism of the identity of `b` gives,
along a 1-cell `f : a ⟶ b` with an inverse `g`. -/
def conjEnd {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (t : 𝟙 b ⟶ 𝟙 b) : 𝟙 a ⟶ 𝟙 a :=
  η.hom ≫ f ◁ ((λ_ g).inv ≫ t ▷ g ≫ (λ_ g).hom) ≫ η.inv

theorem conjEnd_comp {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (t s : 𝟙 b ⟶ 𝟙 b) :
    conjEnd η (t ≫ s) = conjEnd η t ≫ conjEnd η s := by
  simp [conjEnd, comp_whiskerRight]

theorem conjEnd_injective {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) : Function.Injective (conjEnd η) := fun t s h => by
  simp only [conjEnd, cancel_epi, cancel_mono] at h
  have h₁ := whiskerLeft_cancel ε h
  simp only [cancel_epi, cancel_mono] at h₁
  exact whiskerRight_cancel ε h₁

/-- Multiplication by a central element, as an endomorphism of an identity bimodule. -/
def centralEnd {A : Type u} [CommRing A] [Algebra k A] {C : Type u} [Ring C] [Algebra k C]
    (ι : A →ₐ[k] C) (hι : ∀ a c, ι a * c = c * ι a) (a : A) : 𝟙 (of k C) ⟶ 𝟙 (of k C) :=
  BimoduleCat.Hom.mk' (LinearMap.mulLeft k (ι a))
    ⟨fun (b : C) (x : C) => by
      show ι a * (b * x) = b * (ι a * x)
      rw [← mul_assoc, hι, mul_assoc],
    fun (b : Cᵐᵒᵖ) (x : C) => (mul_assoc _ x _).symm⟩

/-- Over a domain, the only idempotent endomorphisms of the identity of `k` take `1` to `0` or
to `1`. -/
theorem eq_zero_or_eq_one_of_idem [IsDomain k] (t : 𝟙 (of k k) ⟶ 𝟙 (of k k)) (h : t ≫ t = t) :
    (show k from t (1 : k)) = 0 ∨ (show k from t (1 : k)) = 1 := by
  have hl (r : k) : (show k from t r) = r * (show k from t (1 : k)) := by
    have h₁ := BimoduleCat.Hom.map_lsmul t r (1 : k)
    exact (congrArg t (mul_one r).symm).trans h₁
  have h₂ : (show k from t (show k from t (1 : k))) = (show k from t (1 : k)) :=
    congrArg (fun q : 𝟙 (of k k) ⟶ 𝟙 (of k k) => (show k from q (1 : k))) h
  rw [hl] at h₂
  rcases eq_or_ne (show k from t (1 : k)) 0 with h₃ | h₃
  · exact Or.inl h₃
  · exact Or.inr ((mul_eq_left₀ h₃).1 h₂)

/-- An endomorphism of the identity of `k` is determined by its value at `1`. -/
theorem end_id_ext {t s : 𝟙 (of k k) ⟶ 𝟙 (of k k)} (h : t (1 : k) = s (1 : k)) : t = s :=
  hom₂_ext_apply fun (r : k) => by
    have ht := BimoduleCat.Hom.map_lsmul t r (1 : k)
    have hs := BimoduleCat.Hom.map_lsmul s r (1 : k)
    rw [h] at ht
    exact (congrArg t (mul_one r).symm).trans
      (ht.trans (hs.symm.trans (congrArg s (mul_one r))))

/-- The split algebra on two or more factors is not invertible: over a commutative ring without
zero divisors its tensor product with an algebra is never equivalent to `k`. -/
theorem isEmpty_split_tensor_equivalence [IsDomain k] {n : ℕ} (hn : 2 ≤ n) (C : Alg2.{u} k) :
    IsEmpty (tensorObj (split k n) C ≌ of k k) := by
  refine ⟨fun e => ?_⟩
  let ι : (Fin n → k) →ₐ[k] (Fin n → k) ⊗[k] C.carrier := Algebra.TensorProduct.includeLeft
  have hι : ∀ a z, ι a * z = z * ι a := fun a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | tmul x c => simp [ι, mul_comm]
  let t (a : Fin n → k) := conjEnd e.counit.symm (centralEnd ι hι a)
  have hidem (a : Fin n → k) (ha : a * a = a) : t a ≫ t a = t a := by
    rw [← conjEnd_comp]
    congr 1
    refine hom₂_ext_apply fun (x : (Fin n → k) ⊗[k] C.carrier) => ?_
    show ι a * (ι a * x) = ι a * x
    rw [← mul_assoc, ← map_mul, ha]
  have hinj : ∀ a b, t a = t b → ι a = ι b := fun a b h => by
    have h₁ := congrArg (fun q : 𝟙 (tensorObj (split k n) C) ⟶ 𝟙 _ =>
      (show (Fin n → k) ⊗[k] C.carrier from q (1 : (Fin n → k) ⊗[k] C.carrier)))
      (conjEnd_injective e.counit.symm e.unit.symm h)
    exact (mul_one (ι a)).symm.trans (h₁.trans (mul_one (ι b)))
  -- `C` is not the zero ring
  have hC : Nontrivial C.carrier := by
    by_contra hC
    rw [not_nontrivial_iff_subsingleton] at hC
    have h0 (x : (Fin n → k) ⊗[k] C.carrier) : x = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul a c => rw [Subsingleton.elim c 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    have : Subsingleton ((Fin n → k) ⊗[k] C.carrier) :=
      ⟨fun x y => (h0 x).trans (h0 y).symm⟩
    have hu := conjEnd_injective e.unit e.counit
      (a₁ := 𝟙 _) (a₂ := centralEnd (AlgHom.id k k) mul_comm 0)
      (hom₂_ext_apply fun _ => Subsingleton.elim (α := (Fin n → k) ⊗[k] C.carrier) _ _)
    exact one_ne_zero ((congrArg (fun q : 𝟙 (of k k) ⟶ 𝟙 _ => (show k from q (1 : k))) hu).trans
      (zero_mul (1 : k)))
  -- three idempotents with different images in `Fin n → k ⊗ C`
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : j ≠ i := by simp [i, j, Fin.ext_iff]
  let p (l : Fin n) : (Fin n → k) ⊗[k] C.carrier →ₗ[k] C.carrier :=
    (TensorProduct.lid k C.carrier).toLinearMap ∘ₗ (LinearMap.proj l).rTensor C.carrier
  have hp (l : Fin n) (a : Fin n → k) : p l (ι a) = a l • (1 : C.carrier) := by simp [p, ι]
  have h01 : t 0 ≠ t 1 := fun h => by
    have h' := congrArg (p i) (hinj _ _ h)
    rw [hp, hp] at h'
    simp at h'
  have h0δ : t 0 ≠ t (coord k n i) := fun h => by
    have h' := congrArg (p i) (hinj _ _ h)
    rw [hp, hp] at h'
    simp at h'
  have h1δ : t 1 ≠ t (coord k n i) := fun h => by
    have h' := congrArg (p j) (hinj _ _ h)
    rw [hp, hp] at h'
    simp [hij] at h'
  have v (a : Fin n → k) (ha : a * a = a) := eq_zero_or_eq_one_of_idem (t a) (hidem a ha)
  rcases v 0 (zero_mul 0) with a | a <;> rcases v 1 (mul_one 1) with b | b <;>
    rcases v (coord k n i) (by rw [coord_mul]; simp) with c | c <;>
    first
    | exact h01 (end_id_ext (a.trans b.symm))
    | exact h0δ (end_id_ext (a.trans c.symm))
    | exact h1δ (end_id_ext (b.trans c.symm))

/-- The split algebra on at least one factor is not equivalent to the zero algebra. -/
theorem isEmpty_split_equivalence_zero [Nontrivial k] {n : ℕ} (hn : 0 < n) :
    IsEmpty (of k (Fin n → k) ≌ of k PUnit.{u + 1}) := by
  refine ⟨fun e => ?_⟩
  have h : centralEnd (AlgHom.id k (Fin n → k)) mul_comm 0 =
      centralEnd (AlgHom.id k (Fin n → k)) mul_comm 1 :=
    conjEnd_injective e.counit.symm e.unit.symm
      (hom₂_ext_apply fun _ => Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  have h₁ := congrFun (congrArg (fun q : 𝟙 (of k (Fin n → k)) ⟶ 𝟙 _ =>
    (show Fin n → k from q (1 : Fin n → k))) h) ⟨0, hn⟩
  exact zero_ne_one (((zero_mul (1 : k)).symm.trans h₁).trans (one_mul (1 : k)))

end SplitAlgebraDual

end Alg2

end Morita
