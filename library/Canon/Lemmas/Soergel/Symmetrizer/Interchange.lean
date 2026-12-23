import Canon.Lemmas.Soergel.TensorTwist
import Canon.Lemmas.Soergel.ExtendTensor
import Canon.Lemmas.Soergel.Symmetrizer.TorusComplex
import Canon.Lemmas.Soergel.RouquierBraid
import Canon.Lemmas.Braid.BlockCrossing

/-!
# Interchange: crossings of added strands commute with added variables

Let `X` be a complex of graded bimodules over the polynomial ring in `m` variables and
`X[y, y']` the complex over `m + 2` variables obtained by adding two variables
(`BimoduleComplex.extend` twice). The Rouquier complexes of the crossing of the two new strands
commute with `X[y, y']` up to homotopy equivalence:
`F(σ_m^{±1}) ⊗ X[y, y'] ≃ X[y, y'] ⊗ F(σ_m^{±1})`.

The reason is that the explicit model `Bfun lo hi X[y, y']` of `B ⊗ X[y, y']`, for `B` the
bimodule of the crossing, is also a model of `X[y, y'] ⊗ B`: the pair `(e₀, e₁)` stands for
`e₀ ⊗ (1 ⊗ 1) + e₁ ⊗ (y ⊗ 1)`, where a monomial `x y ^ a y' ^ b` of `e₀` or `e₁` is read as
`x ⊗ (⋯ ⊗ y ^ a y' ^ b)`, with `y ^ a y' ^ b` on the right of `B`. This uses that the new
variables act in the same way on both sides of `X[y, y']` and that `X[y, y']` is free over
them; for a general complex on which two variables act centrally the statement is false.

## Main results

* `BimoduleComplex.tensorSoergelEquiv`: `Bfun lo hi X[y, y'] ≅ X[y, y'] ⊗ B`.
* `BimoduleComplex.htpyEquiv_extend_extend_tensor_positiveEH`: the model `Fp lo hi X[y, y']` of
  the tensor product with the complex of the positive crossing on the left is also a model of
  the tensor product on the right.
* `BimoduleComplex.htpyEquiv_positiveEH_tensor_extend_extend`: the interchange.
* `inclSucc_mem_commutingBraids_extend`: a braid that commutes with `Z` commutes, with a straight
  strand added, with `Z[y]`.
* `htpyEquiv_positiveEH_tensor_extendTo`: the interchange for a complex extended to any number
  of variables and any crossing of the added strands.
* `σNat_mem_commutingBraids_extendTo`: for `M` over `l` variables, every Artin generator `σ_j`
  with `l ≤ j` commutes with `M` extended to any number `N ≥ l` of variables. Since the braids
  that commute with a complex form a subgroup (`commutingBraids`), so does every braid in the
  added strands.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {m : ℕ}

section Index

variable (i : Fin (m + 2 - 1))

/-- The lower strand of the last crossing on `m + 2` strands is the last but one. -/
theorem lo_eq_castSucc_last (hm : i.val = m) : lo (m + 2) i = (Fin.last m).castSucc :=
  Fin.ext (by simp [lo, hm])

/-- The upper strand of the last crossing on `m + 2` strands is the last one. -/
theorem hi_eq_last (hm : i.val = m) : hi (m + 2) i = Fin.last (m + 1) :=
  Fin.ext (by simp [hi, hm])

/-- The first `m` of `m + 2` strands are not the lower strand of the last crossing. -/
theorem castSucc_castSucc_ne_lo (hm : i.val = m) (q : Fin m) :
    q.castSucc.castSucc ≠ lo (m + 2) i := by
  intro h
  have := congrArg Fin.val h
  simp [lo, hm] at this
  omega

/-- The first `m` of `m + 2` strands are not the upper strand of the last crossing. -/
theorem castSucc_castSucc_ne_hi (hm : i.val = m) (q : Fin m) :
    q.castSucc.castSucc ≠ hi (m + 2) i := by
  intro h
  have := congrArg Fin.val h
  simp [hi, hm] at this
  omega

end Index

namespace BimoduleComplex

section TwistCongr

variable {n : ℕ} {M M' N N' : BimoduleComplex k n}

/-- An isomorphism of twisted direct sums from isomorphisms of the two summands that are
compatible with the twisting maps. -/
def HtpyData.twistCongr (φ : TwistMap M N) (φ' : TwistMap M' N')
    (eM : M.carrier ≃ₗ[k] M'.carrier) (eN : N.carrier ≃ₗ[k] N'.carrier)
    (hM : IsBimodHom M M' 0 0 eM.toLinearMap) (hN : IsBimodHom N N' 0 0 eN.toLinearMap)
    (hMd : ∀ x, eM (M.d x) = M'.d (eM x)) (hNd : ∀ x, eN (N.d x) = N'.d (eN x))
    (hφ : ∀ x, eN (φ.toFun x) = φ'.toFun (eM x)) :
    HtpyData (twist M N φ) (twist M' N' φ') :=
  HtpyData.ofEquiv' (eM.prodCongr eN)
    { xl := fun i u => Prod.ext (hM.xl i u.1) (hN.xl i u.2)
      xr := fun i u => Prod.ext (hM.xr i u.1) (hN.xr i u.2)
      mem := fun p q u hu => ⟨hM.mem p q u.1 hu.1, hN.mem p q u.2 hu.2⟩ }
    (fun u => Prod.ext (hMd u.1) (by
      show eN (φ.toFun u.1 + N.d u.2) = φ'.toFun (eM u.1) + N'.d (eN u.2)
      rw [map_add, hφ, hNd]))

end TwistCongr

section Monomials

variable (X : BimoduleComplex k m)

/-- The monomial `x y ^ a y' ^ b` of `X[y, y']`, as a linear map in the coefficient `x`. -/
def extendMono (a b : ℕ) : X.carrier →ₗ[k] X.extend.extend.carrier :=
  X.extend.extendSingle b ∘ₗ X.extendSingle a

variable {X}

/-- The monomial `x y ^ a y' ^ b` is the monomial `(x y ^ a) y' ^ b` of `X[y][y']`. -/
theorem extendMono_apply (a b : ℕ) (x : X.carrier) :
    X.extendMono a b x = X.extend.extendSingle b (X.extendSingle a x) := rfl

/-- Two linear maps out of `X[y, y']` that agree on the monomials are equal. -/
theorem extend_extend_hom_ext {V : Type*} [AddCommGroup V] [Module k V]
    {F G : X.extend.extend.carrier →ₗ[k] V}
    (h : ∀ (a b : ℕ) (x : X.carrier), F (X.extendMono a b x) = G (X.extendMono a b x)) :
    F = G := by
  refine extend_hom_ext fun b u => ?_
  have key : F ∘ₗ X.extend.extendSingle b = G ∘ₗ X.extend.extendSingle b :=
    extend_hom_ext fun a x => h a b x
  exact LinearMap.congr_fun key u

/-- Multiplying a monomial of `X[y, y']` by `y'` on the right raises the exponent of `y'`. -/
@[simp]
theorem extend_extend_xr_last_mono (a b : ℕ) (x : X.carrier) :
    X.extend.extend.xr (Fin.last (m + 1)) (X.extendMono a b x) = X.extendMono a (b + 1) x := by
  rw [extendMono_apply, extend_xr_last_single]
  rfl

/-- Multiplying a monomial of `X[y, y']` by `y` on the left raises the exponent of `y`. -/
@[simp]
theorem extend_extend_xl_castSucc_last_mono (a b : ℕ) (x : X.carrier) :
    X.extend.extend.xl (Fin.last m).castSucc (X.extendMono a b x) = X.extendMono (a + 1) b x := by
  rw [extendMono_apply, extend_xl_castSucc_single, extend_xl_last_single]
  rfl

/-- Multiplying a monomial of `X[y, y']` by `y` on the right raises the exponent of `y`. -/
@[simp]
theorem extend_extend_xr_castSucc_last_mono (a b : ℕ) (x : X.carrier) :
    X.extend.extend.xr (Fin.last m).castSucc (X.extendMono a b x) = X.extendMono (a + 1) b x := by
  rw [extendMono_apply, extend_xr_castSucc_single, extend_xr_last_single]
  rfl

/-- The old variables act on a monomial of `X[y, y']` from the left through its coefficient. -/
@[simp]
theorem extend_extend_xl_castSucc_castSucc_mono (q : Fin m) (a b : ℕ) (x : X.carrier) :
    X.extend.extend.xl q.castSucc.castSucc (X.extendMono a b x) = X.extendMono a b (X.xl q x) := by
  rw [extendMono_apply, extend_xl_castSucc_single, extend_xl_castSucc_single]
  rfl

/-- The old variables act on a monomial of `X[y, y']` from the right through its coefficient. -/
@[simp]
theorem extend_extend_xr_castSucc_castSucc_mono (q : Fin m) (a b : ℕ) (x : X.carrier) :
    X.extend.extend.xr q.castSucc.castSucc (X.extendMono a b x) = X.extendMono a b (X.xr q x) := by
  rw [extendMono_apply, extend_xr_castSucc_single, extend_xr_castSucc_single]
  rfl

/-- The differential of `X[y, y']` acts on a monomial through its coefficient. -/
@[simp]
theorem extend_extend_d_mono (a b : ℕ) (x : X.carrier) :
    X.extend.extend.d (X.extendMono a b x) = X.extendMono a b (X.d x) := by
  rw [extendMono_apply, extend_d_single, extend_d_single]
  rfl

/-- The monomial `x y ^ a y' ^ b` with `x` of internal degree `p` has internal degree
`p + 2 a + 2 b`. -/
theorem extendMono_mem {p q : ℤ} (a b : ℕ) {x : X.carrier} (hx : x ∈ X.piece p q) :
    X.extendMono a b x ∈ X.extend.extend.piece (p + 2 * a + 2 * b) q :=
  extendSingle_mem b (extendSingle_mem a hx)

/-- The first of the two new variables of `X[y, y']` acts in the same way on both sides. -/
theorem extend_extend_xl_castSucc_last_eq : X.extend.extend.xl (Fin.last m).castSucc =
    X.extend.extend.xr (Fin.last m).castSucc :=
  extend_extend_hom_ext fun a b x => by
    rw [extend_extend_xl_castSucc_last_mono, extend_extend_xr_castSucc_last_mono]

end Monomials

section TensorShiftRegular

variable {n : ℕ} (M : BimoduleComplex k n) (a b : ℤ)

/-- The operator `(-1)^(b q)` for `b = 1` is the sign operator. -/
theorem signPow_one (x : M.carrier) : signPow M 1 x = M.sign x := by
  unfold signPow
  rw [if_neg (by decide)]

/-- The isomorphism `M ⊗ (Q^a T^b R) ≃ Q^a T^b M` of the underlying modules: `x ⊗ r ↦ ε(x) x r`,
with the sign `ε(x) = (-1)^(b q)` for `x` of homological degree `q`. -/
def tensorShiftRegularEquiv :
    (M.tensor ((regular k n).shift a b)).carrier ≃ₗ[k] (M.shift a b).carrier :=
  (tensorShiftEquiv M (regular k n) a b).trans (shiftEquiv (rightUnitEquiv M).symm a b)

/-- The isomorphism `M ⊗ (Q^a T^b R) ≃ Q^a T^b M` on pure tensors. -/
theorem tensorShiftRegularEquiv_tmul (x : M.carrier) (r : MvPolynomial (Fin n) k) :
    tensorShiftRegularEquiv M a b
        (tmul M ((regular k n).shift a b) x ((unshift (regular k n) a b).symm (ofPoly r))) =
      (unshift M a b).symm (ract M r (signPow M b x)) := rfl

/-- The isomorphism `M ⊗ (Q^a T^b R) ≃ Q^a T^b M` is a bimodule map preserving both degrees. -/
theorem tensorShiftRegularEquiv_isBimodHom :
    IsBimodHom (M.tensor ((regular k n).shift a b)) (M.shift a b) 0 0
      (tensorShiftRegularEquiv M a b).toLinearMap :=
  ((shiftEquiv_isBimodHom a b (rightUnitEquiv M).symm
    (IsBimodHom.symm (rightUnitEquiv M) (rightUnitEquiv_isBimodHom M))).comp
    (tensorShiftEquiv_isBimodHom M (regular k n) a b)).congr_deg (by ring) (by ring)

/-- The isomorphism `M ⊗ (Q^a T^b R) ≃ Q^a T^b M` commutes with the differentials. -/
theorem tensorShiftRegularEquiv_d (t : (M.tensor ((regular k n).shift a b)).carrier) :
    tensorShiftRegularEquiv M a b ((M.tensor ((regular k n).shift a b)).d t) =
      (M.shift a b).d (tensorShiftRegularEquiv M a b t) := by
  have h : ∀ x, (rightUnitEquiv M).symm ((M.tensor (regular k n)).d x) =
      M.d ((rightUnitEquiv M).symm x) := by
    intro x
    apply (rightUnitEquiv M).injective
    rw [LinearEquiv.apply_symm_apply, rightUnitEquiv_d, LinearEquiv.apply_symm_apply]
  change shiftEquiv (rightUnitEquiv M).symm a b (tensorShiftEquiv M (regular k n) a b _) =
    (M.shift a b).d (shiftEquiv (rightUnitEquiv M).symm a b
      (tensorShiftEquiv M (regular k n) a b t))
  rw [tensorShiftEquiv_d, shiftEquiv_d a b _ h]

end TensorShiftRegular

section FmMap

variable {n : ℕ} (i j : Fin n) (Y : BimoduleComplex k n)

end FmMap

section Interchange

variable (X : BimoduleComplex k m) (i : Fin (m + 2 - 1))

/-- The monomial `y ^ a y' ^ b` in the two variables of the `i`-th crossing. -/
def crossingMonomial (a b : ℕ) : MvPolynomial (Fin (m + 2)) k :=
  MvPolynomial.X (lo (m + 2) i) ^ a * MvPolynomial.X (hi (m + 2) i) ^ b

/-- The map `x y ^ a y' ^ b ↦ x ⊗ (1 ⊗ y ^ a y' ^ b)` from `X[y, y']` to `X[y, y'] ⊗ B`. -/
def tensorSoergelUnit : X.extend.extend.carrier →ₗ[k]
    (X.extend.extend.tensor (soergel k (m + 2) i)).carrier :=
  X.extend.extendLift fun b => X.extendLift fun a =>
    (tmulₗ X.extend.extend (soergel k (m + 2) i)).flip
      (ofTensor i (1 ⊗ₜ[invariants k (m + 2) i] crossingMonomial (k := k) i a b)) ∘ₗ
        X.extendMono 0 0

/-- The map `e ↦ e ⊗ (1 ⊗ 1)` on a monomial: `x y ^ a y' ^ b ↦ x ⊗ (1 ⊗ y ^ a y' ^ b)`. -/
theorem tensorSoergelUnit_mono (a b : ℕ) (x : X.carrier) :
    tensorSoergelUnit X i (X.extendMono a b x) =
      tmul X.extend.extend (soergel k (m + 2) i) (X.extendMono 0 0 x)
        (ofTensor i (1 ⊗ₜ[invariants k (m + 2) i] crossingMonomial (k := k) i a b)) := by
  rw [tensorSoergelUnit, extendMono_apply, extendLift_single, extendLift_single]
  rfl


/-- The monomial with both exponents zero is `1`. -/
theorem crossingMonomial_zero : crossingMonomial (k := k) i 0 0 = 1 := by
  simp [crossingMonomial]

/-- Raising the exponent of `y` multiplies the monomial by `y`. -/
theorem crossingMonomial_succ_left (a b : ℕ) :
    crossingMonomial (k := k) i (a + 1) b =
      MvPolynomial.X (lo (m + 2) i) * crossingMonomial i a b := by
  simp only [crossingMonomial, pow_succ]
  ring

/-- Raising the exponent of `y'` multiplies the monomial by `y'`. -/
theorem crossingMonomial_succ_right (a b : ℕ) :
    crossingMonomial (k := k) i a (b + 1) =
      MvPolynomial.X (hi (m + 2) i) * crossingMonomial i a b := by
  simp only [crossingMonomial, pow_succ]
  ring

variable {i}

/-- The lower variable of the last crossing acts on `X[y, y']` in the same way on both sides. -/
theorem extend_extend_xl_lo (hm : i.val = m) :
    X.extend.extend.xl (lo (m + 2) i) = X.extend.extend.xr (lo (m + 2) i) := by
  rw [lo_eq_castSucc_last i hm]
  exact extend_extend_xl_castSucc_last_eq

/-- The upper variable of the last crossing acts on `X[y, y']` in the same way on both sides. -/
theorem extend_extend_xl_hi (hm : i.val = m) :
    X.extend.extend.xl (hi (m + 2) i) = X.extend.extend.xr (hi (m + 2) i) := by
  rw [hi_eq_last i hm]
  exact extend_xl_last_eq_xr_last _

/-- In `X[y, y'] ⊗ B` the lower variable of the crossing, acting on the left, can be moved to the
left of `B`. -/
theorem tensor_xl_lo_tmul (hm : i.val = m) (e : X.extend.extend.carrier)
    (t : (soergel k (m + 2) i).carrier) :
    (X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i)
        (tmul X.extend.extend (soergel k (m + 2) i) e t) =
      tmul X.extend.extend (soergel k (m + 2) i) e ((soergel k (m + 2) i).xl (lo (m + 2) i) t) := by
  rw [tensor_xl_tmul, extend_extend_xl_lo X hm, xr_tmul]

/-- In `X[y, y'] ⊗ B` the upper variable of the crossing, acting on the left, can be moved to the
left of `B`. -/
theorem tensor_xl_hi_tmul (hm : i.val = m) (e : X.extend.extend.carrier)
    (t : (soergel k (m + 2) i).carrier) :
    (X.extend.extend.tensor (soergel k (m + 2) i)).xl (hi (m + 2) i)
        (tmul X.extend.extend (soergel k (m + 2) i) e t) =
      tmul X.extend.extend (soergel k (m + 2) i) e ((soergel k (m + 2) i).xl (hi (m + 2) i) t) := by
  rw [tensor_xl_tmul, extend_extend_xl_hi X hm, xr_tmul]

/-- The map `e ↦ e ⊗ (1 ⊗ 1)`, with the monomials in `y`, `y'` moved to the right of `B`,
commutes with the right actions of the variables. -/
theorem tensorSoergelUnit_xr (hm : i.val = m) (p : Fin (m + 2)) (e : X.extend.extend.carrier) :
    tensorSoergelUnit X i (X.extend.extend.xr p e) =
      (X.extend.extend.tensor (soergel k (m + 2) i)).xr p (tensorSoergelUnit X i e) := by
  have key : tensorSoergelUnit X i ∘ₗ X.extend.extend.xr p =
      (X.extend.extend.tensor (soergel k (m + 2) i)).xr p ∘ₗ tensorSoergelUnit X i := by
    refine extend_extend_hom_ext fun a b x => ?_
    simp only [LinearMap.comp_apply, tensorSoergelUnit_mono, tensor_xr_tmul, soergel_xr_ofTensor,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    induction p using Fin.lastCases with
    | last =>
      rw [extend_extend_xr_last_mono, tensorSoergelUnit_mono, ← hi_eq_last i hm,
        crossingMonomial_succ_right]
    | cast p =>
      induction p using Fin.lastCases with
      | last =>
        rw [extend_extend_xr_castSucc_last_mono, tensorSoergelUnit_mono,
          ← lo_eq_castSucc_last i hm, crossingMonomial_succ_left]
      | cast q =>
        rw [extend_extend_xr_castSucc_castSucc_mono, tensorSoergelUnit_mono,
          ← extend_extend_xr_castSucc_castSucc_mono, xr_tmul, soergel_xl_ofTensor,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          tmul_invariant_mul k (m + 2) i _ (X_mem_invariants k (m + 2) i _
            (castSucc_castSucc_ne_lo i hm q) (castSucc_castSucc_ne_hi i hm q)), mul_one]
  exact LinearMap.congr_fun key e

/-- The map `e ↦ e ⊗ (1 ⊗ 1)` commutes with the left actions of the old variables. -/
theorem tensorSoergelUnit_xl_castSucc_castSucc (q : Fin m) (e : X.extend.extend.carrier) :
    tensorSoergelUnit X i (X.extend.extend.xl q.castSucc.castSucc e) =
      (X.extend.extend.tensor (soergel k (m + 2) i)).xl q.castSucc.castSucc
        (tensorSoergelUnit X i e) := by
  have key : tensorSoergelUnit X i ∘ₗ X.extend.extend.xl q.castSucc.castSucc =
      (X.extend.extend.tensor (soergel k (m + 2) i)).xl q.castSucc.castSucc ∘ₗ
        tensorSoergelUnit X i := by
    refine extend_extend_hom_ext fun a b x => ?_
    simp only [LinearMap.comp_apply, tensorSoergelUnit_mono, tensor_xl_tmul,
      extend_extend_xl_castSucc_castSucc_mono]
  exact LinearMap.congr_fun key e

/-- The map `e ↦ e ⊗ (1 ⊗ 1)` commutes with the left action of the invariant `y + y'`. -/
theorem tensorSoergelUnit_xl_add (hm : i.val = m) (e : X.extend.extend.carrier) :
    (X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i) (tensorSoergelUnit X i e) +
        (X.extend.extend.tensor (soergel k (m + 2) i)).xl (hi (m + 2) i)
          (tensorSoergelUnit X i e) =
      tensorSoergelUnit X i (X.extend.extend.xl (lo (m + 2) i) e +
        X.extend.extend.xl (hi (m + 2) i) e) := by
  have key : (X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i) ∘ₗ
        tensorSoergelUnit X i +
      (X.extend.extend.tensor (soergel k (m + 2) i)).xl (hi (m + 2) i) ∘ₗ
        tensorSoergelUnit X i =
      tensorSoergelUnit X i ∘ₗ (X.extend.extend.xl (lo (m + 2) i) +
        X.extend.extend.xl (hi (m + 2) i)) := by
    refine extend_extend_hom_ext fun a b x => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    rw [extend_extend_xl_lo X hm, extend_extend_xl_hi X hm, tensorSoergelUnit_xr X hm,
      tensorSoergelUnit_xr X hm, tensorSoergelUnit_mono, tensor_xl_lo_tmul X hm,
      tensor_xl_hi_tmul X hm, tensor_xr_tmul, tensor_xr_tmul, ← tmul_add, ← tmul_add]
    congr 1
    simp only [soergel_xl_ofTensor, soergel_xr_ofTensor, ← map_add, ← add_mul]
    rw [← TensorProduct.add_tmul, ← TensorProduct.tmul_add,
      tmul_one_eq_one_tmul k (m + 2) i _ (X_add_X_mem_invariants k (m + 2) i)]
  exact LinearMap.congr_fun key e

/-- The map `e ↦ e ⊗ (1 ⊗ 1)` commutes with the left action of the invariant `y y'`. -/
theorem tensorSoergelUnit_xl_mul (hm : i.val = m) (e : X.extend.extend.carrier) :
    (X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i)
        ((X.extend.extend.tensor (soergel k (m + 2) i)).xl (hi (m + 2) i)
          (tensorSoergelUnit X i e)) =
      tensorSoergelUnit X i (X.extend.extend.xl (lo (m + 2) i)
        (X.extend.extend.xl (hi (m + 2) i) e)) := by
  have key : (X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i) ∘ₗ
        (X.extend.extend.tensor (soergel k (m + 2) i)).xl (hi (m + 2) i) ∘ₗ
          tensorSoergelUnit X i =
      tensorSoergelUnit X i ∘ₗ X.extend.extend.xl (lo (m + 2) i) ∘ₗ
        X.extend.extend.xl (hi (m + 2) i) := by
    refine extend_extend_hom_ext fun a b x => ?_
    simp only [LinearMap.comp_apply]
    rw [extend_extend_xl_lo X hm, extend_extend_xl_hi X hm, tensorSoergelUnit_xr X hm,
      tensorSoergelUnit_xr X hm, tensorSoergelUnit_mono, tensor_xl_hi_tmul X hm,
      tensor_xl_lo_tmul X hm, tensor_xr_tmul, tensor_xr_tmul]
    congr 1
    simp only [soergel_xl_ofTensor, soergel_xr_ofTensor, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [tmul_invariant_mul k (m + 2) i _ (X_mul_X_mem_invariants k (m + 2) i), mul_one]
  exact LinearMap.congr_fun key e

variable (i) in
/-- The monomial `y ^ a y' ^ b` has degree `2 a + 2 b`. -/
theorem crossingMonomial_mem (a b : ℕ) :
    crossingMonomial (k := k) i a b ∈ polyPiece k (m + 2) (2 * a + 2 * b) := by
  induction b with
  | zero =>
    induction a with
    | zero => simpa [crossingMonomial_zero] using one_mem_polyPiece k (m + 2)
    | succ a ih =>
      rw [crossingMonomial_succ_left, show (2 : ℤ) * ((a + 1 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) =
        2 * (a : ℤ) + 2 * ((0 : ℕ) : ℤ) + 2 by push_cast; ring]
      exact X_mul_mem_polyPiece k (m + 2) (lo (m + 2) i) _ _ ih
  | succ b ih =>
    rw [crossingMonomial_succ_right, show (2 : ℤ) * (a : ℤ) + 2 * ((b + 1 : ℕ) : ℤ) =
      2 * (a : ℤ) + 2 * (b : ℤ) + 2 by push_cast; ring]
    exact X_mul_mem_polyPiece k (m + 2) (hi (m + 2) i) _ _ ih

/-- The element `1 ⊗ g` of `B_i`, for `g` of degree `d`, has bidegree `(d - 1, 0)`. -/
theorem ofTensor_one_tmul_mem_piece {n : ℕ} (j : Fin (n - 1)) {d : ℤ}
    {g : MvPolynomial (Fin n) k} (hg : g ∈ polyPiece k n d) :
    ofTensor j (1 ⊗ₜ[invariants k n j] g) ∈ (soergel k n j).piece (d - 1) 0 := by
  change _ ∈ (if (0 : ℤ) = 0 then soergelPiece k n j (d - 1 + 1) else ⊥)
  rw [if_pos rfl]
  refine Submodule.subset_span ⟨0, 1, g, one_mem_polyPiece k n, ?_, rfl⟩
  rwa [show d - 1 + 1 - 0 = d by ring]

/-- The map `e ↦ e ⊗ (1 ⊗ 1)` lowers the internal degree by one, the degree of `1 ⊗ 1`. -/
theorem tensorSoergelUnit_mem {p q : ℤ} {e : X.extend.extend.carrier}
    (he : e ∈ X.extend.extend.piece p q) :
    tensorSoergelUnit X i e ∈ (X.extend.extend.tensor (soergel k (m + 2) i)).piece (p - 1) q := by
  refine extend_piece_induction (M := X.extend)
    (motive := fun e => tensorSoergelUnit X i e ∈
      (X.extend.extend.tensor (soergel k (m + 2) i)).piece (p - 1) q) (fun b f hf => ?_)
    (by simp) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) e he
  refine extend_piece_induction (M := X)
    (motive := fun f => tensorSoergelUnit X i (X.extend.extendSingle b f) ∈
      (X.extend.extend.tensor (soergel k (m + 2) i)).piece (p - 1) q) (fun a x hx => ?_)
    (by simp) (fun x y hx hy => by rw [map_add, map_add]; exact add_mem hx hy) f hf
  rw [← extendMono_apply, tensorSoergelUnit_mono]
  have h := tmul_mem_piece X.extend.extend (soergel k (m + 2) i) (extendMono_mem 0 0 hx)
    (ofTensor_one_tmul_mem_piece i (crossingMonomial_mem i a b))
  rw [show p - 1 = p - 2 * (b : ℤ) - 2 * (a : ℤ) + 2 * ((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) +
      (2 * (a : ℤ) + 2 * (b : ℤ) - 1) by push_cast; ring, show q = q + 0 by ring]
  exact h

/-- The map `e ↦ e ⊗ (1 ⊗ 1)` commutes with the differentials. -/
theorem tensorSoergelUnit_d (e : X.extend.extend.carrier) :
    tensorSoergelUnit X i (X.extend.extend.d e) =
      (X.extend.extend.tensor (soergel k (m + 2) i)).d (tensorSoergelUnit X i e) := by
  have key : tensorSoergelUnit X i ∘ₗ X.extend.extend.d =
      (X.extend.extend.tensor (soergel k (m + 2) i)).d ∘ₗ tensorSoergelUnit X i := by
    refine extend_extend_hom_ext fun a b x => ?_
    simp only [LinearMap.comp_apply, extend_extend_d_mono, tensorSoergelUnit_mono, tensor_d_tmul,
      soergel_d_apply, tmul_zero, add_zero]
  exact LinearMap.congr_fun key e

variable (i) in
/-- The map `(e₀, e₁) ↦ e₀ ⊗ (1 ⊗ 1) + e₁ ⊗ (y ⊗ 1)` from the model `Bfun lo hi X[y, y']` to
`X[y, y'] ⊗ B`, where the monomials in `y`, `y'` of `e₀`, `e₁` are moved to the right of `B`. -/
def tensorSoergelHom :
    (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier →ₗ[k]
      (X.extend.extend.tensor (soergel k (m + 2) i)).carrier :=
  tensorSoergelUnit X i ∘ₗ Bfun.fst +
    (X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i) ∘ₗ
      tensorSoergelUnit X i ∘ₗ Bfun.snd

/-- The map from the model to `X[y, y'] ⊗ B` in terms of the map `e ↦ e ⊗ (1 ⊗ 1)`. -/
theorem tensorSoergelHom_apply (u : (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier) :
    tensorSoergelHom X i u = tensorSoergelUnit X i (Bfun.fst u) +
      (X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i)
        (tensorSoergelUnit X i (Bfun.snd u)) := rfl

/-- The map from the model `Bfun lo hi X[y, y']` to `X[y, y'] ⊗ B` is a bimodule map preserving
both degrees. -/
theorem tensorSoergelHom_isBimodHom (hm : i.val = m) :
    IsBimodHom (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend)
      (X.extend.extend.tensor (soergel k (m + 2) i)) 0 0 (tensorSoergelHom X i) where
  xl p u := by
    have h1 := tensorSoergelUnit_xl_add X hm (Bfun.fst u)
    have h2 := tensorSoergelUnit_xl_add X hm (Bfun.snd u)
    have h3 := tensorSoergelUnit_xl_mul X hm (Bfun.snd u)
    rw [map_add] at h1 h2
    have h4 := congrArg ((X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i)) h2
    rw [map_add, map_add] at h4
    rw [tensorSoergelHom_apply, tensorSoergelHom_apply, Bfun.fst_xl, Bfun.snd_xl]
    induction p using Fin.lastCases with
    | last =>
      rw [← hi_eq_last i hm, eps_right (lo_ne_hi (m + 2) i)]
      simp only [neg_smul, one_smul, map_add, map_neg, map_sub, neg_sub]
      rw [(X.extend.extend.tensor (soergel k (m + 2) i)).xl_comm_apply (hi (m + 2) i)
        (lo (m + 2) i)]
      linear_combination (norm := module) -h1 - h3
    | cast p =>
      induction p using Fin.lastCases with
      | last =>
        rw [← lo_eq_castSucc_last i hm, eps_left (lo_ne_hi (m + 2) i)]
        simp only [one_smul, map_add, map_neg, map_sub]
        linear_combination (norm := module) -h4 + h3
      | cast q =>
        rw [eps_of_ne (castSucc_castSucc_ne_lo i hm q) (castSucc_castSucc_ne_hi i hm q)]
        simp only [zero_smul, add_zero, map_add]
        rw [tensorSoergelUnit_xl_castSucc_castSucc, tensorSoergelUnit_xl_castSucc_castSucc,
          (X.extend.extend.tensor (soergel k (m + 2) i)).xl_comm_apply q.castSucc.castSucc
            (lo (m + 2) i)]
  xr p u := by
    rw [tensorSoergelHom_apply, tensorSoergelHom_apply, Bfun.fst_xr, Bfun.snd_xr,
      tensorSoergelUnit_xr X hm, tensorSoergelUnit_xr X hm, map_add,
      (X.extend.extend.tensor (soergel k (m + 2) i)).xl_xr_comm_apply]
  mem p q u hu := by
    rw [add_zero, add_zero, tensorSoergelHom_apply]
    obtain ⟨h1, h2⟩ := (Bfun.mem_piece_iff p q u).1 hu
    have e1 := tensorSoergelUnit_mem X (i := i) h1
    have e2 := (X.extend.extend.tensor (soergel k (m + 2) i)).xl_mem (lo (m + 2) i) _ _ _
      (tensorSoergelUnit_mem X (i := i) h2)
    rw [show p + 1 - 1 = p by ring] at e1
    rw [show p - 1 - 1 + 2 = p by ring] at e2
    exact add_mem e1 e2

/-- The map from the model `Bfun lo hi X[y, y']` to `X[y, y'] ⊗ B` commutes with the
differentials. -/
theorem tensorSoergelHom_d (u : (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier) :
    tensorSoergelHom X i ((Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).d u) =
      (X.extend.extend.tensor (soergel k (m + 2) i)).d (tensorSoergelHom X i u) := by
  rw [tensorSoergelHom_apply, tensorSoergelHom_apply, Bfun.fst_d, Bfun.snd_d, tensorSoergelUnit_d,
    tensorSoergelUnit_d, map_add, (X.extend.extend.tensor (soergel k (m + 2) i)).d_xl_apply]

/-- The right action of a polynomial on a constant of `X[y, y']`, as a bilinear map:
`(g, x) ↦ x g`. -/
def extendConstAct :
    MvPolynomial (Fin (m + 2)) k →ₗ[k] X.carrier →ₗ[k] X.extend.extend.carrier :=
  (ract X.extend.extend).toLinearMap.compl₂ (X.extendMono 0 0)

/-- The bilinear map `(g, x) ↦ x g` is the right action of `g` on the constant `x`. -/
theorem extendConstAct_apply (g : MvPolynomial (Fin (m + 2)) k) (x : X.carrier) :
    extendConstAct X g x = ract X.extend.extend g (X.extendMono 0 0 x) := rfl

/-- The constant `x` acted on by `x_p g` is `x g` acted on by the variable `x_p`. -/
theorem extendConstAct_X_mul (p : Fin (m + 2)) (g : MvPolynomial (Fin (m + 2)) k)
    (x : X.carrier) :
    extendConstAct X (MvPolynomial.X p * g) x = X.extend.extend.xr p (extendConstAct X g x) :=
  polyAct_X_mul X.extend.extend.xr X.extend.extend.xr_comm g p _

/-- An old variable acting on a constant of `X[y, y']` acts on the coefficient. -/
theorem extendConstAct_mul_X_castSucc_castSucc (q : Fin m) (g : MvPolynomial (Fin (m + 2)) k)
    (x : X.carrier) :
    extendConstAct X (g * MvPolynomial.X q.castSucc.castSucc) x =
      extendConstAct X g (X.xr q x) := by
  rw [extendConstAct_apply, extendConstAct_apply, ract_mul_X,
    extend_extend_xr_castSucc_castSucc_mono]

/-- The constant `x` acted on by `y ^ a y' ^ b` is the monomial `x y ^ a y' ^ b`. -/
theorem extendConstAct_crossingMonomial (hm : i.val = m) (a b : ℕ) (x : X.carrier) :
    extendConstAct X (crossingMonomial i a b) x = X.extendMono a b x := by
  induction b with
  | zero =>
    induction a with
    | zero =>
      rw [crossingMonomial_zero, extendConstAct_apply, map_one]
      rfl
    | succ a ih =>
      rw [crossingMonomial_succ_left, extendConstAct_X_mul, ih, lo_eq_castSucc_last i hm,
        extend_extend_xr_castSucc_last_mono]
  | succ b ih =>
    rw [crossingMonomial_succ_right, extendConstAct_X_mul, ih, hi_eq_last i hm,
      extend_extend_xr_last_mono]

/-- The map `e ↦ e ⊗ (1 ⊗ 1)` on a constant acted on by a polynomial: `x g ↦ x ⊗ (1 ⊗ g)`. -/
theorem tensorSoergelUnit_extendConstAct (hm : i.val = m) (g : MvPolynomial (Fin (m + 2)) k)
    (x : X.carrier) :
    tensorSoergelUnit X i (extendConstAct X g x) =
      tmul X.extend.extend (soergel k (m + 2) i) (X.extendMono 0 0 x)
        (ofTensor i (1 ⊗ₜ[invariants k (m + 2) i] g)) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [extendConstAct_apply, ract_C, ← map_smul, tensorSoergelUnit_mono, crossingMonomial_zero,
      map_smul, smul_tmul, ← tmul_smul, ← map_smul, ← TensorProduct.tmul_smul,
      MvPolynomial.smul_eq_C_mul, mul_one]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, hp, hq, TensorProduct.tmul_add, map_add, tmul_add]
  | mul_X p j hp =>
    rw [mul_comm, extendConstAct_X_mul, tensorSoergelUnit_xr X hm, hp, tensor_xr_tmul,
      soergel_xr_ofTensor, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

variable (i) in
/-- The coordinates of `x y ^ a y' ^ b ⊗ t`, for `t` in `B`, in the model: the coefficients of
`(y ^ a y' ^ b ⊗ 1) t` in the basis `1 ⊗ 1`, `y ⊗ 1` of the right module `B`, acting on the
constant `x` from the right. -/
def tensorSoergelInvAux (a b : ℕ) : X.carrier →ₗ[k] (soergel k (m + 2) i).carrier →ₗ[k]
    (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier :=
  ((LinearMap.llcomp k X.carrier X.extend.extend.carrier
        (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier Bfun.inl ∘ₗ
      extendConstAct X ∘ₗ kappaZero k (m + 2) i ∘ₗ
        LinearMap.mulLeft k (crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) ∘ₗ
          (ofTensor i).symm.toLinearMap) +
    (LinearMap.llcomp k X.carrier X.extend.extend.carrier
        (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier Bfun.inr ∘ₗ
      extendConstAct X ∘ₗ kappaOne k (m + 2) i ∘ₗ
        LinearMap.mulLeft k (crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) ∘ₗ
          (ofTensor i).symm.toLinearMap)).flip

variable (i) in
/-- The bilinear map `(e, t) ↦` the coordinates of `e ⊗ t` in the model `Bfun lo hi X[y, y']`. -/
def tensorSoergelInvBilin : X.extend.extend.carrier →ₗ[k] (soergel k (m + 2) i).carrier →ₗ[k]
    (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier :=
  X.extend.extendLift fun b => X.extendLift fun a => tensorSoergelInvAux X i a b

/-- The coordinates of `x y ^ a y' ^ b ⊗ t` in the model. -/
theorem tensorSoergelInvBilin_mono (a b : ℕ) (x : X.carrier)
    (t : MvPolynomial (Fin (m + 2)) k ⊗[invariants k (m + 2) i] MvPolynomial (Fin (m + 2)) k) :
    tensorSoergelInvBilin X i (X.extendMono a b x) (ofTensor i t) =
      Bfun.inl (extendConstAct X (kappaZero k (m + 2) i
          ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) * t)) x) +
        Bfun.inr (extendConstAct X (kappaOne k (m + 2) i
          ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) * t)) x) := by
  rw [tensorSoergelInvBilin, extendMono_apply, extendLift_single, extendLift_single]
  rfl

/-- The coordinates of `e ⊗ t` in the model are balanced for the variables. -/
theorem tensorSoergelInvBilin_xr (hm : i.val = m) (p : Fin (m + 2))
    (e : X.extend.extend.carrier) (t : (soergel k (m + 2) i).carrier) :
    tensorSoergelInvBilin X i (X.extend.extend.xr p e) t =
      tensorSoergelInvBilin X i e ((soergel k (m + 2) i).xl p t) := by
  have key : tensorSoergelInvBilin X i ∘ₗ X.extend.extend.xr p =
      (tensorSoergelInvBilin X i).compl₂ ((soergel k (m + 2) i).xl p) := by
    refine extend_extend_hom_ext fun a b x => ?_
    refine LinearMap.ext fun t => ?_
    obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, soergel_xl_ofTensor]
    induction p using Fin.lastCases with
    | last =>
      rw [extend_extend_xr_last_mono, tensorSoergelInvBilin_mono, tensorSoergelInvBilin_mono,
        ← hi_eq_last i hm, crossingMonomial_succ_right, ← mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm (crossingMonomial i a b)]
    | cast p =>
      induction p using Fin.lastCases with
      | last =>
        rw [extend_extend_xr_castSucc_last_mono, tensorSoergelInvBilin_mono,
          tensorSoergelInvBilin_mono, ← lo_eq_castSucc_last i hm, crossingMonomial_succ_left,
          ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mul_comm (crossingMonomial i a b)]
      | cast q =>
        have hq : (MvPolynomial.X q.castSucc.castSucc ⊗ₜ[invariants k (m + 2) i] 1 :
              MvPolynomial (Fin (m + 2)) k ⊗[invariants k (m + 2) i]
                MvPolynomial (Fin (m + 2)) k) =
            1 ⊗ₜ[invariants k (m + 2) i] MvPolynomial.X q.castSucc.castSucc :=
          tmul_one_eq_one_tmul k (m + 2) i _ (X_mem_invariants k (m + 2) i _
            (castSucc_castSucc_ne_lo i hm q) (castSucc_castSucc_ne_hi i hm q))
        have h0 : kappaZero k (m + 2) i ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) *
              ((MvPolynomial.X q.castSucc.castSucc ⊗ₜ[invariants k (m + 2) i] 1) * t)) =
            kappaZero k (m + 2) i ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) * t) *
              MvPolynomial.X q.castSucc.castSucc := by
          rw [hq, mul_left_comm, kappaZero, kappa_one_tmul_mul, mul_comm]
        have h1 : kappaOne k (m + 2) i ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) *
              ((MvPolynomial.X q.castSucc.castSucc ⊗ₜ[invariants k (m + 2) i] 1) * t)) =
            kappaOne k (m + 2) i ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) * t) *
              MvPolynomial.X q.castSucc.castSucc := by
          rw [hq, mul_left_comm, kappaOne, kappa_one_tmul_mul, mul_comm]
        rw [extend_extend_xr_castSucc_castSucc_mono, tensorSoergelInvBilin_mono,
          tensorSoergelInvBilin_mono, h0, h1, extendConstAct_mul_X_castSucc_castSucc,
          extendConstAct_mul_X_castSucc_castSucc]
  exact LinearMap.congr_fun (LinearMap.congr_fun key e) t

/-- The map `e ⊗ t ↦` the coordinates of `e ⊗ t` from `X[y, y'] ⊗ B` to the model
`Bfun lo hi X[y, y']`. -/
def tensorSoergelInv (hm : i.val = m) :
    (X.extend.extend.tensor (soergel k (m + 2) i)).carrier →ₗ[k]
      (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier :=
  tensorLift X.extend.extend (soergel k (m + 2) i) (tensorSoergelInvBilin X i)
    (tensorSoergelInvBilin_xr X hm)

/-- The map from `X[y, y'] ⊗ B` to the model on a pure tensor with a monomial. -/
theorem tensorSoergelInv_tmul_mono (hm : i.val = m) (a b : ℕ) (x : X.carrier)
    (t : MvPolynomial (Fin (m + 2)) k ⊗[invariants k (m + 2) i] MvPolynomial (Fin (m + 2)) k) :
    tensorSoergelInv X hm
        (tmul X.extend.extend (soergel k (m + 2) i) (X.extendMono a b x) (ofTensor i t)) =
      Bfun.inl (extendConstAct X (kappaZero k (m + 2) i
          ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) * t)) x) +
        Bfun.inr (extendConstAct X (kappaOne k (m + 2) i
          ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) * t)) x) := by
  rw [tensorSoergelInv, tensorLift_tmul, tensorSoergelInvBilin_mono]

/-- The left action of a polynomial on `B_i` is the multiplication by `g ⊗ 1`. -/
theorem lact_soergel {n : ℕ} (j : Fin (n - 1)) (g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n j] MvPolynomial (Fin n) k) :
    lact (soergel k n j) g (ofTensor j t) = ofTensor j ((g ⊗ₜ[invariants k n j] 1) * t) := by
  induction g using MvPolynomial.induction_on generalizing t with
  | C a =>
    rw [lact_C, ← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul,
      ← TensorProduct.smul_tmul', smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul,
      map_smul]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, TensorProduct.add_tmul, add_mul, map_add]
  | mul_X p l hp =>
    rw [lact_mul_X, soergel_xl_ofTensor, hp, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one]

/-- In `X[y, y'] ⊗ B` the monomial in `y`, `y'` of the first factor can be moved to the left
of `B`. -/
theorem tmul_extendMono (hm : i.val = m) (a b : ℕ) (x : X.carrier)
    (t : MvPolynomial (Fin (m + 2)) k ⊗[invariants k (m + 2) i] MvPolynomial (Fin (m + 2)) k) :
    tmul X.extend.extend (soergel k (m + 2) i) (X.extendMono a b x) (ofTensor i t) =
      tmul X.extend.extend (soergel k (m + 2) i) (X.extendMono 0 0 x)
        (ofTensor i ((crossingMonomial i a b ⊗ₜ[invariants k (m + 2) i] 1) * t)) := by
  rw [← extendConstAct_crossingMonomial X hm, extendConstAct_apply, ract_tmul, lact_soergel]

/-- The coordinates of `e ⊗ (1 ⊗ 1)` in the model are `(e, 0)`. -/
theorem tensorSoergelInv_tensorSoergelUnit (hm : i.val = m) (e : X.extend.extend.carrier) :
    tensorSoergelInv X hm (tensorSoergelUnit X i e) = Bfun.inl e := by
  have key : tensorSoergelInv X hm ∘ₗ tensorSoergelUnit X i = Bfun.inl := by
    refine extend_extend_hom_ext fun a b x => ?_
    rw [LinearMap.comp_apply, tensorSoergelUnit_mono, tensorSoergelInv_tmul_mono,
      crossingMonomial_zero, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
      kappaZero_tmul, kappaOne_tmul, demazure_one (lo_ne_hi (m + 2) i), mul_zero, sub_zero,
      one_mul, zero_mul, map_zero, LinearMap.zero_apply, map_zero, add_zero,
      extendConstAct_crossingMonomial X hm]
  exact LinearMap.congr_fun key e

/-- The coordinates of `e ⊗ (y ⊗ 1)` in the model are `(0, e)`. -/
theorem tensorSoergelInv_xl_tensorSoergelUnit (hm : i.val = m) (e : X.extend.extend.carrier) :
    tensorSoergelInv X hm ((X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i)
      (tensorSoergelUnit X i e)) = Bfun.inr e := by
  have key : tensorSoergelInv X hm ∘ₗ
      (X.extend.extend.tensor (soergel k (m + 2) i)).xl (lo (m + 2) i) ∘ₗ
        tensorSoergelUnit X i = Bfun.inr := by
    refine extend_extend_hom_ext fun a b x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorSoergelUnit_mono,
      tensor_xl_lo_tmul X hm, soergel_xl_ofTensor, tensorSoergelInv_tmul_mono,
      crossingMonomial_zero, ← Algebra.TensorProduct.one_def, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      kappaZero_tmul, kappaOne_tmul, demazure_X_left (lo_ne_hi (m + 2) i), mul_one, sub_self,
      one_mul, zero_mul, map_zero, LinearMap.zero_apply, map_zero, zero_add,
      extendConstAct_crossingMonomial X hm]
  exact LinearMap.congr_fun key e

/-- The model `Bfun lo hi X[y, y']` of `B ⊗ X[y, y']` is also a model of `X[y, y'] ⊗ B`, for
`B` the bimodule of the crossing of the two new strands: an isomorphism of the underlying
modules. -/
def tensorSoergelEquiv (hm : i.val = m) :
    (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier ≃ₗ[k]
      (X.extend.extend.tensor (soergel k (m + 2) i)).carrier :=
  LinearEquiv.ofLinearMap (tensorSoergelHom X i) (tensorSoergelInv X hm)
    (tensor_ext _ _ fun e t => by
      obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
      have key : (tensorSoergelHom X i ∘ₗ tensorSoergelInv X hm) ∘ₗ
            (tmulₗ X.extend.extend (soergel k (m + 2) i)).flip (ofTensor i t) =
          (tmulₗ X.extend.extend (soergel k (m + 2) i)).flip (ofTensor i t) := by
        refine extend_extend_hom_ext fun a b x => ?_
        change tensorSoergelHom X i (tensorSoergelInv X hm (tmul X.extend.extend
            (soergel k (m + 2) i) (X.extendMono a b x) (ofTensor i t))) =
          tmul X.extend.extend (soergel k (m + 2) i) (X.extendMono a b x) (ofTensor i t)
        rw [tensorSoergelInv_tmul_mono, tensorSoergelHom_apply, tmul_extendMono X hm]
        simp only [map_add, Bfun.fst_inl, Bfun.fst_inr, Bfun.snd_inl, Bfun.snd_inr, add_zero,
          zero_add, tensorSoergelUnit_extendConstAct X hm, tensor_xl_lo_tmul X hm,
          soergel_xl_ofTensor]
        rw [← tmul_add, ← map_add, ← eq_one_tmul_kappaZero_add]
      exact LinearMap.congr_fun key e)
    (by
      ext u
      rw [LinearMap.comp_apply, tensorSoergelHom_apply, map_add,
        tensorSoergelInv_tensorSoergelUnit, tensorSoergelInv_xl_tensorSoergelUnit,
        LinearMap.id_apply]
      refine Bfun.ext ?_ ?_
      · simp only [map_add, Bfun.fst_inl, Bfun.fst_inr, add_zero]
      · simp only [map_add, Bfun.snd_inl, Bfun.snd_inr, zero_add])

/-- The isomorphism from the model to `X[y, y'] ⊗ B` is the map `tensorSoergelHom`. -/
theorem tensorSoergelEquiv_apply (hm : i.val = m)
    (u : (Bfun (lo (m + 2) i) (hi (m + 2) i) X.extend.extend).carrier) :
    tensorSoergelEquiv X hm u = tensorSoergelHom X i u := rfl

/-- The connecting map of `X[y, y'] ⊗ (B → R(1))` on the image of `e ↦ e ⊗ (1 ⊗ 1)`: it is the
identity of `X[y, y']`. -/
theorem tensorShiftRegularEquiv_tensorLeft_mulMap (hm : i.val = m)
    (φ : TwistMap (soergel k (m + 2) i) ((regular k (m + 2)).shift (-1) 1))
    (hφ : ∀ t, φ.toFun (ofTensor i t) =
      (unshift (regular k (m + 2)) (-1) 1).symm (ofPoly (mulMap k (m + 2) i t)))
    (e : X.extend.extend.carrier) :
    tensorShiftRegularEquiv X.extend.extend (-1) 1
        ((φ.tensorLeft X.extend.extend).toFun (tensorSoergelUnit X i e)) =
      shiftIn (-1) 1 X.extend.extend e := by
  have key : (tensorShiftRegularEquiv X.extend.extend (-1) 1).toLinearMap ∘ₗ
        (φ.tensorLeft X.extend.extend).toFun ∘ₗ tensorSoergelUnit X i =
      shiftIn (-1) 1 X.extend.extend := by
    refine extend_extend_hom_ext fun a b x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorSoergelUnit_mono,
      TwistMap.tensorLeft_tmul, hφ, LinearEquiv.coe_coe, tensorShiftRegularEquiv_tmul,
      signPow_one, sign_sign_apply, mulMap_tmul, one_mul, ← extendConstAct_apply,
      extendConstAct_crossingMonomial X hm]
    rfl
  exact LinearMap.congr_fun key e

/-- Tensoring `X[y, y']` on the right with the complex `B → R(1)` of the positive crossing of the
two new strands gives the explicit model `Fp lo hi X[y, y']` of the tensor product on the
left. -/
theorem htpyEquiv_extend_extend_tensor_positiveEH (hm : i.val = m) :
    HtpyEquiv (X.extend.extend.tensor (positiveEH k (m + 2) i))
      (Fp (lo (m + 2) i) (hi (m + 2) i) X.extend.extend) := by
  refine (HtpyEquiv.tensor_cone X.extend.extend _ _ _).trans
    ⟨HtpyData.twistCongr _ (fpMap (lo (m + 2) i) (hi (m + 2) i) X.extend.extend)
      (tensorSoergelEquiv X hm).symm (tensorShiftRegularEquiv X.extend.extend (-1) 1)
      (IsBimodHom.symm _ (tensorSoergelHom_isBimodHom X hm))
      (tensorShiftRegularEquiv_isBimodHom X.extend.extend (-1) 1) ?_
      (tensorShiftRegularEquiv_d X.extend.extend (-1) 1) ?_⟩
  · intro x
    apply (tensorSoergelEquiv X hm).injective
    rw [LinearEquiv.apply_symm_apply, tensorSoergelEquiv_apply, tensorSoergelHom_d,
      ← tensorSoergelEquiv_apply X hm, LinearEquiv.apply_symm_apply]
  · intro x
    obtain ⟨u, rfl⟩ := (tensorSoergelEquiv X hm).surjective x
    have hxl := (tensorShiftRegularEquiv_isBimodHom X.extend.extend (-1) 1).xl (lo (m + 2) i)
    simp only [LinearEquiv.coe_coe] at hxl
    rw [LinearEquiv.symm_apply_apply, tensorSoergelEquiv_apply, tensorSoergelHom_apply, map_add,
      map_add, (TwistMap.tensorLeft X.extend.extend _).isBimodHom.xl, hxl,
      tensorShiftRegularEquiv_tensorLeft_mulMap X hm _ (fun _ => rfl),
      tensorShiftRegularEquiv_tensorLeft_mulMap X hm _ (fun _ => rfl)]
    rfl

/-- **Interchange.** The complex of the positive crossing of the two new strands commutes with
every complex `X[y, y']` obtained by adding two variables. -/
theorem htpyEquiv_positiveEH_tensor_extend_extend (hm : i.val = m) :
    HtpyEquiv ((positiveEH k (m + 2) i).tensor X.extend.extend)
      (X.extend.extend.tensor (positiveEH k (m + 2) i)) :=
  (positiveEH_tensor k (m + 2) i X.extend.extend).trans
    (htpyEquiv_extend_extend_tensor_positiveEH X hm).symm

end Interchange

end BimoduleComplex

open BimoduleComplex

section Commuting

variable {n : ℕ}

/-- Adding a straight strand to a braid that commutes with a complex `Z` gives a braid that
commutes with `Z[y]`. -/
theorem inclSucc_mem_commutingBraids_extend {Z : BimoduleComplex k n} {b : Braid.BraidGroup n}
    (hb : b ∈ commutingBraids Z) : Braid.BraidGroup.inclSucc n b ∈ commutingBraids Z.extend := by
  rw [mem_commutingBraids] at hb ⊢
  have h := htpyEquiv_rouquierBraid_inclSucc k n b
  exact ((h.tensor (HtpyEquiv.refl _)).trans (HtpyEquiv.extend_tensor _ _).symm).trans
    (hb.extend.trans ((HtpyEquiv.extend_tensor _ _).trans ((HtpyEquiv.refl _).tensor h.symm)))

/-- **Interchange.** The crossings of the added strands commute with a complex with added
variables: for a complex `M` over `l` variables, the Artin generator `σ_j` with `l ≤ j` commutes
with `M` extended to `N ≥ l` variables, up to homotopy equivalence. (Generators that do not
exist on `N` strands are read as the trivial braid.) -/
theorem σNat_mem_commutingBraids_extendTo {l : ℕ} (M : BimoduleComplex k l) {N : ℕ} (hN : l ≤ N)
    (j : ℕ) (hj : l ≤ j) : Braid.BraidGroup.σNat N j ∈ commutingBraids (M.extendTo N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Braid.BraidGroup.σNat_of_le (by omega)]
    exact one_mem _
  | succ N hN ih =>
    rw [extendTo_succ M hN]
    rcases lt_trichotomy (j + 1) N with h | h | h
    · have h' := inclSucc_mem_commutingBraids_extend ih
      rw [Braid.inclSucc_σNat (by omega)] at h'
      exact h'
    · obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [extendTo_succ M (by omega), Braid.BraidGroup.σNat_of_lt (by omega),
        mem_commutingBraids]
      exact ((htpyEquiv_rouquierBraid_σ k _ _).tensor (HtpyEquiv.refl _)).trans
        ((htpyEquiv_positiveEH_tensor_extend_extend (M.extendTo N) (by simp; omega)).trans
          ((HtpyEquiv.refl _).tensor (htpyEquiv_rouquierBraid_σ k _ _).symm))
    · rw [Braid.BraidGroup.σNat_of_le (by omega)]
      exact one_mem _

/-- **Interchange.** The complex of a positive crossing of two added strands commutes with a
complex `M` over `l` variables, extended to `N ≥ l` variables. -/
theorem htpyEquiv_positiveEH_tensor_extendTo {l : ℕ} (M : BimoduleComplex k l) {N : ℕ}
    (hN : l ≤ N) (i : Fin (N - 1)) (hi : l ≤ i.val) :
    HtpyEquiv ((positiveEH k N i).tensor (M.extendTo N))
      ((M.extendTo N).tensor (positiveEH k N i)) := by
  have h := σNat_mem_commutingBraids_extendTo M hN i.val hi
  rw [Braid.BraidGroup.σNat_val, mem_commutingBraids] at h
  exact (((htpyEquiv_rouquierBraid_σ k N i).symm.tensor (HtpyEquiv.refl _)).trans h).trans
    ((HtpyEquiv.refl _).tensor (htpyEquiv_rouquierBraid_σ k N i))

/-- Every Artin generator of the added strands commutes with the normalised symmetrizer on the
first `l` of `N` strands. -/
theorem KFamily.σNat_mem_commutingBraids_block (fam : KFamily k) {l N : ℕ} (h : l ≤ N) (j : ℕ)
    (hj : l ≤ j) : Braid.BraidGroup.σNat N j ∈ commutingBraids (fam.block l N) :=
  σNat_mem_commutingBraids_extendTo (fam.KE l) h j hj

end Commuting

end Soergel
