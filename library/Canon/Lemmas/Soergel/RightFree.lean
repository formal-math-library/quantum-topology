/-
Complexes of graded bimodules that are free as right modules.
-/
import Canon.Lemmas.Soergel.Invariance

/-!
# Complexes of graded bimodules that are free on the right

A complex of graded bimodules over `R = k[x_1, …, x_n]` is free as a right module when its
underlying module is a module of polynomials `W[y_1, …, y_n]` with coefficients in a `k`-module
`W`, the right multiplication by `x_q` being the multiplication by `y_q`.

## Main definitions

* `Soergel.BimoduleComplex.RightFree M`: the complex `M` is free as a right module.

## Main results

* `Soergel.BimoduleComplex.RightFree.regular`: the bimodule `R` is free on the right.
* `Soergel.BimoduleComplex.RightFree.Fp`, `Soergel.BimoduleComplex.RightFree.Fm`: the models of
  the tensor products with the complexes of a positive and of a negative crossing keep this
  property.
* `Soergel.exists_rightFree_htpyEquiv_rouquierEH`: the Rouquier complex of a braid word is
  homotopy equivalent to a complex that is free on the right.
* `Soergel.htpyEquiv_rouquierEH_append`: the Rouquier complex of a concatenation of two words is
  homotopy equivalent to the tensor product of the Rouquier complexes of the words.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

section Finsupp

variable {ι W W' : Type} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

variable (k ι W W') in
/-- A pair of finitely supported functions is a finitely supported function with values in the
product. -/
def finsuppPairEquiv : ((ι →₀ W) × (ι →₀ W')) ≃ₗ[k] (ι →₀ W × W') :=
  LinearEquiv.ofLinearMap
    ((Finsupp.mapRange.linearMap (LinearMap.inl k W W')).coprod
      (Finsupp.mapRange.linearMap (LinearMap.inr k W W')))
    ((Finsupp.mapRange.linearMap (LinearMap.fst k W W')).prod
      (Finsupp.mapRange.linearMap (LinearMap.snd k W W')))
    (by
      ext f a <;> simp)
    (by
      ext f a <;> simp)

/-- The identification of pairs of finitely supported functions with finitely supported
functions into the product commutes with a change of the variable. -/
theorem finsuppPairEquiv_mapDomain (g : ι → ι) (f : ι →₀ W) (f' : ι →₀ W') :
    finsuppPairEquiv k ι W W' (f.mapDomain g, f'.mapDomain g) =
      (finsuppPairEquiv k ι W W' (f, f')).mapDomain g := by
  simp only [finsuppPairEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.coprod_apply,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapDomain_add]
  rw [Finsupp.mapDomain_mapRange g f _ (map_zero _) (map_add _),
    Finsupp.mapDomain_mapRange g f' _ (map_zero _) (map_add _)]

/-- The coefficients of the product of a variable with a polynomial are the coefficients of the
polynomial, with the exponent of this variable raised by one. -/
theorem coeffLinearEquiv_X_mul (q : Fin n) (f : MvPolynomial (Fin n) k) :
    AddMonoidAlgebra.coeffLinearEquiv k (MvPolynomial.X q * f) =
      Finsupp.mapDomain (fun α => α + Finsupp.single q 1)
        (AddMonoidAlgebra.coeffLinearEquiv k f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [← pow_one (MvPolynomial.X q : MvPolynomial (Fin n) k), ← MvPolynomial.monomial_single_add,
      add_comm]
    show Finsupp.single _ _ = Finsupp.mapDomain _ (Finsupp.single _ _)
    rw [Finsupp.mapDomain_single]
  | add f g hf hg =>
    rw [mul_add, map_add, map_add, Finsupp.mapDomain_add, hf, hg]

end Finsupp

namespace BimoduleComplex

/-- A complex of graded bimodules is free as a right module: it is isomorphic to a module of
polynomials `W[y_1, …, y_n]` on which the right multiplication by `x_q` is the multiplication
by `y_q`. -/
def RightFree (M : BimoduleComplex k n) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (e : M.carrier ≃ₗ[k] ((Fin n →₀ ℕ) →₀ W)),
    ∀ q x, e (M.xr q x) = Finsupp.lmapDomain W k (fun α => α + Finsupp.single q 1) (e x)

/-- The polynomial ring is free as a right module over itself. -/
theorem RightFree.regular : (regular k n).RightFree :=
  ⟨k, inferInstance, inferInstance, AddMonoidAlgebra.coeffLinearEquiv k,
    fun q x => coeffLinearEquiv_X_mul q x⟩

/-- A twisted direct sum of two complexes that are free on the right is free on the right. -/
theorem RightFree.twist {M N : BimoduleComplex k n} (hM : M.RightFree) (hN : N.RightFree)
    (φ : TwistMap M N) : (twist M N φ).RightFree := by
  obtain ⟨W, _, _, e, he⟩ := hM
  obtain ⟨W', _, _, e', he'⟩ := hN
  refine ⟨W × W', inferInstance, inferInstance,
    (e.prodCongr e').trans (finsuppPairEquiv k (Fin n →₀ ℕ) W W'), fun q x => ?_⟩
  obtain ⟨x₁, x₂⟩ := x
  show finsuppPairEquiv k (Fin n →₀ ℕ) W W' (e (M.xr q x₁), e' (N.xr q x₂)) =
    Finsupp.mapDomain _ (finsuppPairEquiv k (Fin n →₀ ℕ) W W' (e x₁, e' x₂))
  rw [he, he']
  exact finsuppPairEquiv_mapDomain _ _ _

/-- A grading shift of a complex that is free on the right is free on the right. -/
theorem RightFree.shift {X : BimoduleComplex k n} (h : X.RightFree) (a b : ℤ) :
    (shift a b X).RightFree := h

/-- The model of the tensor product with a Bott–Samelson bimodule of a complex that is free on
the right is free on the right. -/
theorem RightFree.Bfun {X : BimoduleComplex k n} (h : X.RightFree) (i j : Fin n) :
    (Bfun i j X).RightFree := by
  obtain ⟨W, _, _, e, he⟩ := h
  refine ⟨W × W, inferInstance, inferInstance,
    (e.prodCongr e).trans (finsuppPairEquiv k (Fin n →₀ ℕ) W W), fun q x => ?_⟩
  obtain ⟨x₁, x₂⟩ := x
  show finsuppPairEquiv k (Fin n →₀ ℕ) W W (e (X.xr q x₁), e (X.xr q x₂)) =
    Finsupp.mapDomain _ (finsuppPairEquiv k (Fin n →₀ ℕ) W W (e x₁, e x₂))
  rw [he, he]
  exact finsuppPairEquiv_mapDomain _ _ _

/-- The model of the tensor product of the complex of a positive crossing with a complex that is
free on the right is free on the right. -/
theorem RightFree.Fp {X : BimoduleComplex k n} (h : X.RightFree) (i j : Fin n) :
    (Fp i j X).RightFree :=
  (h.Bfun i j).twist (h.shift (-1) 1) (fpMap i j X)

/-- The model of the tensor product of the complex of a negative crossing with a complex that is
free on the right is free on the right. -/
theorem RightFree.Fm {X : BimoduleComplex k n} (h : X.RightFree) (i j : Fin n) :
    (Fm i j X).RightFree :=
  (h.shift 1 (-1)).twist (h.Bfun i j) (fmMap i j X)

end BimoduleComplex

open BimoduleComplex

/-- The Rouquier complex of a braid word is homotopy equivalent to a complex of graded bimodules
that is free as a right module. -/
theorem exists_rightFree_htpyEquiv_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    ∃ X : BimoduleComplex k n, X.RightFree ∧ HtpyEquiv (rouquierEH k n w) X := by
  induction w with
  | nil => exact ⟨regular k n, RightFree.regular, HtpyEquiv.refl _⟩
  | cons x w ih =>
    obtain ⟨X, hX, h⟩ := ih
    obtain ⟨i, b⟩ := x
    cases b
    · exact ⟨Fm (lo n i) (hi n i) X, hX.Fm _ _, htpyEquiv_negativeEH_tensor_of i h⟩
    · exact ⟨Fp (lo n i) (hi n i) X, hX.Fp _ _, htpyEquiv_positiveEH_tensor_of i h⟩

/-- The Rouquier complex of a concatenation of two braid words is homotopy equivalent to the
tensor product of the Rouquier complexes of the two words. -/
theorem htpyEquiv_rouquierEH_append (w₁ w₂ : List (Fin (n - 1) × Bool)) :
    HtpyEquiv (rouquierEH k n (w₁ ++ w₂)) ((rouquierEH k n w₁).tensor (rouquierEH k n w₂)) := by
  induction w₁ with
  | nil => exact (HtpyEquiv.leftUnit (rouquierEH k n w₂)).symm
  | cons x w₁ ih =>
    exact ((HtpyEquiv.refl _).tensor ih).trans (HtpyEquiv.assoc _ _ _).symm

end Soergel
