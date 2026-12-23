/-
Transport of the braid elements and of the product formula along semilinear ring homomorphisms.
-/
import Canon.Lemmas.QuantumGroup.WeightBraidingMap
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.RingTheory.MatrixAlgebra

/-!
# Transport of the product formula along a change of the base ring

The data of `QuantumGroup.rMatrixFormula` live in two algebras over a commutative ring.  Let
`φ : k₀ →+* k` be a homomorphism of commutative rings and let `Φ : A₀ →+* A` be a ring
homomorphism from a `k₀`-algebra to a `k`-algebra that is semilinear over `φ`.  When the data
are finite (the divided powers vanish from some index on and finitely many weight projections
are not zero), `Φ` carries Lusztig's braid elements (`ringHom_map_braidElt`), the sums of weight
projections (`ringHom_map_coordProj`) and the conjugation along a word
(`ringHom_map_braidConj`) to those of the image data, and a ring homomorphism of the tensor
products that is `Φ ⊗ Ψ` on pure tensors carries the product formula to the product formula
(`ringHom_map_rMatrix`).

For matrix algebras such a homomorphism of the tensor products is
`QuantumGroup.mapMatrixTensor φ`, which applies `φ` to the entries; it is injective when `φ`
is.
-/

namespace QuantumGroup

open TensorProduct

section Data

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (φ : k₀ →+* k)
  {A₀ A D₀ D : Type*} [Ring A₀] [Algebra k₀ A₀] [Ring A] [Algebra k A]
  [Ring D₀] [Algebra k₀ D₀] [Ring D] [Algebra k D] {I : Type*}

/-- A ring homomorphism carries the powers of a unit, with natural exponents, to the powers of
its image. -/
theorem map_val_pow (v : k₀ˣ) (n : ℕ) :
    φ ((v ^ n : k₀ˣ) : k₀) = ((Units.map (φ : k₀ →* k) v ^ n : kˣ) : k) := by
  rw [← map_pow, Units.coe_map, MonoidHom.coe_coe]

variable {φ}

/-- A ring homomorphism that is semilinear over a homomorphism `φ` of the base rings carries
Lusztig's braid element to the braid element of the image data, when the divided powers vanish
from some index on. -/
theorem ringHom_map_braidElt (Φ : A₀ →+* A) (hΦ : ∀ (c : k₀) (a : A₀), Φ (c • a) = φ c • Φ a)
    (v : k₀ˣ) (e f : ℕ → A₀) (P : ℤ → A₀) (N : ℕ) (he : ∀ n, N ≤ n → e n = 0)
    (hf : ∀ n, N ≤ n → f n = 0) :
    Φ (braidElt v e f P) =
      braidElt (Units.map (φ : k₀ →* k) v) (fun n => Φ (e n)) (fun n => Φ (f n))
        (fun n => Φ (P n)) := by
  unfold braidElt
  have hfin : (Function.support fun x : ℕ × ℕ × ℕ => braidTerm v e f P x.1 x.2.1 x.2.2).Finite := by
    refine ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).finite_toSet).subset ?_
    rintro ⟨a, b, c⟩ hx
    rw [Function.mem_support] at hx
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact hx (by simp [braidTerm, he a (not_lt.mp h)])
    · by_contra h
      exact hx (by simp [braidTerm, hf b (not_lt.mp h)])
    · by_contra h
      exact hx (by simp [braidTerm, he c (not_lt.mp h)])
  rw [map_finsum Φ hfin]
  refine finsum_congr fun x => ?_
  simp only [braidTerm, hΦ, map_mul, map_pow, map_neg, map_one, map_val_zpow]

/-- A ring homomorphism carries the sums of weight projections to those of the image data, when
finitely many weight projections are not zero. -/
theorem ringHom_map_coordProj (Φ : A₀ →+* A) (P : (I → ℤ) → A₀)
    (hP : (Function.support P).Finite) (i : I) (n : ℤ) :
    Φ (coordProj P i n) = coordProj (fun μ => Φ (P μ)) i n := by
  unfold coordProj
  exact (Φ : A₀ →+ A).map_finsum_mem' (hP.subset Set.inter_subset_right)

/-- A ring homomorphism that is semilinear over a homomorphism `φ` of the base rings commutes
with conjugation by braid elements along a word, for finite data. -/
theorem ringHom_map_braidConj (Φ : A₀ →+* A) (hΦ : ∀ (c : k₀) (a : A₀), Φ (c • a) = φ c • Φ a)
    (v : I → k₀ˣ) (e f : I → ℕ → A₀) (P : (I → ℤ) → A₀) (N : ℕ)
    (he : ∀ i n, N ≤ n → e i n = 0) (hf : ∀ i n, N ≤ n → f i n = 0)
    (hP : (Function.support P).Finite) (w : List I) (x : A₀) :
    Φ (braidConj v e f P w x) =
      braidConj (fun i => Units.map (φ : k₀ →* k) (v i)) (fun i n => Φ (e i n))
        (fun i n => Φ (f i n)) (fun μ => Φ (P μ)) w (Φ x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h : ∀ (v : I → k₀ˣ) (e f : I → ℕ → A₀) (P : (I → ℤ) → A₀) (x : A₀),
        braidConj v e f P (i :: w) x = braidElt (v i) (e i) (f i) (coordProj P i) *
          braidConj v e f P w x * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) :=
      fun _ _ _ _ _ => rfl
    have h' : ∀ (v : I → kˣ) (e f : I → ℕ → A) (P : (I → ℤ) → A) (x : A),
        braidConj v e f P (i :: w) x = braidElt (v i) (e i) (f i) (coordProj P i) *
          braidConj v e f P w x * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) :=
      fun _ _ _ _ _ => rfl
    rw [h, h', map_mul, map_mul, ih,
      ringHom_map_braidElt Φ hΦ (v i) (e i) (f i) _ N (he i) (hf i),
      ringHom_map_braidElt Φ hΦ (v i)⁻¹ (f i) (e i) _ N (hf i) (he i), map_inv]
    simp only [ringHom_map_coordProj Φ P hP]

/-- A ring homomorphism `T` of the tensor products that is `Φ ⊗ Ψ` on pure tensors, for ring
homomorphisms `Φ` and `Ψ` semilinear over a homomorphism `φ` of the base rings, carries the
product formula for the R-matrix to the product formula of the image data, for finite data. -/
theorem ringHom_map_rMatrix (Φ : A₀ →+* A) (hΦ : ∀ (c : k₀) (a : A₀), Φ (c • a) = φ c • Φ a)
    (Ψ : D₀ →+* D) (hΨ : ∀ (c : k₀) (d : D₀), Ψ (c • d) = φ c • Ψ d)
    (T : A₀ ⊗[k₀] D₀ →+* A ⊗[k] D) (hT : ∀ a d, T (a ⊗ₜ[k₀] d) = Φ a ⊗ₜ[k] Ψ d)
    (χ : (I → ℤ) → (I → ℤ) → k₀) (v : I → k₀ˣ) (e f : I → ℕ → A₀) (P : (I → ℤ) → A₀)
    (e' f' : I → ℕ → D₀) (P' : (I → ℤ) → D₀) (N : ℕ)
    (he : ∀ i n, N ≤ n → e i n = 0) (hf : ∀ i n, N ≤ n → f i n = 0)
    (he' : ∀ i n, N ≤ n → e' i n = 0) (hf' : ∀ i n, N ≤ n → f' i n = 0)
    (hP : (Function.support P).Finite) (hP' : (Function.support P').Finite) (w : List I) :
    T (rMatrixFormula χ v e f P e' f' P' w) =
      rMatrixFormula (fun x y => φ (χ x y)) (fun i => Units.map (φ : k₀ →* k) (v i))
        (fun i n => Φ (e i n)) (fun i n => Φ (f i n)) (fun μ => Φ (P μ))
        (fun i n => Ψ (e' i n)) (fun i n => Ψ (f' i n)) (fun μ => Ψ (P' μ)) w := by
  have hsmul : ∀ (c : k₀) (a : A₀) (d : D₀), T (c • (a ⊗ₜ[k₀] d)) = φ c • (Φ a ⊗ₜ[k] Ψ d) := by
    intro c a d
    rw [TensorProduct.smul_tmul', hT, hΦ, TensorProduct.smul_tmul']
  have hzero : ∀ u : List I, braidConj v e f P u 0 = 0 := by
    intro u
    induction u with
    | nil => rfl
    | cons i u ih =>
      have h : braidConj v e f P (i :: u) 0 = braidElt (v i) (e i) (f i) (coordProj P i) *
          braidConj v e f P u 0 * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) := rfl
      rw [h, ih, mul_zero, zero_mul]
  unfold rMatrixFormula
  have hfin1 : (Function.support fun x : (I → ℤ) × (I → ℤ) =>
      χ x.1 x.2 • (P x.1 ⊗ₜ[k₀] P' x.2)).Finite := by
    refine (hP.prod hP').subset ?_
    rintro ⟨x, y⟩ hx
    rw [Function.mem_support] at hx
    refine ⟨?_, ?_⟩
    · intro h
      exact hx (by simp only [h, TensorProduct.zero_tmul, smul_zero])
    · intro h
      exact hx (by simp only [h, TensorProduct.tmul_zero, smul_zero])
  rw [map_mul, map_finsum T hfin1, map_list_prod, List.map_ofFn]
  congr 1
  · exact finsum_congr fun x => hsmul _ _ _
  · congr 2
    funext r
    have hfin2 : (Function.support fun t : ℕ =>
        (((v (w.get r) ^ (t * (t + 1) / 2) : k₀ˣ) : k₀) *
          (1 - ((v (w.get r) ^ (-2 : ℤ) : k₀ˣ) : k₀)) ^ t * qFactorial (v (w.get r)) t) •
        (braidConj v e f P (w.take r) (e (w.get r) t) ⊗ₜ[k₀]
          braidConj v e' f' P' (w.take r) (f' (w.get r) t))).Finite := by
      refine (Finset.range N).finite_toSet.subset ?_
      intro t ht
      rw [Function.mem_support] at ht
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact ht (by rw [he _ t (not_lt.mp h), hzero, TensorProduct.zero_tmul, smul_zero])
    rw [Function.comp_apply, map_finsum T hfin2]
    refine finsum_congr fun t => ?_
    rw [hsmul, ringHom_map_braidConj Φ hΦ v e f P N he hf hP,
      ringHom_map_braidConj Ψ hΨ v e' f' P' N he' hf' hP']
    simp only [map_mul, map_pow, map_sub, map_one, map_val_zpow, map_val_pow, map_qFactorial]

end Data

section Matrix

variable {k₀ k : Type*} [CommRing k₀] [CommRing k] (φ : k₀ →+* k)
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The ring homomorphism between the tensor products of two matrix algebras, over `k₀` and over
`k`, that applies a homomorphism `φ : k₀ →+* k` to the entries: the tensor product of matrix
algebras is the algebra of matrices indexed by pairs (`Matrix.kroneckerAlgEquiv`). -/
noncomputable def mapMatrixTensor :
    Matrix ι ι k₀ ⊗[k₀] Matrix ι' ι' k₀ →+* Matrix ι ι k ⊗[k] Matrix ι' ι' k :=
  ((Matrix.kroneckerAlgEquiv ι ι' k).symm : Matrix (ι × ι') (ι × ι') k →+* _).comp
    (φ.mapMatrix.comp
      (Matrix.kroneckerAlgEquiv ι ι' k₀ : Matrix ι ι k₀ ⊗[k₀] Matrix ι' ι' k₀ →+* _))

/-- On a pure tensor the homomorphism `mapMatrixTensor` applies `φ` to the entries of both
factors. -/
theorem mapMatrixTensor_tmul (a : Matrix ι ι k₀) (d : Matrix ι' ι' k₀) :
    mapMatrixTensor φ (a ⊗ₜ[k₀] d) = a.map φ ⊗ₜ[k] d.map φ := by
  have h1 : Matrix.kroneckerAlgEquiv ι ι' k₀ (a ⊗ₜ[k₀] d) = Matrix.kroneckerMap (· * ·) a d := by
    rw [Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
  have h2 : (Matrix.kroneckerMap (· * ·) a d).map φ =
      Matrix.kroneckerMap (· * ·) (a.map φ) (d.map φ) := by
    ext ⟨i, i'⟩ ⟨j, j'⟩
    simp [Matrix.kroneckerMap_apply]
  change (Matrix.kroneckerAlgEquiv ι ι' k).symm
    ((Matrix.kroneckerAlgEquiv ι ι' k₀ (a ⊗ₜ[k₀] d)).map φ) = _
  rw [h1, h2, Matrix.kroneckerAlgEquiv_symm_apply, kroneckerLinearEquiv_symm_kronecker]

/-- The homomorphism `mapMatrixTensor` is injective when `φ` is. -/
theorem mapMatrixTensor_injective (hφ : Function.Injective φ) :
    Function.Injective (mapMatrixTensor (ι := ι) (ι' := ι') φ) := by
  intro x y h
  have h1 : (Matrix.kroneckerAlgEquiv ι ι' k₀ x).map φ =
      (Matrix.kroneckerAlgEquiv ι ι' k₀ y).map φ :=
    (Matrix.kroneckerAlgEquiv ι ι' k).symm.injective h
  exact (Matrix.kroneckerAlgEquiv ι ι' k₀).injective (Matrix.map_injective hφ h1)

end Matrix

end QuantumGroup
