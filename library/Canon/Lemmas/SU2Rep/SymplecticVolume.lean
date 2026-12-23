import Canon.SU2Rep.SymplecticVolume
import Canon.Lemmas.SU2Rep.Goldman
import Canon.Lemmas.Alexander.FoxCalculus

/-!
# The Goldman pairing and the symplectic density

## The Fox derivatives of the product of commutators

In the free group on `a 0, …, a (g - 1), b 0, …, b (g - 1)` the product
`R = ⁅a 0, b 0⁆ * ⋯ * ⁅a (g - 1), b (g - 1)⁆` has the Fox derivatives
`∂R/∂aᵢ = Cᵢ (1 - aᵢ bᵢ aᵢ⁻¹)` and `∂R/∂bᵢ = Cᵢ (aᵢ - aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹)`, where `Cᵢ` is the product
of the first `i` commutators (`SU2Rep.foxDerivative_commutatorProd_inl`,
`SU2Rep.foxDerivative_commutatorProd_inr`).  Hence the Goldman pairing is the cup product
evaluated on the chain `∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)` (`SU2Rep.goldmanForm_eq_sum_foxRow`).

## The symplectic density does not depend on the parametrisation

For a family `ρ` of representations of `Γ` in `SU(2)` parametrised by `ℝⁿ`, the symplectic
density at the parameter `x` is `√|det (ω (τᵢ, τⱼ))|`, with `ω` the Goldman pairing at `ρ x` and
`τᵢ` the tangents of the family.  Under a reparametrisation `φ` the tangents of `ρ ∘ φ` are the
combinations of the tangents of `ρ` with the entries of the derivative of `φ`
(`SU2Rep.tangentCocycle_comp`), the matrix `(ω (τᵢ, τⱼ))` is multiplied on both sides by the
matrix of the derivative and its transpose, and the density by `|det φ'|`.  By the change of
variables formula the integral of the density of `ρ ∘ φ` over a set is the integral of the
density of `ρ` over its image (`SU2Rep.lintegral_familyDensity_comp`).
-/

namespace SU2Rep

section FoxChain

open Alexander

variable {H : Type*} [Group H]

/-- The free differential of a commutator. -/
theorem foxRow_commutator {α : Type*} [DecidableEq α] (f : FreeGroup α →* H)
    (x y : FreeGroup α) :
    foxRow f (x * y * x⁻¹ * y⁻¹) =
      (1 - MonoidAlgebra.of ℤ H (f (x * y * x⁻¹))) • foxRow f x +
        (MonoidAlgebra.of ℤ H (f x) - MonoidAlgebra.of ℤ H (f (x * y * x⁻¹ * y⁻¹))) •
          foxRow f y := by
  rw [foxRow_mul, foxRow_mul, foxRow_mul, foxRow_inv, foxRow_inv]
  simp only [smul_neg, smul_smul, ← map_mul]
  rw [sub_smul, sub_smul, one_smul]
  abel

variable {g : ℕ}

/-- The product of the first `i + 1` commutators is the product of the first `i` commutators
times the commutator of `a i` and `b i`. -/
theorem commutatorProd_succ {Γ : Type*} [Group Γ] (a b : Fin g → Γ) (i : Fin g) :
    commutatorProd a b ((i : ℕ) + 1) =
      commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹) :=
  prod_take_ofFn_succ _ i

/-- The Fox derivatives of the product of the first `k` commutators with respect to the
generators `aᵢ`. -/
theorem foxRow_commutatorProd_inl (f : FreeGroup (Fin g ⊕ Fin g) →* H) (k : ℕ) (hk : k ≤ g)
    (i : Fin g) :
    foxRow f (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) k) (Sum.inl i) =
      if (i : ℕ) < k then
        MonoidAlgebra.of ℤ H (f (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) i)) -
        MonoidAlgebra.of ℤ H (f (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * FreeGroup.of (Sum.inl i) *
            FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹))
      else 0 := by
  induction k with
  | zero =>
    have h1 : commutatorProd
        (fun j : Fin g => (FreeGroup.of (Sum.inl j) : FreeGroup (Fin g ⊕ Fin g)))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) 0 = 1 := by
      simp [commutatorProd]
    rw [h1, foxRow_one]
    simp
  | succ k ih =>
    have hkg : k < g := by omega
    have ih' := ih (by omega)
    have e := commutatorProd_succ
      (fun j : Fin g => (FreeGroup.of (Sum.inl j) : FreeGroup (Fin g ⊕ Fin g)))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) ⟨k, hkg⟩
    simp only at e
    rw [e, foxRow_mul, Pi.add_apply, Pi.smul_apply, ih', foxRow_commutator, foxRow_of, foxRow_of]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Sum.inl.injEq,
      reduceCtorEq, if_false, mul_zero, add_zero]
    rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
    · have hne : i ≠ ⟨k, hkg⟩ := fun h => by rw [h] at hik; exact lt_irrefl _ hik
      have h1 : (i : ℕ) < k + 1 := by omega
      rw [if_pos hik, if_pos h1, if_neg hne, mul_zero, mul_zero, add_zero]
    · have he : i = ⟨k, hkg⟩ := Fin.ext hik
      have h0 : ¬ (i : ℕ) < k := by omega
      have h1 : (i : ℕ) < k + 1 := by omega
      rw [if_neg h0, if_pos h1, if_pos he, mul_one, zero_add, mul_sub, mul_one, ← map_mul,
        ← map_mul, he]
      simp only [mul_assoc]
    · have hne : i ≠ ⟨k, hkg⟩ := fun h => by rw [h] at hik; exact lt_irrefl _ hik
      have h0 : ¬ (i : ℕ) < k := by omega
      have h1 : ¬ (i : ℕ) < k + 1 := by omega
      rw [if_neg h0, if_neg h1, if_neg hne, mul_zero, mul_zero, add_zero]

/-- The Fox derivatives of the product of the first `k` commutators with respect to the
generators `bᵢ`. -/
theorem foxRow_commutatorProd_inr (f : FreeGroup (Fin g ⊕ Fin g) →* H) (k : ℕ) (hk : k ≤ g)
    (i : Fin g) :
    foxRow f (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) k) (Sum.inr i) =
      if (i : ℕ) < k then
        MonoidAlgebra.of ℤ H (f (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * FreeGroup.of (Sum.inl i))) -
        MonoidAlgebra.of ℤ H (f (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) i * (FreeGroup.of (Sum.inl i) *
            FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹ *
            (FreeGroup.of (Sum.inr i))⁻¹)))
      else 0 := by
  induction k with
  | zero =>
    have h1 : commutatorProd
        (fun j : Fin g => (FreeGroup.of (Sum.inl j) : FreeGroup (Fin g ⊕ Fin g)))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) 0 = 1 := by
      simp [commutatorProd]
    rw [h1, foxRow_one]
    simp
  | succ k ih =>
    have hkg : k < g := by omega
    have ih' := ih (by omega)
    have e := commutatorProd_succ
      (fun j : Fin g => (FreeGroup.of (Sum.inl j) : FreeGroup (Fin g ⊕ Fin g)))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) ⟨k, hkg⟩
    simp only at e
    rw [e, foxRow_mul, Pi.add_apply, Pi.smul_apply, ih', foxRow_commutator, foxRow_of, foxRow_of]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Sum.inr.injEq,
      reduceCtorEq, if_false, mul_zero, zero_add]
    rcases lt_trichotomy (i : ℕ) k with hik | hik | hik
    · have hne : i ≠ ⟨k, hkg⟩ := fun h => by rw [h] at hik; exact lt_irrefl _ hik
      have h1 : (i : ℕ) < k + 1 := by omega
      rw [if_pos hik, if_pos h1, if_neg hne, mul_zero, mul_zero, add_zero]
    · have he : i = ⟨k, hkg⟩ := Fin.ext hik
      have h0 : ¬ (i : ℕ) < k := by omega
      have h1 : (i : ℕ) < k + 1 := by omega
      rw [if_neg h0, if_pos h1, if_pos he, mul_one, zero_add, mul_sub, he]
      simp only [← map_mul]
    · have hne : i ≠ ⟨k, hkg⟩ := fun h => by rw [h] at hik; exact lt_irrefl _ hik
      have h0 : ¬ (i : ℕ) < k := by omega
      have h1 : ¬ (i : ℕ) < k + 1 := by omega
      rw [if_neg h0, if_neg h1, if_neg hne, mul_zero, mul_zero, add_zero]

/-- In the free group on `a 0, …, b (g - 1)`, the Fox derivative of the product `R` of the `g`
commutators with respect to `aᵢ` is `Cᵢ (1 - aᵢ bᵢ aᵢ⁻¹)`, with `Cᵢ` the product of the first
`i` commutators. -/
theorem foxDerivative_commutatorProd_inl (i : Fin g) :
    FreeGroup.foxDerivativeB (Sum.inl i) (MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)) =
      MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
          (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
            (fun j : Fin g => FreeGroup.of (Sum.inr j)) i) *
        (1 - MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
          (FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
            (FreeGroup.of (Sum.inl i))⁻¹)) := by
  have h := foxRow_commutatorProd_inl (MonoidHom.id (FreeGroup (Fin g ⊕ Fin g))) g le_rfl i
  rw [foxRow_apply, if_pos i.2] at h
  simp only [MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply, MonoidHom.id_apply] at h
  rw [h, mul_sub, mul_one, ← map_mul]
  simp only [mul_assoc]

/-- In the free group on `a 0, …, b (g - 1)`, the Fox derivative of the product `R` of the `g`
commutators with respect to `bᵢ` is `Cᵢ (aᵢ - aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹)`, with `Cᵢ` the product of the
first `i` commutators. -/
theorem foxDerivative_commutatorProd_inr (i : Fin g) :
    FreeGroup.foxDerivativeB (Sum.inr i) (MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)) =
      MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
          (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
            (fun j : Fin g => FreeGroup.of (Sum.inr j)) i) *
        (MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g)) (FreeGroup.of (Sum.inl i)) -
          MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
            (FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹ *
              (FreeGroup.of (Sum.inr i))⁻¹)) := by
  have h := foxRow_commutatorProd_inr (MonoidHom.id (FreeGroup (Fin g ⊕ Fin g))) g le_rfl i
  rw [foxRow_apply, if_pos i.2] at h
  simp only [MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply, MonoidHom.id_apply] at h
  rw [h, mul_sub, ← map_mul, ← map_mul]

variable {Γ : Type*} [Group Γ]

/-- The homomorphism of the free group on `a 0, …, b (g - 1)` to `Γ` sends the partial products
of commutators to the partial products of commutators. -/
theorem lift_commutatorProd (a b : Fin g → Γ) (k : ℕ) :
    FreeGroup.lift (Sum.elim a b) (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) k) = commutatorProd a b k := by
  unfold commutatorProd
  rw [map_list_prod, List.map_take, List.map_ofFn]
  congr 3
  funext j
  simp

/-- The Goldman pairing is the sum `foxSum` of the cup product. -/
theorem goldmanForm_eq_foxSum (a b : Fin g → Γ)
    (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u v =
      foxSum a b (fun x y => -((u x * ((ρ x).1 * v y * (ρ x)⁻¹.1)).trace).re) := rfl

/-- The Goldman pairing is the cup product evaluated on the chain of the Fox derivatives of the
product of commutators. -/
theorem goldmanForm_eq_sum_foxRow (a b : Fin g → Γ)
    (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u v = ∑ i : Fin g,
      (Finsupp.linearCombination ℤ (fun x => cupForm ρ u v x (a i))
          (foxRow (FreeGroup.lift (Sum.elim a b))
            (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) (Sum.inl i)).coeff
        + Finsupp.linearCombination ℤ (fun x => cupForm ρ u v x (b i))
          (foxRow (FreeGroup.lift (Sum.elim a b))
            (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) (Sum.inr i)).coeff) := by
  unfold goldmanForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [foxRow_commutatorProd_inl _ g le_rfl i, foxRow_commutatorProd_inr _ g le_rfl i,
    if_pos i.2, if_pos i.2]
  simp only [map_mul, map_inv, lift_commutatorProd, FreeGroup.lift_apply_of, Sum.elim_inl,
    Sum.elim_inr]
  simp [MonoidAlgebra.of_apply, Finsupp.linearCombination_single]
  ring

end FoxChain

section Density

open Matrix MeasureTheory
open scoped ContDiff

variable {Γ : Type*} [Group Γ]

/-- The chain rule for the tangent of a family of representations: the tangent of `ρ ∘ φ` at
`x` in the `i`-th direction is the combination of the tangents of `ρ` at `φ x` with coefficients
the coordinates of the derivative of `φ` at `x` in the `i`-th direction. -/
theorem tangentCocycle_comp {m n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m))
    (hφ : DifferentiableAt ℝ φ x)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) (φ x))
    (i : Fin m) :
    tangentCocycle (fun y => ρ (φ y)) x i =
      ∑ k, (fderiv ℝ φ x (EuclideanSpace.single i 1)) k • tangentCocycle ρ (φ x) k := by
  funext γ
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  unfold tangentCocycle
  simp only [← smul_mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  ext p q
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply]
  have h := fderiv_comp x (hρ γ p q) hφ
  have e : (fun y => (ρ (φ y) γ).1 p q) = (fun y => (ρ y γ).1 p q) ∘ φ := rfl
  rw [e, h, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
    (fderiv ℝ φ x (EuclideanSpace.single i 1))]
  simp [map_sum, map_smul]

/-- The Goldman pairing as a bilinear form on functions. -/
noncomputable def goldmanFormBilin {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (Γ → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] (Γ → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (goldmanForm a b ρ)
    (fun u u' v => by
      show foxSum a b _ = foxSum a b _ + foxSum a b _
      rw [← foxSum_add]
      refine foxSum_congr a b fun x y => ?_
      unfold cupForm
      rw [Pi.add_apply, add_mul, trace_add, Complex.add_re]
      ring)
    (fun t u v => by
      show foxSum a b _ = t • foxSum a b _
      rw [smul_eq_mul, ← foxSum_smul]
      refine foxSum_congr a b fun x y => ?_
      unfold cupForm
      rw [Pi.smul_apply, smul_mul_assoc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
      ring)
    (fun u v v' => by
      show foxSum a b _ = foxSum a b _ + foxSum a b _
      rw [← foxSum_add]
      refine foxSum_congr a b fun x y => ?_
      unfold cupForm
      rw [Pi.add_apply, mul_add, add_mul, mul_add, trace_add, Complex.add_re]
      ring)
    (fun t u v => by
      show foxSum a b _ = t • foxSum a b _
      rw [smul_eq_mul, ← foxSum_smul]
      refine foxSum_congr a b fun x y => ?_
      unfold cupForm
      rw [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, mul_smul_comm, trace_smul,
        Complex.real_smul, Complex.re_ofReal_mul]
      ring)

/-- The value of the bilinear form is the pairing. -/
@[simp]
theorem goldmanFormBilin_apply {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanFormBilin a b ρ u v = goldmanForm a b ρ u v := rfl

/-- The Gram matrix of a bilinear form on the columns of `J` applied to a family of vectors is
`Jᵀ G J`, so its determinant is `(det J)² det G`. -/
theorem det_of_bilin_sum_smul {M : Type*} [AddCommGroup M] [Module ℝ M] {n : ℕ}
    (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (τ : Fin n → M) (J : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun i j => B (∑ k, J k i • τ k) (∑ l, J l j • τ l)).det =
      J.det ^ 2 * (Matrix.of fun i j => B (τ i) (τ j)).det := by
  have e : (Matrix.of fun i j => B (∑ k, J k i • τ k) (∑ l, J l j • τ l)) =
      Jᵀ * (Matrix.of fun i j => B (τ i) (τ j)) * J := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- The determinant of the matrix of pairings of the tangents of a reparametrised family. -/
theorem det_goldmanForm_tangentCocycle_comp {g n : ℕ} (a b : Fin g → Γ)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (hφ : DifferentiableAt ℝ φ x)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) (φ x)) :
    (Matrix.of fun i j => goldmanForm a b (ρ (φ x))
        (tangentCocycle (fun y => ρ (φ y)) x i) (tangentCocycle (fun y => ρ (φ y)) x j)).det =
      (fderiv ℝ φ x).det ^ 2 * (Matrix.of fun i j => goldmanForm a b (ρ (φ x))
        (tangentCocycle ρ (φ x) i) (tangentCocycle ρ (φ x) j)).det := by
  have hJ : (fderiv ℝ φ x).det =
      (Matrix.of fun k i => (fderiv ℝ φ x (EuclideanSpace.single i 1)) k).det := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    refine congrArg Matrix.det ?_
    ext k i
    simp [LinearMap.toMatrix_apply]
  have key := det_of_bilin_sum_smul (goldmanFormBilin a b (ρ (φ x)))
    (fun k => tangentCocycle ρ (φ x) k)
    (Matrix.of fun k i => (fderiv ℝ φ x (EuclideanSpace.single i 1)) k)
  simp only [goldmanFormBilin_apply, Matrix.of_apply] at key
  rw [hJ, ← key]
  refine congrArg Matrix.det ?_
  ext i j
  simp only [Matrix.of_apply]
  rw [tangentCocycle_comp ρ φ x hφ hρ i, tangentCocycle_comp ρ φ x hφ hρ j]

/-- The density of the volume of the Goldman form in the coordinates of a family `ρ` of
representations parametrised by `ℝⁿ`, for any two families `a`, `b`: at the parameter `x` it is
`√|det (ω (τᵢ, τⱼ))|`, where `ω` is the form `goldmanForm a b (ρ x)` and `τᵢ = (∂ρ/∂xᵢ) ρ⁻¹` are
the tangents of the family, as functions.  For standard generators and a differentiable family it
is the symplectic density of the tangent crossed homomorphisms
(`SU2Rep.symplecticDensity_eq_familyDensity`). -/
noncomputable def familyDensity {g n : ℕ} (a b : Fin g → Γ)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt |Matrix.det (Matrix.of fun i j : Fin n =>
    goldmanForm a b (ρ x) (tangentCocycle ρ x i) (tangentCocycle ρ x j))|

/-- The symplectic density of a reparametrised family is the density of the family times the
absolute value of the determinant of the derivative of the reparametrisation. -/
theorem familyDensity_comp {g n : ℕ} (a b : Fin g → Γ)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (hφ : DifferentiableAt ℝ φ x)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) (φ x)) :
    familyDensity a b (fun y => ρ (φ y)) x =
      |(fderiv ℝ φ x).det| * familyDensity a b ρ (φ x) := by
  unfold familyDensity
  rw [det_goldmanForm_tangentCocycle_comp a b ρ φ x hφ hρ, abs_mul, abs_pow,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _)]

/-- The integral of the symplectic density of a reparametrised family over a set is the
integral of the density of the family over the image of the set. -/
theorem lintegral_familyDensity_comp {g n : ℕ} (a b : Fin g → Γ)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : MeasurableSet W)
    (hφ : ∀ x ∈ W, DifferentiableAt ℝ φ x) (hinj : Set.InjOn φ W)
    (hρ : ∀ x ∈ W, ∀ (γ : Γ) (p q : Fin 2),
      DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) (φ x)) :
    ∫⁻ x in W, ENNReal.ofReal (familyDensity a b (fun y => ρ (φ y)) x) =
      ∫⁻ y in φ '' W, ENNReal.ofReal (familyDensity a b ρ y) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hW
    (fun x hx => (hφ x hx).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hW fun x hx => ?_
  rw [familyDensity_comp a b ρ φ x (hφ x hx) (hρ x hx),
    ENNReal.ofReal_mul (abs_nonneg _)]

/-- If a measure on the irreducible locus is given by the symplectic density in the
parametrisation `ρ` on `V`, then it is given by the symplectic density of `ρ ∘ φ` on every
measurable set on which `φ` is differentiable and injective with values in `V`. -/
theorem measure_eq_lintegral_comp {g n : ℕ} (a b : Fin g → Γ)
    [MeasurableSpace ↥(irreducibleLocus Γ)] (ν : Measure ↥(irreducibleLocus Γ))
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (V : Set (EuclideanSpace ℝ (Fin n)))
    (hρ : ∀ x ∈ V, ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x)
    (hν : ∀ W : Set (EuclideanSpace ℝ (Fin n)), W ⊆ V → MeasurableSet W →
      ν {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)} =
        ∫⁻ x in W, ENNReal.ofReal (familyDensity a b ρ x))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : MeasurableSet W)
    (hφ : ∀ x ∈ W, DifferentiableAt ℝ φ x) (hinj : Set.InjOn φ W) (hmaps : Set.MapsTo φ W V) :
    ν {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ (φ x))} =
      ∫⁻ x in W, ENNReal.ofReal (familyDensity a b (fun y => ρ (φ y)) x) := by
  have hset : {c : ↥(irreducibleLocus Γ) | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ (φ x))} =
      {c : ↥(irreducibleLocus Γ) | ∃ y ∈ φ '' W, (c : RepSpace Γ) = RepSpace.mk (ρ y)} := by
    ext c
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨φ x, Set.mem_image_of_mem φ hx, h⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
      exact ⟨x, hx, h⟩
  have hcont : ContinuousOn φ W := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  rw [hset, hν (φ '' W) hmaps.image_subset (hW.image_of_continuousOn_injOn hcont hinj)]
  exact (lintegral_familyDensity_comp a b ρ φ hW hφ hinj
    fun x hx => hρ (φ x) (hmaps hx)).symm

/-- In Darboux coordinates, that is, when the matrix of pairings of the tangents is a diagonal of
blocks with rows `(0, 1)` and `(-1, 0)` after a pairing `e` of the parameters, the symplectic
density is `1`. -/
theorem familyDensity_of_darboux {g n m : ℕ} (a b : Fin g → Γ)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (e : Fin 2 × Fin m ≃ Fin n)
    (h : ∀ i j : Fin 2 × Fin m,
      goldmanForm a b (ρ x) (tangentCocycle ρ x (e i)) (tangentCocycle ρ x (e j)) =
        if i.2 = j.2 then (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i.1 j.1 else 0) :
    familyDensity a b ρ x = 1 := by
  unfold familyDensity
  have hsub : (Matrix.of fun i j : Fin n => goldmanForm a b (ρ x) (tangentCocycle ρ x i)
      (tangentCocycle ρ x j)).submatrix e e =
      Matrix.blockDiagonal fun _ : Fin m => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, h i j, Matrix.blockDiagonal_apply]
  have hdet : (Matrix.of fun i j : Fin n => goldmanForm a b (ρ x) (tangentCocycle ρ x i)
      (tangentCocycle ρ x j)).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_blockDiagonal]
    simp [Matrix.det_fin_two_of]
  rw [hdet, abs_one, Real.sqrt_one]

/-! ### Standard generators in genus at most one -/

/-- When each `a j` commutes with `b j`, the partial products of the commutators are `1`. -/
theorem commutatorProd_eq_one_of_commute {g : ℕ} (a b : Fin g → Γ)
    (h : ∀ j, a j * b j = b j * a j) (k : ℕ) : commutatorProd a b k = 1 := by
  unfold commutatorProd
  have e : (fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹) = fun _ => 1 := by
    funext j
    rw [h j, mul_inv_cancel_right, mul_inv_cancel]
  rw [e]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨_, rfl⟩ := (List.mem_ofFn' _ _).mp (List.mem_of_mem_take hx)
  rfl

/-- Standard generators generate the group. -/
theorem IsStandardGenerators.closure_eq_top {g : ℕ} {a b : Fin g → Γ}
    (h : IsStandardGenerators a b) : Subgroup.closure (Set.range a ∪ Set.range b) = ⊤ := by
  have h1 := FreeGroup.lift_surjective_iff_closure_range_eq_top.mp h.1
  rwa [Set.Sum.elim_range] at h1

/-- The product of the commutators of standard generators is `1`. -/
theorem IsStandardGenerators.commutatorProd_eq_one {g : ℕ} {a b : Fin g → Γ}
    (h : IsStandardGenerators a b) : commutatorProd a b g = 1 := by
  have hmem : commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g ∈ (FreeGroup.lift (Sum.elim a b)).ker := by
    rw [h.2]
    exact Subgroup.subset_normalClosure (Set.mem_singleton _)
  rw [MonoidHom.mem_ker, lift_commutatorProd] at hmem
  exact hmem

/-- The product of the commutators of standard generators is `1`, as a product over a list. -/
theorem IsStandardGenerators.prod_ofFn_eq_one {g : ℕ} {a b : Fin g → Γ}
    (h : IsStandardGenerators a b) :
    (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1 := by
  rw [← prod_take_ofFn_self]
  exact h.commutatorProd_eq_one

/-- The generators of a group presented by `2 g` generators and the product of their
commutators are standard generators. -/
theorem isStandardGenerators_presentedGroup (g : ℕ) :
    IsStandardGenerators
      (fun j : Fin g => (PresentedGroup.of (Sum.inl j) : PresentedGroup
        {commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g}))
      (fun j : Fin g => PresentedGroup.of (Sum.inr j)) := by
  have e : FreeGroup.lift (Sum.elim
      (fun j : Fin g => (PresentedGroup.of (Sum.inl j) : PresentedGroup
        {commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g}))
      (fun j : Fin g => PresentedGroup.of (Sum.inr j))) = PresentedGroup.mk _ := by
    ext (j | j) <;> simp [PresentedGroup.of]
  refine ⟨?_, ?_⟩
  · rw [e]
    exact PresentedGroup.mk_surjective _
  · rw [e]
    exact QuotientGroup.ker_mk' _

/-- A group with standard generators of genus at most one is commutative. -/
theorem IsStandardGenerators.mul_comm_of_le_one {g : ℕ} (hg : g ≤ 1) {a b : Fin g → Γ}
    (h : IsStandardGenerators a b) (x y : Γ) : x * y = y * x := by
  have hc : ∀ x ∈ Set.range a ∪ Set.range b, ∀ y ∈ Set.range a ∪ Set.range b,
      x * y = y * x := by
    have hab : ∀ i j : Fin g, a i * b j = b j * a i := by
      intro i j
      have hi : i = ⟨0, i.pos⟩ := Fin.ext (by have := i.2; omega)
      have hj : j = ⟨0, i.pos⟩ := Fin.ext (by have := j.2; omega)
      have h1 : g = 1 := by have := i.2; omega
      subst h1
      have h2 := h.commutatorProd_eq_one
      have e : commutatorProd a b 1 =
          commutatorProd a b 0 * (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹) :=
        commutatorProd_succ a b (0 : Fin 1)
      have h3 : commutatorProd a b 0 = 1 := prod_take_ofFn_zero _
      rw [e, h3, one_mul] at h2
      have hi0 : i = 0 := Subsingleton.elim _ _
      have hj0 : j = 0 := Subsingleton.elim _ _
      rw [hi0, hj0]
      calc a 0 * b 0 = a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * b 0 * a 0 := by group
        _ = b 0 * a 0 := by rw [h2, one_mul]
    have haa : ∀ i j : Fin g, a i = a j ∧ b i = b j := by
      intro i j
      have : i = j := Fin.ext (by have := i.2; have := j.2; omega)
      rw [this]
      exact ⟨rfl, rfl⟩
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) y (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · rw [(haa i j).1]
    · exact hab i j
    · exact (hab j i).symm
    · rw [(haa i j).2]
  have hx : x ∈ Subgroup.closure (Set.range a ∪ Set.range b) := by rw [h.closure_eq_top]; trivial
  have hy : y ∈ Subgroup.closure (Set.range a ∪ Set.range b) := by rw [h.closure_eq_top]; trivial
  have := (Subgroup.isMulCommutative_closure hc).is_comm.comm
    (⟨x, hx⟩ : Subgroup.closure (Set.range a ∪ Set.range b)) ⟨y, hy⟩
  exact congrArg Subtype.val this

/-- The tangent of a family of representations, differentiable at the parameter, is a crossed
homomorphism. -/
theorem tangentCocycle_mem_cocycles {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) (i : Fin n) :
    tangentCocycle ρ x i ∈ cocycles (ρ x) :=
  (mem_cocycles_iff _).mpr ⟨fun γ => of_fderiv_mul_inv_mem_su2 (U := fun y => ρ y γ) (hρ γ) _,
    fun γ δ => of_fderiv_map_mul_inv ρ hρ (EuclideanSpace.single i 1) γ δ⟩

/-- The symplectic density of a family of crossed homomorphisms that are the tangents of a
family of representations is the density of the family. -/
theorem symplecticDensity_eq_familyDensity {g n : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (τ : Fin n → cocycles (ρ x))
    (hτ : ∀ i, (τ i : Γ → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle ρ x i) :
    symplecticDensity hab (ρ x) τ = familyDensity a b ρ x := by
  unfold symplecticDensity familyDensity goldmanPairing
  simp only [hτ]

/-- The condition of the symplectic volume in terms of the density of the families: the group
has standard generators, and for all of them the measure of every set of classes parametrised
injectively by a smooth family of irreducible representations is the integral of the density of
the family. -/
theorem isSymplecticVolume_iff (g : ℕ) [MeasurableSpace ↥(irreducibleLocus Γ)]
    [BorelSpace ↥(irreducibleLocus Γ)] (ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)) :
    IsSymplecticVolume g ν ↔
      (∃ a b : Fin g → Γ, IsStandardGenerators a b) ∧
        ∀ a b : Fin g → Γ, IsStandardGenerators a b →
          ∀ (V : Set (EuclideanSpace ℝ (Fin (6 * g - 6))))
            (ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ),
            IsOpen V →
            (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) →
            (∀ x ∈ V, IsIrreducible (ρ x)) →
            Set.InjOn (fun x => RepSpace.mk (ρ x)) V →
            ∀ W : Set (EuclideanSpace ℝ (Fin (6 * g - 6))), W ⊆ V → MeasurableSet W →
              ν {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)} =
                ∫⁻ x in W, ENNReal.ofReal (familyDensity a b ρ x) := by
  classical
  constructor
  · rintro ⟨hex, h⟩
    refine ⟨hex, fun a b hab V ρ hV hρ hirr hinj W hWV hW => ?_⟩
    have hd : ∀ x ∈ V, ∀ (γ : Γ) (p q : Fin 2),
        DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x := fun x hx γ p q =>
      ((hρ γ p q).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
    set τ : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) → cocycles (ρ x) :=
      fun x i => if hx : tangentCocycle ρ x i ∈ cocycles (ρ x) then ⟨_, hx⟩ else 0 with hτdef
    have hτ : ∀ x ∈ V, ∀ i, (τ x i : Γ → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle ρ x i := by
      intro x hx i
      simp only [hτdef, dif_pos (tangentCocycle_mem_cocycles ρ (hd x hx) i)]
    rw [h a b hab V ρ τ hV hρ hirr hinj hτ W hWV hW]
    exact MeasureTheory.setLIntegral_congr_fun hW fun x hx => by
      rw [symplecticDensity_eq_familyDensity hab ρ x (τ x) (hτ x (hWV hx))]
  · rintro ⟨hex, h⟩
    refine ⟨hex, fun a b hab V ρ τ hV hρ hirr hinj hτ W hWV hW => ?_⟩
    rw [h a b hab V ρ hV hρ hirr hinj W hWV hW]
    exact MeasureTheory.setLIntegral_congr_fun hW fun x hx => by
      rw [symplecticDensity_eq_familyDensity hab ρ x (τ x) (hτ x (hWV hx))]

end Density

end SU2Rep
