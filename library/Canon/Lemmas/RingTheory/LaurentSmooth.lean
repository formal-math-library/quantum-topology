/-
Smoothness and coordinates of the algebras of polynomials and Laurent polynomials.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Polynomials tensored with Laurent polynomials

The Laurent polynomials in finitely many variables are smooth over a Noetherian ring, a unit
lifting along a square-zero ideal.  A polynomial algebra in two families of variables tensored with
the monoid algebra of `L` is the monoid algebra of exponents, with one family rescaled by units.

## Main results

* `Algebra.smooth_addMonoidAlgebra_finsupp`: `R[I →₀ ℤ]` is smooth.
* `Algebra.exists_algEquiv_tmul_addMonoidAlgebra`: the monoid algebra of exponents.
-/

open TensorProduct

namespace Algebra

/-- A family of units extends to a homomorphism of the Laurent polynomials. -/
theorem exists_algHom_laurent {R B I : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (u : I → Bˣ) :
    ∃ g : AddMonoidAlgebra R (I →₀ ℤ) →ₐ[R] B,
      ∀ i, g (AddMonoidAlgebra.single (Finsupp.single i 1) 1) = u i := by
  let φ : Multiplicative (I →₀ ℤ) →* B := (Units.coeHom B).comp
    { toFun := fun a => (Multiplicative.toAdd a).prod fun i n => u i ^ n
      map_one' := Finsupp.prod_zero_index
      map_mul' := fun a b => by
        rw [toAdd_mul]
        exact Finsupp.prod_add_index' (fun i => zpow_zero _) fun i n m => zpow_add _ n m }
  refine ⟨AddMonoidAlgebra.lift R B _ φ, fun i => ?_⟩
  simp [φ]

/-- Homomorphisms of the Laurent polynomials that agree on the variables are equal. -/
theorem algHom_ext_laurent {R B I : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {f g : AddMonoidAlgebra R (I →₀ ℤ) →ₐ[R] B}
    (h : ∀ i, f (AddMonoidAlgebra.single (Finsupp.single i 1) 1) =
      g (AddMonoidAlgebra.single (Finsupp.single i 1) 1)) : f = g := by
  have hunit : ∀ (p : I →₀ ℤ), AddMonoidAlgebra.single p (1 : R) *
      AddMonoidAlgebra.single (-p) 1 = 1 := fun p => by
    rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
  have hneg : ∀ p, f (AddMonoidAlgebra.single p 1) = g (AddMonoidAlgebra.single p 1) →
      f (AddMonoidAlgebra.single (-p) 1) = g (AddMonoidAlgebra.single (-p) 1) := fun p hp => by
    have h1 : f (AddMonoidAlgebra.single p 1) * f (AddMonoidAlgebra.single (-p) 1) = 1 := by
      rw [← map_mul, hunit, map_one]
    have h2 : g (AddMonoidAlgebra.single p 1) * g (AddMonoidAlgebra.single (-p) 1) = 1 := by
      rw [← map_mul, hunit, map_one]
    rw [hp] at h1
    exact left_inv_eq_right_inv ((mul_comm _ _).trans h1) h2
  have hadd : ∀ p q, f (AddMonoidAlgebra.single p 1) = g (AddMonoidAlgebra.single p 1) →
      f (AddMonoidAlgebra.single q 1) = g (AddMonoidAlgebra.single q 1) →
      f (AddMonoidAlgebra.single (p + q) 1) = g (AddMonoidAlgebra.single (p + q) 1) :=
    fun p q hp hq => by
      rw [← mul_one (1 : R), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul, hp, hq]
  refine AddMonoidAlgebra.algHom_ext (fun p => ?_) (Subsingleton.elim _ _)
  induction p using Finsupp.induction_linear with
  | zero => rw [← AddMonoidAlgebra.one_def, map_one, map_one]
  | add p q hp hq => exact hadd p q hp hq
  | single i n =>
    induction n using Int.induction_on with
    | zero => rw [Finsupp.single_zero, ← AddMonoidAlgebra.one_def, map_one, map_one]
    | succ n ih => rw [Finsupp.single_add]; exact hadd _ _ ih (h i)
    | pred n ih =>
      rw [show Finsupp.single i (-(n : ℤ) - 1) = Finsupp.single i (-(n : ℤ)) + -Finsupp.single i 1 by
        rw [← Finsupp.single_neg, ← Finsupp.single_add, sub_eq_add_neg]]
      exact hadd _ _ ih (hneg _ (h i))

/-- **The Laurent polynomials in finitely many variables are smooth.** -/
theorem smooth_addMonoidAlgebra_finsupp (R : Type*) [CommRing R] [IsNoetherianRing R]
    (I : Type*) [Finite I] : Algebra.Smooth R (AddMonoidAlgebra R (I →₀ ℤ)) where
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp
    (have : AddMonoid.FG (I →₀ ℤ) := AddGroup.fg_iff_addMonoid_fg.mp
      (Module.Finite.iff_addGroup_fg.mp inferInstance)
    AddMonoidAlgebra.finiteType_of_fg R (I →₀ ℤ))
  formallySmooth := by
    refine FormallySmooth.of_comp_surjective fun B _ _ J hJ f => ?_
    have hu : ∀ i, ∃ u : Bˣ, Ideal.Quotient.mkₐ R J u =
        f (AddMonoidAlgebra.single (Finsupp.single i 1) 1) := by
      intro i
      obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective R J
        (f (AddMonoidAlgebra.single (Finsupp.single i 1) 1))
      obtain ⟨b, hb⟩ := Ideal.Quotient.mkₐ_surjective R J
        (f (AddMonoidAlgebra.single (-Finsupp.single i 1) 1))
      have hab : a * b - 1 ∈ J := by
        rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← Ideal.Quotient.mkₐ_eq_mk R, map_mul, ha, hb,
          ← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, map_one]
        exact map_one f
      have hnil : IsNilpotent (a * b - 1) := ⟨2, by
        have := Ideal.pow_mem_pow hab 2
        rwa [hJ, Ideal.mem_bot] at this⟩
      have h := hnil.isUnit_one_add
      rw [add_sub_cancel] at h
      exact ⟨(isUnit_of_mul_isUnit_left h).unit, ha⟩
    choose u hu using hu
    obtain ⟨g, hg⟩ := exists_algHom_laurent (R := R) u
    exact ⟨g, algHom_ext_laurent (R := R) fun i => by
      show Ideal.Quotient.mkₐ R J (g _) = _
      rw [hg, hu]⟩

/-- **Polynomials in two families of variables tensored with a monoid algebra are the monoid
algebra of exponents**, with the second family rescaled by units. -/
theorem exists_algEquiv_tmul_addMonoidAlgebra {R α β L : Type*} [CommRing R] [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] [AddCommMonoid L] (c : β → Rˣ) :
    ∃ e : (MvPolynomial (α ⊕ β) R ⊗[R] AddMonoidAlgebra R L) ≃ₐ[R]
        AddMonoidAlgebra R ((β → ℕ) × L × (α → ℕ)),
      (∀ a, e (MvPolynomial.X (Sum.inl a) ⊗ₜ 1) =
        AddMonoidAlgebra.single (0, 0, Pi.single a 1) 1) ∧
      (∀ b, e (MvPolynomial.X (Sum.inr b) ⊗ₜ 1) =
        AddMonoidAlgebra.single (Pi.single b 1, 0, 0) (c b : R)) ∧
      ∀ μ, e (1 ⊗ₜ AddMonoidAlgebra.single μ 1) = AddMonoidAlgebra.single (0, μ, 0) 1 := by
  let φ₁ : MvPolynomial (α ⊕ β) R →ₐ[R] AddMonoidAlgebra R ((β → ℕ) × L × (α → ℕ)) :=
    MvPolynomial.aeval (Sum.elim (fun a => AddMonoidAlgebra.single (0, 0, Pi.single a 1) 1)
      fun b => AddMonoidAlgebra.single (Pi.single b 1, 0, 0) (c b : R))
  let φ₂ : AddMonoidAlgebra R L →ₐ[R] AddMonoidAlgebra R ((β → ℕ) × L × (α → ℕ)) :=
    AddMonoidAlgebra.mapDomainAlgHom R R
      ((AddMonoidHom.inr (β → ℕ) (L × (α → ℕ))).comp (AddMonoidHom.inl L (α → ℕ)))
  let φ := Algebra.TensorProduct.lift φ₁ φ₂ fun _ _ => Commute.all _ _
  have hφ₂ : ∀ μ, φ (1 ⊗ₜ AddMonoidAlgebra.single μ 1) =
      AddMonoidAlgebra.single (0, μ, 0) 1 := fun μ => by
    simp [φ, φ₂]
  let t : (β → ℕ) × L × (α → ℕ) → MvPolynomial (α ⊕ β) R ⊗[R] AddMonoidAlgebra R L := fun p =>
    ((∏ b, (((c b)⁻¹ : Rˣ) • MvPolynomial.X (Sum.inr b)) ^ p.1 b) *
      ∏ a, MvPolynomial.X (Sum.inl a) ^ p.2.2 a) ⊗ₜ AddMonoidAlgebra.single p.2.1 1
  let ψ : AddMonoidAlgebra R ((β → ℕ) × L × (α → ℕ)) →ₐ[R]
      MvPolynomial (α ⊕ β) R ⊗[R] AddMonoidAlgebra R L :=
    AddMonoidAlgebra.lift R _ _
      { toFun := fun p => t (Multiplicative.toAdd p)
        map_one' := by simp [t, ← AddMonoidAlgebra.one_def, Algebra.TensorProduct.one_def]
        map_mul' := fun p q => by
          simp only [t, toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add,
            Finset.prod_mul_distrib, Algebra.TensorProduct.tmul_mul_tmul,
            AddMonoidAlgebra.single_mul_single, mul_one]
          congr 1
          ring }
  have hψ : ∀ p a, ψ (AddMonoidAlgebra.single p a) = a • t p := fun p a => by
    simp [ψ]
  have hl : ψ.comp φ = AlgHom.id R _ := by
    refine Algebra.TensorProduct.ext (MvPolynomial.algHom_ext fun i => ?_)
      (AddMonoidAlgebra.algHom_ext (fun μ => ?_) (Subsingleton.elim _ _))
    · obtain a | b := i
      · simp [φ, φ₁, hψ, t, Pi.single_apply, ← AddMonoidAlgebra.one_def]
      · simp [φ, φ₁, hψ, t, Pi.single_apply, ← AddMonoidAlgebra.one_def, smul_tmul',
          Units.smul_def, smul_smul]
    · simp [hφ₂, hψ, t]
  have hr : φ.comp ψ = AlgHom.id R _ := by
    refine AddMonoidAlgebra.algHom_ext (fun p => ?_) (Subsingleton.elim _ _)
    let S : AddSubmonoid ((β → ℕ) × L × (α → ℕ)) :=
      { carrier := {p | φ (ψ (AddMonoidAlgebra.single p 1)) = AddMonoidAlgebra.single p 1}
        zero_mem' := by
          show φ (ψ (AddMonoidAlgebra.single 0 1)) = _
          rw [← AddMonoidAlgebra.one_def, map_one, map_one]
        add_mem' := fun {p q} (hp : _ = _) (hq : _ = _) => by
          show φ (ψ (AddMonoidAlgebra.single (p + q) 1)) = _
          rw [← mul_one (1 : R), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul, hp, hq] }
    suffices p ∈ S from this
    have hb : ∀ b, ((Pi.single b 1, 0, 0) : (β → ℕ) × L × (α → ℕ)) ∈ S := fun b => by
      show φ (ψ _) = _
      simp [φ, φ₁, hψ, t, Pi.single_apply, ← AddMonoidAlgebra.one_def, Units.smul_def]
    have ha : ∀ a, ((0, 0, Pi.single a 1) : (β → ℕ) × L × (α → ℕ)) ∈ S := fun a => by
      show φ (ψ _) = _
      simp [φ, φ₁, hψ, t, Pi.single_apply, ← AddMonoidAlgebra.one_def]
    have hμ : ∀ μ, ((0, μ, 0) : (β → ℕ) × L × (α → ℕ)) ∈ S := fun μ => by
      show φ (ψ _) = _
      simp [hφ₂, hψ, t]
    have hp : p = ∑ b, p.1 b • ((Pi.single b 1, 0, 0) : (β → ℕ) × L × (α → ℕ)) + (0, p.2.1, 0) +
        ∑ a, p.2.2 a • ((0, 0, Pi.single a 1) : (β → ℕ) × L × (α → ℕ)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext b; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.fst_sum, Prod.snd_sum]
      · ext a; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hp]
    exact add_mem (add_mem (sum_mem fun b _ => nsmul_mem (hb b) _) (hμ _))
      (sum_mem fun a _ => nsmul_mem (ha a) _)
  exact ⟨AlgEquiv.ofAlgHom φ ψ hr hl, fun a => by simp [φ, φ₁], fun b => by simp [φ, φ₁], hφ₂⟩

end Algebra
