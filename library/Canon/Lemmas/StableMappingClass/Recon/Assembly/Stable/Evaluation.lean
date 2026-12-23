/-
Evaluation of polynomials at classes of even degree.
-/
import Canon.Lemmas.SingularCohomology.GysinPolynomial
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Cross

/-!
# Evaluation at even classes

A class of even degree commutes with every class, so polynomials may be evaluated at such classes;
a weighted homogeneous polynomial gives a homogeneous class.

## Main definitions

* `StableMappingClass.Recon.evenAeval v hv`: evaluation at the classes `v i` of degree `2 w i`.
* `StableMappingClass.Recon.IsInjectiveUpTo w Φ j`, `IsGeneratedAt w Φ j`: the values are
  independent up to weight `j`, and span in weight `j`.

## Main results

* `StableMappingClass.Recon.isPureDegree_evenAeval`: the degree of a value.
* `StableMappingClass.Recon.eq_zero_of_cross`: independence on a product.
-/

open DirectSum AlgebraicTopology StableMappingClass.Moduli MvPolynomial

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {σ τ : Type*}

/-- A class of even degree is central. -/
theorem mem_center_of_isPureDegree {k : ℕ} {x : ComplexCohomology X}
    (hx : IsPureDegree (2 * k) x) : x ∈ Subalgebra.center ℂ (ComplexCohomology X) := by
  obtain ⟨a, rfl⟩ := hx
  refine Subalgebra.mem_center_iff.2 fun b => ?_
  rw [ComplexCohomology.of, DirectSum.lof_eq_of]
  exact (commute_of_even ℂ (even_two_mul k) a b).eq.symm

variable {w : σ → ℕ}

/-- Evaluation of polynomials at classes of degree twice their weights. -/
def evenAeval (v : σ → ComplexCohomology X) (hv : ∀ i, IsPureDegree (2 * w i) (v i)) :
    MvPolynomial σ ℂ →ₐ[ℂ] ComplexCohomology X :=
  (Subalgebra.center ℂ (ComplexCohomology X)).val.comp
    (aeval fun i => ⟨v i, mem_center_of_isPureDegree (hv i)⟩)

/-- The value at a variable. -/
theorem evenAeval_X (v : σ → ComplexCohomology X) (hv : ∀ i, IsPureDegree (2 * w i) (v i)) (i : σ) :
    evenAeval v hv (MvPolynomial.X i) = v i := by
  simp [evenAeval]

/-- A weighted homogeneous polynomial has a homogeneous value. -/
theorem isPureDegree_evenAeval (v : σ → ComplexCohomology X)
    (hv : ∀ i, IsPureDegree (2 * w i) (v i)) {j : ℕ} {P : MvPolynomial σ ℂ}
    (hP : IsWeightedHomogeneous w P j) : IsPureDegree (2 * j) (evenAeval v hv P) := by
  classical
  have hmon : ∀ (d : σ →₀ ℕ) (c : ℂ),
      IsPureDegree (2 * Finsupp.weight w d) (evenAeval v hv (monomial d c)) := fun d => by
    induction d using Finsupp.induction with
    | zero =>
      intro c
      obtain ⟨a₁, ha₁⟩ := isPureDegree_one (X := X)
      refine ⟨c • a₁, ?_⟩
      have h1 : (MvPolynomial.monomial 0 c : MvPolynomial σ ℂ) = algebraMap ℂ _ c := rfl
      rw [h1, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      rw [ha₁, ← map_smul]
      rfl
    | single_add i m d hi hm ih =>
      intro c
      have hs : IsPureDegree (2 * (m * w i)) (evenAeval v hv (MvPolynomial.X i) ^ m) := by
        rw [evenAeval_X]
        exact mul_left_comm 2 m (w i) ▸ (hv i).pow m
      rw [monomial_single_add, map_mul, map_pow, map_add, Finsupp.weight_single, smul_eq_mul,
        mul_add]
      exact hs.mul (ih c)
  have hcomp : ∀ d ∈ P.support, ∃ a, evenAeval v hv (monomial d (coeff d P)) =
      ComplexCohomology.of (2 * j) a := fun d hd => by
    have h := hmon d (coeff d P)
    rwa [hP (mem_support_iff.1 hd)] at h
  choose! a ha using hcomp
  refine ⟨∑ d ∈ P.support, a d, ?_⟩
  rw [map_sum]
  conv_lhs => rw [P.as_sum, map_sum]
  exact Finset.sum_congr rfl ha

/-- The values are independent up to the weight `j`. -/
def IsInjectiveUpTo (w : σ → ℕ) (Φ : MvPolynomial σ ℂ →ₐ[ℂ] ComplexCohomology X) (j : ℕ) : Prop :=
  ∀ i ≤ j, ∀ P, IsWeightedHomogeneous w P i → Φ P = 0 → P = 0

/-- The values of weight `j` give all classes of degree `2 j`. -/
def IsGeneratedAt (w : σ → ℕ) (Φ : MvPolynomial σ ℂ →ₐ[ℂ] ComplexCohomology X) (j : ℕ) : Prop :=
  ∀ x, IsPureDegree (2 * j) x → ∃ P, IsWeightedHomogeneous w P j ∧ Φ P = x

variable {w' : τ → ℕ}

/-- The monomials up to the weight `j` have independent values. -/
theorem linearIndependent_monomial {Φ : MvPolynomial τ ℂ →ₐ[ℂ] ComplexCohomology Y} {j : ℕ}
    (hdeg : ∀ i P, IsWeightedHomogeneous w' P i → IsPureDegree (2 * i) (Φ P))
    (hΦ : IsInjectiveUpTo w' Φ j) (s : Finset (τ →₀ ℕ))
    (hs : ∀ e ∈ s, Finsupp.weight w' e ≤ j) :
    LinearIndependent ℂ fun e : s => Φ (monomial e.1 1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc e
  have hmon : ∀ e' : s, IsWeightedHomogeneous w' (monomial e'.1 (1 : ℂ)) (Finsupp.weight w' e'.1) :=
    fun e' => isWeightedHomogeneous_monomial w' _ 1 rfl
  let i := Finsupp.weight w' e.1
  let Q : MvPolynomial τ ℂ :=
    ∑ e' : s, if Finsupp.weight w' e'.1 = i then c e' • monomial e'.1 (1 : ℂ) else 0
  have hQ : IsWeightedHomogeneous w' Q i := IsWeightedHomogeneous.sum _ _ _ fun e' _ => by
    split_ifs with h
    · exact (weightedHomogeneousSubmodule ℂ w' i).smul_mem _ (h ▸ hmon e')
    · exact isWeightedHomogeneous_zero ℂ w' i
  have h0 : Φ Q = 0 := by
    have h := congrArg (degreePart Y (2 * i)) hc
    rw [map_sum, map_zero] at h
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun e' _ => ?_) h
    rw [map_smul, (hdeg _ _ (hmon e')).degreePart_eq, apply_ite Φ, map_zero, map_smul]
    by_cases he' : Finsupp.weight w' e'.1 = i
    · rw [if_pos he', if_pos (by rw [he'])]
    · rw [if_neg he', if_neg (by omega), smul_zero]
  have hcoeff := congrArg (coeff e.1) (hΦ i (hs e.1 e.2) Q hQ h0)
  rw [coeff_sum, coeff_zero, Finset.sum_eq_single e] at hcoeff
  · simpa [i] using hcoeff
  · intro e' _ hne
    split_ifs with h
    · rw [coeff_smul, coeff_monomial, if_neg fun h' => hne (Subtype.ext h'), smul_zero]
    · exact coeff_zero e.1
  · simp

/-- **Independence on a product**: independent values on the factors give independent values of
the polynomials in both sets of variables. -/
theorem eq_zero_of_cross {Φ : MvPolynomial σ ℂ →ₐ[ℂ] ComplexCohomology X}
    {Φ' : MvPolynomial τ ℂ →ₐ[ℂ] ComplexCohomology Y}
    {Ψ : MvPolynomial (σ ⊕ τ) ℂ →ₐ[ℂ] ComplexCohomology (X × Y)}
    (hl : ∀ i, Ψ (MvPolynomial.X (Sum.inl i)) =
      ComplexCohomology.pullback (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))
        (Φ (MvPolynomial.X i)))
    (hr : ∀ i, Ψ (MvPolynomial.X (Sum.inr i)) =
      ComplexCohomology.pullback (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))
        (Φ' (MvPolynomial.X i))) {j : ℕ} (hΦ : IsInjectiveUpTo w Φ j)
    (hdeg : ∀ i P, IsWeightedHomogeneous w' P i → IsPureDegree (2 * i) (Φ' P))
    (hΦ' : IsInjectiveUpTo w' Φ' j) {Q : MvPolynomial (σ ⊕ τ) ℂ}
    (hQ : IsWeightedHomogeneous (Sum.elim w w') Q j) (h : Ψ Q = 0) : Q = 0 := by
  classical
  have hl' : ∀ A : MvPolynomial σ ℂ, Ψ (rename Sum.inl A) =
      ComplexCohomology.pullback (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (Φ A) := fun A =>
    AlgHom.congr_fun (φ₁ := Ψ.comp (rename Sum.inl))
      (φ₂ := (ComplexCohomology.pullback _).comp Φ)
      (MvPolynomial.algHom_ext fun i =>
        (congrArg Ψ (rename_X Sum.inl i)).trans (hl i)) A
  have hr' : ∀ A : MvPolynomial τ ℂ, Ψ (rename Sum.inr A) =
      ComplexCohomology.pullback (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (Φ' A) := fun A =>
    AlgHom.congr_fun (φ₁ := Ψ.comp (rename Sum.inr))
      (φ₂ := (ComplexCohomology.pullback _).comp Φ')
      (MvPolynomial.algHom_ext fun i =>
        (congrArg Ψ (rename_X Sum.inr i)).trans (hr i)) A
  let F := Finsupp.sumFinsuppEquivProdFinsupp (α := σ) (β := τ) (γ := ℕ)
  have hd : ∀ d : σ ⊕ τ →₀ ℕ,
      d = Finsupp.mapDomain Sum.inl (F d).1 + Finsupp.mapDomain Sum.inr (F d).2 := fun d => by
    refine Finsupp.ext fun x => ?_
    rw [Finsupp.add_apply]
    rcases x with x | x
    · rw [Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
      rfl
    · rw [Finsupp.mapDomain_apply Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
      rfl
  have hsplit : ∀ (d : σ ⊕ τ →₀ ℕ) (c : ℂ), monomial d c =
      rename Sum.inl (monomial (F d).1 c) * rename Sum.inr (monomial (F d).2 (1 : ℂ)) :=
    fun d c => by
      rw [rename_monomial, rename_monomial, monomial_mul, mul_one]
      exact congrArg (monomial · c) (hd d)
  have hwt : ∀ d ∈ Q.support,
      Finsupp.weight w (F d).1 + Finsupp.weight w' (F d).2 = j := fun d hmem => by
    rw [← hQ (mem_support_iff.1 hmem)]
    conv_rhs => rw [hd d, map_add]
    exact congrArg₂ (· + ·)
      (Finsupp.linearCombination_mapDomain (v' := Sum.elim w w') ℕ Sum.inl (F d).1).symm
      (Finsupp.linearCombination_mapDomain (v' := Sum.elim w w') ℕ Sum.inr (F d).2).symm
  let s := Q.support.image fun d => (F d).2
  let A : (τ →₀ ℕ) → MvPolynomial σ ℂ := fun e =>
    ∑ d ∈ Q.support with (F d).2 = e, monomial (F d).1 (coeff d Q)
  have hQA : Q = ∑ e ∈ s, rename Sum.inl (A e) * rename Sum.inr (monomial e (1 : ℂ)) := by
    conv_lhs => rw [Q.as_sum]
    rw [← Finset.sum_fiberwise_of_maps_to fun d hd => Finset.mem_image_of_mem (fun d => (F d).2) hd]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hsplit, (Finset.mem_filter.1 hd).2]
  have hse : ∀ e ∈ s, Finsupp.weight w' e ≤ j := fun e he => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 he
    have := hwt d hd
    omega
  have key : ∀ e : s, Φ (A e.1) = 0 := by
    refine eq_zero_of_sum_cross_eq_zero (linearIndependent_monomial hdeg hΦ' s hse) ?_
    rw [hQA, map_sum] at h
    rw [Finset.sum_coe_sort s fun e =>
      ComplexCohomology.pullback (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (Φ (A e)) *
        ComplexCohomology.pullback (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))
          (Φ' (monomial e 1)), ← h]
    exact Finset.sum_congr rfl fun e _ => by rw [map_mul, hl', hr']
  rw [hQA]
  refine Finset.sum_eq_zero fun e he => ?_
  have hA : IsWeightedHomogeneous w (A e) (j - Finsupp.weight w' e) :=
    IsWeightedHomogeneous.sum _ _ _ fun d hd => isWeightedHomogeneous_monomial w _ _ (by
      have := hwt d (Finset.mem_filter.1 hd).1
      rw [(Finset.mem_filter.1 hd).2] at this
      omega)
  rw [hΦ _ (Nat.sub_le _ _) _ hA (key ⟨e, he⟩), map_zero, zero_mul]

end StableMappingClass.Recon
