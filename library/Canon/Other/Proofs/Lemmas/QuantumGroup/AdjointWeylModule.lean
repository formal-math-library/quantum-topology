import Canon.Other.Proofs.Lemmas.QuantumGroup.AdjointCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylFiltrationCharacter

/-!
# Weight spaces of the adjoint Weyl module

At every parameter the Weyl module of the highest root of a simply-laced datum has lines as its
weight spaces at the roots, a weight space of dimension the rank at zero, spanned by the images of
the simple root spaces under the `F i`, and no other weights. The `E j` and `F i` act on the simple
root lines through the rule of the adjoint representation.

## Main statements

* `Canon.LusztigSpecialisation.finrank_weightSpace_adjoint_simple`
* `Canon.LusztigSpecialisation.weightSpace_adjoint_eq_bot`
* `Canon.LusztigSpecialisation.exists_eq_sum_dividedF_smul_of_mem_zero`
-/

noncomputable section

open Finsupp Module

namespace Canon.LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {θ : I →₀ ℤ} {n : I → ℕ}

/-- The multiplicities of the adjoint Weyl module are the coefficients of the adjoint character. -/
lemma finrank_weightSpace_adjoint (hD : D.IsFiniteType) (hd : ∀ i, D.d i = 1)
    (hθ : D.IsHighestRoot θ)
    (hmin : ∀ η : I →₀ ℤ, η ≤ θ → (∀ i, 0 ≤ D.rootLattice.coroot i η) → η = 0 ∨ η = θ)
    (hn : D.weightLattice.rootHom θ = fun i => (n i : ℤ)) (μ : I → ℤ) :
    (finrank k (weightSpace D ζ (WeylModule D ζ n) μ) : ℤ) = hD.adjointCharacter.coeff μ := by
  have := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := n) hD
  rw [← formalCharacter_coeff, formalCharacter_weylModule hD, ← hn,
    (hD.isWeylCharacter_adjointCharacter hd hθ hmin).weylCharacter_eq]

variable (hD : D.IsFiniteType) (hd : ∀ i, D.d i = 1) (hθ : D.IsHighestRoot θ)
  (hmin : ∀ η : I →₀ ℤ, η ≤ θ → (∀ i, 0 ≤ D.rootLattice.coroot i η) → η = 0 ∨ η = θ)
  (hn : D.weightLattice.rootHom θ = fun i => (n i : ℤ))

include hD hd hθ hmin hn

/-- The zero weight space has dimension the rank. -/
lemma finrank_weightSpace_adjoint_zero :
    finrank k (weightSpace D ζ (WeylModule D ζ n) 0) = Fintype.card I := by
  classical
  have h := finrank_weightSpace_adjoint (k := k) (ζ := ζ) hD hd hθ hmin hn 0
  rw [CartanDatum.IsFiniteType.adjointCharacter, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_eq_zero fun β hβ => ?_] at h
  · simpa using h
  · have h0 : D.weightLattice.rootHom β ≠ 0 := fun e =>
      CartanDatum.ne_zero_of_mem_positiveRoots (hD.finite_positiveRoots.mem_toFinset.1 hβ)
        (hD.eq_zero_of_rootHom_eq_zero e)
    simp [Ne.symm h0, h0]

/-- A simple root is a weight of multiplicity one. -/
lemma finrank_weightSpace_adjoint_simple (i : I) :
    finrank k (weightSpace D ζ (WeylModule D ζ n) (D.weightLattice.root i)) = 1 := by
  classical
  have e : D.weightLattice.root i = D.weightLattice.rootHom (single i 1) := by simp
  have h := finrank_weightSpace_adjoint (k := k) (ζ := ζ) hD hd hθ hmin hn
    (D.weightLattice.root i)
  have h0 : (0 : I → ℤ) ≠ D.weightLattice.rootHom (single i 1) := fun e' =>
    single_ne_zero.2 one_ne_zero (hD.eq_zero_of_rootHom_eq_zero e'.symm)
  rw [CartanDatum.IsFiniteType.adjointCharacter, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem (single i 1)
      (hD.finite_positiveRoots.mem_toFinset.2 (D.single_one_mem_positiveRoots i))
      (fun β hβ hne => ?_), e] at h
  · have h1 : -D.weightLattice.rootHom (single i 1) ≠ D.weightLattice.rootHom (single i 1) :=
      fun e' => single_ne_zero.2 one_ne_zero (hD.eq_zero_of_rootHom_eq_zero
        (x := single i 1) (funext fun j => by
          have := congrFun e' j
          simp only [Pi.neg_apply] at this
          simp only [Pi.zero_apply]
          omega))
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      single_eq_same, single_eq_of_ne' h0, single_eq_of_ne' h1, smul_zero, zero_add,
      add_zero] at h
    rw [e]
    exact_mod_cast h
  · have hβ' := hD.finite_positiveRoots.mem_toFinset.1 hβ
    have h1 : D.weightLattice.rootHom β ≠ D.weightLattice.rootHom (single i 1) := fun e' =>
      hne (hD.rootHom_injective e')
    have h2 : -D.weightLattice.rootHom β ≠ D.weightLattice.rootHom (single i 1) := fun e' => by
      rw [← map_neg] at e'
      have := DFunLike.congr_fun (hD.rootHom_injective e') i
      have := hβ'.2 i
      rw [Finsupp.neg_apply, single_eq_same] at *
      simp only [Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply]
    rw [e, single_eq_of_ne' h1, single_eq_of_ne' h2, add_zero]

/-- A non-zero element of the root lattice of squared length other than two is not a weight. -/
lemma weightSpace_adjoint_eq_bot {x : I →₀ ℤ} (hx : x ≠ 0) (hxx : D.form x x ≠ 2) :
    weightSpace D ζ (WeylModule D ζ n) (D.weightLattice.rootHom x) = ⊥ := by
  classical
  have := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := n) hD
  have h := finrank_weightSpace_adjoint (k := k) (ζ := ζ) hD hd hθ hmin hn
    (D.weightLattice.rootHom x)
  have h0 : (0 : I → ℤ) ≠ D.weightLattice.rootHom x := fun e =>
    hx (hD.eq_zero_of_rootHom_eq_zero e.symm)
  rw [CartanDatum.IsFiniteType.adjointCharacter, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, Finset.sum_eq_zero fun β hβ => ?_] at h
  · refine Submodule.finrank_eq_zero.1 ?_
    simp only [AddMonoidAlgebra.coeff_single, single_eq_of_ne' h0, smul_zero, add_zero] at h
    exact_mod_cast h
  · have hβ' := hD.finite_positiveRoots.mem_toFinset.1 hβ
    have h1 : D.weightLattice.rootHom β ≠ D.weightLattice.rootHom x := fun e' =>
      hxx (hD.rootHom_injective e' ▸ CartanDatum.form_self_eq_two hd hβ')
    have h2 : -D.weightLattice.rootHom β ≠ D.weightLattice.rootHom x := fun e' => by
      rw [← map_neg] at e'
      refine hxx (hD.rootHom_injective e' ▸ ?_)
      rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      exact CartanDatum.form_self_eq_two hd hβ'
    simp [Ne.symm h1, Ne.symm h2]

/-- The zero weight space is spanned by the images of the simple root spaces. -/
lemma exists_eq_sum_dividedF_smul_of_mem_zero (hn0 : n ≠ 0) {x : WeylModule D ζ n}
    (hx : x ∈ weightSpace D ζ (WeylModule D ζ n) 0) :
    x ∈ Submodule.span k {y | ∃ i, ∃ v ∈ weightSpace D ζ (WeylModule D ζ n)
      (D.weightLattice.root i),
      y = ofForm D ζ (dividedF D i 1) • v} := by
  classical
  set S := Submodule.span k {y : WeylModule D ζ n | ∃ i,
    ∃ v ∈ weightSpace D ζ (WeylModule D ζ n) (D.weightLattice.root i),
      y = ofForm D ζ (dividedF D i 1) • v}
  have hgen : ∀ w : List (I × ℕ), fWeight D n w = 0 →
      ofForm D ζ (fMonomial D w) • weylVector D ζ n ∈ S := by
    intro w hw
    induction w with
    | nil =>
      refine absurd (funext fun i => ?_) hn0
      have := congrFun hw i
      simp only [fWeight, fDegree, List.map_nil, List.sum_nil, map_zero, sub_zero,
        Pi.zero_apply] at this
      exact_mod_cast this
    | cons a w ih =>
      obtain ⟨i, r⟩ := a
      have hmem := fMonomial_smul_weylVector_mem_weightSpace D ζ n w
      have hdeg : fWeight D n w = D.weightLattice.rootHom (single i (r : ℤ)) := by
        rw [fWeight, fDegree_cons, map_add] at hw
        rw [fWeight]
        linear_combination hw
      rw [show fMonomial D ((i, r) :: w) = dividedF D i r * fMonomial D w from List.prod_cons,
        map_mul, mul_smul]
      rw [hdeg] at hmem
      match r, hdeg, hmem with
      | 0, hdeg, _ =>
        rw [show dividedF D i 0 = 1 from Subtype.ext (by simp), map_one,
          one_smul]
        exact ih (hdeg.trans (by simp))
      | 1, _, hmem =>
        exact Submodule.subset_span ⟨i, _, by simpa using hmem, rfl⟩
      | r + 2, _, hmem =>
        have hb := weightSpace_adjoint_eq_bot (k := k) (ζ := ζ) hD hd hθ hmin hn
          (x := single i ((r + 2 : ℕ) : ℤ)) (single_ne_zero.2 (by omega)) (by
            rw [CartanDatum.form_single, CartanDatum.dot_self, hd]
            push_cast
            nlinarith)
        rw [hb] at hmem
        rw [(Submodule.mem_bot k).1 hmem, smul_zero]
        exact zero_mem _
  have hspan : x ∈ Submodule.span k ((fun w => ofForm D ζ (fMonomial D w) • weylVector D ζ n) ''
      Set.univ) := by
    rw [Set.image_univ, span_fMonomial_smul_weylVector]
    trivial
  refine Submodule.span_le.2 ?_ (mem_span_of_mem_of_iSupIndep iSupIndep_weightSpace
    (wt := fWeight D n) (fun w _ => fMonomial_smul_weylVector_mem_weightSpace D ζ n w) hx hspan)
  rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
  exact hgen w hw

end Canon.LusztigSpecialisation
