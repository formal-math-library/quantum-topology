import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Casimir
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Classical
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexBraid

/-!
# The spectrum of the standard Casimir tensor is rational

In finite type the Casimir operator of every finite-dimensional module has the rational
eigenvalues `(μ, μ + 2ρ)`, so half a Casimir operator less the Casimir operators of commuting
parts has rational eigenvalues too. These are the sums of the chords of the standard Casimir
tensor between two blocks and inside one, so every parameter outside `πiℚ` is in the domain of
the associators.

## Main definitions

* `Canon.FiniteType.KZ.blockLie`: the sum of the actions at a set of places.

## Main results

* `Canon.SerreAlgebra.spectrum_half_sub_subset`
* `Canon.FiniteType.KZ.innerSum_eq`
* `Canon.FiniteType.KZ.spectrum_domainOperator_subset`
* `Canon.FiniteType.KZ.mem_braidDomain_standardCasimir`
-/

noncomputable section

open scoped TensorProduct
open Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon

namespace SerreAlgebra

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I}
  {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {M : Type} [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ M]

/-- A scalar of the Casimir operator on a non-zero invariant subspace is a Casimir value. -/
theorem exists_casimirValue_eq (hD : D.IsFiniteType) (ht : FiniteType.IsStandardCasimir D t)
    (π : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) {N : Submodule ℂ M}
    (hN : ∀ x, ∀ n ∈ N, π x n ∈ N) (hN0 : N ≠ ⊥) {r : ℂ}
    (hr : ∀ n ∈ N, actProduct π t n = r • n) : ∃ μ : I → ℤ, r = (D.casimirValue μ : ℂ) := by
  obtain ⟨v, hvN, hv0, hE, μ, hμ⟩ := exists_highest hD π hN hN0
  exact ⟨μ, smul_left_injective ℂ hv0
    ((hr v hvN).symm.trans ((standardCasimir_spec hD ht).2.2 M π v μ hμ hE))⟩

/-- The eigenvalues of the Casimir operator are rational. -/
theorem spectrum_actProduct_subset (hD : D.IsFiniteType) (ht : FiniteType.IsStandardCasimir D t)
    (π : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) :
    spectrum ℂ (actProduct π t) ⊆ range ((↑) : ℚ → ℂ) := by
  intro r hr
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum] at hr
  obtain ⟨μ, rfl⟩ := exists_casimirValue_eq hD ht π (N := (actProduct π t).eigenspace r)
    (fun x n hn => by
      rw [Module.End.mem_eigenspace_iff] at hn ⊢
      rw [← Module.End.mul_apply, ← (commute_actProduct_standardCasimir hD ht π x).eq,
        Module.End.mul_apply, hn, map_smul])
    hr (fun n hn => Module.End.mem_eigenspace_iff.1 hn)
  exact ⟨_, rfl⟩

/-- Half the Casimir operator of an action, less commuting operators with rational eigenvalues
that commute with the action, has rational eigenvalues. -/
theorem spectrum_half_sub_subset (hD : D.IsFiniteType) (ht : FiniteType.IsStandardCasimir D t)
    (σ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) {ι : Type*} (s : Finset ι)
    (f : ι → Module.End ℂ M) (hf : ∀ a x, Commute (f a) (σ x))
    (hff : ∀ a b, Commute (f a) (f b))
    (hrat : ∀ a ∈ s, spectrum ℂ (f a) ⊆ range ((↑) : ℚ → ℂ)) :
    spectrum ℂ ((2 : ℂ)⁻¹ • (actProduct σ t - ∑ a ∈ s, f a)) ⊆ range ((↑) : ℚ → ℂ) := by
  intro r hr
  rw [← Module.End.hasEigenvalue_iff_mem_spectrum] at hr
  set P := (2 : ℂ)⁻¹ • (actProduct σ t - ∑ a ∈ s, f a) with hP
  have hC : ∀ a, Commute (f a) (actProduct σ t) := fun a => by
    rw [← pairProduct_self]
    exact commute_pairProduct_of_forall (hf a) (hf a) t
  have keep : ∀ {g : Module.End ℂ M}, Commute g P → ∀ n ∈ P.eigenspace r,
      g n ∈ P.eigenspace r := fun {g} hg n hn => by
    rw [Module.End.mem_eigenspace_iff] at hn ⊢
    rw [← Module.End.mul_apply, ← hg.eq, Module.End.mul_apply, hn, map_smul]
  have hσ : ∀ x, Commute (σ x) P := fun x =>
    ((commute_actProduct_standardCasimir hD ht σ x).sub_right
      (Commute.sum_right _ _ _ fun a _ => (hf a x).symm)).smul_right _
  have hfP : ∀ a, Commute (f a) P := fun a =>
    ((hC a).sub_right (Commute.sum_right _ _ _ fun b _ => hff a b)).smul_right _
  obtain ⟨N, hNle, hN0, hNσ, -, hscal⟩ := exists_invariant_scalar σ f hf hff s
    (N := P.eigenspace r) (fun x => keep (hσ x)) (fun a => keep (hfP a)) hr
  choose! c hc using hscal
  have hQ : ∀ a ∈ s, ∃ p : ℚ, c a = p := fun a ha => by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hN0
    obtain ⟨p, hp⟩ := hrat a ha (Module.End.hasEigenvalue_iff_mem_spectrum.1
      (Module.End.hasEigenvalue_of_hasEigenvector (x := v)
        ⟨Module.End.mem_eigenspace_iff.2 (hc a ha v hv), hv0⟩))
    exact ⟨p, hp.symm⟩
  choose! p hp using hQ
  have hsum : ∀ n ∈ N, (∑ a ∈ s, f a) n = (∑ a ∈ s, c a) • n := fun n hn => by
    rw [LinearMap.sum_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a ha => hc a ha n hn
  obtain ⟨μ, hμ⟩ := exists_casimirValue_eq hD ht σ hNσ hN0 (r := 2 * r + ∑ a ∈ s, c a)
    fun n hn => by
      have h := Module.End.mem_eigenspace_iff.1 (hNle hn)
      rw [hP, LinearMap.smul_apply, LinearMap.sub_apply, hsum n hn,
        inv_smul_eq_iff₀ (two_ne_zero' ℂ), sub_eq_iff_eq_add, smul_smul] at h
      rw [h, add_smul]
  refine ⟨(D.casimirValue μ - ∑ a ∈ s, p a) / 2, ?_⟩
  push_cast
  rw [← hμ, Finset.sum_congr rfl fun a ha => (hp a ha).symm]
  ring

/-- The standard Casimir tensor in two commuting actions has rational eigenvalues. -/
theorem spectrum_pairProduct_subset (hD : D.IsFiniteType) (ht : FiniteType.IsStandardCasimir D t)
    {π₁ π₂ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} (h : ∀ a b, Commute (π₁ a) (π₂ b))
    (σ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (hσ : ∀ x, σ x = π₁ x + π₂ x) :
    spectrum ℂ (pairProduct π₁ π₂ t) ⊆ range ((↑) : ℚ → ℂ) := by
  have key : ∀ u, actProduct σ u = actProduct π₁ u + actProduct π₂ u + pairProduct π₁ π₂ u +
      pairProduct π₁ π₂ (TensorProduct.comm ℂ _ _ u) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [actProduct_tmul, TensorProduct.comm_tmul, pairProduct_tmul, hσ, mul_add, add_mul,
        (h b a).eq]
      abel
    | add a b ha hb => simp only [map_add, ha, hb]; abel
  have h12 : ∀ x, Commute (actProduct π₁ t) (π₂ x) := fun x => by
    rw [← pairProduct_self]
    exact (commute_pairProduct_of_forall (fun a => (h a x).symm) (fun a => (h a x).symm) t).symm
  have h21 : ∀ x, Commute (actProduct π₂ t) (π₁ x) := fun x => by
    rw [← pairProduct_self]
    exact (commute_pairProduct_of_forall (fun a => h x a) (fun a => h x a) t).symm
  have e : pairProduct π₁ π₂ t = (2 : ℂ)⁻¹ • (actProduct σ t -
      ∑ i : Fin 2, ![actProduct π₁ t, actProduct π₂ t] i) := by
    rw [key t, (standardCasimir_spec hD ht).1, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  rw [e]
  have hC : Commute (actProduct π₁ t) (actProduct π₂ t) := by
    rw [← pairProduct_self π₂]
    exact commute_pairProduct_of_forall h12 h12 t
  refine spectrum_half_sub_subset hD ht σ _ _ (fun i x => ?_) (fun i j => ?_) fun i _ => ?_
  · rw [hσ]
    fin_cases i
    · exact ((commute_actProduct_standardCasimir hD ht π₁ x).symm).add_right (h12 x)
    · exact (h21 x).add_right (commute_actProduct_standardCasimir hD ht π₂ x).symm
  · fin_cases i <;> fin_cases j
    exacts [Commute.refl _, hC, hC.symm, Commute.refl _]
  · fin_cases i <;> exact spectrum_actProduct_subset hD ht _

end SerreAlgebra

namespace FiniteType.KZ

open SerreAlgebra Finset

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V] {n : ℕ}

variable (V D) in
/-- The sum of the actions at the places of a block. -/
def blockLie (S : Finset (Fin n)) :
    D.lieAlgebra ℂ →ₗ⁅ℂ⁆ Module.End ℂ (⨂[ℂ] _ : Fin n, V) where
  toFun x := ∑ a ∈ S, placeLie (D.lieAlgebra ℂ) V a x
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
  map_lie' {x y} := by
    simp only [LieRing.of_associative_ring_bracket, Finset.sum_mul, Finset.mul_sum,
      LieHom.map_lie]
    rw [Finset.sum_comm (f := fun b a =>
      placeLie (D.lieAlgebra ℂ) V a y * placeLie (D.lieAlgebra ℂ) V b x), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a]
    · exact fun b _ hb => sub_eq_zero.2 (commute_placeLie b a hb x y).eq
    · exact fun h => absurd ha h

/-- The value of the action of a block. -/
theorem blockLie_apply (S : Finset (Fin n)) (x : D.lieAlgebra ℂ) :
    blockLie D V S x = ∑ a ∈ S, placeLie (D.lieAlgebra ℂ) V a x := rfl

/-- A chord is the tensor in the actions at its two places. -/
theorem chord_eq_pairProduct (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) {a b : Fin n} (h : a ≠ b) :
    chord V t a b =
      pairProduct (placeLie (D.lieAlgebra ℂ) V a) (placeLie (D.lieAlgebra ℂ) V b) t := by
  rw [chord, if_neg h]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [EnvelopingPower.placeTwo_tmul, map_mul, placeAction, EnvelopingPower.lift_leg,
      EnvelopingPower.lift_leg, pairProduct_tmul]
  | add x y hx hy => simp [hx, hy]

/-- A tensor in the actions of two blocks is the sum of it at their pairs of places. -/
theorem pairProduct_blockLie (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) (S T : Finset (Fin n)) :
    pairProduct (blockLie D V S) (blockLie D V T) t = ∑ a ∈ S, ∑ b ∈ T,
      pairProduct (placeLie (D.lieAlgebra ℂ) V a) (placeLie (D.lieAlgebra ℂ) V b) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [pairProduct_tmul, blockLie_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]

variable [Fintype I] {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}

/-- The sum of the chords inside a block is half the Casimir operator of the block less those of
its places. -/
theorem innerSum_eq (hD : D.IsFiniteType) (ht : IsStandardCasimir D t) (S : Finset (Fin n)) :
    innerSum V t S = (2 : ℂ)⁻¹ • (actProduct (blockLie D V S) t -
      ∑ a ∈ S, actProduct (placeLie (D.lieAlgebra ℂ) V a) t) := by
  set π := fun a => placeLie (D.lieAlgebra ℂ) V (n := n) a
  have hsymm : ∀ a b, a ≠ b → pairProduct (π a) (π b) t = pairProduct (π b) (π a) t :=
    fun a b h => by
      conv_lhs => rw [← pairProduct_comm (commute_placeLie a b h) t,
        (standardCasimir_spec hD ht).1]
  have hsplit : actProduct (blockLie D V S) t =
      innerSum V t S + innerSum V t S + ∑ a ∈ S, actProduct (π a) t := by
    have h1 : innerSum V t S = ∑ a ∈ S, ∑ b ∈ S,
        if a < b then pairProduct (π a) (π b) t else 0 := by
      rw [innerSum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ => ite_congr rfl
        (fun h => chord_eq_pairProduct t h.ne) fun _ => rfl
    have h2 : innerSum V t S = ∑ a ∈ S, ∑ b ∈ S,
        if b < a then pairProduct (π a) (π b) t else 0 := by
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        ite_congr rfl (fun h => hsymm b a h.ne) fun _ => rfl
    have h3 : ∑ a ∈ S, actProduct (π a) t = ∑ a ∈ S, ∑ b ∈ S,
        if a = b then pairProduct (π a) (π b) t else 0 :=
      Finset.sum_congr rfl fun a ha => by
        rw [Finset.sum_ite_eq, if_pos ha, pairProduct_self]
    rw [← pairProduct_self, pairProduct_blockLie]
    nth_rewrite 1 [h1]
    rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne, h.asymm, π]
    · simp [π]
    · simp [h, h.ne', h.asymm, π]
  rw [hsplit]
  module

variable [FiniteDimensional ℂ V]

/-- The sums of chords of the standard Casimir tensor between blocks and inside blocks have
rational eigenvalues. -/
theorem spectrum_domainOperator_subset (hD : D.IsFiniteType) (ht : IsStandardCasimir D t)
    (p : {p : Finset (Fin n) × Finset (Fin n) // Disjoint p.1 p.2} ⊕ Finset (Fin n)) :
    spectrum ℂ (domainOperator V t p) ⊆ range ((↑) : ℚ → ℂ) := by
  obtain ⟨⟨S, T⟩, hST⟩ | S := p
  · have hcomm : ∀ x y, Commute (blockLie D V S x) (blockLie D V T y) := fun x y => by
      rw [blockLie_apply, blockLie_apply]
      exact Commute.sum_left _ _ _ fun a ha => Commute.sum_right _ _ _ fun b hb =>
        commute_placeLie a b (fun e => Finset.disjoint_left.1 hST ha (e ▸ hb)) x y
    have e : blockSum V t S T = pairProduct (blockLie D V S) (blockLie D V T) t := by
      rw [pairProduct_blockLie, blockSum]
      exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
        chord_eq_pairProduct t fun e => Finset.disjoint_left.1 hST ha (e ▸ hb)
    simp only [domainOperator, Sum.elim_inl, e]
    exact spectrum_pairProduct_subset hD ht hcomm (blockLie D V (S ∪ T)) fun x => by
      simp only [blockLie_apply, Finset.sum_union hST]
  · set π := fun a => placeLie (D.lieAlgebra ℂ) V (n := n) a
    simp only [domainOperator, Sum.elim_inr, innerSum_eq hD ht]
    have hop : ∀ a b, a ≠ b → ∀ x, Commute (π b x) (actProduct (π a) t) := fun a b h x => by
      rw [← pairProduct_self]
      exact commute_pairProduct_of_forall (fun y => (commute_placeLie a b h y x).symm)
        (fun y => (commute_placeLie a b h y x).symm) t
    refine spectrum_half_sub_subset hD ht _ S _ (fun a x => ?_) (fun a b => ?_) fun a _ =>
      spectrum_actProduct_subset hD ht _
    · rw [blockLie_apply]
      refine Commute.sum_right _ _ _ fun b _ => ?_
      rcases eq_or_ne a b with rfl | h
      · exact (commute_actProduct_standardCasimir hD ht _ x).symm
      · exact (hop a b h x).symm
    · rcases eq_or_ne a b with rfl | h
      · exact Commute.refl _
      · rw [← pairProduct_self (π b)]
        exact commute_pairProduct_of_forall (fun x => (hop a b h x).symm)
          (fun x => (hop a b h x).symm) t

/-- Every parameter outside `πiℚ` is in the domain of the standard Casimir tensor. -/
theorem mem_braidDomain_standardCasimir (hD : D.IsFiniteType) (ht : IsStandardCasimir D t) {ℏ : ℂ}
    (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) : ℏ ∈ braidDomain V n t :=
  mem_braidDomain_of_spectrum (spectrum_domainOperator_subset hD ht) hℏ

end FiniteType.KZ

end Canon
