import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestRoot
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct
import Canon.Other.Proofs.QuantumGroup.SimpleDatum

/-!
# The character of the adjoint representation

In a datum with all symmetrisers one and a highest root below which no other non-zero element of
the root lattice is dominant, Weyl's character of the highest root is the sum of `e^β` over all
roots and of the rank times `e^0`.

## Main definitions

* `Canon.CartanDatum.IsFiniteType.adjointCharacter`

## Main statements

* `Canon.CartanDatum.IsFiniteType.isWeylCharacter_adjointCharacter`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- The rank times `e^0` plus the sum of `e^β` over all roots `β`. -/
def IsFiniteType.adjointCharacter (h : D.IsFiniteType) : AddMonoidAlgebra ℤ (I → ℤ) :=
  (Fintype.card I : ℤ) • AddMonoidAlgebra.single (0 : I → ℤ) 1 +
    ∑ β ∈ h.finite_positiveRoots.toFinset,
      (AddMonoidAlgebra.single (D.weightLattice.rootHom β) 1 +
        AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1)

/-- The alternating sum of `ρ` is supported below `ρ`. -/
lemma IsFiniteType.exists_of_coeff_alternatingSum_ne_zero (h : D.IsFiniteType) {μ : I → ℤ}
    (hμ : (D.alternatingSum D.weylVector).coeff μ ≠ 0) :
    ∃ η : I →₀ ℤ, 0 ≤ η ∧ μ = D.weylVector - D.weightLattice.rootHom η := by
  classical
  rw [h.alternatingSum_weylVector_eq_prod, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hμ
  have key : ∀ ν, (∏ β ∈ h.finite_positiveRoots.toFinset,
      (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1) :
        AddMonoidAlgebra ℤ (I → ℤ)).coeff ν ≠ 0 →
      ∃ η : I →₀ ℤ, 0 ≤ η ∧ ν = -D.weightLattice.rootHom η := by
    refine Finset.prod_induction _
      (fun f : AddMonoidAlgebra ℤ (I → ℤ) => ∀ ν, f.coeff ν ≠ 0 →
        ∃ η : I →₀ ℤ, 0 ≤ η ∧ ν = -D.weightLattice.rootHom η)
      (fun f g hf hg ν hν => ?_) (fun ν hν => ?_) fun β hβ ν hν => ?_
    · rw [AddMonoidAlgebra.coeff_mul] at hν
      obtain ⟨a, ha, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
      obtain ⟨b, hb, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
      obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 hν
      obtain ⟨η, hη, rfl⟩ := hf a (mem_support_iff.1 ha)
      obtain ⟨η', hη', rfl⟩ := hg b (mem_support_iff.1 hb)
      exact ⟨η + η', add_nonneg hη hη', by rw [map_add, neg_add]⟩
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, single_apply] at hν
      split_ifs at hν with e
      · exact ⟨0, le_rfl, by simp [← e]⟩
      · exact absurd rfl hν
    · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, single_apply,
        single_apply] at hν
      by_cases e : (0 : I → ℤ) = ν
      · exact ⟨0, le_rfl, by simp [← e]⟩
      · refine ⟨β, (h.finite_positiveRoots.mem_toFinset.1 hβ).2, ?_⟩
        by_contra e'
        exact hν (by rw [if_neg e, if_neg (Ne.symm e'), sub_zero])
  obtain ⟨η, hη, e⟩ := key _ hμ
  exact ⟨η, hη, by rw [sub_eq_add_neg, ← e]; abel⟩

/-- The adjoint character is invariant under the simple reflections. -/
lemma IsFiniteType.weightTransport_adjointCharacter (h : D.IsFiniteType) (i : I) :
    weightTransport (D.weightLattice.reflection i) h.adjointCharacter = h.adjointCharacter := by
  classical
  have hs : ∀ x : I → ℤ, weightTransport (D.weightLattice.reflection i)
      (AddMonoidAlgebra.single x 1) = AddMonoidAlgebra.single (D.weightLattice.reflection i x) 1 :=
    fun x => AddMonoidAlgebra.mapDomain_single
  simp only [adjointCharacter, map_add, map_zsmul, map_sum, hs, map_zero, map_neg,
    RootDatum.reflection_rootHom]
  congr 1
  set g : (I →₀ ℤ) → AddMonoidAlgebra ℤ (I → ℤ) := fun β =>
    AddMonoidAlgebra.single (D.weightLattice.rootHom β) 1 +
      AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1 with hg
  set P := h.finite_positiveRoots.toFinset
  show ∑ β ∈ P, g (D.simpleReflection i β) = ∑ β ∈ P, g β
  have hinv : ∀ β, D.simpleReflection i (D.simpleReflection i β) = β := fun β =>
    D.rootLattice.reflection i |>.symm_apply_apply β
  let φ : (I →₀ ℤ) → (I →₀ ℤ) := fun β =>
    if β = single i 1 then single i 1 else D.simpleReflection i β
  have hφ : ∀ β ∈ P, φ β ∈ P ∧ φ (φ β) = β := fun β hβ => by
    by_cases e : β = single i 1
    · simp [φ, e, P, single_one_mem_positiveRoots]
    · have h' := h.reflection_mem_positiveRoots i (h.finite_positiveRoots.mem_toFinset.1 hβ) e
      refine ⟨?_, ?_⟩
      · simp only [φ, if_neg e]
        exact h.finite_positiveRoots.mem_toFinset.2 h'.1
      · simp only [φ, if_neg e, if_neg h'.2, hinv]
  refine Finset.sum_nbij' φ φ (fun β hβ => (hφ β hβ).1) (fun β hβ => (hφ β hβ).1)
    (fun β hβ => (hφ β hβ).2) (fun β hβ => (hφ β hβ).2) fun β hβ => ?_
  by_cases e : β = single i 1
  · simp only [φ, e, D.simpleReflection_single_self, hg, map_neg, neg_neg]
    exact add_comm _ _
  · simp only [φ, if_neg e]

/-- Weyl's character of the highest root of a simply-laced datum is the adjoint character. -/
theorem IsFiniteType.isWeylCharacter_adjointCharacter (h : D.IsFiniteType)
    (hd : ∀ i, D.d i = 1) {θ : I →₀ ℤ} (hθ : D.IsHighestRoot θ)
    (hmin : ∀ η : I →₀ ℤ, η ≤ θ → (∀ i, 0 ≤ D.rootLattice.coroot i η) → η = 0 ∨ η = θ) :
    D.IsWeylCharacter (D.weightLattice.rootHom θ) h.adjointCharacter := by
  classical
  have hfin : Finite I := h.1
  set R := D.weightLattice.rootHom
  set P := h.finite_positiveRoots.toFinset
  set A := D.alternatingSum D.weylVector
  have hP : ∀ {β}, β ∈ P ↔ β ∈ D.positiveRoots := h.finite_positiveRoots.mem_toFinset
  have hanti : ∀ i μ, A.coeff (D.weightLattice.reflection i μ) = -A.coeff μ :=
    coeff_reflection_of_weightTransport fun i =>
      h.weightTransport_reflection_alternatingSum i D.weylVector
  have hcoeff : ∀ μ, (h.adjointCharacter * A).coeff μ = (Fintype.card I : ℤ) * A.coeff μ +
      ∑ β ∈ P, (A.coeff (μ - R β) + A.coeff (μ + R β)) := fun μ => by
    rw [adjointCharacter, add_mul, smul_mul_assoc, Finset.sum_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, one_mul, smul_eq_mul, neg_zero, zero_add, neg_neg]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun β _ => ?_)
    rw [neg_add_eq_sub, add_comm μ]
  -- the non-zero terms
  have hterm : ∀ {μ}, (h.adjointCharacter * A).coeff μ ≠ 0 →
      ∃ η γ : I →₀ ℤ, 0 ≤ η ∧ γ ≤ θ ∧ μ = D.weylVector + R γ - R η := fun {μ} hμ => by
    rw [hcoeff] at hμ
    by_cases h0 : A.coeff μ = 0
    · rw [h0, mul_zero, zero_add] at hμ
      obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
      by_cases h1 : A.coeff (μ - R β) = 0
      · rw [h1, zero_add] at hne
        obtain ⟨η, hη, e⟩ := h.exists_of_coeff_alternatingSum_ne_zero hne
        exact ⟨η, -β, hη, ((neg_nonpos.2 (hP.1 hβ).2).trans hθ.1.2), by
          rw [map_neg, eq_sub_of_add_eq e]; abel⟩
      · obtain ⟨η, hη, e⟩ := h.exists_of_coeff_alternatingSum_ne_zero h1
        exact ⟨η, β, hη, hθ.2 β (hP.1 hβ), by rw [sub_eq_iff_eq_add.1 e]; abel⟩
    · obtain ⟨η, hη, e⟩ := h.exists_of_coeff_alternatingSum_ne_zero h0
      exact ⟨η, 0, hη, hθ.1.2, by rw [e, map_zero, add_zero]⟩
  have hdom : D.weightLattice.IsDominant (R θ) := fun i => by
    show 0 ≤ R θ i
    rw [weightLattice_rootHom_apply]
    exact hθ.coroot_nonneg h i
  refine ⟨h, hdom, h.eq_alternatingSum (fun i => ?_) (coeff_reflection_of_weightTransport fun i =>
    ?_) ?_ (fun μ hμ => ?_) fun μ hμ hpos => ?_⟩
  · have := hdom i
    show 0 < R θ i + D.weylVector i
    have e : D.weylVector i = 1 := rfl
    have h0 : 0 ≤ R θ i := this
    omega
  · rw [map_mul, h.weightTransport_adjointCharacter,
      h.weightTransport_reflection_alternatingSum, mul_neg]
  · -- the coefficient at the highest weight
    have hzero : ∀ γ : I →₀ ℤ, γ ≤ θ → γ ≠ θ → A.coeff (R θ + D.weylVector - R γ) = 0 := by
      intro γ hle hne
      by_contra hA
      obtain ⟨η, hη, e⟩ := h.exists_of_coeff_alternatingSum_ne_zero hA
      have e' : θ + η = γ := h.rootHom_injective (by
        rw [map_add]
        linear_combination e)
      exact hne (le_antisymm hle (e' ▸ le_add_of_nonneg_right hη))
    rw [hcoeff, show A.coeff (R θ + D.weylVector) = 0 by
      simpa using hzero 0 hθ.1.2 (ne_zero_of_mem_positiveRoots hθ.1).symm, mul_zero, zero_add,
      Finset.sum_add_distrib, Finset.sum_eq_single_of_mem θ (hP.2 hθ.1)
        (fun β hβ hne => hzero β (hθ.2 β (hP.1 hβ)) hne),
      Finset.sum_eq_zero fun β hβ => ?_]
    · rw [add_sub_cancel_left, add_zero]
      exact h.alternatingSum_coeff_weylVector
    · have := hzero (-β) ((neg_nonpos.2 (hP.1 hβ).2).trans hθ.1.2) fun e =>
        (ne_zero_of_mem_positiveRoots hθ.1) (le_antisymm
          (e ▸ neg_nonpos.2 (hP.1 hβ).2) hθ.1.2)
      rwa [map_neg, sub_neg_eq_add] at this
  · obtain ⟨η, γ, hη, hγ, rfl⟩ := hterm hμ
    exact ⟨η + (θ - γ), add_nonneg hη (sub_nonneg.2 hγ), by rw [map_add, map_sub]; abel⟩
  · -- the only strictly dominant one
    obtain ⟨η, γ, hη, hγ, hμe⟩ := hterm hμ
    have hdiff : μ = D.weylVector + R (γ - η) := by rw [hμe, map_sub]; abel
    have hκ : ∀ i, 0 ≤ D.rootLattice.coroot i (γ - η) := fun i => by
      have h' := hpos i
      rw [hdiff] at h'
      change 0 < D.weylVector i + R (γ - η) i at h'
      rw [show D.weylVector i = 1 from rfl, weightLattice_rootHom_apply] at h'
      omega
    rcases hmin (γ - η) ((sub_le_self γ hη).trans hγ) hκ with e | e
    · exfalso
      refine hμ ?_
      rw [hdiff, e, map_zero, add_zero, hcoeff, show A.coeff D.weylVector = 1 from
        h.alternatingSum_coeff_weylVector, mul_one]
      have hplus : ∀ β ∈ P, A.coeff (D.weylVector + R β) = 0 := fun β hβ => by
        by_contra hA
        obtain ⟨ξ, hξ, e⟩ := h.exists_of_coeff_alternatingSum_ne_zero hA
        have e' : β + ξ = 0 := h.rootHom_injective (by rw [map_add, map_zero]; linear_combination e)
        exact ne_zero_of_mem_positiveRoots (hP.1 hβ)
          ((add_eq_zero_iff_of_nonneg (hP.1 hβ).2 hξ).1 e').1
      have hminus : ∀ β ∈ P, A.coeff (D.weylVector - R β) =
          if β ∈ Finset.univ.image (fun i : I => single i (1 : ℤ)) then -1 else 0 := by
        intro β hβ
        split_ifs with hs
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
          have e : D.weylVector - R (single j 1) =
              D.weightLattice.reflection j D.weylVector := by
            rw [RootDatum.reflection_apply, RootDatum.rootHom_single]; rfl
          rw [e, hanti, h.alternatingSum_coeff_weylVector]
        · by_contra hA
          refine hs ?_
          obtain ⟨g, hg, hgρ⟩ : ∃ g ∈ D.weightLattice.weylGroup,
              g D.weylVector = D.weylVector - R β := by
            by_contra hno
            push Not at hno
            refine hA ?_
            rw [show A = D.alternatingSum D.weylVector from rfl, alternatingSum]
            have := h.finite_weightLattice_weylGroup
            cases nonempty_fintype D.weightLattice.weylGroup
            rw [finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
            exact Finset.sum_eq_zero fun w _ => by
              rw [AddMonoidAlgebra.coeff_single, single_eq_of_ne (hno w.1 w.2).symm]
          -- equal norms force height one
          have hht : D.weightPairing D.weylVector β = 1 := by
            obtain ⟨g', hg', hcomp, hpair⟩ := D.exists_pairing_companion hg
            have e0 : D.weightPairing (g D.weylVector) (g' D.twoRho) =
                D.weightPairing D.weylVector D.twoRho := hpair _ _
            have e1 : D.weightLattice.rootHom (g' D.twoRho) = (2 : ℤ) • g D.weylVector := by
              rw [← hcomp, h.rootHom_twoRho_eq, map_smul]
            have e2 : g' D.twoRho = D.twoRho - (2 : ℤ) • β := h.rootHom_injective (by
              rw [e1, hgρ, map_sub, map_smul, h.rootHom_twoRho_eq, smul_sub])
            rw [hgρ, e2, sub_eq_add_neg D.weylVector, ← map_neg, weightPairing_add_left,
              weightPairing_rootHom] at e0
            simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
              smul_eq_mul] at e0
            have e3 : D.form D.twoRho β = 2 * D.weightPairing D.weylVector β := by
              rw [D.form_comm, ← weightPairing_rootHom, h.rootHom_twoRho_eq, weightPairing_smul]
            rw [e3, form_self_eq_two hd (hP.1 hβ)] at e0
            omega
          have hsum : β.sum (fun _ c => c) = 1 := by
            rw [← hht, weightPairing, linearCombination_apply]
            exact Finsupp.sum_congr fun j _ => by simp [hd, weylVector]
          obtain ⟨j, hj⟩ := support_nonempty_iff.2 (ne_zero_of_mem_positiveRoots (hP.1 hβ))
          have hjle := Finset.single_le_sum (f := fun l => β l)
            (fun l _ => (hP.1 hβ).2 l) hj
          have hjpos : 0 < β j := lt_of_le_of_ne ((hP.1 hβ).2 j) (mem_support_iff.1 hj).symm
          rw [Finsupp.sum] at hsum
          refine Finset.mem_image.2 ⟨j, Finset.mem_univ _, Finsupp.ext fun l => ?_⟩
          by_cases hl : l = j
          · subst hl
            rw [single_eq_same]
            change β l ≤ _ at hjle
            omega
          · rw [single_eq_of_ne hl]
            by_contra hl0
            have := Finset.add_sum_erase β.support β hj
            have h2 := Finset.single_le_sum (f := fun l => β l) (fun l _ => (hP.1 hβ).2 l)
              (Finset.mem_erase.2 ⟨hl, mem_support_iff.2 fun e => hl0 e.symm⟩ :
                l ∈ β.support.erase j)
            have := (hP.1 hβ).2 l
            simp only [Finsupp.coe_zero, Pi.zero_apply] at this h2
            omega
      rw [Finset.sum_add_distrib, Finset.sum_eq_zero hplus, add_zero, Finset.sum_congr rfl hminus,
        Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.image_subset_iff.2 fun i _ =>
          hP.2 (D.single_one_mem_positiveRoots i)), Finset.sum_const, Finset.card_image_of_injective
          _ (Finsupp.single_left_injective one_ne_zero), Finset.card_univ]
      simp
    · rw [hdiff, e, add_comm]

end Canon.CartanDatum
