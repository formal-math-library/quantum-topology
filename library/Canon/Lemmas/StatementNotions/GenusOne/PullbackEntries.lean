/-
Entries of the double braiding on the representations of a reductive group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CentralMonomials
import Canon.Lemmas.StatementNotions.GenusOne.CoveringHom
import Canon.Lemmas.StatementNotions.GenusOne.LowestEntries

/-!
# Entries on the representations of `G`

The entries of `R₂₁ R` at a lowest vector of weight `-x` of the pull-back of a representation of `G`
are products of `K_(2 l x)` and combinations of products of the `l`-th powers of root vectors.

* `StatementNotions.GenusOne.weight_pullFree`: the weights of a pull-back.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_span_lowerPower`: the entries at a lowest
  vector.
* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.exists_span_raisePower`: the entries at a lowest
  functional.
-/

open ChainFactorization QuantumGroup
open ChainFactorization.IsFrobeniusMap (pullFree)
open QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra
open Uq.latticeSpecialization (K K_mul_K)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {hq : G.IsFrobeniusOrder q}

section Pullback

variable {V : ClassicalRep G ℂ} [Module.Finite ℂ V.V]

/-- The weights of a pull-back. -/
theorem weight_pullFree (y : Λ) :
    (pullFree hq V).obj.weight (orderOf q • y) = weightSpace G ℂ V.ρ y :=
  IsQuantumFrobenius.pullbackWeight_nsmul hq V.ρ y

/-- The divided powers of the `F_i` kill a lowest vector of a pull-back. -/
theorem rho_F_pullFree_eq_zero {v : V.V} (hv : ∀ i, V.ρ (ι G ℂ (lieAlgebra.f G ℂ i)) v = 0) (i : I)
    (r : ℕ) (hr : r ≠ 0) : (pullFree hq V).obj.ρ (RestrictedUq.F _ ℂ q i r) v = 0 := by
  change V.ρ (G.quantumFrobenius q (RestrictedUq.F _ ℂ q i r)) v = 0
  have h := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  by_cases hd : orderOf q ∣ r
  · obtain ⟨m, rfl⟩ := hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul hr)
    rw [mul_comm, h.map_F_mul hq, envelopingAlgebra.F, map_smul, map_pow, pow_succ,
      LinearMap.smul_apply, Module.End.mul_apply, hv, map_zero, smul_zero]
  · rw [h.map_F_of_not_dvd i hd, map_zero, LinearMap.zero_apply]

/-- The divided powers of the `E_i` kill a lowest functional of a pull-back. -/
theorem comp_rho_E_pullFree_eq_zero {ψ : Module.Dual ℂ V.V}
    (hψ : ∀ i, ψ ∘ₗ V.ρ (ι G ℂ (lieAlgebra.e G ℂ i)) = 0) (i : I) (r : ℕ) (hr : r ≠ 0) :
    ψ ∘ₗ (pullFree hq V).obj.ρ (RestrictedUq.E _ ℂ q i r) = 0 := by
  change ψ ∘ₗ V.ρ (G.quantumFrobenius q (RestrictedUq.E _ ℂ q i r)) = 0
  have h := isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq
  by_cases hd : orderOf q ∣ r
  · obtain ⟨m, rfl⟩ := hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul hr)
    rw [mul_comm, h.map_E_mul hq, envelopingAlgebra.E, map_smul, map_pow, pow_succ',
      LinearMap.comp_smul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hψ, LinearMap.zero_comp,
      smul_zero]
  · rw [h.map_E_of_not_dvd i hd, map_zero, LinearMap.comp_zero]

/-- A functional on one weight space, on the pull-back. -/
theorem comp_proj_pullFree {y : Λ} {ψ : Module.Dual ℂ V.V}
    (hψ : ∀ x ≠ y, ∀ u ∈ weightSpace G ℂ V.ρ x, ψ u = 0) :
    ψ ∘ₗ (pullFree hq V).obj.proj (orderOf q • y) = ψ := by
  refine (pullFree hq V).obj.linearMap_ext fun x u hu => ?_
  obtain rfl | hx := eq_or_ne x (orderOf q • y)
  · exact congrArg ψ ((pullFree hq V).obj.proj_of_mem hu)
  · refine (congrArg ψ ((pullFree hq V).obj.proj_of_mem_of_ne hu hx)).trans
      ((map_zero ψ).trans ?_)
    by_cases h : ∃ z, orderOf q • z = x
    · obtain ⟨z, rfl⟩ := h
      exact (hψ z (fun h => hx (by rw [h])) u ((weight_pullFree z).le hu)).symm
    · have h1 : (pullFree hq V).obj.weight x = ⊥ :=
        IsQuantumFrobenius.pullbackWeight_eq_bot V.ρ fun z hz => h ⟨z, hz⟩
      exact ((congrArg ψ ((Submodule.mem_bot ℂ).1 (h1.le hu))).trans (map_zero ψ)).symm

/-- A functional on one weight space that does not kill a vector. -/
theorem exists_dual_apply_ne_zero (hq : G.IsFrobeniusOrder q) {y : Λ} {u : V.V}
    (hu : u ∈ weightSpace G ℂ V.ρ y) (h0 : u ≠ 0) :
    ∃ χ : Module.Dual ℂ V.V, (∀ x ≠ y, ∀ u ∈ weightSpace G ℂ V.ρ x, χ u = 0) ∧ χ u ≠ 0 := by
  obtain ⟨χ, hχ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ u).1 h0)
  refine ⟨χ ∘ₗ (pullFree hq V).obj.proj (orderOf q • y), fun x hx u hu => ?_, fun h => hχ ?_⟩
  · exact (congrArg χ ((pullFree hq V).obj.proj_of_mem_of_ne ((weight_pullFree x).ge hu) fun h =>
      hx (hq.nsmul_injective h))).trans (map_zero χ)
  · exact (congrArg χ ((pullFree hq V).obj.proj_of_mem ((weight_pullFree y).ge hu))).symm.trans h

end Pullback

namespace HalfRMatrix

variable {P : HalfRMatrix G q} {V : FreeLusztigRep G ℂ q} {x : Λ}

/-- The entry of `R₂₁ R` at a lowest vector and a lowest functional. -/
theorem IsRMatrix.entriesOf_matrix_lowest_lowest (hP : P.IsRMatrix) {v : V.obj.V}
    (hv : v ∈ V.obj.weight (-x))
    (hF : ∀ i r, r ≠ 0 → V.obj.ρ (RestrictedUq.F _ ℂ q i r) v = 0) {ψ : Module.Dual ℂ V.obj.V}
    (hE : ∀ i r, r ≠ 0 → ψ ∘ₗ V.obj.ρ (RestrictedUq.E _ ℂ q i r) = 0) :
    entriesOf (P.matrix V) (ψ ∘ₗ LinearMap.applyₗ (R := ℂ) v) = ψ v • K ℂ _ q (2 • x) := by
  obtain ⟨n₀, hn₀, -, a, b, hab, ha, hb⟩ := hP.exists_index_zero
  rw [hP.entriesOf_matrix_lowest V hv hF, finsum_eq_single _ n₀]
  · rw [ha, map_smul, map_one, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply,
      map_smul, hb, smul_smul, smul_eq_mul, mul_right_comm, hab, one_mul, smul_mul_assoc, one_mul]
  · intro n hn
    rw [← LinearMap.comp_apply, comp_rho_raise_eq_zero hE (mt (hn₀ n).1 hn), LinearMap.zero_apply,
      zero_smul]

variable [DecidableEq I] {w : List I} {ν : I →₀ ℕ}

/-- **Entries at a lowest vector**, in the root vectors. -/
theorem IsRMatrix.exists_span_lowerPower (hP : P.IsRMatrix) (hq : G.IsFrobeniusOrder q)
    (hw : G.cartan.IsLongestWord w)
    (hV : ∀ m, V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) ≠ 0 → m ∈ P.powers)
    {v : V.obj.V} (hv : v ∈ V.obj.weight (-(orderOf q • x)))
    (hF : ∀ i r, r ≠ 0 → V.obj.ρ (RestrictedUq.F _ ℂ q i r) v = 0) {χ : Module.Dual ℂ V.obj.V}
    (hχ : χ ∘ₗ V.obj.proj (orderOf q • (-x + Finsupp.linearCombination ℕ G.root ν)) = χ) :
    ∃ a ∈ Submodule.span ℂ (lowerPower G q w ''
      {n | G.cartan.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}),
      entriesOf (P.matrix V) (χ ∘ₗ LinearMap.applyₗ (R := ℂ) v) =
        K ℂ _ q (2 • orderOf q • x) * a := by
  refine ⟨∑ᶠ m, χ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) v) • P.f m, ?_, ?_⟩
  · refine finsum_induction (· ∈ Submodule.span ℂ _) (zero_mem _) (fun _ _ => add_mem) fun m => ?_
    by_cases hm : χ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.raise m)) v) = 0
    · rw [hm, zero_smul]
      exact zero_mem _
    refine Submodule.smul_mem _ _ (f_mem_span_lowerPower hq hw (hV m fun h => hm (by simp [h])) ?_)
    by_contra hν
    refine hm ?_
    rw [← hχ, LinearMap.comp_apply, V.obj.proj_of_mem_of_ne (P.raise_mem_weight V m hv), map_zero]
    intro h
    refine hν (linearCombination_root_injective G ?_)
    rw [smul_add, smul_neg] at h
    rw [map_nsmul]
    exact add_left_cancel h
  · rw [hP.entriesOf_matrix_lowest V hv hF, smul_comm]
    exact (commute_K_orderOf_smul _ _).symm

/-- **Entries at a lowest functional**, in the root vectors. -/
theorem IsRMatrix.exists_span_raisePower (hP : P.IsRMatrix) (hq : G.IsFrobeniusOrder q)
    (hw : G.cartan.IsLongestWord w)
    (hV : ∀ m, V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower m)) ≠ 0 → m ∈ P.powers)
    {ψ : Module.Dual ℂ V.obj.V} (hψ : ψ ∘ₗ V.obj.proj (-(orderOf q • x)) = ψ)
    (hE : ∀ i r, r ≠ 0 → ψ ∘ₗ V.obj.ρ (RestrictedUq.E _ ℂ q i r) = 0) {u : V.obj.V}
    (hu : u ∈ V.obj.weight (orderOf q • (-x + Finsupp.linearCombination ℕ G.root ν))) :
    ∃ a ∈ Submodule.span ℂ (raisePower G q w ''
      {n | G.cartan.wordWeight w n = ν.mapRange (↑) Nat.cast_zero}),
      entriesOf (P.matrix V) (ψ ∘ₗ LinearMap.applyₗ (R := ℂ) u) =
        K ℂ _ q (2 • orderOf q • x) * a := by
  refine ⟨(∑ᶠ m, ψ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower m)) u) • P.e m) *
    K ℂ _ q (-(orderOf q • Finsupp.linearCombination ℕ G.root ν)), ?_, ?_⟩
  · rw [← LinearMap.mulRight_apply (R := ℂ), ← Submodule.mem_comap]
    refine finsum_induction (· ∈ Submodule.comap _ _) (zero_mem _) (fun _ _ => add_mem) fun m => ?_
    by_cases hm : ψ (V.obj.ρ (RestrictedUq.ofRootLattice _ ℂ q (P.lower m)) u) = 0
    · rw [hm, zero_smul]
      exact zero_mem _
    refine Submodule.smul_mem _ _
      (e_mul_K_mem_span_raisePower hq hw (hV m fun h => hm (by simp [h])) ?_)
    by_contra hν
    refine hm ?_
    rw [← hψ, LinearMap.comp_apply, V.obj.proj_of_mem_of_ne (P.lower_mem_weight V m hu), map_zero]
    intro h
    refine hν (linearCombination_root_injective G ?_)
    rw [smul_add, smul_neg] at h
    rw [map_nsmul]
    linear_combination (norm := module) (-1 : ℤ) • h
  · have h1 : -(orderOf q • (-x + Finsupp.linearCombination ℕ G.root ν)) =
        -(orderOf q • Finsupp.linearCombination ℕ G.root ν) + orderOf q • x := by
      rw [smul_add, smul_neg, neg_add, neg_neg, add_comm]
    rw [hP.entriesOf_matrix_lowest' V hψ hE hu, h1, ← K_mul_K, ← mul_assoc,
      ← (commute_K_orderOf_smul x _).eq, two_nsmul, ← K_mul_K]
    simp only [mul_assoc]

end HalfRMatrix

end StatementNotions.GenusOne

end
