/-
Tests for formal characters of modules of a semisimple Lie algebra.
-/
import Canon.Lie.FormalCharacter
import Canon.Lie.SimpleHighestWeightModule.Sanity
import Canon.Lemmas.Lie.HighestWeightCharacter.Expansion
import Canon.Lemmas.Lie.Sl2Roots
import Canon.Lemmas.Lie.Sl2Weyl
import Canon.Lemmas.Lie.Sl3Chevalley
import Canon.LinearAlgebra.RootSystem.WeightLattice
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Tests for `Canon.Lie.FormalCharacter`

* For a finite-dimensional module the coefficient of `e^ν` is the dimension of the weight space,
  which is `LieModule.weightMultiplicity` of the restriction to the Cartan subalgebra; the zero
  module has the character `0`, and copies of the trivial module their number times `e^0`.
* For every semisimple Lie algebra `μ` has multiplicity one in `V_μ`, the other weights are
  lower, and the characters of different dominant weights are linearly independent.
* For `sl₂` with `e` positive the dominant weights are those with `μ(h)` a natural number; the
  highest weight is a weight of multiplicity one of `V_μ`; the trivial module has the character
  `1`, and the standard module has the multiplicity one at `ϖ` and at `-ϖ` and the dimension two.
* The character is additive on direct sums and invariant under the reflections of the Weyl group.
* A module with a basis of weight vectors has the sum of the `e^ν` of their weights as character,
  so the character is multiplicative on tensor products and its coefficients add up to the
  dimension.
* For `sl₂` the character of `V_μ` with `μ(h) = n` is `∑ e^(μ - k α)` over `k = 0, …, n`.
* For `sl₃` a simple root takes a natural value at its own coroot and is not dominant.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

namespace FormalCharacterSanity

open LieModule Module UniversalEnvelopingAlgebra

section General

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (M : Type*) [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

/-- A vector has the weight `ν` when every element `h` of the Cartan subalgebra multiplies it by
`ν h`. -/
theorem mem_weightSpace {ν : Dual K H} {v : M} :
    v ∈ formalCharacter.weightSpace H M ν ↔ ∀ h : H, ι K (h : L) • v = ν h • v := by
  simp [formalCharacter.weightSpace, Submodule.mem_iInf]

/-- The weight spaces of two different linear forms meet in zero. -/
theorem weightSpace_disjoint {ν ν' : Dual K H} (hne : ν ≠ ν') :
    formalCharacter.weightSpace H M ν ⊓ formalCharacter.weightSpace H M ν' = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  by_contra hv0
  refine hne (LinearMap.ext fun h => ?_)
  exact smul_left_injective K hv0
    (((mem_weightSpace H M).1 hv.1 h).symm.trans ((mem_weightSpace H M).1 hv.2 h))

variable [FiniteDimensional K M]

/-- A finite-dimensional module has finitely many weights. -/
theorem finite_setOf_weightSpace_ne_bot :
    {ν : Dual K H | formalCharacter.weightSpace H M ν ≠ ⊥}.Finite := by
  classical
  have : FiniteDimensional K H := inferInstanceAs (FiniteDimensional K H.toSubmodule)
  let e := Module.Free.chooseBasis K H
  refine Set.Finite.of_finite_image (f := fun (ν : Dual K H) i => ν (e i))
    (Set.Finite.subset (Set.Finite.pi fun i =>
      Module.End.finite_hasEigenvalue (Algebra.lsmul K K M (ι K ((e i : H) : L)))) ?_) ?_
  · rintro _ ⟨ν, hν, rfl⟩ i -
    exact fun hbot => hν (eq_bot_iff.2 ((iInf_le _ (e i)).trans hbot.le))
  · intro ν _ ν' _ h
    exact e.ext fun i => congrFun h i

/-- The coefficient of `e^ν` in the character of a finite-dimensional module is the dimension of
the weight space of `ν`. -/
theorem coeff_formalCharacter (ν : Dual K H) :
    (formalCharacter H M).coeff ν = finrank K (formalCharacter.weightSpace H M ν) := by
  classical
  have hs : (Function.support fun ν : Dual K H => AddMonoidAlgebra.single ν
      (finrank K (formalCharacter.weightSpace H M ν) : ℤ)) ⊆
      ((finite_setOf_weightSpace_ne_bot H M).toFinset : Set (Dual K H)) := by
    intro ν hν
    simp only [Set.Finite.coe_toFinset]
    intro hbot
    exact hν (by simp [hbot])
  rw [formalCharacter, finsum_eq_sum_of_support_subset _ hs, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Set.Finite.mem_toFinset] at h
    rw [show formalCharacter.weightSpace H M ν = ⊥ from not_not.1 h, finrank_bot, Nat.cast_zero]

/-- Two different weight spaces have dimensions adding up to at most the dimension of the
module. -/
theorem finrank_weightSpace_add_le {ν ν' : Dual K H} (hne : ν ≠ ν') :
    finrank K (formalCharacter.weightSpace H M ν) +
      finrank K (formalCharacter.weightSpace H M ν') ≤ finrank K M := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, weightSpace_disjoint H M hne, finrank_bot,
    add_zero]
  exact Submodule.finrank_le _

/-- A module on which the Cartan subalgebra acts by zero, such as copies of the trivial module,
has the character `d e^0`, `d` its dimension. -/
theorem formalCharacter_of_forall_smul_eq_zero
    (hM : ∀ (h : H) (v : M), ι K (h : L) • v = 0) :
    formalCharacter H M = AddMonoidAlgebra.single 0 (finrank K M : ℤ) := by
  classical
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
  rw [coeff_formalCharacter, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rcases eq_or_ne 0 ν with rfl | hν
  · have : formalCharacter.weightSpace H M 0 = ⊤ :=
      eq_top_iff.2 fun v _ => (mem_weightSpace H M).2 fun h => by
        rw [hM, LinearMap.zero_apply, zero_smul]
    rw [if_pos rfl, this, finrank_top]
  · have : formalCharacter.weightSpace H M ν = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => by_contra fun hv0 => hν ?_
      refine LinearMap.ext fun h => smul_left_injective K hv0 ?_
      have h1 := (mem_weightSpace H M).1 hv h
      rw [hM] at h1
      simpa using h1
    rw [if_neg hν, this, finrank_bot, Nat.cast_zero]

omit [FiniteDimensional K M] in
/-- The zero module has the character `0`. -/
theorem formalCharacter_of_subsingleton [Subsingleton M] : formalCharacter H M = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun ν => ?_
  simp [finrank_zero_of_subsingleton]

/-- For a module of `g` seen as a module of `U(g)`, the coefficient of `e^ν` is the multiplicity
of the weight `ν` of the module of the Cartan subalgebra. -/
theorem coeff_formalCharacter_eq_weightMultiplicity [LieRingModule L M] [LieModule K L M]
    (hM : ∀ (x : L) (v : M), ι K x • v = ⁅x, v⁆) (ν : Dual K H) :
    (formalCharacter H M).coeff ν = weightMultiplicity K H M ν := by
  rw [coeff_formalCharacter, weightMultiplicity]
  have : formalCharacter.weightSpace H M ν = (LieModule.weightSpace M (ν : H → K)).toSubmodule := by
    ext v
    rw [mem_weightSpace, LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace]
    exact forall_congr' fun h => by rw [hM]; rfl
  rw [this]
  rfl

/-- The coefficients of the character are additive on direct sums. -/
theorem coeff_formalCharacter_prod (N : Type*) [AddCommGroup N] [Module K N]
    [Module (UniversalEnvelopingAlgebra K L) N] [IsScalarTower K (UniversalEnvelopingAlgebra K L) N]
    [FiniteDimensional K N] (ν : Dual K H) :
    (formalCharacter H (M × N)).coeff ν =
      (formalCharacter H M).coeff ν + (formalCharacter H N).coeff ν := by
  have h : formalCharacter.weightSpace H (M × N) ν =
      (formalCharacter.weightSpace H M ν).prod (formalCharacter.weightSpace H N ν) := by
    ext v
    simp only [mem_weightSpace, Submodule.mem_prod, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
    exact forall_and
  let e : (formalCharacter.weightSpace H M ν).prod (formalCharacter.weightSpace H N ν) ≃ₗ[K]
      formalCharacter.weightSpace H M ν × formalCharacter.weightSpace H N ν :=
    { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      invFun := fun w => ⟨(w.1, w.2), w.1.2, w.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [coeff_formalCharacter, coeff_formalCharacter, coeff_formalCharacter, h, e.finrank_eq,
    Module.finrank_prod, Nat.cast_add]

/-- The character of a finite-dimensional module is invariant under the reflections of the Weyl
group. -/
theorem coeff_formalCharacter_reflection (α : H.root) (ν : Dual K H) :
    (formalCharacter H M).coeff ((rootSystem H).reflection α ν) =
      (formalCharacter H M).coeff ν := by
  rw [coeff_formalCharacter, coeff_formalCharacter, finrank_weightSpace_reflection]

/-- A module with a basis of weight vectors of the weights `f i` has the character
`∑ i, e^(f i)`. -/
theorem formalCharacter_eq_sum_of_basis {ι' : Type*} [Fintype ι'] (B : Module.Basis ι' K M)
    (f : ι' → Dual K H) (hB : ∀ i, B i ∈ formalCharacter.weightSpace H M (f i)) :
    formalCharacter H M = ∑ i, AddMonoidAlgebra.single (f i) 1 := by
  classical
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
  rw [coeff_formalCharacter, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_boole]
  have hspan : formalCharacter.weightSpace H M ν =
      Submodule.span K (Set.range fun i : {i // f i = ν} => B i) := by
    refine le_antisymm (fun v hv => ?_)
      (Submodule.span_le.2 (by rintro _ ⟨⟨i, rfl⟩, rfl⟩; exact hB i))
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : f i = ν
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · obtain ⟨h, hh⟩ : ∃ h, f i h ≠ ν h := by
        by_contra hc
        exact hi (LinearMap.ext fun h => not_not.1 fun hh => hc ⟨h, hh⟩)
      have h1 : ∑ j, (B.repr v j * (f j h - ν h)) • B j = 0 := by
        have h2 := (mem_weightSpace H M).1 hv h
        conv_lhs at h2 => rw [← B.sum_repr v, Finset.smul_sum]
        conv_rhs at h2 => rw [← B.sum_repr v, Finset.smul_sum]
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h2.trans
          (Finset.sum_congr rfl fun j _ => ?_))
        · rw [mul_smul, ← (mem_weightSpace H M).1 (hB j) h, smul_comm]
        · rw [smul_smul, mul_comm]
      have h3 := Fintype.linearIndependent_iff.1 B.linearIndependent _ h1 i
      rw [(mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hh), zero_smul]
      exact zero_mem _
  rw [hspan, show (fun i : {i // f i = ν} => B i) = B ∘ Subtype.val from rfl,
    finrank_span_eq_card (B.linearIndependent.comp _ Subtype.val_injective), Fintype.card_subtype]

/-- The character is multiplicative on tensor products: if `g` acts on a space `P` identified with
`M ⊗ N` by `x (v ⊗ w) = x v ⊗ w + v ⊗ x w` and both factors have bases of weight vectors, then
`ch P = ch M ch N`. -/
theorem formalCharacter_tensorProduct (N : Type*) [AddCommGroup N]
    [Module K N] [Module (UniversalEnvelopingAlgebra K L) N]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) N] [FiniteDimensional K N]
    (P : Type*) [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) P] [FiniteDimensional K P]
    (e : TensorProduct K M N ≃ₗ[K] P)
    (hT : ∀ (x : L) (v : M) (w : N),
      ι K x • e (TensorProduct.tmul K v w) =
        e (TensorProduct.tmul K (ι K x • v) w) + e (TensorProduct.tmul K v (ι K x • w)))
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (B : Module.Basis ι₁ K M)
    (C : Module.Basis ι₂ K N)
    (f : ι₁ → Dual K H) (g : ι₂ → Dual K H)
    (hB : ∀ i, B i ∈ formalCharacter.weightSpace H M (f i))
    (hC : ∀ j, C j ∈ formalCharacter.weightSpace H N (g j)) :
    formalCharacter H P = formalCharacter H M * formalCharacter H N := by
  classical
  rw [formalCharacter_eq_sum_of_basis H M B f hB, formalCharacter_eq_sum_of_basis H N C g hC,
    formalCharacter_eq_sum_of_basis H P ((B.tensorProduct C).map e)
      (fun p => f p.1 + g p.2) fun p => (mem_weightSpace H _).2 fun h => ?_,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  · simp [AddMonoidAlgebra.single_mul_single]
  · rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply, hT,
      (mem_weightSpace H M).1 (hB p.1) h, (mem_weightSpace H N).1 (hC p.2) h,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
      LinearMap.add_apply, add_smul]

/-- With a basis of weight vectors the coefficients of the character add up to the dimension. -/
theorem sum_coeff_formalCharacter {ι' : Type*} [Fintype ι'] (B : Module.Basis ι' K M)
    (f : ι' → Dual K H) (hB : ∀ i, B i ∈ formalCharacter.weightSpace H M (f i)) :
    ((formalCharacter H M).coeff.sum fun _ a => a) = (finrank K M : ℤ) := by
  classical
  rw [formalCharacter_eq_sum_of_basis H M B f hB, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl,
    finrank_eq_card_basis B]
  simp

end General

section HighestWeight

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base}

/-- For every semisimple Lie algebra the weight `μ` has multiplicity one in `V_μ`, and every other
weight lies strictly lower. -/
theorem highest_highestWeightCharacter {μ : Dual K H} (hμ : IsDominantWeight H b μ) :
    (highestWeightCharacter H b μ).coeff μ = 1 ∧
      ∀ ν, (highestWeightCharacter H b μ).coeff ν ≠ 0 →
        ν = μ ∨ ∃ n : ℕ, 0 < n ∧ ν (sumPosCoroot H b) = μ (sumPosCoroot H b) - 2 * n :=
  ⟨LieAlgebra.IsKilling.coeff_highestWeightCharacter_self hμ,
    fun _ hν => eq_or_exists_pos_of_coeff_ne_zero hμ hν⟩

/-- The irreducible characters of different dominant weights are linearly independent. -/
theorem highestWeightCharacter_linearIndependent {c : Dual K H →₀ ℤ}
    (hc : ∀ ν ∈ c.support, IsDominantWeight H b ν)
    (h : (c.sum fun ν a => a • highestWeightCharacter H b ν) = 0) : c = 0 :=
  eq_of_sum_smul_highestWeightCharacter_eq hc (by simp) (by simpa using h)

end HighestWeight

/-! ### `sl₂` -/

section Sl2

open Sl2Chevalley SpecialLinear

/-- In a module of `sl₂` a vector of weight `1` killed by `e` is moved by `f` to a non-zero
vector of weight `-1`. -/
theorem lower_mem_weightSpace {K : Type*} [Field K] [CharZero K] {M : Type*} [AddCommGroup M]
    [Module K M] [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    {μ : Dual K (cartan K)} (hμ : μ (hCartan K) = 1) {g : M} (hg : g ≠ 0)
    (hhg : ι K (h K) • g = g) (heg : ι K (e K) • g = 0) :
    ι K (f K) • g ≠ 0 ∧
      ι K (f K) • g ∈ formalCharacter.weightSpace (cartan K) M (-μ) := by
  have hbr : ∀ (x y : sl (Fin 2) K) (v : M),
      ι K x • ι K y • v = ι K y • ι K x • v + ι K ⁅x, y⁆ • v := fun x y v => by
    rw [← mul_smul, ← mul_smul, ← add_smul, LieHom.map_lie, Ring.lie_def]
    congr 1
    abel
  refine ⟨fun h0 => hg ?_, (mem_weightSpace _ _).2 fun x => ?_⟩
  · have h1 := hbr (e K) (f K) g
    rw [h0, smul_zero, heg, smul_zero, zero_add, lie_e_f, hhg] at h1
    exact h1.symm
  · have hcoe : (x : sl (Fin 2) K) = x.1.val 0 0 • h K :=
      congrArg Subtype.val (eq_smul_hCartan K x)
    have hx : μ x = x.1.val 0 0 := by
      conv_lhs => rw [eq_smul_hCartan K x]
      rw [map_smul, hμ, smul_eq_mul, mul_one]
    rw [hcoe, map_smul, LinearMap.neg_apply, hx, smul_assoc, hbr, hhg, lie_h_f, map_neg,
      map_smul, neg_smul, smul_assoc]
    generalize ι K (f K) • g = w
    module

/-- In a module of `sl₂` of dimension two with a vector of weight `1` killed by `e`, the weight
`-1` has multiplicity one when the weight `1` has. -/
theorem finrank_weightSpace_neg {K : Type*} [Field K] [CharZero K] {M : Type*} [AddCommGroup M]
    [Module K M] [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] [FiniteDimensional K M]
    {μ : Dual K (cartan K)} (hμ : μ (hCartan K) = 1) {g : M} (hg : g ≠ 0)
    (hhg : ι K (h K) • g = g) (heg : ι K (e K) • g = 0) (hd : finrank K M = 2)
    (hself : (finrank K (formalCharacter.weightSpace (cartan K) M μ) : ℤ) = 1) :
    (finrank K (formalCharacter.weightSpace (cartan K) M (-μ)) : ℤ) = 1 := by
  have hne : μ ≠ -μ := fun h => by
    have h1 := LinearMap.congr_fun h (hCartan K)
    rw [LinearMap.neg_apply, hμ, eq_neg_iff_add_eq_zero] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨hfne, hfmem⟩ := lower_mem_weightSpace hμ hg hhg heg
  have h1 := Submodule.one_le_finrank_iff.2 fun hbot =>
    hfne ((Submodule.eq_bot_iff _).1 hbot _ hfmem)
  have hle := finrank_weightSpace_add_le (cartan K) M hne
  omega

/-- In a finite-dimensional module of `sl₂` the vector `f ^ k g`, for `g` of weight `μ` with
`μ(h) = n`, has the weight `μ - k α` and is not zero for `k ≤ n`. -/
theorem pow_f_smul {K : Type*} [Field K] [CharZero K] {M : Type*} [AddCommGroup M]
    [Module K M] [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) M] [FiniteDimensional K M]
    {α : (cartan K).root} (hα : α.1 (hCartan K) = 2) {μ : Dual K (cartan K)} {n : ℕ}
    (hμ : μ (hCartan K) = n) {g : M} (hg0 : g ≠ 0)
    (hg : g ∈ formalCharacter.weightSpace (cartan K) M μ) (k : ℕ) :
    (ι K (f K)) ^ k • g ∈
      formalCharacter.weightSpace (cartan K) M (μ - k • (rootSystem (cartan K)).root α) ∧
    (k ≤ n → (ι K (f K)) ^ k • g ≠ 0) := by
  obtain ⟨β, hβ⟩ := exists_root_apply_neg_two K
  have hroot : (rootSystem (cartan K)).root β = -(rootSystem (cartan K)).root α := by
    refine dual_ext K ?_
    rw [LinearMap.neg_apply, rootSystem_root_apply, rootSystem_root_apply,
      Weight.toLinear_apply, Weight.toLinear_apply, hα, hβ]
  refine ⟨?_, fun hk h0 => ?_⟩
  · have h := formalCharacter.pow_ι_smul_mem_weightSpace (f_mem_rootSpace_of_apply K hβ) hg k
    rw [hroot] at h
    have hν : μ + k • -(rootSystem (cartan K)).root α = μ - k • (rootSystem (cartan K)).root α :=
      dual_ext K (by simp [sub_eq_add_neg])
    exact hν ▸ h
  · have ht : IsSl2Triple (h K) (e K) (f K) :=
      ⟨fun h1 => one_ne_zero ((h_val K).1.symm.trans (by rw [h1]; rfl)), lie_e_f K,
        by rw [lie_h_e, ← Nat.cast_smul_eq_nsmul K]; norm_num,
        by rw [lie_h_f, ← Nat.cast_smul_eq_nsmul K]; norm_num⟩
    have hw := (mem_weightSpace _ _).1 hg (hCartan K)
    rw [coe_hCartan, hμ] at hw
    refine pow_ι_f_smul_ne_zero ht hg0 hw (exists_pow_ι_e_smul_eq_zero ht hw) ?_
    rw [← Nat.sub_add_cancel hk, pow_add, mul_smul, h0, smul_zero]

variable (K : Type*) [Field K] [CharZero K] (b : (rootSystem (cartan K)).Base)
  (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2)

include hb

/-- For `sl₂` the dominant weights are those whose value at `h` is a natural number. -/
theorem isDominantWeight_iff (μ : Dual K (cartan K)) :
    IsDominantWeight (cartan K) b μ ↔ ∃ n : ℕ, μ (hCartan K) = n := by
  constructor
  · intro h
    obtain ⟨α, hα⟩ := exists_root_apply_two K
    obtain ⟨n, hn⟩ := h α ((hb α).2 hα)
    refine ⟨n, ?_⟩
    rwa [coroot_eq, hα, div_self two_ne_zero, one_smul] at hn
  · rintro ⟨n, hn⟩ α hα
    refine ⟨n, ?_⟩
    rw [coroot_eq, (hb α).1 hα, div_self two_ne_zero, one_smul, hn]

/-- For `sl₂` a weight with `μ(h) = -1` is not dominant. -/
theorem not_isDominantWeight (μ : Dual K (cartan K)) (hμ : μ (hCartan K) = -1) :
    ¬ IsDominantWeight (cartan K) b μ := by
  rw [isDominantWeight_iff K b hb]
  rintro ⟨n, hn⟩
  have : ((n + 1 : ℕ) : K) = 0 := by rw [Nat.cast_add, ← hn, hμ]; simp
  exact absurd (Nat.cast_eq_zero.1 this) (Nat.succ_ne_zero n)

/-- For `sl₂` the value at `h` of `μ + ρ` is `μ(h) + 1`. -/
theorem apply_add_halfSumPos (μ : Dual K (cartan K)) :
    (μ + halfSumPos (cartan K) b) (hCartan K) = μ (hCartan K) + 1 := by
  rw [LinearMap.add_apply, ShiftedVermaModuleSanity.halfSumPos_apply_hCartan K b hb]

/-- For `sl₂` the module `V_μ` of a dominant weight with `μ(h) = n` has dimension `n + 1`. -/
theorem finrank_simple (μ : Dual K (cartan K)) (n : ℕ) (hμ : μ (hCartan K) = n) :
    finrank K (ShiftedSimpleModule (cartan K) b (μ + halfSumPos (cartan K) b)) = n + 1 :=
  ShiftedSimpleModuleSanity.finrank_eq K b _ hb n (by rw [apply_add_halfSumPos K b hb, hμ])

/-- For `sl₂` the highest weight is a weight of multiplicity one of `V_μ`. -/
theorem coeff_highestWeightCharacter_self (μ : Dual K (cartan K)) (n : ℕ)
    (hμ : μ (hCartan K) = n) : (highestWeightCharacter (cartan K) b μ).coeff μ = 1 := by
  have : FiniteDimensional K (ShiftedSimpleModule (cartan K) b (μ + halfSumPos (cartan K) b)) :=
    Module.finite_of_finrank_eq_succ (finrank_simple K b hb μ n hμ)
  rw [highestWeightCharacter, coeff_formalCharacter]
  have hmem : ShiftedSimpleModuleSanity.generator (cartan K) b (μ + halfSumPos (cartan K) b) ∈
      formalCharacter.weightSpace (cartan K)
        (ShiftedSimpleModule (cartan K) b (μ + halfSumPos (cartan K) b)) μ :=
    (mem_weightSpace _ _).2 fun h => by
      rw [ShiftedSimpleModuleSanity.ι_smul_generator, add_sub_cancel_right]
  have hne := ShiftedSimpleModuleSanity.generator_ne_zero K b (μ + halfSumPos (cartan K) b) hb
  have heq : formalCharacter.weightSpace (cartan K)
      (ShiftedSimpleModule (cartan K) b (μ + halfSumPos (cartan K) b)) μ =
      K ∙ ShiftedSimpleModuleSanity.generator (cartan K) b (μ + halfSumPos (cartan K) b) := by
    refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
    obtain ⟨c, rfl⟩ := ShiftedSimpleModuleSanity.exists_eq_smul_generator_of_ι_h_smul K b
      (μ + halfSumPos (cartan K) b) hb v (by
        rw [apply_add_halfSumPos K b hb, add_sub_cancel_right]
        exact (mem_weightSpace _ _).1 hv (hCartan K))
    exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
  rw [heq, finrank_span_singleton hne, Nat.cast_one]

/-- For `sl₂` the trivial module has the character `1`. -/
theorem highestWeightCharacter_zero :
    highestWeightCharacter (cartan K) b 0 = AddMonoidAlgebra.single 0 1 := by
  classical
  have hd := finrank_simple K b hb 0 0 (by simp)
  have : FiniteDimensional K (ShiftedSimpleModule (cartan K) b (0 + halfSumPos (cartan K) b)) :=
    Module.finite_of_finrank_eq_succ hd
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun ν => ?_)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact coeff_highestWeightCharacter_self K b hb 0 0 (by simp)
  · have h0 := coeff_highestWeightCharacter_self K b hb 0 0 (by simp)
    rw [highestWeightCharacter, coeff_formalCharacter] at h0 ⊢
    have hle := finrank_weightSpace_add_le (cartan K)
      (ShiftedSimpleModule (cartan K) b (0 + halfSumPos (cartan K) b)) h
    omega

/-- For `sl₂` the standard module: the weights `ϖ` and `-ϖ` have multiplicity one and the
dimension is two. -/
theorem highestWeightCharacter_standard (μ : Dual K (cartan K)) (hμ : μ (hCartan K) = 1) :
    (highestWeightCharacter (cartan K) b μ).coeff μ = 1 ∧
      (highestWeightCharacter (cartan K) b μ).coeff (-μ) = 1 ∧
        finrank K (ShiftedSimpleModule (cartan K) b (μ + halfSumPos (cartan K) b)) = 2 := by
  have hd := finrank_simple K b hb μ 1 (by rw [hμ, Nat.cast_one])
  have hself := coeff_highestWeightCharacter_self K b hb μ 1 (by rw [hμ, Nat.cast_one])
  refine ⟨hself, ?_, hd⟩
  have : FiniteDimensional K (ShiftedSimpleModule (cartan K) b (μ + halfSumPos (cartan K) b)) :=
    Module.finite_of_finrank_eq_succ hd
  rw [highestWeightCharacter, coeff_formalCharacter] at hself ⊢
  refine finrank_weightSpace_neg hμ (ShiftedSimpleModuleSanity.generator_ne_zero K b _ hb) ?_ ?_
    hd hself
  · rw [ShiftedSimpleModuleSanity.ι_h_smul_generator K b _ hb, apply_add_halfSumPos K b hb, hμ,
      add_sub_cancel_right, one_smul]
  · obtain ⟨α, hα⟩ := exists_root_apply_two K
    refine ShiftedSimpleModuleSanity.ι_smul_generator_of_mem_rootSpace _ b _ ((hb α).2 hα)
      (e_mem_rootSpace K fun x => ?_)
    conv_lhs => rw [eq_smul_hCartan K x]
    rw [map_smul, hα, smul_eq_mul, mul_comm]

omit hb in
/-- A module of dimension `n + 1` with non-zero vectors of `n + 1` different weights has exactly
these weights, each once. -/
theorem formalCharacter_eq_sum {L : Type*} [LieRing L] [LieAlgebra K L] [IsKilling K L]
    [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] {V : Type*} [AddCommGroup V] [Module K V]
    [Module (UniversalEnvelopingAlgebra K L) V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] [FiniteDimensional K V] {n : ℕ}
    (hd : finrank K V = n + 1) {ν : ℕ → Dual K H} (hν : Function.Injective ν) {v : ℕ → V}
    (hmem : ∀ k, v k ∈ formalCharacter.weightSpace H V (ν k)) (hne : ∀ k ≤ n, v k ≠ 0) :
    formalCharacter H V = ∑ k ∈ Finset.range (n + 1), AddMonoidAlgebra.single (ν k) 1 := by
  classical
  have hind := formalCharacter.iSupIndep_weightSpace H V
  have hli : LinearIndependent K fun k : Fin (n + 1) => v k :=
    (hind.comp (hν.comp (Fin.val_injective (n := n + 1)))).linearIndependent _
      (fun k => hmem k) fun k => hne k (Nat.lt_succ_iff.1 k.2)
  have hspan : Submodule.span K (Set.range fun k : Fin (n + 1) => v k) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hd])
  have hline : ∀ k : Fin (n + 1), formalCharacter.weightSpace H V (ν k) ≤ K ∙ v k := by
    intro k w hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hspan ▸ Submodule.mem_top : w ∈ Submodule.span K _)
    have h2 : ∑ j ∈ Finset.univ.erase k, c j • v j ∈ formalCharacter.weightSpace H V (ν k) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]
      exact sub_mem hw (Submodule.smul_mem _ _ (hmem k))
    have h3 : ∑ j ∈ Finset.univ.erase k, c j • v j ∈
        ⨆ j, ⨆ (_ : j ≠ ν k), formalCharacter.weightSpace H V j :=
      Submodule.sum_mem _ fun j hj => Submodule.mem_iSup_of_mem (ν j)
        (Submodule.mem_iSup_of_mem (fun e => (Finset.ne_of_mem_erase hj) (Fin.ext (hν e)))
          (Submodule.smul_mem _ _ (hmem j)))
    have h4 := Submodule.disjoint_def.1 (hind (ν k)) _ h2 h3
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), h4, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun χ => ?_)
  rw [coeff_formalCharacter, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hχ : ∃ k : Fin (n + 1), ν k = χ
  · obtain ⟨k, rfl⟩ := hχ
    rw [Finset.sum_eq_single (k : ℕ) (fun j _ hj => if_neg fun e => hj (hν e))
      (fun hk => absurd (Finset.mem_range.2 k.2) hk), if_pos rfl]
    have h5 := (Submodule.finrank_mono (hline k)).trans
      (finrank_span_singleton (hne k (Nat.lt_succ_iff.1 k.2))).le
    exact_mod_cast le_antisymm h5 (Submodule.one_le_finrank_iff.2 fun hbot =>
      hne k (Nat.lt_succ_iff.1 k.2) ((Submodule.eq_bot_iff _).1 hbot _ (hmem k)))
  · rw [Finset.sum_eq_zero fun j hj => if_neg fun e => hχ ⟨⟨j, Finset.mem_range.1 hj⟩, e⟩,
      Nat.cast_eq_zero, Submodule.finrank_eq_zero]
    refine by_contra fun hb0 => hχ ?_
    refine formalCharacter.mem_of_weightSpace_ne_bot
      (S := {χ | ∃ k : Fin (n + 1), ν k = χ}) ?_ hb0
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.mem_iSup_of_mem (ν k) (Submodule.mem_iSup_of_mem ⟨k, rfl⟩ (hmem k))

/-- For `sl₂` the character of `V_μ` with `μ(h) = n` is `∑ e^(μ - k α)`, `k` from `0` to `n`,
with `α` the positive root: the weights `n - 2 k`, each of multiplicity one. -/
theorem highestWeightCharacter_eq_sum (α : (cartan K).root) (hα : α.1 (hCartan K) = 2)
    (μ : Dual K (cartan K)) (n : ℕ) (hμ : μ (hCartan K) = n) :
    highestWeightCharacter (cartan K) b μ = ∑ k ∈ Finset.range (n + 1),
      AddMonoidAlgebra.single (μ - k • (rootSystem (cartan K)).root α) 1 := by
  have hd := finrank_simple K b hb μ n hμ
  have : FiniteDimensional K (ShiftedSimpleModule (cartan K) b (μ + halfSumPos (cartan K) b)) :=
    Module.finite_of_finrank_eq_succ hd
  have hg := fun k => pow_f_smul hα hμ (ShiftedSimpleModuleSanity.generator_ne_zero K b
    (μ + halfSumPos (cartan K) b) hb) ((mem_weightSpace _ _).2 fun x => by
      rw [ShiftedSimpleModuleSanity.ι_smul_generator, add_sub_cancel_right]) k
  refine formalCharacter_eq_sum K hd (fun i j hij => ?_) (fun k => (hg k).1) fun k => (hg k).2
  have h1 := LinearMap.congr_fun hij (hCartan K)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, rootSystem_root_apply,
    Weight.toLinear_apply, hα, nsmul_eq_mul, sub_right_inj] at h1
  exact Nat.cast_injective (mul_right_cancel₀ two_ne_zero h1)

omit hb in
/-- A base with `e` positive exists; with it the weights with the values `n = 0, 1, 2, …` at `h`
are dominant and the one with the value `-1` is not. -/
theorem exists_base_isDominantWeight :
    ∃ b : (rootSystem (cartan K)).Base, ∀ μ : Dual K (cartan K),
      ((∃ n : ℕ, μ (hCartan K) = n) → IsDominantWeight (cartan K) b μ) ∧
        (μ (hCartan K) = -1 → ¬ IsDominantWeight (cartan K) b μ) :=
  (exists_base_isPos_iff K).elim fun b hb => ⟨b, fun μ =>
    ⟨(isDominantWeight_iff K b hb μ).2, not_isDominantWeight K b hb μ⟩⟩

omit hb in
/-- A base with `e` positive exists; with it the module with `μ(h) = n` has the `n + 1` weights
`μ - k α`, each once. -/
theorem exists_base_highestWeightCharacter_eq_sum :
    ∃ (b : (rootSystem (cartan K)).Base) (α : (cartan K).root), α.1 (hCartan K) = 2 ∧
      ∀ (μ : Dual K (cartan K)) (n : ℕ), μ (hCartan K) = n →
        highestWeightCharacter (cartan K) b μ = ∑ k ∈ Finset.range (n + 1),
          AddMonoidAlgebra.single (μ - k • (rootSystem (cartan K)).root α) 1 := by
  obtain ⟨b, hb⟩ := exists_base_isPos_iff K
  obtain ⟨α, hα⟩ := exists_root_apply_two K
  exact ⟨b, α, hα, highestWeightCharacter_eq_sum K b hb α hα⟩

omit hb in
/-- Bases with `e` positive exist, so for `sl₂` there are dominant weights and the trivial module
has the character `1`. -/
theorem exists_base_highestWeightCharacter_zero :
    ∃ b : (rootSystem (cartan K)).Base, IsDominantWeight (cartan K) b 0 ∧
      highestWeightCharacter (cartan K) b 0 = AddMonoidAlgebra.single 0 1 :=
  (exists_base_isPos_iff K).elim fun b hb =>
    ⟨b, (isDominantWeight_iff K b hb 0).2 ⟨0, by simp⟩, highestWeightCharacter_zero K b hb⟩

end Sl2

/-! ### `sl₃` -/

section Sl3

open Sl3Chevalley SpecialLinear

/-- In `sl₃` a simple root takes a natural value at its own coroot but is not dominant: dominance
is asked at every positive coroot, not at one of them. -/
theorem exists_not_isDominantWeight_sl3 :
    ∃ i : cartan.root, basis.base.IsPos i ∧ (i.1 : cartan →ₗ[ℚ] ℚ) (coroot i.1) = (2 : ℕ) ∧
      ¬ IsDominantWeight cartan basis.base (Weight.toLinear ℚ cartan (sl (Fin 3) ℚ) i.1) := by
  obtain ⟨i, j, hij, hs, hp, -⟩ := exists_simpleRoots
  have hi : i ∈ basis.base.support := by
    rw [← Finset.mem_coe, hs]; exact Set.mem_insert _ _
  have hj : j ∈ basis.base.support := by
    rw [← Finset.mem_coe, hs]; exact Set.mem_insert_of_mem _ rfl
  refine ⟨i, basis.base.isPos_of_mem_support hi, ?_, fun h => ?_⟩
  · have := (rootSystem cartan).pairing_same i
    rw [rootSystem_pairing_apply] at this
    simpa using this
  · obtain ⟨n, hn⟩ := h j (basis.base.isPos_of_mem_support hj)
    rw [rootSystem_pairing_apply] at hp
    have hn' : (-1 : ℚ) = n := hp ▸ hn
    have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    linarith

end Sl3

end FormalCharacterSanity

end LieAlgebra.IsKilling

end
