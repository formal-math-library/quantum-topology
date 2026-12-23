/-
The lowering operators carry singular vectors of any weight to singular vectors of an antidominant
one.
-/
import Canon.Lemmas.RootDatum.HighestWeight.Singular

/-!
# From dominant to antidominant singular vectors

On a representation with integral weights a singular vector of weight `μ` with `a = ⟨μ, αᵢ^∨⟩ ≥ 0`
goes to another one under `f i ^ (a + 1)`. Along a chain of simple reflections every weight becomes
antidominant, and this gives a product of lowering operators on the singular vectors of one weight.

## Main results

* `RootPairing.Base.WeightRep.IsSingular.f_pow`: one step.
* `RootPairing.Base.WeightRep.exists_isSingular_antidominant`: the chain.
-/

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}

/-- A regular weight that is not antidominant is made smaller by a simple reflection: the number of
positive coroots on which it is positive goes down. -/
theorem ncard_reflection_lt [Finite ι] [P.IsReduced] {i : ι} (hi : i ∈ b.support) {μ : X}
    (hμ : 0 < P.coroot' i μ) :
    {j | b.IsPos j ∧ 0 < P.coroot' j (P.reflection i μ)}.ncard <
      {j | b.IsPos j ∧ 0 < P.coroot' j μ}.ncard := by
  have h1 : P.reflectionPerm i '' {j | b.IsPos j ∧ 0 < P.coroot' j (P.reflection i μ)} ⊆
      {j | b.IsPos j ∧ 0 < P.coroot' j μ} \ {i} := by
    rintro _ ⟨j, ⟨hj, hjμ⟩, rfl⟩
    have hji : j ≠ i := by
      rintro rfl
      rw [P.reflection_apply, map_sub, map_smul, P.root_coroot'_eq_pairing, P.pairing_same,
        smul_eq_mul] at hjμ
      linarith
    rw [P.coroot'_reflection] at hjμ
    refine ⟨⟨hj.reflectionPerm hi hji, hjμ⟩, fun h => ?_⟩
    have h2 : j = P.reflectionPerm i i := by
      rw [← P.reflectionPerm_self i j, Set.mem_singleton_iff.1 h]
    refine ((RootPairing.Base.IsPos.neg_iff_not b i).1 ?_) (b.isPos_of_mem_support hi)
    rwa [h2] at hj
  rw [← Set.ncard_image_of_injective _ (P.reflectionPerm i).injective]
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans_lt ?_
  exact Set.ncard_sdiff_singleton_lt_of_mem ⟨b.isPos_of_mem_support hi, hμ⟩ (Set.toFinite _)

namespace WeightRep

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : WeightRep k b V)

variable {ρ} in
/-- A power of one lowering operator carries singular vectors to singular vectors. -/
theorem IsSingular.f_pow {i : b.support} {μ : X} {x : V} (hx : ρ.IsSingular μ x) {a : ℕ}
    (ha : P.coroot' i μ = a) :
    ρ.IsSingular (P.reflection i μ - P.root i) ((ρ.f i ^ (a + 1)) x) where
  mem := by
    have h := ρ.f_pow_mem i hx.mem (a + 1)
    rwa [succ_nsmul, ← sub_sub, ← natCast_zsmul, ← ha, ← P.reflection_apply] at h
  e_eq_zero j := by
    obtain rfl | hij := eq_or_ne j i
    · rw [ρ.e_f_pow_succ j hx.mem, hx.e_eq_zero, map_zero, ha, sub_self, mul_zero, Int.cast_zero,
        zero_smul, add_zero]
    · induction a + 1 with
      | zero => exact hx.e_eq_zero j
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ρ.e_f_apply_of_ne hij, ih, map_zero]

/-- **From any weight to an antidominant one**: a product of lowering operators carries the singular
vectors of a weight to singular vectors of an antidominant weight. -/
theorem exists_isSingular_antidominant [Fintype ι] [P.IsReduced] (μ : X) :
    ∃ ν, (∀ i ∈ b.support, P.coroot' i ν < 0) ∧ ∃ u ∈ Submonoid.closure (Set.range ρ.f),
      ∀ x, ρ.IsSingular μ x → ρ.IsSingular ν (u x) := by
  induction hN : {j | b.IsPos j ∧ 0 < P.coroot' j (2 • μ + b.twoRho)}.ncard using
    Nat.strong_induction_on generalizing μ with
  | _ N ih =>
    by_cases h1 : ∀ i ∈ b.support, P.coroot' i μ < 0
    · exact ⟨μ, h1, 1, one_mem _, fun x hx => hx⟩
    push Not at h1
    obtain ⟨i, hi, hiμ⟩ := h1
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hiμ
    have h2 : 2 • (P.reflection i μ - P.root i) + b.twoRho = P.reflection i (2 • μ + b.twoRho) := by
      rw [map_add, map_nsmul, b.reflection_twoRho hi, smul_sub, two_nsmul (P.root i)]
      abel
    have hpos : 0 < P.coroot' i (2 • μ + b.twoRho) := by
      rw [map_add, map_nsmul, b.coroot'_twoRho hi, ha, nsmul_eq_mul]
      positivity
    obtain ⟨ν, hν, u, hu, huν⟩ := ih _ (hN ▸ h2 ▸ ncard_reflection_lt hi hpos) _ rfl
    exact ⟨ν, hν, u * ρ.f ⟨i, hi⟩ ^ (a + 1), mul_mem hu
      (pow_mem (Submonoid.subset_closure (Set.mem_range_self (⟨i, hi⟩ : b.support))) _),
      fun x hx => huν _ (hx.f_pow (i := ⟨i, hi⟩) ha)⟩

end WeightRep

end RootPairing.Base
