import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.LawrenceKrammer.HighestWeightVector
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.Lemmas.QuantumGroup.VermaBraidingTwoStrands
import Canon.Lemmas.YangBaxter.GenericVerma
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The braid group on tensor powers of a generic Verma module

For `q` not a root of unity the normalised braiding of the Verma module of highest weight `s`
(see `YangBaxter.yangBaxter_genericVerma`) is bijective
(`YangBaxter.bijective_genericVerma`) and gives an action of the braid group on every tensor power
(`YangBaxter.exists_braidGroup_genericVerma`). On the tensor basis it acts through two
neighbouring indices, and on the vectors of index two it is a frame in the sense of
`LawrenceKrammer.WeightTwoFrame` (`YangBaxter.weightTwoFrame_genericVerma`).
-/

open scoped TensorProduct

namespace YangBaxter

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {q s : kˣ}

section Bijective

variable {γ : ℕ → ℕ → k} (hγ₀ : ∀ a, γ a 0 = 1) (b : Module.Basis ℕ k V)
  (B : Module.End k (V ⊗[k] V))
  (hB : ∀ a c, B (b a ⊗ₜ[k] b c) = ∑ n ∈ Finset.range (a + 1),
    (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) * γ a n) •
      (b (c + n) ⊗ₜ[k] b (a - n)))
include hγ₀ hB

/-- The braiding of the generic Verma module is bijective: it is triangular. -/
theorem bijective_genericVerma : Function.Bijective B := by
  let bb := b.tensorProduct b
  have hlead : ∀ a c : ℕ, ((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * a * c) ≠ 0 := fun a c =>
    mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ q.ne_zero)
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    by_contra hne
    have hsupp : (bb.repr x).support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      exact fun h => hne (bb.repr.map_eq_zero_iff.1 h)
    obtain ⟨⟨a, c⟩, hmem, hmax⟩ := (bb.repr x).support.exists_max_image (fun p => p.1) hsupp
    have hsum : x = ∑ p ∈ (bb.repr x).support, bb.repr x p • bb p := by
      conv_lhs => rw [← bb.linearCombination_repr x]
      rfl
    have h := congrArg (fun z => bb.repr z (c, a)) hx
    simp only [map_zero, Finsupp.zero_apply] at h
    rw [hsum] at h
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h
    rw [Finset.sum_eq_single (a, c)] at h
    · simp only [bb, Module.Basis.tensorProduct_apply, hB, map_sum, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h
      rw [Finset.sum_eq_single 0] at h
      · simp [hγ₀] at h
        exact Finsupp.mem_support_iff.1 hmem h
      · intro n hn hn0
        have : n ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
        simp [Module.Basis.tensorProduct_repr_tmul_apply, show a - n ≠ a by omega]
      · simp
    · rintro ⟨a', c'⟩ hp hne'
      have hle : a' ≤ a := hmax _ hp
      simp only [bb, Module.Basis.tensorProduct_apply, hB, map_sum, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun n hn => ?_)
      have hn' : n ≤ a' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      by_cases h1 : a' - n = a
      · have : c' + n ≠ c := fun h2 => hne' (Prod.ext (by omega) (by omega))
        simp [Module.Basis.tensorProduct_repr_tmul_apply, this]
      · simp [Module.Basis.tensorProduct_repr_tmul_apply, h1]
    · intro h0
      exact absurd hmem h0
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← bb.span_eq, Submodule.span_le]
    rintro _ ⟨⟨c, a⟩, rfl⟩
    show bb (c, a) ∈ LinearMap.range B
    induction a using Nat.strong_induction_on generalizing c with
    | _ a ih =>
      have h := hB a c
      rw [Finset.sum_range_succ', hγ₀] at h
      have hterm : (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * a * c)) • bb (c, a) ∈
          LinearMap.range B := by
        have hrest : ∑ n ∈ Finset.range a, (((s⁻¹ : kˣ) : k) ^ (a + c) *
            (q : k) ^ (2 * (a - (n + 1)) * (c + (n + 1))) * γ a (n + 1)) •
              (b (c + (n + 1)) ⊗ₜ[k] b (a - (n + 1))) ∈ LinearMap.range B := by
          refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ ?_
          have := Finset.mem_range.1 hn
          simpa [bb] using ih (a - (n + 1)) (by omega) (c + (n + 1))
        have := Submodule.sub_mem _ (LinearMap.mem_range_self B (b a ⊗ₜ[k] b c)) hrest
        rw [h, add_sub_cancel_left] at this
        simpa [bb] using this
      exact (Submodule.smul_mem_iff _ (hlead a c)).1 hterm

/-- The Artin generators act on the tensor powers of the generic Verma module by the braiding of
two neighbouring factors. -/
theorem exists_braidGroup_genericVerma (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hγ : ∀ a n, γ a (n + 1) *
        (((q ^ ((n : ℤ) + 1) : kˣ) : k) - ((q ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
      γ a n * (q : k) ^ n * raiseScalar q s (a - n)) (n : ℕ) :
    ∃ τ : Braid.BraidGroup n →* (Module.End k (⨂[k]^n V))ˣ, ∀ i : Fin (n - 1),
      (τ (Braid.BraidGroup.σ i)).val = TensorPower.adjacentOperator k V n i B := by
  have hu : ∀ i : Fin (n - 1), IsUnit (TensorPower.adjacentOperator k V n i B) := fun i =>
    TensorPower.isUnit_adjacentOperator n i
      ((Module.End.isUnit_iff B).2 (bijective_genericVerma hγ₀ b B hB))
  refine ⟨Braid.BraidGroup.lift (fun i => (hu i).unit) ?_ ?_, fun i => ?_⟩
  · intro i j h
    exact Units.ext (TensorPower.adjacentOperator_comm i j h B B)
  · intro i j h
    exact Units.ext (TensorPower.adjacentOperator_braid i j (by omega) B
      (yangBaxter_genericVerma hγ₀ hγ hq b B hB))
  · simp

omit hγ₀ in
/-- The action on a vector of the tensor basis, with the indices of the factors given by a
function on the natural numbers. -/
theorem adjacentOperator_genericVerma_apply (n : ℕ) (i : Fin (n - 1)) (g : ℕ → ℕ) :
    TensorPower.adjacentOperator k V n i B (PiTensorProduct.tprod k fun x : Fin n => b (g x)) =
      ∑ m ∈ Finset.range (g i + 1), (((s⁻¹ : kˣ) : k) ^ (g i + g (i + 1)) *
        (q : k) ^ (2 * (g i - m) * (g (i + 1) + m)) * γ (g i) m) •
          PiTensorProduct.tprod k fun x : Fin n => b (Function.update
            (Function.update g i (g (i + 1) + m)) (i + 1) (g i - m) x) := by
  have hi : (i : ℕ) + 1 < n := by omega
  rw [TensorPower.adjacentOperator_tprod i (a := ⟨i, by omega⟩) (b := ⟨i + 1, hi⟩)
    (by simp [Fin.ext_iff]) rfl rfl, hB, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, TensorPower.insertTwo_tmul]
  congr 2
  funext x
  simp only [Function.update_apply, Fin.ext_iff]
  split_ifs <;> rfl

/-- The basis vectors of index two on the first three factors are a frame: the braidings of the
tensor power act on them by the six formulas of the braiding on indices at most two. -/
theorem weightTwoFrame_genericVerma (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hγ : ∀ a n, γ a (n + 1) *
        (((q ^ ((n : ℤ) + 1) : kˣ) : k) - ((q ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
      γ a n * (q : k) ^ n * raiseScalar q s (a - n)) (n : ℕ)
    (τ : Braid.BraidGroup n →* (Module.End k (⨂[k]^n V))ˣ)
    (hτ : ∀ i : Fin (n - 1),
      (τ (Braid.BraidGroup.σ i)).val = TensorPower.adjacentOperator k V n i B) :
    LawrenceKrammer.WeightTwoFrame (A := Module.End k (⨂[k]^n V)) q s
      (fun i => τ (Braid.BraidGroup.σNat n i)) n
      (PiTensorProduct.tprod k fun x : Fin n => b ([2, 0, 0].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin n => b ([0, 2, 0].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin n => b ([0, 0, 2].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin n => b ([1, 1, 0].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin n => b ([1, 0, 1].getD x 0))
      (PiTensorProduct.tprod k fun x : Fin n => b ([0, 1, 1].getD x 0)) := by
  have hq1 : ((q ^ ((1 : ℕ) : ℤ) : kˣ) : k) - ((q ^ (-((1 : ℕ) : ℤ)) : kˣ) : k) ≠ 0 := by
    simpa using zpow_sub_zpow_neg_ne_zero hq 0
  have g11 : γ 1 1 = (s : k) - (s⁻¹ : kˣ) := by
    apply mul_right_cancel₀ hq1
    have := hγ 1 0
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add, hγ₀, pow_zero, mul_one, one_mul] at this
    rw [Nat.cast_one, this]
    simp [raiseScalar, mul_comm]
  have g21 : γ 2 1 = LawrenceKrammer.raiseTwoCoeff q s := by
    apply mul_right_cancel₀ hq1
    have := hγ 2 0
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add, hγ₀, pow_zero, mul_one, one_mul] at this
    rw [Nat.cast_one, this]
    simp only [raiseScalar, LawrenceKrammer.raiseTwoCoeff]
    norm_num [zpow_ofNat]
    have hq0 : (q : k) ≠ 0 := q.ne_zero
    field_simp
    ring
  have g22 : γ 2 2 = LawrenceKrammer.doubleRaiseCoeff q s := by
    apply mul_right_cancel₀ (zpow_sub_zpow_neg_ne_zero hq 1)
    have := hγ 2 1
    rw [g21] at this
    simp only [Nat.reduceAdd, Nat.reduceSub] at this
    rw [this]
    simp only [raiseScalar, LawrenceKrammer.raiseTwoCoeff, LawrenceKrammer.doubleRaiseCoeff,
      pow_one, Nat.cast_one]
    norm_num [zpow_ofNat]
    have hq0 : (q : k) ≠ 0 := q.ne_zero
    have hs0 : (s : k) ≠ 0 := s.ne_zero
    field_simp
    ring
  -- the action of the generators on the basis vectors
  have act : ∀ (i : ℕ) (hi : i + 1 < n) (g : ℕ → ℕ),
      τ (Braid.BraidGroup.σNat n i) • PiTensorProduct.tprod k (fun x : Fin n => b (g x)) =
        ∑ m ∈ Finset.range (g i + 1), (((s⁻¹ : kˣ) : k) ^ (g i + g (i + 1)) *
          (q : k) ^ (2 * (g i - m) * (g (i + 1) + m)) * γ (g i) m) •
            PiTensorProduct.tprod k fun x : Fin n => b (Function.update
              (Function.update g i (g (i + 1) + m)) (i + 1) (g i - m) x) := by
    intro i hi g
    rw [Units.smul_def, Braid.BraidGroup.σNat_of_lt (by omega), hτ]
    exact adjacentOperator_genericVerma_apply b B hB n ⟨i, by omega⟩ g
  have vec : ∀ (g : ℕ → ℕ) (l : List ℕ), (∀ x : ℕ, g x = l.getD x 0) →
      (PiTensorProduct.tprod k fun x : Fin n => b (g x)) =
        PiTensorProduct.tprod k fun x : Fin n => b (l.getD x 0) := fun g l h => by
    simp only [h]
  have fix : ∀ (i : ℕ), 2 ≤ i → i + 1 < n → ∀ p p' : ℕ,
      τ (Braid.BraidGroup.σNat n i) •
          PiTensorProduct.tprod k (fun x : Fin n => b ([p, p', 0].getD x 0)) =
        PiTensorProduct.tprod k fun x : Fin n => b ([p, p', 0].getD x 0) := by
    intro i hi hin p p'
    have h0 : ∀ x, 2 ≤ x → [p, p', 0].getD x 0 = 0 := by
      intro x hx
      match x, hx with
      | 2, _ => rfl
      | x + 3, _ => simp
    rw [act i hin fun x => [p, p', 0].getD x 0]
    simp only [h0 i hi, h0 (i + 1) (by omega), zero_add, Finset.sum_range_one, hγ₀, Nat.sub_zero,
      pow_zero, mul_one, one_smul, mul_zero]
    refine vec _ _ fun x => ?_
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1, h0 _ (by omega)]
    · rw [h2, h0 _ (by omega)]
    · rfl
  have act₀ : 1 < n → ∀ p p' p'' : ℕ,
      τ (Braid.BraidGroup.σNat n 0) •
          PiTensorProduct.tprod k (fun x : Fin n => b ([p, p', p''].getD x 0)) =
        ∑ m ∈ Finset.range (p + 1), (((s⁻¹ : kˣ) : k) ^ (p + p') *
          (q : k) ^ (2 * (p - m) * (p' + m)) * γ p m) •
            PiTensorProduct.tprod k (fun x : Fin n => b ([p' + m, p - m, p''].getD x 0)) := by
    intro h p p' p''
    rw [act 0 (by omega) fun x => [p, p', p''].getD x 0]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine vec _ _ fun x => ?_
    match x with
    | 0 | 1 => simp
    | 2 | x + 3 => simp
  have act₁ : 2 < n → ∀ p p' p'' : ℕ,
      τ (Braid.BraidGroup.σNat n 1) •
          PiTensorProduct.tprod k (fun x : Fin n => b ([p, p', p''].getD x 0)) =
        ∑ m ∈ Finset.range (p' + 1), (((s⁻¹ : kˣ) : k) ^ (p' + p'') *
          (q : k) ^ (2 * (p' - m) * (p'' + m)) * γ p' m) •
            PiTensorProduct.tprod k (fun x : Fin n => b ([p, p'' + m, p' - m].getD x 0)) := by
    intro h p p' p''
    rw [act 1 (by omega) fun x => [p, p', p''].getD x 0]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine vec _ _ fun x => ?_
    match x with
    | 0 | 1 => simp
    | 2 | x + 3 => simp
  refine ⟨⟨fun i j hij hj => by
      simp only [← map_mul, (Braid.BraidGroup.σNat_rel n).comm i j hij hj], fun i hi => by
      simp only [← map_mul, (Braid.BraidGroup.σNat_rel n).braid i hi]⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun i hi hin => fix i hi hin 2 0, fun i hi hin => fix i hi hin 1 1,
    fun i hi hin => fix i hi hin 0 2⟩ <;>
  · first
      | rw [act₀ (by omega)]
      | rw [act₁ (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hγ₀, g11, g21, g22,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.sub_zero, pow_zero, pow_one, mul_one,
      one_mul, one_smul]
    try (simp only [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, ← sq]; done)
    try module

end Bijective

end YangBaxter
