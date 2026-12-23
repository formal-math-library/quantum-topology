import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Grading
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralTensor

/-!
# Divided standard vectors span the integral form

Lists of items from left to right stand for vectors as Stendhal triples do, with an item
`some (i, r)` for `r` black strands of colour `i` acting by the divided power `F_i^(r)` and
`none` for a red strand. These vectors span the integral form over `ℤ[q, q⁻¹]`.

## Main statements

* `Canon.QuantumGroup.HighestWeightTensor.span_dividedStandardVector`
-/

noncomputable section

open TensorProduct

namespace Canon.QuantumGroup

universe u

variable {I : Type u} {D : CartanDatum I}

/-- The negative copy takes divided powers to divided powers. -/
lemma toQuantumGroup_dividedPower' (i : I) (r : ℕ) :
    NegativeHalf.toQuantumGroup D.rootLattice (NegativeHalf.dividedPower i r) = dividedF i r := by
  simp [NegativeHalf.dividedPower, dividedF]

/-- Divided powers preserve the integral module. -/
lemma dividedF_smul_mem_integralHighestWeight {n : I → ℕ} (i : I) (r : ℕ)
    {y : HighestWeightModule D n} (hy : y ∈ integralHighestWeight D n) :
    (dividedF i r : QuantumGroup D.rootLattice qVar) • y ∈ integralHighestWeight D n := by
  obtain ⟨x, hx, rfl⟩ := mem_integralHighestWeight.1 hy
  refine mem_integralHighestWeight.2 ⟨NegativeHalf.dividedPower i r * x,
    mul_mem (NegativeHalf.dividedPower_mem_integralForm i r) hx, ?_⟩
  rw [projHighestWeight_apply, projHighestWeight_apply, map_mul, mul_smul,
    toQuantumGroup_dividedPower']

/-- Powers of `K_i⁻¹` preserve the integral module. -/
lemma K_zsmul_smul_mem_integralHighestWeight {n : I → ℕ} (i : I) (k : ℕ)
    {y : HighestWeightModule D n} (hy : y ∈ integralHighestWeight D n) :
    (K ((-(k : ℤ)) • D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • y ∈
      integralHighestWeight D n := by
  rw [← K_neg_pow]
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ', mul_smul]
    exact K_neg_root_smul_mem_integralHighestWeight i ih

/-- Submodules over `ℤ[q, q⁻¹]` are stable under powers of `q_i`. -/
lemma qi_zpow_smul_mem_integralForm {ℓ : ℕ} {n : Fin ℓ → I → ℕ} (i : I) (c : ℤ)
    {S : Submodule (LaurentPolynomial ℤ) (HighestWeightTensor D n)}
    {z : HighestWeightTensor D n} (hz : z ∈ S) :
    (((qVar ^ D.d i) ^ c : (RatFunc ℚ)ˣ) : RatFunc ℚ) • z ∈ S := by
  rw [← zpow_natCast qVar, ← zpow_mul, ← integralLaurentHom_T,
    ← HighestWeightTensor.laurent_smul_def]
  exact Submodule.smul_mem _ _ hz

namespace HighestWeightTensor

/-- A divided power on a product. -/
lemma dividedF_smul_snoc {m : ℕ} {n : Fin (m + 1) → I → ℕ} (i : I) (r : ℕ)
    (x : HighestWeightTensor D (Fin.init n)) (y : HighestWeightModule D (n (Fin.last m))) :
    (dividedF i r : QuantumGroup D.rootLattice qVar) • snoc D n (x ⊗ₜ y) =
      ∑ j ∈ Finset.range (r + 1),
        (((qVar ^ D.d i) ^ ((j : ℤ) * ((r : ℤ) - j)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          snoc D n (((dividedF i (r - j) : QuantumGroup D.rootLattice qVar) • x) ⊗ₜ
            ((dividedF i j : QuantumGroup D.rootLattice qVar) •
              (K ((-((r - j : ℕ) : ℤ)) • D.rootLattice.root i) :
                QuantumGroup D.rootLattice qVar) • y)) := by
  rw [smul_snoc, show comulHom D.rootLattice qVar (dividedF i r) =
    Coalgebra.comul (R := RatFunc ℚ) (dividedF i r : QuantumGroup D.rootLattice qVar) from rfl,
    comul_dividedF]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← mul_smul]
  rfl

/-- The integral form is stable under divided powers. -/
theorem dividedF_smul_mem_integralForm (i : I) : ∀ {ℓ : ℕ} {n : Fin ℓ → I → ℕ} (r : ℕ)
    {z : HighestWeightTensor D n}, z ∈ integralForm D n →
      (dividedF i r : QuantumGroup D.rootLattice qVar) • z ∈ integralForm D n
  | 0, n, r, z, hz => by
    obtain ⟨c, rfl⟩ := (empty D n).surjective z
    cases r with
    | zero => simpa [dividedF, qFactorial_zero] using hz
    | succ r => simp [smul_empty, dividedF, counitHom_F]
  | m + 1, n, r, z, hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      rw [dividedF_smul_snoc]
      exact Submodule.sum_mem _ fun j _ => qi_zpow_smul_mem_integralForm i _
        (snoc_mem_integralForm (dividedF_smul_mem_integralForm i _ hx)
          (dividedF_smul_mem_integralHighestWeight i _
            (K_zsmul_smul_mem_integralHighestWeight i _ hy)))
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [laurent_smul_def, smul_comm, ← laurent_smul_def]
      exact Submodule.smul_mem _ c ha

/-- The vector of a list of items read from the right. -/
def dividedStandardVectorFromRight (D : CartanDatum I) :
    ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ), List (Option (I × ℕ)) → HighestWeightTensor D n
  | 0, n, [] => empty D n 1
  | 0, _, none :: _ => 0
  | _ + 1, _, [] => 0
  | m + 1, n, none :: w => snoc D n
      (dividedStandardVectorFromRight D (Fin.init n) w ⊗ₜ highestWeightVector D (n (Fin.last m)))
  | _, n, some p :: w =>
      (dividedF p.1 p.2 : QuantumGroup D.rootLattice qVar) • dividedStandardVectorFromRight D n w

/-- The standard vector of a list of items, divided powers and red strands, from left to right. -/
def dividedStandardVector (D : CartanDatum I) {ℓ : ℕ} (n : Fin ℓ → I → ℕ)
    (w : List (Option (I × ℕ))) : HighestWeightTensor D n :=
  dividedStandardVectorFromRight D n w.reverse

/-- The divided standard vector of no strands. -/
lemma dividedStandardVector_nil (n : Fin 0 → I → ℕ) :
    dividedStandardVector D n [] = empty D n 1 := by
  simp [dividedStandardVector, dividedStandardVectorFromRight]

/-- A red strand on the right tensors with a highest weight vector. -/
lemma dividedStandardVector_append_none {m : ℕ} (n : Fin (m + 1) → I → ℕ)
    (w : List (Option (I × ℕ))) :
    dividedStandardVector D n (w ++ [none]) = snoc D n
      (dividedStandardVector D (Fin.init n) w ⊗ₜ highestWeightVector D (n (Fin.last m))) := by
  simp [dividedStandardVector, dividedStandardVectorFromRight]

/-- A block of black strands on the right acts by a divided power. -/
lemma dividedStandardVector_append_some {ℓ : ℕ} (n : Fin ℓ → I → ℕ) (w : List (Option (I × ℕ)))
    (i : I) (r : ℕ) : dividedStandardVector D n (w ++ [some (i, r)]) =
      (dividedF i r : QuantumGroup D.rootLattice qVar) • dividedStandardVector D n w := by
  cases ℓ <;> simp [dividedStandardVector, dividedStandardVectorFromRight]

/-- Divided standard vectors are integral. -/
theorem dividedStandardVector_mem_integralForm : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ)
    (w : List (Option (I × ℕ))), dividedStandardVector D n w ∈ integralForm D n := by
  intro ℓ n w
  induction w using List.reverseRecOn generalizing ℓ with
  | nil =>
    cases ℓ with
    | zero => rw [dividedStandardVector_nil]; exact Submodule.subset_span rfl
    | succ m => simp [dividedStandardVector, dividedStandardVectorFromRight]
  | append_singleton w s ih =>
    cases s with
    | some p =>
      rw [dividedStandardVector_append_some]
      exact dividedF_smul_mem_integralForm _ _ (ih n)
    | none =>
      cases ℓ with
      | zero => simp [dividedStandardVector, dividedStandardVectorFromRight]
      | succ m =>
        rw [dividedStandardVector_append_none]
        exact snoc_mem_integralForm (ih _) highestWeightVector_mem_integralHighestWeight

/-- The divided standard vectors span the integral form over `ℤ[q, q⁻¹]`. -/
theorem span_dividedStandardVector : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ),
    Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedStandardVector D n)) =
      integralForm D n := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro n
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, rfl⟩
      exact dividedStandardVector_mem_integralForm n w
    · rintro _ rfl
      exact Submodule.subset_span ⟨[], dividedStandardVector_nil n⟩
  | succ m ih =>
    intro n
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨w, rfl⟩
      exact dividedStandardVector_mem_integralForm n w
    set S := Submodule.span (LaurentPolynomial ℤ) (Set.range (dividedStandardVector D n))
    have hS : ∀ (i : I) (r : ℕ) {z : HighestWeightTensor D n}, z ∈ S →
        (dividedF i r : QuantumGroup D.rootLattice qVar) • z ∈ S := fun i r z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, rfl⟩ := hz
        exact Submodule.subset_span ⟨_, dividedStandardVector_append_some n w i r⟩
      | zero => simp
      | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
      | smul c a _ ha =>
        rw [laurent_smul_def, smul_comm, ← laurent_smul_def]
        exact Submodule.smul_mem _ c ha
    have key : ∀ (w : List (I × ℕ)), ∀ x ∈ integralForm D (Fin.init n),
        snoc D n (x ⊗ₜ projHighestWeight D (n (Fin.last m)) (NegativeHalf.dividedWord D w))
          ∈ S := by
      intro w
      induction w with
      | nil =>
        intro x hx
        rw [← ih] at hx
        rw [NegativeHalf.dividedWord_nil, projHighestWeight_one]
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨z, rfl⟩ := hx
          exact Submodule.subset_span ⟨_, dividedStandardVector_append_none n z⟩
        | zero => simp
        | add a b _ _ ha hb => rw [add_tmul, map_add]; exact add_mem ha hb
        | smul c a _ ha =>
          rw [laurent_smul_def, ← smul_tmul', map_smul, ← laurent_smul_def]
          exact Submodule.smul_mem _ c ha
      | cons p w ihw =>
        obtain ⟨i, r⟩ := p
        set y := projHighestWeight D (n (Fin.last m)) (NegativeHalf.dividedWord D w) with hy
        have hy' : ∃ c : ℤ, ∀ k : ℕ,
            (K ((-(k : ℤ)) • D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • y =
              (((qVar ^ D.d i) ^ (c * k) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • y := by
          have hwl := degreeSpace_le_weightLine D (n (Fin.last m)) i _
            ⟨_, NegativeHalf.dividedWord_mem_weightSpace w, rfl⟩
          rw [mem_weightLine, ← hy] at hwl
          refine ⟨-degreeWeight D (n (Fin.last m)) ((w.map fun p => Finsupp.single p.1 p.2).sum) i,
            fun k => ?_⟩
          have h1 : (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • y =
              (((qVar ^ D.d i) ^ (-degreeWeight D (n (Fin.last m))
                ((w.map fun p => Finsupp.single p.1 p.2).sum) i) : (RatFunc ℚ)ˣ) :
                  RatFunc ℚ) • y := by
            have e := congrArg
              ((K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) • ·) hwl
            simp only [← mul_smul, Ki_eq, K_neg_mul_K, one_smul] at e
            rw [smul_comm] at e
            conv_rhs => rw [e, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
          rw [← K_neg_pow]
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ', mul_smul, ihk, smul_comm, h1, smul_smul, ← Units.val_mul, ← zpow_add]
            congr 3
            push_cast
            ring
        obtain ⟨c, hc⟩ := hy'
        rw [NegativeHalf.dividedWord_cons, projHighestWeight_apply, map_mul, mul_smul,
          ← projHighestWeight_apply, toQuantumGroup_dividedPower', ← hy]
        induction r using Nat.strong_induction_on with
        | _ r ihr =>
          intro x hx
          have hxy := hS i r (ihw x hx)
          rw [dividedF_smul_snoc, Finset.sum_range_succ] at hxy
          have hlast : ((((qVar ^ D.d i) ^ ((r : ℤ) * ((r : ℤ) - r))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
              snoc D n (((dividedF i (r - r) : QuantumGroup D.rootLattice qVar) • x) ⊗ₜ
                ((dividedF i r : QuantumGroup D.rootLattice qVar) •
                  (K ((-((r - r : ℕ) : ℤ)) • D.rootLattice.root i) :
                    QuantumGroup D.rootLattice qVar) • y)) =
              snoc D n (x ⊗ₜ ((dividedF i r : QuantumGroup D.rootLattice qVar) • y)) := by
            simp [dividedF, qFactorial_zero]
          rw [hlast] at hxy
          refine (Submodule.add_mem_iff_right _ (Submodule.sum_mem _ fun j hj => ?_)).1 hxy
          rw [hc, smul_comm _ (((qVar ^ D.d i) ^ _ : (RatFunc ℚ)ˣ) : RatFunc ℚ) y,
            tmul_smul, map_smul]
          exact qi_zpow_smul_mem_integralForm i _ (qi_zpow_smul_mem_integralForm i _
            (ihr j (Finset.mem_range.1 hj) _ (dividedF_smul_mem_integralForm i _ hx)))
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_integralHighestWeight.1 hy
    have hp' : p ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range (NegativeHalf.dividedWord D)) :=
      NegativeHalf.span_dividedWord.ge hp
    clear hy hp
    induction hp' using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨w, rfl⟩ := hp
      exact key w x hx
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, tmul_add, map_add]
      exact add_mem ha hb
    | smul c a _ ha =>
      rw [NegativeHalf.laurent_smul_def, map_smul, tmul_smul, map_smul, ← laurent_smul_def]
      exact Submodule.smul_mem _ c ha

end HighestWeightTensor

end Canon.QuantumGroup

end
