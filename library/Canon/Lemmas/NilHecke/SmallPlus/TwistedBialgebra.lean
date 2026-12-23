/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.NilHecke.SmallPlus.Cyclotomic

/-!
# The twisted bialgebra `u⁺_O`

The multiples of the divided powers make `u⁺_O` a graded algebra, and with its comultiplication
a twisted bialgebra for the unit `q²` and the pairing `m n` of degrees, so with the twist
`q^(-2 m n)` (`SmallQuantumPlus.exists_gradedAlgebra_isTwistedBialgebra`).
-/

noncomputable section

open Finset
open scoped TensorProduct

namespace SmallQuantumPlus

open NilHecke.SmallPlus

variable (p : ℕ) [Fact p.Prime]

/-- The multiples of `E^(n)`. -/
abbrev piece (n : ℕ) : Submodule (SmallQuantumRing p) (SmallQuantumPlus p) :=
  Submodule.span (SmallQuantumRing p) {dividedPower p n}

/-- The quantum binomial relation holds for some scalar. -/
theorem exists_mul_symFact {m n : ℕ} (hm : m < p) (hn : n < p) :
    ∃ c : SmallQuantumRing p, c * symFact (SmallQuantumRing.q p) m *
      symFact (SmallQuantumRing.q p) n = symFact (SmallQuantumRing.q p) (m + n) := by
  obtain ⟨u, hu⟩ := (isUnit_symFact_q p hm).mul (isUnit_symFact_q p hn)
  exact ⟨symFact (SmallQuantumRing.q p) (m + n) * ((u⁻¹ : (SmallQuantumRing p)ˣ) :
    SmallQuantumRing p), by rw [mul_assoc, ← hu, Units.inv_mul_cancel_right]⟩

/-- The divided powers from `p` on vanish. -/
theorem dividedPower_eq_zero_of_le {n : ℕ} (hn : p ≤ n) : dividedPower p n = 0 := by
  rw [dividedPower_eq]
  exact NilHecke.SmallPlus.dividedPower_eq_zero Fact.out (SmallQuantumRing.sum_q_sq p) hn _

/-- `E^(0) = 1`. -/
theorem dividedPower_zero_eq_one : dividedPower p 0 = 1 := by
  rw [dividedPower_eq, NilHecke.SmallPlus.dividedPower_zero]

/-- The pieces are multiplicative. -/
theorem gradedMonoid_piece : SetLike.GradedMonoid (piece p) where
  one_mem := Submodule.subset_span (dividedPower_zero_eq_one p).symm
  mul_mem m n x y hx hy := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [smul_mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    rcases Nat.lt_or_ge m p with hm | hm
    · rcases Nat.lt_or_ge n p with hn | hn
      · obtain ⟨c, hc⟩ := exists_mul_symFact p hm hn
        rw [dividedPower_mul_dividedPower p hc]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [dividedPower_eq_zero_of_le p hn, mul_zero]
        exact Submodule.zero_mem _
    · rw [dividedPower_eq_zero_of_le p hm, zero_mul]
      exact Submodule.zero_mem _

/-- The divided powers below `p` are a basis. -/
theorem exists_basis : ∃ e : Module.Basis (Fin p) (SmallQuantumRing p) (SmallQuantumPlus p),
    ∀ i : Fin p, e i = dividedPower p i := by
  have := SmallQuantumRing.nontrivial p
  simp only [dividedPower_eq]
  exact exists_basis_dividedPower Fact.out (SmallQuantumRing.sum_q_sq p)

/-- The pieces decompose `u⁺_O`. -/
theorem isInternal_piece : DirectSum.IsInternal (piece p) := by
  obtain ⟨e, he⟩ := exists_basis p
  have hle : ∀ n, piece p n ≤ Submodule.span _ (e '' {i | (i : ℕ) = n}) := fun n => by
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
    rcases Nat.lt_or_ge n p with hn | hn
    · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl, he ⟨n, hn⟩⟩
    · rw [dividedPower_eq_zero_of_le p hn]
      exact Submodule.zero_mem _
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun n => ?_) ?_
  · refine (e.linearIndependent.disjoint_span_image
      (s := {i | (i : ℕ) = n}) (t := {i | (i : ℕ) ≠ n})
      (Set.disjoint_left.2 fun i hi hi' => hi' hi)).mono (hle n) (iSup₂_le fun m hm => ?_)
    refine (hle m).trans (Submodule.span_mono (Set.image_mono fun i hi => ?_))
    show (i : ℕ) ≠ n
    rw [show (i : ℕ) = m from hi]
    exact hm
  · rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (i : ℕ)
      (by rw [he]; exact Submodule.mem_span_singleton_self _)

/-- The comultiplication is coassociative on divided powers. -/
theorem coassoc_dividedPower {r : ℕ} (hr : r < p) :
    (TensorProduct.assoc _ _ _ _).toLinearMap
        ((comul p).rTensor _ (comul p (dividedPower p r))) =
      (comul p).lTensor _ (comul p (dividedPower p r)) := by
  let R := SmallQuantumRing p
  have hle : ∀ ab ∈ antidiagonal r, ab.1 < p ∧ ab.2 < p := fun ab h => by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    omega
  have h₁ : ∀ ab ∈ antidiagonal r,
      (TensorProduct.assoc _ _ _ _).toLinearMap ((comul p).rTensor _
          (dividedPower p ab.1 ⊗ₜ[R] dividedPower p ab.2)) =
        ∑ cd ∈ antidiagonal ab.1,
          ((SmallQuantumRing.q p ^ (-((cd.1 * cd.2 : ℕ) : ℤ)) : Rˣ) : R) •
            (dividedPower p cd.1 ⊗ₜ[R] (dividedPower p cd.2 ⊗ₜ[R] dividedPower p ab.2)) :=
    fun ab h => by
      rw [LinearMap.rTensor_tmul, comul_dividedPower p (hle ab h).1, TensorProduct.sum_tmul,
        map_sum]
      refine sum_congr rfl fun cd _ => ?_
      rw [← TensorProduct.smul_tmul', map_smul]
      rfl
  have h₂ : ∀ ab ∈ antidiagonal r,
      (comul p).lTensor _ (dividedPower p ab.1 ⊗ₜ[R] dividedPower p ab.2) =
        ∑ cd ∈ antidiagonal ab.2,
          ((SmallQuantumRing.q p ^ (-((cd.1 * cd.2 : ℕ) : ℤ)) : Rˣ) : R) •
            (dividedPower p ab.1 ⊗ₜ[R] (dividedPower p cd.1 ⊗ₜ[R] dividedPower p cd.2)) :=
    fun ab h => by
      rw [LinearMap.lTensor_tmul, comul_dividedPower p (hle ab h).2, TensorProduct.tmul_sum]
      exact sum_congr rfl fun cd _ => TensorProduct.tmul_smul _ _ _
  rw [comul_dividedPower p hr, map_sum, map_sum, map_sum]
  simp only [map_smul]
  rw [sum_congr rfl fun ab h => by rw [h₁ ab h]]
  conv_rhs => rw [sum_congr rfl fun ab h => by rw [h₂ ab h]]
  simp only [smul_sum, smul_smul, ← Units.val_mul, ← zpow_add]
  simp only [Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩)
  case h =>
    rintro ⟨⟨i, j⟩, ⟨c, d⟩⟩ hx
    obtain ⟨-, rfl⟩ : i + j = r ∧ c + d = i := by simpa using hx
    congr 3
    push_cast
    ring
  all_goals
    simp +contextual only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, true_and,
      and_imp, implies_true, add_assoc, Prod.forall, Sigma.forall]
    try simp +contextual [← add_assoc]

/-- With its grading and comultiplication `u⁺_O` is a twisted bialgebra, for the twist
`q^(-2 m n)`. -/
theorem exists_gradedAlgebra_isTwistedBialgebra :
    ∃ _ : GradedAlgebra (piece p),
      IsTwistedBialgebra (SmallQuantumRing.q p ^ 2)
        ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)) (piece p) (comul p) := by
  classical
  let inst : GradedAlgebra (piece p) :=
    { gradedMonoid_piece p, (isInternal_piece p).chooseDecomposition with }
  obtain ⟨e, he⟩ := exists_basis p
  let R := SmallQuantumRing p
  have hone : comul p 1 = (1 : SmallQuantumPlus p) ⊗ₜ[SmallQuantumRing p] 1 := by
    rw [← dividedPower_zero_eq_one p, comul_dividedPower p (Fact.out : p.Prime).pos]
    simp
  refine ⟨inst, ⟨e.ext fun i => ?_, fun n x hx => ?_, hone, fun x y => ?_, ?_⟩⟩
  · rw [he]
    exact coassoc_dividedPower p i.isLt
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases Nat.lt_or_ge n p with hn | hn
    · rw [comul_dividedPower p hn]
      exact Submodule.sum_mem _ fun ab hab => Submodule.smul_mem _ _
        (TwistedBialgebra.tmul_mem_iSup_range (piece p)
          (Finset.HasAntidiagonal.mem_antidiagonal.1 hab)
          (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _))
    · rw [dividedPower_eq_zero_of_le p hn, map_zero]
      exact Submodule.zero_mem _
  · suffices h : (LinearMap.mul R (SmallQuantumPlus p)).compr₂ (comul p) =
        (TwistedBialgebra.mul (SmallQuantumRing.q p ^ 2)
          ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)) (piece p)).compl₁₂
            (comul p) (comul p) from LinearMap.congr_fun₂ h x y
    refine e.ext fun i => e.ext fun j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', he]
    rw [comul_dividedPower_mul_dividedPower p i.isLt j.isLt, comul_dividedPower p i.isLt,
      comul_dividedPower p j.isLt]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [TwistedBialgebra.mul_tmul_of_mem _ _ (piece p) _ _
      (Submodule.mem_span_singleton_self (dividedPower p a.2))
      (Submodule.mem_span_singleton_self (dividedPower p b.1))]
    simp only [smul_smul, ← Units.val_mul]
    congr 2
    rw [← zpow_natCast (SmallQuantumRing.q p) 2, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    simp
    ring
  · let ε : SmallQuantumPlus p →ₐ[R] R :=
      AdjoinRoot.liftAlgHom _ (AlgHom.id R R) 0
        (by simp [(Fact.out : p.Prime).ne_zero])
    have hε : ∀ n, n ≠ 0 → ε (dividedPower p n) = 0 := fun n hn => by
      rw [dividedPower, map_smul, map_pow, show ε (gen p) =
          0 from AdjoinRoot.liftAlgHom_root _ _ _ _,
        zero_pow hn, smul_zero]
    have hε₀ : ε (dividedPower p 0) = 1 := by rw [dividedPower_zero_eq_one, map_one]
    refine ⟨ε, fun n x hn hx => ?_, e.ext fun i => ?_, e.ext fun i => ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, hε n hn, smul_zero]
    · rw [LinearMap.comp_apply, he, comul_dividedPower p i.isLt, map_sum,
        Finset.sum_eq_single (0, (i : ℕ))]
      · simp [hε₀]
      · rintro ⟨a, c⟩ h hne
        have ha : a ≠ 0 := fun ha => hne (by
          subst ha
          simpa using h)
        simp [hε a ha]
      · intro h
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.zero_add _)) h
    · rw [LinearMap.comp_apply, he, comul_dividedPower p i.isLt, map_sum,
        Finset.sum_eq_single ((i : ℕ), 0)]
      · simp [hε₀]
      · rintro ⟨a, c⟩ h hne
        have hc : c ≠ 0 := fun hc => hne (by
          subst hc
          simpa using h)
        simp [hε c hc]
      · intro h
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.add_zero _)) h

end SmallQuantumPlus

end
