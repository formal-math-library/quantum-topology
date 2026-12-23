/-
Hedgehog fibrations that exchange the two kinds of fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.ActionSign
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.BoundaryRanks
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.IsomorphicBase

/-!
# Hedgehog fibrations that exchange the two kinds of fields

An `A`-field of form degree `q` has the degree of a `B`-field dual to one of form degree `3 - q`.
So a pair of residual fields of form degrees `0` and `1` and a pair of form degrees `2` and `3` give
isomorphic odd symplectic spaces with the same action, though neither space of residual fields is a
smaller one than the other.

## Main results

* `QuantisationTheory.BVBFV.exists_isHedgehog_and_not_isResidualReduction`: on a manifold of dimension
  at least three, a hedgehog fibration over a space that is not a smaller one.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

namespace AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]

/-- The coordinate of the other kind and the same degree, on the new pair. -/
def otherKind {R : Type} : Bool × ι × (R ⊕ Bool) → Bool × ι × (R ⊕ Bool)
  | (k, i, .inl r) => (k, i, .inl r)
  | (k, i, .inr b) => (!k, i, .inr !b)

/-- The signs of the exchange. -/
def exchangeSign (n : ℕ) {R : Type} : Bool × ι × (R ⊕ Bool) → ℝ
  | (_, _, .inl _) => 1
  | (true, _, .inr true) => (-1) ^ n
  | (true, _, .inr false) => -1
  | (false, _, .inr true) => 1
  | (false, _, .inr false) => (-1) ^ (n + 1)

/-- The exchange of the kinds of fields on the new pair. -/
def exchange (n : ℕ) (ι R : Type) :
    (Bool × ι × (R ⊕ Bool) → ℝ) ≃ₗ[ℝ] (Bool × ι × (R ⊕ Bool) → ℝ) where
  toFun v y := exchangeSign n y * v (otherKind y)
  invFun v y := exchangeSign n (otherKind y) * v (otherKind y)
  map_add' v w := funext fun y => mul_add _ _ _
  map_smul' c v := funext fun y => mul_left_comm _ _ _
  left_inv v := funext fun ⟨k, i, r⟩ => by
    rcases r with r | b <;> [skip; cases k <;> cases b] <;>
      simp [exchangeSign, otherKind, ← mul_assoc, ← pow_add, ← two_mul]
  right_inv v := funext fun ⟨k, i, r⟩ => by
    rcases r with r | b <;> [skip; cases k <;> cases b] <;>
      simp [exchangeSign, otherKind, ← mul_assoc, ← pow_add, ← two_mul]

variable {W : ResidualSpace P}

/-- The exchange keeps the pairing. -/
theorem coordinatePairing_exchange (v w : Bool × ι × (W.Res ⊕ Bool) → ℝ) :
    coordinatePairing n (pairDeg W 2) (exchange n ι W.Res v) (exchange n ι W.Res w) =
      coordinatePairing n (pairDeg W 0) v w := by
  have h (p m : ℕ) (h : Even (1 + (n : ℤ) * (1 - p) - m)) :
      koszulSign ℝ 1 (1 + (n : ℤ) * (1 - p)) = (-1) ^ m := koszulSign_eq_pow (by rwa [one_mul])
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_sum_type, Fintype.sum_bool]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [exchange, exchangeSign, otherKind, pairDeg]
  · show koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (3 : ℕ))) * _ +
        koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (2 : ℕ))) * _ =
      koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (1 : ℕ))) * _ +
        koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (0 : ℕ))) * _
    rw [h 3 1 ⟨-n, by push_cast; ring⟩, h 2 (n + 1) ⟨-n, by push_cast; ring⟩,
      h 1 1 ⟨0, by push_cast; ring⟩, h 0 (n + 1) ⟨0, by push_cast; ring⟩]
    have h2 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    simp only [exchange, exchangeSign, otherKind, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Bool.not_true, Bool.not_false, pow_succ, pow_zero]
    linear_combination -(v (true, i, .inr true) * w (false, i, .inr true) +
      v (false, i, .inr true) * w (true, i, .inr true)) * h2

section Action

variable {p : ℕ} (α : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
  (β : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - (p + 1))) (hp : p ≤ n)
  (hD : ∀ r s, W.differential r s = 0)
  (h1 : P.wedgeIntegral β.1 (Manifold.extDeriv (𝓡∂ (n + 1)) α.1) = 1)
  (h2 : ∀ r, W.deg r = p → P.wedgeIntegral (W.chiDual r).1 α.1 = 0)
  (h3 : ∀ s, W.deg s = p + 1 → P.wedgeIntegral β.1 (W.chi s).1 = 0)

/-- The action of the larger space. -/
theorem actionValue_acyclicExtension (v w : Bool × ι × (W.Res ⊕ Bool) → ℝ) :
    actionValue (acyclicExtension W α β hp hD h1 h2 h3) v w =
      ∑ i, (((1 - (p : ℤ)) * ((n : ℤ) + 1 - p)).negOnePow : ℤ) *
        (v (false, i, .inr true) * w (true, i, .inr false) +
          koszulSign ℝ (1 - (p : ℤ)) (((p + 1 : ℕ) : ℤ) - 2) *
            (v (true, i, .inr false) * w (false, i, .inr true))) := by
  have hd (s r : W.Res ⊕ Bool) : acyclicDifferential W s r =
      if s = .inr false ∧ r = .inr true then 1 else 0 := by
    rcases s with s | (_ | _) <;> rcases r with r | (_ | _) <;> simp [acyclicDifferential]
  have key : ∀ A : Bool × ι × (W.Res ⊕ Bool) → Bool × ι × (W.Res ⊕ Bool) → ℝ,
      (∀ i j r s, A (false, i, r) (true, j, s) = if i = j then
        (((1 - (pairDeg W p s : ℤ)) * ((n : ℤ) + 1 - pairDeg W p s)).negOnePow : ℤ) *
          acyclicDifferential W s r else 0) →
      (∀ i j r s, A (true, j, s) (false, i, r) = if i = j then
        koszulSign ℝ (1 - (pairDeg W p s : ℤ)) ((pairDeg W p r : ℤ) - 2) *
          ((((1 - (pairDeg W p s : ℤ)) * ((n : ℤ) + 1 - pairDeg W p s)).negOnePow : ℤ) *
            acyclicDifferential W s r) else 0) →
      (∀ k i j r s, A (k, i, r) (k, j, s) = 0) →
      ∑ y, ∑ z, v y * w z * A y z = ∑ i, (((1 - (p : ℤ)) * ((n : ℤ) + 1 - p)).negOnePow : ℤ) *
        (v (false, i, .inr true) * w (true, i, .inr false) +
          koszulSign ℝ (1 - (p : ℤ)) (((p + 1 : ℕ) : ℤ) - 2) *
            (v (true, i, .inr false) * w (false, i, .inr true))) := by
    intro A hF hT h0
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hF, hT, h0, hd, mul_zero, mul_ite, mul_one,
      ite_and, Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_irrel, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ * (koszulSign ℝ (1 - (p : ℤ)) (((p + 1 : ℕ) : ℤ) - 2) * _) + _ = _
    simp only [pairDeg]
    ring
  exact key _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) fun k _ _ _ _ => by cases k <;> rfl

end Action

omit [Fintype ι] in
/-- The coordinates of the other kind have the same degree. -/
theorem coordinateDegree_otherKind {p q : ℕ} (h : p + q = 2) (y : Bool × ι × (W.Res ⊕ Bool)) :
    coordinateDegree (pairDeg W p) (otherKind y) = coordinateDegree (pairDeg W q) y := by
  obtain ⟨k, i, r | b⟩ := y
  · rfl
  · cases k <;> cases b <;> simp [coordinateDegree, otherKind, pairDeg] <;> omega

end AcyclicPair

open AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n} (ι : Type) [Fintype ι]

/-- **Hedgehog fibrations that mix the kinds of fields**: on a manifold of dimension at least three
there are spaces of residual fields `W` and `W'` such that `W` is fibred over `W'` as a hedgehog and
a fibre integral takes the free state to the free state, though `W'` is not a smaller space than
`W`.  The fibration takes some `A`-fields to `B`-fields. -/
theorem exists_isHedgehog_and_not_isResidualReduction (x : P.M) (hn : 2 ≤ n) :
    ∃ W W' : ResidualSpace P,
      (∃ (π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g)
        (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) (L : Submodule ℝ (Bool × ι × W.Res → ℝ))
        (κ : LaurentSeries ℂ), IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
        (∀ g x, ∃ v, v.1 = x.1 ᵥ* Matrix.of M ∧ π g v = x ∧
          ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) ∧
        IsFibreIntegral n P.aPart W.deg W'.deg M L
          (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
          (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ) ∧
      ¬ ∃ M, IsResidualReduction W W' M := by
  obtain ⟨c, hc⟩ := exists_isInteriorPoint x
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨bases⟩ := nonempty_residualBases gf
  have hD (r s : (ResidualSpace.ofBases bases).Res) :
    (ResidualSpace.ofBases bases).differential r s = 0 := rfl
  obtain ⟨α₀, β₀, h₀⟩ := exists_wedgeIntegral_extDeriv_ne_zero P hc n.zero_le
  obtain ⟨α, β, h1, h2, h3⟩ := exists_adjusted hD n.zero_le α₀ β₀ h₀
  obtain ⟨α₀', β₀', h₀'⟩ := exists_wedgeIntegral_extDeriv_ne_zero P hc hn
  obtain ⟨α', β', h1', h2', h3'⟩ := exists_adjusted hD hn α₀' β₀' h₀'
  let W := acyclicExtension _ α β n.zero_le hD h1 h2 h3
  let W' := acyclicExtension _ α' β' hn hD h1' h2' h3'
  refine ⟨W, W', ?_, fun h => ?_⟩
  · obtain ⟨M, hM⟩ := (exists_isResidualReduction_iff_boundaryRank_le (W := W)).2 fun _ => le_rfl
    let φ (g : ℤ) : residualPart W ι g ≃ₗ[ℝ] residualPart W' ι g :=
      { toFun v := ⟨exchange n ι _ v.1, fun y hy => mul_eq_zero_of_right _
          (v.2 (otherKind y) ((coordinateDegree_otherKind rfl y).trans_ne hy))⟩
        invFun v := ⟨(exchange n ι _).symm v.1, fun y hy => mul_eq_zero_of_right _
          (v.2 (otherKind y) ((coordinateDegree_otherKind rfl y).trans_ne hy))⟩
        map_add' v w := Subtype.ext (map_add (exchange n ι _) v.1 w.1)
        map_smul' r v := Subtype.ext (map_smul (exchange n ι _) r v.1)
        left_inv v := Subtype.ext ((exchange n ι _).symm_apply_apply v.1)
        right_inv v := Subtype.ext ((exchange n ι _).apply_symm_apply v.1) }
    refine exists_isHedgehog_of_equiv hM φ (fun g h v w => coordinatePairing_exchange v.1 w.1)
      fun g h v w => ?_
    refine (actionValue_acyclicExtension α' β' hn hD h1' h2' h3' _ _).trans
      (Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        (actionValue_acyclicExtension α β n.zero_le hD h1 h2 h3 v.1 w.1).symm)
    have hs : koszulSign ℝ (1 - ((0 : ℕ) : ℤ)) (((0 + 1 : ℕ) : ℤ) - 2) = -1 :=
      (koszulSign_eq_pow (m := 1) (by decide)).trans (pow_one _)
    have hs' : koszulSign ℝ (1 - ((2 : ℕ) : ℤ)) (((2 + 1 : ℕ) : ℤ) - 2) = -1 :=
      (koszulSign_eq_pow (m := 1) (by decide)).trans (pow_one _)
    rw [hs, hs', show (1 - ((2 : ℕ) : ℤ)) * ((n : ℤ) + 1 - (2 : ℕ)) =
      (1 - ((0 : ℕ) : ℤ)) * ((n : ℤ) + 1 - (0 : ℕ)) + 2 * -n by push_cast; ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
    have h (a b c d : ℝ) : 1 * a * (-1 * b) + -1 * (-1 * c * (1 * d)) = c * d + -1 * (a * b) := by
      ring
    exact congrArg (_ * ·) (h _ _ _ _)
  · have h' := exists_isResidualReduction_iff_boundaryRank_le.1 h 3
    have hW : W.boundaries 2 = ⊥ := (Submodule.eq_bot_iff _).2 (by
      rintro _ ⟨a, ha, rfl⟩
      funext s
      rw [differentialA_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases r with r | (_ | _)
      · exact mul_zero _
      · exact mul_eq_zero_of_left (ha (.inr false) two_ne_zero.symm) _
      · exact mul_zero _)
    have hW' : W'.boundaries 2 = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1
      (h'.trans_eq (Submodule.finrank_eq_zero.2 hW)))
    let r₀ : W'.Res := .inr false
    have h4 : differentialA W' (Pi.single r₀ 1) = 0 := (Submodule.eq_bot_iff _).1 hW' _
      ⟨_, fun r hr => Pi.single_eq_of_ne (fun e => hr (congrArg W'.deg e)) _, rfl⟩
    have h5 := (differentialA_apply W' (Pi.single r₀ 1) (.inr true)).symm.trans (congrFun h4 _)
    rw [Finset.sum_eq_single r₀ (fun r _ hr => by rw [Pi.single_eq_of_ne hr, zero_mul])
      fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_mul] at h5
    exact one_ne_zero h5

end QuantisationTheory.BVBFV
