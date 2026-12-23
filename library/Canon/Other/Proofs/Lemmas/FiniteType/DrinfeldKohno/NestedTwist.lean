import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Gauge

/-!
# Carrying a twisted R-matrix to the bracketed exchange along nested twists

Let `G` turn an associator `Φ` into the trivial one, `G₁₂ (Δ ⊗ id)G = G₂₃ (id ⊗ Δ)G Φ`, and let
`S G = G₂₁ E` for an invariant `E`. The nested twist on `n` legs is built from left to right, and
carries `S` at two neighbours `k`, `k + 1` to the conjugate of `E` by the associator of the legs
before `k`, the leg `k` and the leg `k + 1`.

## Main definitions

* `Canon.FiniteType.nestedTwist`: the nested twist.
* `Canon.FiniteType.bracketedExchange`: the conjugate of `E`.

## Main results

* `Canon.FiniteType.legUnit_pairLeg_mul_nestedTwist`: the identity.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The first `n` of `n + 1` legs. -/
def initialLegs (n : ℕ) : Fin (n + 1) → Option (Fin n) := fun j ↦
  if h : (j : ℕ) < n then some ⟨j, h⟩ else none

/-- Composing with the map to the first `n` legs forgets the last one. -/
theorem initialLegs_bind {α : Type*} {n : ℕ} (j : Fin (n + 1)) (f : Fin n → Option α) :
    (initialLegs n j).bind f = if h : (j : ℕ) < n then f ⟨j, h⟩ else none := by
  unfold initialLegs
  split_ifs <;> rfl

/-- The first `n` legs in one group and the last in the other. -/
def lastLeg (n : ℕ) : Fin (n + 1) → Option (Fin 2) := fun j ↦
  if (j : ℕ) < n then some 0 else some 1

/-- The legs at `i` and `i + 1`. -/
def pairLeg (n i : ℕ) : Fin n → Option (Fin 2) := fun j ↦
  if (j : ℕ) = i then some 0 else if (j : ℕ) = i + 1 then some 1 else none

/-- The legs before `i` in one group, then the legs at `i` and `i + 1`. -/
def prefixLeg (n i : ℕ) : Fin n → Option (Fin 3) := fun j ↦
  if (j : ℕ) < i then some 0 else
    if (j : ℕ) = i then some 1 else if (j : ℕ) = i + 1 then some 2 else none

/-- The exchange of the legs at `i` and `i + 1`. -/
def swapLeg (n i : ℕ) (h : i + 1 < n) : Fin n → Option (Fin n) := fun j ↦
  some (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ j)

variable (G : (PowerSeries (EnvelopingPower k g 2))ˣ)

/-- The twist of `n` legs nested from the left: on `n + 1` legs that of the first `n`, then `G`
between these and the last. -/
def nestedTwist : ∀ n : ℕ, (PowerSeries (EnvelopingPower k g n))ˣ
  | 0 => 1
  | n + 1 => legUnit (initialLegs n) (nestedTwist n) * legUnit (lastLeg n) G

/-- The recursion of the nested twist. -/
theorem nestedTwist_succ (n : ℕ) :
    nestedTwist G (n + 1) = legUnit (initialLegs n) (nestedTwist G n) * legUnit (lastLeg n) G :=
  rfl

/-- The invertible series `σ(Φ)⁻¹ E Φ` in the legs before `i`, at `i` and at `i + 1`, `σ` the
exchange of the last two and `E` placed in them. -/
def bracketedExchange (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ)
    (E : (PowerSeries (EnvelopingPower k g 2))ˣ) (n i : ℕ) :
    (PowerSeries (EnvelopingPower k g n))ˣ :=
  legUnit (prefixLeg n i)
    ((legUnit ![some 0, some 2, some 1] Φ)⁻¹ * legUnit ![none, some 0, some 1] E * Φ)

variable {G} {Φ : (PowerSeries (EnvelopingPower k g 3))ˣ}
  {E S : (PowerSeries (EnvelopingPower k g 2))ˣ}

/-- The bracketed exchange is invariant. -/
theorem isInvariantSeries_bracketedExchange (hE : IsInvariantSeries E.val)
    (hΦ : IsInvariantSeries Φ.val) (n i : ℕ) :
    IsInvariantSeries (bracketedExchange Φ E n i).val := by
  rw [bracketedExchange, coe_legUnit]
  refine IsInvariantSeries.legMapSeries ?_ _
  rw [Units.val_mul, Units.val_mul, ← map_inv]
  exact ((hΦ.units_inv.legMapSeries _).mul (hE.legMapSeries _)).mul hΦ

/-- The nested twist carries `S` at two neighbours to the bracketed exchange. -/
theorem legUnit_pairLeg_mul_nestedTwist
    (hG : legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G =
      legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G * Φ)
    (hS : S * G = legUnit ![some 1, some 0] G * E) (hE : IsInvariantSeries E.val)
    (hΦ : IsInvariantSeries Φ.val) :
    ∀ (n i : ℕ) (h : i + 1 < n), legUnit (pairLeg n i) S * nestedTwist G n =
      legUnit (swapLeg n i h) (nestedTwist G n) * bracketedExchange Φ E n i
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | m + 1, i, h => by
    rcases (Nat.lt_succ_iff.1 h).lt_or_eq with hi | hi
    · -- the pair lies among the first `m` legs
      have ih := legUnit_pairLeg_mul_nestedTwist hG hS hE hΦ m i hi
      have e₁ : legUnit (initialLegs m) (legUnit (pairLeg m i) S) =
          legUnit (pairLeg (m + 1) i) S := by
        refine legUnit_legUnit (fun j ↦ ?_) S
        rcases Nat.lt_or_ge j m with hj | hj
        · simp [initialLegs, pairLeg, hj]
        · simp [initialLegs, pairLeg, hj.not_gt, show (j : ℕ) ≠ i by omega,
            show (j : ℕ) ≠ i + 1 by omega]
      have e₂ : legUnit (swapLeg (m + 1) i h) (legUnit (lastLeg m) G) = legUnit (lastLeg m) G := by
        refine legUnit_legUnit (fun j ↦ ?_) G
        simp only [swapLeg, lastLeg, Option.bind_some, Equiv.swap_apply_def, Fin.ext_iff]
        split_ifs <;> simp_all; omega
      have e₃ : legUnit (initialLegs m) (legUnit (swapLeg m i hi) (nestedTwist G m)) =
          legUnit (swapLeg (m + 1) i h) (legUnit (initialLegs m) (nestedTwist G m)) := by
        rw [legUnit_legUnit (f' := fun j ↦ (initialLegs m j).bind (swapLeg m i hi)) fun _ ↦ rfl,
          legUnit_legUnit]
        intro j
        rcases Nat.lt_or_ge j m with hj | hj
        · simp only [swapLeg, initialLegs, dif_pos hj, Option.bind_some, Equiv.swap_apply_def,
            Fin.ext_iff]
          split_ifs <;> simp_all <;> omega
        · simp only [swapLeg, initialLegs, dif_neg hj.not_gt, Option.bind_some,
            Option.bind_none, Equiv.swap_apply_def, Fin.ext_iff]
          rw [if_neg (by omega), if_neg (by omega), dif_neg hj.not_gt]
      have e₄ : legUnit (initialLegs m) (bracketedExchange Φ E m i) =
          bracketedExchange Φ E (m + 1) i := by
        rw [bracketedExchange, bracketedExchange]
        refine legUnit_legUnit (fun j ↦ ?_) _
        rcases Nat.lt_or_ge j m with hj | hj
        · simp [initialLegs, prefixLeg, hj]
        · simp [initialLegs, prefixLeg, hj.not_gt, show ¬(j : ℕ) < i by omega,
            show (j : ℕ) ≠ i by omega, show (j : ℕ) ≠ i + 1 by omega]
      have hc : Commute (legUnit (initialLegs m) (bracketedExchange Φ E m i))
          (legUnit (lastLeg m) G) := by
        refine commute_legUnit (isInvariantSeries_bracketedExchange hE hΦ m i) _ _ (fun a ↦ ?_) G
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
        · exact Or.inr fun j hj ↦ by simp_all [initialLegs, lastLeg]
        · refine Or.inl fun j hj ↦ ?_
          simp only [lastLeg] at hj
          split_ifs at hj with hjm
          · simp [Fin.ext_iff] at hj
          · simp [initialLegs, hjm]
      rw [nestedTwist_succ, map_mul, ← e₁, ← mul_assoc, ← map_mul, ih, map_mul, mul_assoc, hc.eq,
        ← mul_assoc, e₃, e₂, e₄]
    · -- the pair consists of the last two legs
      subst hi
      have eN : legUnit (initialLegs (i + 1)) (legUnit (lastLeg i) G) =
          legUnit (prefixLeg (i + 2) i) (legUnit ![some 0, some 1, none] G) := by
        rw [legUnit_legUnit (f' := fun j ↦ (initialLegs (i + 1) j).bind (lastLeg i)) fun _ ↦ rfl,
          legUnit_legUnit]
        intro j
        simp only [initialLegs_bind, lastLeg, prefixLeg]
        split_ifs <;> simp_all <;> omega
      have eL : legUnit (lastLeg (i + 1)) G =
          legUnit (prefixLeg (i + 2) i) (legUnit ![some 0, some 0, some 1] G) := by
        refine (legUnit_legUnit (fun j ↦ ?_) G).symm
        simp only [lastLeg, prefixLeg]
        split_ifs <;> simp_all <;> omega
      have eS : legUnit (pairLeg (i + 2) i) S =
          legUnit (prefixLeg (i + 2) i) (legUnit ![none, some 0, some 1] S) := by
        refine (legUnit_legUnit (fun j ↦ ?_) S).symm
        simp only [pairLeg, prefixLeg]
        split_ifs <;> simp_all
      have eσ : ∀ u : (PowerSeries (EnvelopingPower k g 3))ˣ,
          legUnit (swapLeg (i + 2) i h) (legUnit (prefixLeg (i + 2) i) u) =
            legUnit (prefixLeg (i + 2) i) (legUnit ![some 0, some 2, some 1] u) := fun u ↦ by
        rw [legUnit_legUnit (f' := fun j ↦ (swapLeg (i + 2) i h j).bind (prefixLeg (i + 2) i))
          fun _ ↦ rfl, legUnit_legUnit]
        intro j
        simp only [swapLeg, prefixLeg, Option.bind_some, Equiv.swap_apply_def, Fin.ext_iff]
        split_ifs <;> simp_all
      -- the twist of the legs before the pair
      set P := legUnit (initialLegs (i + 1)) (legUnit (initialLegs i) (nestedTwist G i)) with hP
      have hPf : ∀ j : Fin (i + 2), (initialLegs (i + 1) j).bind (initialLegs i) =
          if hj : (j : ℕ) < i then some ⟨j, hj⟩ else none := fun j ↦ by
        rw [initialLegs_bind]
        simp only [initialLegs]
        split_ifs <;> first | rfl | omega
      have hPσ : legUnit (swapLeg (i + 2) i h) P = P := by
        rw [hP, legUnit_legUnit hPf]
        refine legUnit_legUnit (fun j ↦ ?_) _
        simp only [swapLeg, Option.bind_some, Equiv.swap_apply_def, Fin.ext_iff]
        rcases Nat.lt_or_ge j i with hj | hj
        · simp [hj.ne, show (j : ℕ) ≠ i + 1 by omega]
        · rw [dif_neg hj.not_gt, dif_neg]
          split_ifs <;> simp <;> omega
      have hPS : Commute (legUnit (pairLeg (i + 2) i) S) P := by
        rw [hP, legUnit_legUnit hPf]
        refine commute_legUnit_of_disjoint _ _ (fun j ↦ ?_) S _
        rcases Nat.lt_or_ge j i with hj | hj
        · simp [pairLeg, hj.ne, show (j : ℕ) ≠ i + 1 by omega]
        · simp [hj.not_gt]
      -- the identity in three legs
      have key : legUnit ![none, some 0, some 1] S *
            (legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G) =
          legUnit ![some 0, some 2, some 1]
              (legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G) *
            ((legUnit ![some 0, some 2, some 1] Φ)⁻¹ * legUnit ![none, some 0, some 1] E * Φ) := by
        have hcE : Commute (legUnit ![none, some 0, some 1] E)
            (legUnit ![some 0, some 1, some 1] G) :=
          commute_legUnit hE _ _ (by decide) G
        have e₂₃ : legUnit ![none, some 0, some 1] (legUnit ![some 1, some 0] G) =
            legUnit ![some 0, some 2, some 1] (legUnit ![none, some 0, some 1] G) := by
          rw [legUnit_legUnit (f' := ![none, some 1, some 0]) (by decide),
            legUnit_legUnit (f' := ![none, some 1, some 0]) (by decide)]
        have e' : legUnit ![some 0, some 2, some 1] (legUnit ![some 0, some 1, some 1] G) =
            legUnit ![some 0, some 1, some 1] G := legUnit_legUnit (by decide) G
        calc legUnit ![none, some 0, some 1] S *
              (legUnit ![some 0, some 1, none] G * legUnit ![some 0, some 0, some 1] G)
            = legUnit ![none, some 0, some 1] (S * G) *
                legUnit ![some 0, some 1, some 1] G * Φ := by rw [hG, map_mul]; group
          _ = legUnit ![none, some 0, some 1] (legUnit ![some 1, some 0] G) *
                (legUnit ![none, some 0, some 1] E * legUnit ![some 0, some 1, some 1] G) * Φ := by
              rw [hS, map_mul]; group
          _ = legUnit ![some 0, some 2, some 1]
                (legUnit ![none, some 0, some 1] G * legUnit ![some 0, some 1, some 1] G) *
                legUnit ![none, some 0, some 1] E * Φ := by
              rw [hcE.eq, e₂₃, map_mul, e']; group
          _ = _ := by rw [hG, map_mul _ (_ * _) Φ]; group
      rw [nestedTwist_succ, nestedTwist_succ, map_mul, ← hP, eN, eL, bracketedExchange,
        mul_assoc, ← map_mul, ← mul_assoc, hPS.eq, mul_assoc, eS, ← map_mul, key, map_mul,
        map_mul (legUnit (swapLeg (i + 2) i h)), hPσ, eσ]
      simp only [mul_assoc]

end Canon.FiniteType

end
