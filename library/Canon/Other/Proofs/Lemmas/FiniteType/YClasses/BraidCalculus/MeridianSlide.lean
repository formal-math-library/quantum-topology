import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPair

/-!
# A component slid twice over a meridian

A component of one strand slides over a split strand only while the two do not link. A slide over
a meridian framed `±1` with the same linking number is read off from the slide of a stabilised
component: both of its positions turn around the meridian, and the braid destabilises again.

## Main results

* `Canon.BraidGroup.SurgeryValuation.val_slide_meridian`: the meridian then links the component
  twice.
-/

noncomputable section

namespace Canon.BraidGroup.SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] (V : SurgeryValuation K Q) {m : ℕ}

/-- Two neighbours at the end and a stabilisation of the second: one position fewer. -/
private theorem val_stabilization_pair (X : BraidGroup (m + 1)) (p q : ℤ) (o : Bool)
    (φ : Fin m → ℤ) (v e : ℤ) {r : ℤ} (hr : 2 * r = p + q) :
    V.val (stabilization (m + 1).succ_pos
        (natGen (m + 2) m ^ p * inclusion (m + 1).le_succ X * natGen (m + 2) m ^ q) o)
      (Fin.snoc ((Fin.snoc (Fin.snoc φ v) e : Fin (m + 2) → ℤ) ∘ toPerm (natGen (m + 2) m ^ q))
        (((Fin.snoc (Fin.snoc φ v) e : Fin (m + 2) → ℤ) ∘ toPerm (natGen (m + 2) m ^ q))
          (Fin.last (m + 1)))) =
      V.val (inclusion (m + 1).le_succ X * natGen (m + 2) m ^ (2 * r))
        (Fin.snoc (Fin.snoc φ v) e) := by
  set a := natGen (m + 2) m with ha
  have he : toPerm (a ^ (2 * r)) = 1 := by
    rw [map_zpow, zpow_mul, ha, natGen_of_lt (by omega), toPerm_σ, zpow_two, Equiv.swap_mul_self,
      one_zpow]
  rw [V.val_stabilization, V.val_mul_comm_pure he]
  conv_rhs => rw [← V.val_conj _ (a ^ q)]
  congr 1
  rw [hr, zpow_add]
  group

/-- A component slides over a meridian framed `ε = ±1` that links it `ε` times: the meridian links
the new component `2 * ε` times, and the framing number grows by `3 * ε`. -/
theorem val_slide_meridian (X : BraidGroup (m + 1))
    (hX : toPerm X (Fin.last m) = Fin.last m) (φ : Fin m → ℤ) (v : ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    V.val (inclusion (m + 1).le_succ X * natGen (m + 2) m ^ (4 * ε))
        (Fin.snoc (Fin.snoc φ (v + 3 * ε)) ε) =
      V.val (inclusion (m + 1).le_succ X * natGen (m + 2) m ^ (2 * ε))
        (Fin.snoc (Fin.snoc φ v) ε) := by
  set a := natGen (m + 3) m with ha
  set b := natGen (m + 3) (m + 1) with hb
  set Y := inclusion (show m + 1 ≤ m + 3 by omega) X with hY
  have hYb : Commute Y b := inclusion_commute_natGen _ le_rfl X
  have hbr : a * b * a = b * a * b := natGen_braid (by omega)
  set ψ : Fin (m + 3) → ℤ := Fin.snoc (Fin.snoc (Fin.snoc φ v) v) ε with hψ
  set X₂ := inclusion (m + 1).le_succ X * natGen (m + 2) m ^ (-ε) with hX₂
  have hs : toPerm (natGen (m + 2) m) = Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    rw [natGen_of_lt (by omega), toPerm_σ]; rfl
  have hs' : toPerm (natGen (m + 2) m ^ ε) = Equiv.swap (Fin.last m).castSucc
      (Fin.last (m + 1)) := by
    rcases hε with rfl | rfl <;> simp [hs, Equiv.swap_inv]
  have hp : toPerm X₂ = toPerm (inclusion (m + 1).le_succ X) *
      Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    rw [hX₂, map_mul, zpow_neg, map_inv, hs', Equiv.swap_inv]
  have hS₀ : toPerm X₂ (Fin.last (m + 1)) = (Fin.last m).castSucc := by
    rw [hp, Equiv.Perm.mul_apply, Equiv.swap_apply_right, toPerm_inclusion_castSucc, hX]
  have hS₁ : toPerm X₂ (Fin.last m).castSucc = Fin.last (m + 1) := by
    rw [hp, Equiv.Perm.mul_apply, Equiv.swap_apply_left, toPerm_inclusion_last]
  have hS : ∀ p : Fin (m + 2),
      (toPerm X₂).SameCycle (Fin.last (m + 1)) p ↔ m ≤ (p : ℕ) := fun p => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have key : ∀ q : Fin (m + 2), m ≤ (q : ℕ) → m ≤ ((toPerm X₂ q : Fin _) : ℕ) := fun q hq => by
        obtain rfl | rfl : q = (Fin.last m).castSucc ∨ q = Fin.last (m + 1) := by
          simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega
        · rw [hS₁]; simp
        · rw [hS₀]; simp
      obtain ⟨j, -, rfl⟩ := h.exists_pow_eq'
      clear h
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact key _ ih
    · obtain rfl | rfl : p = (Fin.last m).castSucc ∨ p = Fin.last (m + 1) := by
        simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_last]; omega
      · exact ⟨1, by simpa using hS₀⟩
      · exact .refl _ _
  have hwind : (loopWinding X₂ (FreeGroup.of (Fin.last m) ^ ε)).toAdd = ε := by
    rw [map_zpow, loopWinding, FreeGroup.lift_apply_of, if_pos ((hS _).2 (by simp))]
    simp
  have hframe : slideFraming X₂ (FreeGroup.of (Fin.last m) ^ ε) ψ =
      Fin.snoc (Fin.snoc (Fin.snoc φ (v + 3 * ε)) (v + 3 * ε)) ε := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [slideFraming, hψ]
    | cast p =>
      rw [slideFraming, Fin.lastCases_castSucc, hwind]
      simp only [hS, hψ, Fin.snoc_castSucc, Fin.snoc_last]
      induction p using Fin.lastCases with
      | last =>
        rw [if_pos (by simp), Fin.snoc_last, Fin.snoc_last]; ring
      | cast p =>
        simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        induction p using Fin.lastCases with
        | last => rw [if_pos (by simp), Fin.snoc_last, Fin.snoc_last]; ring
        | cast p => rw [if_neg (by simp [p.2]), Fin.snoc_castSucc, Fin.snoc_castSucc, add_zero]
  have hsl := V.val_slide X₂ (FreeGroup.of (Fin.last m) ^ ε) ψ
  have hout : lastLoop (m + 2) (Fin.last m).castSucc = b * a ^ 2 * b⁻¹ := by
    rw [lastLoop, toLast_succ _ (show ((Fin.last m).castSucc : ℕ) + 1 < m + 2 by simp),
      toLast_of_le _ (show m + 2 ≤ ((Fin.last m).castSucc : ℕ) + 1 + 1 by simp)]
    simp only [Fin.val_castSucc, Fin.val_last, one_mul]
    rfl
  have hin : inclusion (m + 2).le_succ (lastLoop (m + 1) (Fin.last m)) = a ^ 2 := by
    rw [lastLoop_of_succ_eq (by simp), map_pow, inclusion_natGen _ (by simp)]
    rfl
  have hX₃ : inclusion (m + 2).le_succ X₂ = Y * a ^ (-ε) := by
    rw [hX₂, map_mul, map_zpow, inclusion_natGen _ (by omega), inclusion_inclusion]
  rw [hframe, map_zpow (pairLoop _), map_zpow (outerLoop _), pairLoop_of, outerLoop_of, hout, hin,
    hX₃, show ψ (Fin.last (m + 2)) = ε by simp [hψ]] at hsl
  -- destabilise both sides
  have key : ∀ (w : ℤ) (o : Bool) (p q : ℤ) {r : ℤ}, 2 * r = p + q →
      toPerm (natGen (m + 2) m ^ q) = Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) →
      V.val (a ^ p * Y * a ^ q * cond o b b⁻¹)
          (Fin.snoc (Fin.snoc (Fin.snoc φ ε) w) w) =
        V.val (inclusion (m + 1).le_succ X * natGen (m + 2) m ^ (2 * r))
          (Fin.snoc (Fin.snoc φ w) ε) := by
    intro w o p q r hr hq
    rw [← V.val_stabilization_pair X p q o φ w ε hr]
    congr 1
    · rw [stabilization, map_mul, map_mul, map_zpow, map_zpow,
        inclusion_natGen _ (show m < m + 2 - 1 by omega), inclusion_inclusion,
        show (σ ⟨m + 2 - 1, by omega⟩ : BraidGroup (m + 2 + 1)) = b from
          (natGen_of_lt (by omega)).symm.trans rfl]
    · have e : (Fin.snoc (Fin.snoc φ w) ε : Fin (m + 2) → ℤ) ∘
          toPerm (natGen (m + 2) m ^ q) = Fin.snoc (Fin.snoc φ ε) w := by
        rw [hq, ← hs, snoc_snoc_comp_toPerm_natGen]
      rw [e, Fin.snoc_last]
  have ea : ∀ x y z : ℤ, (Fin.snoc (Fin.snoc (Fin.snoc φ x) y) z : Fin (m + 3) → ℤ) ∘ toPerm a =
      Fin.snoc (Fin.snoc (Fin.snoc φ y) x) z := fun x y z => by
    rw [ha, ← inclusion_natGen (show m + 2 ≤ m + 3 by omega) (show m < m + 2 - 1 by omega),
      snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen]
  have ea' : ∀ (k : ℤ) (x y z : ℤ),
      (Fin.snoc (Fin.snoc (Fin.snoc φ x) y) z : Fin (m + 3) → ℤ) ∘ toPerm (a ^ (2 * k + 1)) =
        Fin.snoc (Fin.snoc (Fin.snoc φ y) x) z := fun k x y z => by
    rw [zpow_add, zpow_mul, zpow_one, map_mul, map_zpow, map_zpow, zpow_two (toPerm a),
      ha, natGen_of_lt (by omega), toPerm_σ, Equiv.swap_mul_self, one_zpow, one_mul,
      ← toPerm_σ, ← natGen_of_lt (by omega), ← ha, ea]
  have eb : ∀ x y z : ℤ, (Fin.snoc (Fin.snoc (Fin.snoc φ x) y) z : Fin (m + 3) → ℤ) ∘ toPerm b =
      Fin.snoc (Fin.snoc (Fin.snoc φ x) z) y := fun x y z => snoc_snoc_comp_toPerm_natGen _ _ _
  have hbab : b⁻¹ * a * b = a * b * a⁻¹ := by
    calc b⁻¹ * a * b = b⁻¹ * (a * b * a) * a⁻¹ := by group
      _ = b⁻¹ * (b * a * b) * a⁻¹ := by rw [hbr]
      _ = _ := by group
  -- turn the loops into stabilisations
  rcases hε with rfl | rfl
  · have hL : V.val (Y * a ^ (-1 : ℤ) * (b * a ^ 2 * b⁻¹) ^ (1 : ℤ)) ψ =
        V.val (a ^ (1 : ℤ) * Y * a ^ (1 : ℤ) * cond false b b⁻¹)
          (Fin.snoc (Fin.snoc (Fin.snoc φ 1) v) v) := by
      rw [← V.val_conj _ b, eb, ← V.val_conj _ (a ^ (2 * (-1 : ℤ) + 1)), ea']
      congr 1
      have : b⁻¹ * a⁻¹ * b = a * b⁻¹ * a⁻¹ := by
        simpa [mul_inv_rev, mul_assoc] using congrArg (·⁻¹) hbab
      calc _ = a * (b⁻¹ * Y) * a⁻¹ * b * a := by group
        _ = a * Y * (b⁻¹ * a⁻¹ * b) * a := by rw [(hYb.inv_right).eq.symm]; group
        _ = _ := by rw [this]; simp [mul_assoc]
    have hR : V.val (Y * a ^ (-1 : ℤ) * (a ^ 2 * (b * a ^ 2 * b⁻¹)) ^ (1 : ℤ) *
          natGen (m + 3) (m + 1) ^ (2 * (1 : ℤ)))
          (Fin.snoc (Fin.snoc (Fin.snoc φ (v + 3 * 1)) (v + 3 * 1)) 1) =
        V.val (a ^ (3 : ℤ) * Y * a ^ (1 : ℤ) * cond true b b⁻¹)
          (Fin.snoc (Fin.snoc (Fin.snoc φ 1) (v + 3 * 1)) (v + 3 * 1)) := by
      rw [← V.val_conj _ b⁻¹, map_inv, show (toPerm b)⁻¹ = toPerm b by
          rw [hb, natGen_of_lt (by omega), toPerm_σ, Equiv.swap_inv],
        eb, ← V.val_conj _ (a ^ (2 * (-2 : ℤ) + 1)), ea', ← hb]
      congr 1
      calc _ = a ^ 3 * (b * Y) * a * b * a * a * (b * b⁻¹) * a⁻¹ * a⁻¹ * a⁻¹ := by group
        _ = a ^ 3 * Y * (b * a * b) * a⁻¹ := by rw [← hYb.eq]; group
        _ = a ^ 3 * Y * (a * b * a) * a⁻¹ := by rw [hbr]
        _ = _ := by rw [cond_true]; group
    have h2 : toPerm (natGen (m + 2) m ^ (1 : ℤ)) = _ := hs'
    rw [hL, hR] at hsl
    rwa [key _ _ _ _ (r := 2) (by norm_num) h2, key _ _ _ _ (r := 1) (by norm_num) h2] at hsl
  · have h2 : toPerm (natGen (m + 2) m ^ (-1 : ℤ)) = _ := hs'
    have hL : V.val (Y * a ^ (- -1 : ℤ) * (b * a ^ 2 * b⁻¹) ^ (-1 : ℤ)) ψ =
        V.val (a ^ (-3 : ℤ) * Y * a ^ (1 : ℤ) * cond true b b⁻¹)
          (Fin.snoc (Fin.snoc (Fin.snoc φ (-1)) v) v) := by
      rw [← V.val_conj _ b, eb, ← V.val_conj _ (a ^ (2 * (1 : ℤ) + 1)), ea']
      congr 1
      calc _ = a ^ (-3 : ℤ) * (b⁻¹ * Y) * a * b * (a⁻¹ * a⁻¹) * a ^ 3 := by group
        _ = a ^ (-3 : ℤ) * Y * (b⁻¹ * a * b) * a := by rw [(hYb.inv_right).eq.symm]; group
        _ = _ := by rw [hbab]; simp [mul_assoc]
    have hR : V.val (Y * a ^ (- -1 : ℤ) * (a ^ 2 * (b * a ^ 2 * b⁻¹)) ^ (-1 : ℤ) *
          natGen (m + 3) (m + 1) ^ (2 * (-1 : ℤ)))
          (Fin.snoc (Fin.snoc (Fin.snoc φ (v + 3 * -1)) (v + 3 * -1)) (-1)) =
        V.val (a ^ (-3 : ℤ) * Y * a ^ (-1 : ℤ) * cond false b b⁻¹)
          (Fin.snoc (Fin.snoc (Fin.snoc φ (-1)) (v + 3 * -1)) (v + 3 * -1)) := by
      rw [← V.val_conj _ b, eb, ← V.val_conj _ (a ^ (2 * (1 : ℤ) + 1)), ea', ← hb]
      congr 1
      have hc : a * (b * a ^ 2 * b) = b * a ^ 2 * b * a :=
        calc a * (b * a ^ 2 * b) = a * b * a * (a * b) := by simp [pow_two, mul_assoc]
          _ = b * a * b * (a * b) := by rw [hbr]
          _ = b * a * (b * a * b) := by simp [mul_assoc]
          _ = b * a * (a * b * a) := by rw [hbr]
          _ = _ := by simp [pow_two, mul_assoc]
      have hC : (a ^ 2 * (b * a ^ 2 * b⁻¹)) ^ (-1 : ℤ) * b ^ (2 * (-1 : ℤ)) =
          (b * a ^ 2 * b)⁻¹ * (a ^ 2)⁻¹ := by
        have hC' : Commute (a ^ 2 * (b * a ^ 2 * b⁻¹)) (b ^ 2) := by
          have := (pairLoop_commute_natGen (FreeGroup.of (Fin.last m))).pow_right 2
          rwa [pairLoop_of, hout, hin, ← hb] at this
        rw [zpow_neg_one, show b ^ (2 * (-1 : ℤ)) = (b ^ 2)⁻¹ by group, ← mul_inv_rev, ← hC'.eq,
          ← mul_inv_rev]
        group
      calc _ = a ^ (-3 : ℤ) * b⁻¹ * Y * a *
            ((a ^ 2 * (b * a ^ 2 * b⁻¹)) ^ (-1 : ℤ) * b ^ (2 * (-1 : ℤ))) * b * a ^ 3 := by group
        _ = a ^ (-3 : ℤ) * (b⁻¹ * Y) * a * ((b * a ^ 2 * b)⁻¹ * (a ^ 2)⁻¹) * b * a ^ 3 := by
          rw [hC]; group
        _ = a ^ (-3 : ℤ) * (Y * b⁻¹) * a * ((a ^ 2)⁻¹ * (b * a ^ 2 * b)⁻¹) * b * a ^ 3 := by
          rw [(hYb.inv_right).eq,
            ((show Commute a (b * a ^ 2 * b) from hc).pow_left 2).inv_inv.eq]
        _ = a ^ (-3 : ℤ) * Y * (b * a * b)⁻¹ * a := by group
        _ = _ := by rw [← hbr, cond_false]; group
    rw [hL, hR] at hsl
    rwa [key _ _ _ _ (r := -2) (by norm_num) h2, key _ _ _ _ (r := -1) (by norm_num)
      (by simp [hs])] at hsl

end Canon.BraidGroup.SurgeryValuation

end
