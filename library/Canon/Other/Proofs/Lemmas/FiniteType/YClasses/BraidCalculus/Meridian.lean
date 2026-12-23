import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.StrandLoop
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitRing
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# A loop moved to the meridian of a meridian

A strand that runs along a loop may hand the loop to a new strand, which turns once about a second
new strand, itself turning backwards once about the first: one slide of the first strand over the
outer new one and the deletion of the pair recover the old braid.

## Main definitions

* `Canon.BraidGroup.meridianFraming`: the numbers after the loop has been handed over.

## Main results

* `Canon.BraidGroup.SurgeryValuation.val_meridian`: the exchange keeps every value.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n m : ℕ}

/-- A braid with straight strands added permutes the old positions with the old cycles. -/
theorem sameCycle_inclusion_castSucc (b : BraidGroup n) (p q : Fin n) :
    (toPerm (inclusion n.le_succ b)).SameCycle p.castSucc q.castSucc ↔
      (toPerm b).SameCycle p q := by
  refine exists_congr fun i => ?_
  rw [← map_zpow, ← map_zpow, toPerm_inclusion_castSucc, Fin.castSucc_inj, map_zpow]

/-- The last strand is alone on its cycle. -/
theorem not_sameCycle_inclusion_last (b : BraidGroup n) (p : Fin n) :
    ¬(toPerm (inclusion n.le_succ b)).SameCycle p.castSucc (Fin.last n) := fun h => by
  obtain ⟨i, hi⟩ := h.symm
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (toPerm_inclusion_last n b) i] at hi
  exact Fin.castSucc_ne_last p hi.symm

/-- The numbers on `n + 3` positions after the component of the last strand of `W` has given up
the loop `z` to a strand with number `s`, two new strands having been added. -/
def meridianFraming (W : BraidGroup (n + 1)) (z : FreeGroup (Fin n)) (φ : Fin (n + 1) → ℤ)
    (s : ℤ) : Fin (n + 3) → ℤ :=
  Fin.snoc (Fin.snoc (fun q => φ q - open Classical in
    if (toPerm W).SameCycle (Fin.last n) q then s + 2 * (loopWinding W z).toAdd else 0) 0) s

/-- A pair loop one position further on, seen from the position skipped. -/
theorem conj_pairLoop_map_castSucc (z : FreeGroup (Fin n)) :
    (natGen (n + 3) (n + 1))⁻¹ * ((natGen (n + 3) n)⁻¹ *
        pairLoop (n + 1) (FreeGroup.map Fin.castSucc z) * natGen (n + 3) n) *
        natGen (n + 3) (n + 1) =
      inclusion (n + 2).le_succ (pairLoop n z) := by
  set a := natGen (n + 3) n
  set b := natGen (n + 3) (n + 1)
  refine DFunLike.congr_fun
    (f := ((MulAut.conj b⁻¹).toMonoidHom.comp ((MulAut.conj a⁻¹).toMonoidHom.comp
      ((pairLoop (n + 1)).comp (FreeGroup.map Fin.castSucc)))))
    (g := (inclusion (n + 2).le_succ).comp (pairLoop n)) (FreeGroup.ext_hom _ _ fun i => ?_) z
    |> fun h => by simpa [mul_assoc] using h
  set P := inclusion (show n + 1 ≤ n + 3 by omega) (lastLoop n i)
  have hL : inclusion (show n + 2 ≤ n + 3 by omega) (lastLoop (n + 1) i.castSucc) =
      a * P * a⁻¹ := by
    rw [lastLoop_castSucc, map_mul, map_mul, map_inv,
      inclusion_natGen _ (show n < n + 2 - 1 by omega), inclusion_inclusion]
  have hM : lastLoop (n + 2) i.castSucc.castSucc = b * (a * P * a⁻¹) * b⁻¹ := by
    rw [lastLoop_castSucc (m := n + 1) i.castSucc, hL]
  have hPb : Commute P b := inclusion_commute_natGen _ le_rfl _
  have hb : b * a * b = a * b * a := (natGen_braid (by omega)).symm
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    FreeGroup.map.of, pairLoop_of, hL, hM]
  rw [map_mul (inclusion (n + 2).le_succ), inclusion_inclusion, hL]
  have e : a⁻¹ * b * a = b * a * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, hb]
  calc b⁻¹ * (a⁻¹ * (a * P * a⁻¹ * (b * (a * P * a⁻¹) * b⁻¹)) * a) * b
      = (b⁻¹ * P * b) * (b⁻¹ * (a⁻¹ * b * a) * P * (a⁻¹ * b * a)⁻¹ * b) := by group
    _ = (b⁻¹ * P * b) * (a * (b⁻¹ * P * b) * a⁻¹) := by rw [e]; group
    _ = _ := by rw [hPb.inv_right.symm.eq, inv_mul_cancel_right]

/-- The braid whose last strand but one has slid over the last, with the skipped position moved to
the end. -/
private theorem conj_slid (Y : BraidGroup (n + 1)) (z : FreeGroup (Fin n)) (r : ℤ) :
    let a := natGen (n + 3) n
    let b := natGen (n + 3) (n + 1)
    (a * b)⁻¹⁻¹ * (inclusion (n + 2).le_succ
          (inclusion (n + 1).le_succ Y * pairLoop n z * natGen (n + 2) n ^ r) * b ^ 2) *
        (a * b)⁻¹ =
      a * inclusion (show n + 1 ≤ n + 3 by omega) Y * a⁻¹ *
        pairLoop (n + 1) (FreeGroup.map Fin.castSucc z) * b ^ r * (a * b ^ 2 * a⁻¹) := by
  intro a b
  have hYb : Commute (inclusion (show n + 1 ≤ n + 3 by omega) Y) b :=
    inclusion_commute_natGen _ le_rfl _
  have hb : b * a * b = a * b * a := (natGen_braid (by omega)).symm
  have hab : a * b * a * b⁻¹ * a⁻¹ = b := by
    rw [← hb]; group
  rw [map_mul, map_mul, map_zpow, inclusion_inclusion,
    inclusion_natGen _ (show n < n + 2 - 1 by omega), ← conj_pairLoop_map_castSucc, inv_inv]
  have : (a * b * a * b⁻¹ * a⁻¹) ^ r = a * b * a ^ r * (a * b)⁻¹ := by
    rw [show a * b * a * b⁻¹ * a⁻¹ = a * b * a * (a * b)⁻¹ by group, conj_zpow]
  rw [hab] at this
  calc a * b * (inclusion _ Y * (b⁻¹ * (a⁻¹ * pairLoop (n + 1) (FreeGroup.map Fin.castSucc z) *
          a) * b) * a ^ r * b ^ 2) * (a * b)⁻¹
      = a * (b * inclusion _ Y * b⁻¹) * a⁻¹ *
          pairLoop (n + 1) (FreeGroup.map Fin.castSucc z) * (a * b * a ^ r * (a * b)⁻¹) *
          (a * b ^ 2 * a⁻¹) := by group
    _ = _ := by rw [← hYb.eq, mul_inv_cancel_right, ← this]

/-- The permutation of a braid with a straight strand put before the last position. -/
private theorem toPerm_slider (W : BraidGroup (n + 1)) :
    toPerm ((natGen (n + 2) n ^ 2)⁻¹ *
        (natGen (n + 2) n * inclusion (n + 1).le_succ W * (natGen (n + 2) n)⁻¹)) =
      toPerm (natGen (n + 2) n) * toPerm (inclusion (n + 1).le_succ W) *
        (toPerm (natGen (n + 2) n))⁻¹ := by
  have : toPerm (natGen (n + 2) n ^ 2) = 1 := by
    rw [map_pow, natGen_of_lt (by omega), toPerm_σ, pow_two, Equiv.swap_mul_self]
  simp [this]

namespace SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] (V : SurgeryValuation K Q)

/-- Handing a loop of the last strand to a new strand linked to it through a second one keeps
the value. -/
theorem val_meridian (W : BraidGroup (n + 1)) (z : FreeGroup (Fin n)) (φ : Fin (n + 1) → ℤ)
    (s : ℤ) :
    V.val (inclusion (n + 2).le_succ
          (inclusion (n + 1).le_succ W * (natGen (n + 2) n ^ 2)⁻¹) *
          FreeGroup.lift (lastLoop (n + 2))
            (FreeGroup.map (fun i => i.castSucc.castSucc) z) *
          natGen (n + 3) (n + 1) ^ 2)
      (meridianFraming W z φ s) = V.val (W * FreeGroup.lift (lastLoop n) z) φ := by
  classical
  set a := natGen (n + 3) n with ha
  set b := natGen (n + 3) (n + 1) with hb'
  set a₂ := natGen (n + 2) n with ha₂
  have hba : b * a * b = a * b * a := (natGen_braid (by omega)).symm
  have hab : a⁻¹ * b * a = b * a * b⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, hba]
  -- the braid before the slide
  set X := (a₂ ^ 2)⁻¹ * (a₂ * inclusion (n + 1).le_succ W * a₂⁻¹) with hX
  set y := FreeGroup.map Fin.castSucc z * FreeGroup.of (Fin.last n) with hy
  set ψ : Fin (n + 1) → ℤ := fun q => φ q -
    if (toPerm W).SameCycle (Fin.last n) q then s + 2 * (loopWinding W z).toAdd else 0 with hψ
  set χ : Fin (n + 3) → ℤ := Fin.snoc (Fin.snoc ψ 0) s ∘ toPerm a⁻¹ with hχ
  have e₁ : V.val (inclusion (n + 2).le_succ X * outerLoop (n + 1) y) χ =
      V.val (inclusion (n + 2).le_succ (inclusion (n + 1).le_succ W * (a₂ ^ 2)⁻¹) *
          FreeGroup.lift (lastLoop (n + 2))
            (FreeGroup.map (fun i => i.castSucc.castSucc) z) * b ^ 2)
        (meridianFraming W z φ s) := by
    set W₃ := inclusion (show n + 1 ≤ n + 3 by omega) W
    set L := FreeGroup.lift (lastLoop (n + 2))
      (FreeGroup.map (fun i => (i : Fin n).castSucc.castSucc) z) with hLdef
    have hL : outerLoop (n + 1) (FreeGroup.map Fin.castSucc z) = L := by
      rw [outerLoop_eq_lift, FreeGroup.map.comp, hLdef]
      rfl
    have haL : Commute a L := by
      refine DFunLike.congr_fun (f := (MulAut.conj a).toMonoidHom.comp
          ((FreeGroup.lift (lastLoop (n + 2))).comp
            (FreeGroup.map fun i : Fin n => i.castSucc.castSucc)))
        (g := (FreeGroup.lift (lastLoop (n + 2))).comp
          (FreeGroup.map fun i : Fin n => i.castSucc.castSucc))
        (FreeGroup.ext_hom _ _ fun i => ?_) z |> fun h => mul_inv_eq_iff_eq_mul.1 (by simpa using h)
      have := lastLoop_conj (n + 2) ⟨n, by omega⟩ i.castSucc.castSucc
      rw [artinImageInv_of_ne _ (by simp [left, Fin.ext_iff]; omega)
        (by simp [right, Fin.ext_iff]; omega)] at this
      simpa using this
    have hlast : lastLoop (n + 2) (Fin.last n).castSucc = b * a ^ 2 * b⁻¹ := by
      rw [lastLoop_castSucc, lastLoop_of_succ_eq (k := Fin.last n) rfl, map_pow, Fin.val_last,
        inclusion_natGen _ (show n < n + 1 + 1 - 1 by omega)]
    have hWb : Commute W₃ b := inclusion_commute_natGen _ le_rfl _
    have hbraid : inclusion (n + 2).le_succ X * outerLoop (n + 1) y =
        a * ((a ^ 2)⁻¹ * (W₃ * L * (a ^ 2)⁻¹ * b ^ 2) * a ^ 2) * a⁻¹ := by
      rw [hX, hy, map_mul (outerLoop _), hL, outerLoop_of, hlast]
      simp only [map_mul, map_inv, map_pow, inclusion_inclusion, ha₂,
        inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega), ← ha]
      calc (a ^ 2)⁻¹ * (a * W₃ * a⁻¹) * (L * (b * a ^ 2 * b⁻¹))
          = (a ^ 2)⁻¹ * (a * W₃ * (a⁻¹ * L)) * ((b * a * b⁻¹) * (b * a * b⁻¹)) := by
            simp only [pow_two]; group
        _ = (a ^ 2)⁻¹ * (a * W₃ * (L * a⁻¹)) * ((a⁻¹ * b * a) * (a⁻¹ * b * a)) := by
          rw [haL.inv_left.eq, hab]
        _ = _ := by simp only [pow_two]; group
    rw [hbraid, V.val_conj_comp, V.val_conj_pure (g := a ^ 2)]
    · rw [hχ, Function.comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        Equiv.Perm.coe_one, Function.comp_id, map_mul, map_inv, map_pow,
        inclusion_inclusion, ha₂,
        inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega), ← ha,
        meridianFraming, ← hψ]
      -- the clasp stands before or after the loop
      congr 1
      rw [mul_assoc W₃ L, (haL.symm.pow_right 2).inv_right.eq, ← mul_assoc]
    · rw [map_pow, ha, natGen_of_lt (by omega), toPerm_σ, pow_two, Equiv.swap_mul_self]
  -- the braid after the slide
  rw [← e₁, ← V.val_slide X y χ]
  have hcyc : ∀ q : Fin (n + 2), (toPerm X).SameCycle (Fin.last (n + 1)) q ↔
      ∃ p, (toPerm W).SameCycle (Fin.last n) p ∧ toPerm a₂ p.castSucc = q := by
    intro q
    rw [hX, toPerm_slider, Equiv.Perm.sameCycle_conj]
    have h1 : (toPerm a₂)⁻¹ (Fin.last (n + 1)) = (Fin.last n).castSucc := by
      rw [Equiv.Perm.inv_eq_iff_eq, ha₂, natGen_of_lt (by omega), toPerm_σ,
        show (Fin.last n).castSucc = left (⟨n, by omega⟩ : Fin (n + 2 - 1)) from Fin.ext rfl,
        Equiv.swap_apply_left]
      exact Fin.ext rfl
    rw [h1]
    obtain ⟨p, rfl⟩ := (toPerm a₂).surjective q
    rw [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    induction p using Fin.lastCases with
    | last =>
      simp only [not_sameCycle_inclusion_last, false_iff, not_exists, not_and]
      exact fun p _ h => Fin.castSucc_ne_last p ((toPerm a₂).injective h)
    | cast p =>
      rw [sameCycle_inclusion_castSucc]
      exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨p', h, he⟩ => by
        rwa [← Fin.castSucc_inj.1 ((toPerm a₂).injective he)]⟩
  have hswap : ∀ p : Fin n, toPerm a₂ p.castSucc.castSucc = p.castSucc.castSucc := fun p => by
    rw [ha₂, natGen_of_lt (by omega), toPerm_σ, Equiv.swap_apply_of_ne_of_ne] <;>
      simp [left, right, Fin.ext_iff] <;> omega
  have hswap' : toPerm a₂ (Fin.last n).castSucc = Fin.last (n + 1) := by
    rw [ha₂, natGen_of_lt (by omega), toPerm_σ,
      show (Fin.last n).castSucc = left (⟨n, by omega⟩ : Fin (n + 2 - 1)) from Fin.ext rfl,
      Equiv.swap_apply_left]
    exact Fin.ext rfl
  have hwind : (loopWinding X y).toAdd = (loopWinding W z).toAdd := by
    have h : (loopWinding X).comp (FreeGroup.map Fin.castSucc) = loopWinding W :=
      FreeGroup.ext_hom _ _ fun i => by
        simp only [MonoidHom.comp_apply, FreeGroup.map.of, loopWinding, FreeGroup.lift_apply_of]
        congr 1
        refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ rfl rfl
        rw [hcyc]
        exact ⟨fun ⟨p, hp, he⟩ => by
          rwa [← Fin.castSucc_inj.1 ((toPerm a₂).injective (he.trans (hswap i).symm))],
          fun h => ⟨_, h, hswap i⟩⟩
    have hn : ¬(toPerm X).SameCycle (Fin.last (n + 1)) (Fin.last n).castSucc := by
      rw [hcyc]
      rintro ⟨p, -, he⟩
      have : toPerm a₂ (Fin.last (n + 1)) = (Fin.last n).castSucc := by
        rw [← hswap', ha₂, natGen_of_lt (by omega), toPerm_σ, Equiv.swap_apply_self]
      exact Fin.castSucc_ne_last p ((toPerm a₂).injective (he.trans this.symm))
    rw [hy, map_mul, ← h]
    simp [loopWinding, hn]
  have hA : ∀ r : Fin (n + 2), toPerm a r.castSucc = (toPerm a₂ r).castSucc := fun r => by
    rw [ha, ha₂, ← inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega)]
    exact toPerm_inclusion_castSucc _ a₂ r
  have hA₀ : toPerm a (Fin.last (n + 2)) = Fin.last (n + 2) := by
    rw [ha, ← inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega)]
    exact toPerm_inclusion_last _ a₂
  have hA' : ∀ r : Fin (n + 2), toPerm a (toPerm a₂ r).castSucc = r.castSucc := fun r => by
    rw [hA, ha₂, natGen_of_lt (by omega), toPerm_σ, Equiv.swap_apply_self]
  have hinv : toPerm a⁻¹ = toPerm a ∧ toPerm b⁻¹ = toPerm b := by
    rw [map_inv, map_inv, ha, hb', natGen_of_lt (by omega), natGen_of_lt (by omega), toPerm_σ,
      toPerm_σ, Equiv.swap_inv, Equiv.swap_inv]
    exact ⟨rfl, rfl⟩
  have hs : χ (Fin.last (n + 2)) = s := by
    simp [hχ, hinv.1, hA₀]
  have hframe : slideFraming X y χ = Fin.snoc (Fin.snoc φ s) 0 ∘ toPerm ((a * b)⁻¹) := by
    have hbl : toPerm b (Fin.last (n + 2)) = (Fin.last (n + 1)).castSucc ∧
        toPerm b (Fin.last (n + 1)).castSucc = Fin.last (n + 2) ∧
        ∀ r : Fin (n + 1), toPerm b r.castSucc.castSucc = r.castSucc.castSucc := by
      rw [hb', natGen_of_lt (by omega), toPerm_σ]
      refine ⟨?_, ?_, fun r => ?_⟩ <;>
        simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff, Fin.val_last, Fin.val_castSucc] <;>
        split_ifs <;> first | rfl | (simp only [Fin.ext_iff, Fin.val_last, Fin.val_castSucc] at *; omega)
    rw [mul_inv_rev, map_mul, hinv.1, hinv.2]
    funext q
    induction q using Fin.lastCases with
    | last => simp [slideFraming, hs, hA₀, hbl.1]
    | cast p =>
      obtain ⟨r, rfl⟩ := (toPerm a₂).surjective p
      simp only [slideFraming, Fin.lastCases_castSucc, Function.comp_apply, Equiv.Perm.mul_apply,
        hA', hs, hwind]
      simp only [hχ, hinv.1, Function.comp_apply, hA', hcyc]
      induction r using Fin.lastCases with
      | last =>
        rw [if_neg (by
          rintro ⟨p, -, he⟩
          exact Fin.castSucc_ne_last p ((toPerm a₂).injective he)), add_zero, hbl.2.1]
        simp
      | cast t =>
        rw [hbl.2.2]
        simp only [Fin.snoc_castSucc, hψ]
        have : (∃ p, (toPerm W).SameCycle (Fin.last n) p ∧
            toPerm a₂ p.castSucc = toPerm a₂ t.castSucc) ↔
            (toPerm W).SameCycle (Fin.last n) t :=
          ⟨fun ⟨p, h, he⟩ => by rwa [← Fin.castSucc_inj.1 ((toPerm a₂).injective he)],
            fun h => ⟨t, h, rfl⟩⟩
        rw [if_congr this rfl rfl, sub_add_cancel]
  obtain ⟨v, hv, -⟩ := exists_pairLoop_eq z
  have hend : inclusion (n + 1).le_succ W * pairLoop n z * a₂ ^ (2 * s) =
      inclusion (n + 1).le_succ (W * FreeGroup.lift (lastLoop n) z) *
        FreeGroup.lift (lastLoop (n + 1)) (v * FreeGroup.of (Fin.last n) ^ s) := by
    rw [hv, map_mul, map_mul, map_zpow, FreeGroup.lift_apply_of,
      lastLoop_of_succ_eq (k := Fin.last n) rfl, Fin.val_last, ← zpow_natCast a₂ 2, ← zpow_mul,
      ha₂]
    simp only [mul_assoc]
    norm_num
  have hpair := V.val_pair (W * FreeGroup.lift (lastLoop n) z) φ
    (v * FreeGroup.of (Fin.last n) ^ s) s
  rw [← hend] at hpair
  rw [← hpair, hs, hframe,
    ← V.val_conj (inclusion (n + 2).le_succ (inclusion (n + 1).le_succ W * pairLoop n z *
      natGen (n + 2) n ^ (2 * s)) * natGen (n + 3) (n + 1) ^ 2) (a * b)⁻¹, conj_slid W z (2 * s),
    ← V.val_conj_pure (g := a ^ 2) (β := a * inclusion (show n + 1 ≤ n + 3 by omega) W * a⁻¹ *
      pairLoop (n + 1) (FreeGroup.map Fin.castSucc z) * b ^ (2 * s) * (a * b ^ 2 * a⁻¹))]
  · congr 1
    have hlast : lastLoop (n + 2) (Fin.last n).castSucc = b * a ^ 2 * b⁻¹ := by
      rw [lastLoop_castSucc, lastLoop_of_succ_eq (k := Fin.last n) rfl, map_pow, Fin.val_last,
        inclusion_natGen _ (show n < n + 1 + 1 - 1 by omega)]
    have hbab : b * a * b⁻¹ = a⁻¹ * b * a := by rw [hab]
    have hc : Commute (a * b ^ 2 * a) b :=
      calc a * b ^ 2 * a * b = a * b * (b * a * b) := by simp only [pow_two]; group
        _ = a * b * (a * b * a) := by rw [hba]
        _ = (a * b * a) * (b * a) := by group
        _ = (b * a * b) * (b * a) := by rw [hba]
        _ = b * (a * b ^ 2 * a) := by simp only [pow_two]; group
    have hP : Commute (pairLoop (n + 1) (FreeGroup.map Fin.castSucc z)) b :=
      pairLoop_commute_natGen _
    rw [hX, hy, map_mul (pairLoop _), pairLoop_of, hlast,
      lastLoop_of_succ_eq (k := Fin.last n) rfl]
    simp only [map_mul, map_inv, map_pow, inclusion_inclusion, ha₂, Fin.val_last,
      inclusion_natGen (show n + 2 ≤ n + 3 by omega) (show n < n + 2 - 1 by omega), ← ha]
    calc (a ^ 2)⁻¹ * (a * inclusion (show n + 1 ≤ n + 3 by omega) W * a⁻¹) *
          (pairLoop (n + 1) (FreeGroup.map Fin.castSucc z) * (a ^ 2 * (b * a ^ 2 * b⁻¹))) *
          b ^ (2 * s)
        = (a ^ 2)⁻¹ * (a * inclusion (show n + 1 ≤ n + 3 by omega) W * a⁻¹) *
          pairLoop (n + 1) (FreeGroup.map Fin.castSucc z) *
          (a ^ 2 * ((b * a * b⁻¹) * (b * a * b⁻¹)) * b ^ (2 * s)) := by
            simp only [pow_two]; group
      _ = (a ^ 2)⁻¹ * (a * inclusion (show n + 1 ≤ n + 3 by omega) W * a⁻¹) *
          pairLoop (n + 1) (FreeGroup.map Fin.castSucc z) * ((a * b ^ 2 * a) * b ^ (2 * s)) := by
        rw [hbab]
        simp only [pow_two]
        group
      _ = _ := by
        rw [(hc.zpow_right (2 * s)).eq]
        simp only [pow_two]
        group
  · rw [map_pow, ha, natGen_of_lt (by omega), toPerm_σ, pow_two, Equiv.swap_mul_self]

end SurgeryValuation

end Canon.BraidGroup

end
