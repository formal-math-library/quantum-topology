import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Meridian
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidLevels

/-!
# From all braids to pure braids

A strand that passes from the last position to the one before hands the rest of its loop to a
meridian of a meridian and is destabilised. The braid that is left moves fewer positions, and it
changes by a deep pure braid when the braid does. So every value is the value of a pure braid,
and deep pure braids are negligible as soon as they are negligible after pure braids.

## Main definitions

* `Canon.BraidGroup.mergedBraid`: the braid left by the destabilisation.
* `Canon.BraidGroup.SurgeryValuation.PureNegligible`: negligible after pure braids.

## Main results

* `Canon.BraidGroup.SurgeryValuation.exists_pure_val_eq`
* `Canon.BraidGroup.SurgeryValuation.PureNegligible.negligible`
-/

noncomputable section

namespace Canon.BraidGroup

open scoped commutatorElement

variable {n k : ℕ}

/-- The braid `b` with the first new strand turning backwards once about the last old one and the
second new strand running along the loop and turning once about the first. -/
def mergedBraid (b : BraidGroup (n + 1)) (z : FreeGroup (Fin (n + 1))) : BraidGroup (n + 3) :=
  inclusion (n + 2).le_succ ((natGen (n + 2) n ^ 2)⁻¹ * inclusion (n + 1).le_succ b) *
    natGen (n + 3) (n + 1) ^ 2 *
    FreeGroup.lift (lastLoop (n + 2)) (FreeGroup.map Fin.castSucc z)

/-- The numbers on the positions of the merged braid. -/
def mergedFraming (b : BraidGroup (n + 1)) (z : FreeGroup (Fin (n + 1)))
    (φ : Fin (n + 2) → ℤ) : Fin (n + 3) → ℤ :=
  Fin.snoc (Fin.snoc (fun q => φ q.castSucc - open Classical in
    if (toPerm (natGen (n + 2) n * inclusion (n + 1).le_succ b)).SameCycle
        (Fin.last (n + 1)) q.castSucc
    then 2 * (loopWinding (natGen (n + 2) n * inclusion (n + 1).le_succ b) z).toAdd else 0) 0) 0

/-- A braid carrying the last position to the one before is the crossing of the two, a braid off
the last strand and a loop of the last strand. -/
theorem exists_eq_crossing_mul_loop {β : BraidGroup (n + 2)}
    (h : toPerm β (Fin.last (n + 1)) = (Fin.last n).castSucc) :
    ∃ (b : BraidGroup (n + 1)) (z : FreeGroup (Fin (n + 1))),
      β = natGen (n + 2) n * inclusion (n + 1).le_succ b *
        FreeGroup.lift (lastLoop (n + 1)) z := by
  obtain ⟨b, z, hbz⟩ := exists_eq_inclusion_mul_loop (g := (natGen (n + 2) n)⁻¹ * β) (by
    rw [map_mul, map_inv, Equiv.Perm.mul_apply, h, Equiv.Perm.inv_eq_iff_eq,
      toPerm_natGen _ (Nat.lt_succ_self n)]
    exact (Equiv.swap_apply_right _ _).symm)
  exact ⟨b, z, by rw [mul_assoc, ← hbz, mul_inv_cancel_left]⟩

/-- The braid off the last strand moves fewer positions. -/
theorem card_support_merged_lt (b : BraidGroup (n + 1)) (z w : FreeGroup (Fin (n + 1))) :
    (toPerm (mergedBraid b z)).support.card <
      (toPerm (natGen (n + 2) n * inclusion (n + 1).le_succ b *
        FreeGroup.lift (lastLoop (n + 1)) w)).support.card := by
  set π := toPerm b
  set τ := toPerm (natGen (n + 2) n * inclusion (n + 1).le_succ b *
    FreeGroup.lift (lastLoop (n + 1)) w) with hτ
  have hσ : toPerm (natGen (n + 2) n) = Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) := by
    rw [toPerm_natGen _ (Nat.lt_succ_self n)]
    rfl
  have hm : toPerm (mergedBraid b z) = toPerm (inclusion (show n + 1 ≤ n + 3 by omega) b) := by
    simp [mergedBraid, toPerm_lift_lastLoop, map_mul, map_inv, pow_two,
      inclusion_natGen _ (show n < n + 2 - 1 by omega), inclusion_inclusion,
      natGen_of_lt (show n < n + 3 - 1 by omega), natGen_of_lt (show n + 1 < n + 3 - 1 by omega)]
  have h0 : ∀ q : Fin (n + 1), toPerm (inclusion (show n + 1 ≤ n + 3 by omega) b)
      q.castSucc.castSucc = (π q).castSucc.castSucc := fun q => by
    rw [← inclusion_inclusion (n + 1).le_succ (n + 2).le_succ, toPerm_inclusion_castSucc,
      toPerm_inclusion_castSucc]
  have h1 : ∀ q : Fin (n + 1), τ q.castSucc =
      Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) (π q).castSucc := fun q => by
    rw [hτ, map_mul, toPerm_lift_lastLoop, mul_one, map_mul, hσ, Equiv.Perm.mul_apply,
      toPerm_inclusion_castSucc]
  have hlast : τ (Fin.last (n + 1)) = (Fin.last n).castSucc := by
    rw [hτ, map_mul, toPerm_lift_lastLoop, mul_one, map_mul, hσ, Equiv.Perm.mul_apply,
      toPerm_inclusion_last, Equiv.swap_apply_right]
  refine lt_of_le_of_lt (le_of_le_of_eq (Finset.card_le_card (t := π.support.map
    (Fin.castSuccEmb.trans Fin.castSuccEmb)) ?_) (Finset.card_map _)) ?_
  · intro q hq
    rw [Equiv.Perm.mem_support, hm] at hq
    induction q using Fin.lastCases with
    | last =>
      rw [← inclusion_inclusion (n + 1).le_succ (n + 2).le_succ, toPerm_inclusion_last] at hq
      exact absurd rfl hq
    | cast q =>
      induction q using Fin.lastCases with
      | last =>
        rw [← inclusion_inclusion (n + 1).le_succ (n + 2).le_succ, toPerm_inclusion_castSucc,
          toPerm_inclusion_last] at hq
        exact absurd rfl hq
      | cast q =>
        rw [h0] at hq
        exact Finset.mem_map.2 ⟨q, Equiv.Perm.mem_support.2 fun e => hq (by rw [e]), rfl⟩
  · rw [← Finset.card_map Fin.castSuccEmb]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
      ⟨Fin.last (n + 1), Equiv.Perm.mem_support.2 (hlast ▸ Fin.castSucc_ne_last _),
        fun h => ?_⟩)
    · intro q hq
      obtain ⟨q, hq', rfl⟩ := Finset.mem_map.1 hq
      rw [Equiv.Perm.mem_support] at hq' ⊢
      rw [Fin.coe_castSuccEmb, h1]
      intro e
      by_cases hn : π q = Fin.last n
      · rw [hn, Equiv.swap_apply_left] at e
        exact Fin.castSucc_ne_last q e.symm
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e' => hn (Fin.castSucc_inj.1 e'))
          (Fin.castSucc_ne_last _)] at e
        exact hq' (Fin.castSucc_inj.1 e)
    · obtain ⟨q, -, hq⟩ := Finset.mem_map.1 h
      exact Fin.castSucc_ne_last q hq

/-- A braid that is not pure has a conjugate carrying the last position to the one before. -/
theorem exists_conj_apply_last {β : BraidGroup (n + 2)} (hβ : toPerm β ≠ 1) :
    ∃ g : BraidGroup (n + 2),
      toPerm (g⁻¹ * β * g) (Fin.last (n + 1)) = (Fin.last n).castSucc := by
  obtain ⟨p, hp⟩ : ∃ p, toPerm β p ≠ p := by
    contrapose! hβ
    exact Equiv.ext hβ
  set s := Equiv.swap (Fin.last (n + 1)) p
  obtain ⟨g, hg⟩ := exists_toPerm_eq (s * Equiv.swap (Fin.last n).castSucc (s (toPerm β p)))
  have hne : s (toPerm β p) ≠ Fin.last (n + 1) := fun e =>
    hp (s.injective (e.trans (Equiv.swap_apply_right _ _).symm))
  refine ⟨g, ?_⟩
  rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_eq_iff_eq, hg, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm hne.symm, Equiv.swap_apply_left,
    Equiv.swap_apply_left]
  exact (Equiv.swap_apply_self _ _ _).symm

/-- The windings depend only on the exponent sums. -/
theorem loopWinding_congr {W : BraidGroup (n + 1)} {z z' : FreeGroup (Fin n)}
    (h : loopExponent z = loopExponent z') : loopWinding W z = loopWinding W z' := by
  classical
  have key : ∀ u : FreeGroup (Fin n), (loopWinding W u).toAdd = ∑ i, (loopExponent u).toAdd i *
      if (toPerm W).SameCycle (Fin.last n) i.castSucc then 1 else 0 := fun u => by
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      simp only [loopWinding, FreeGroup.lift_apply_of, toAdd_ofAdd, loopExponent_of,
        Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs <;> rfl
    | inv_of i ih =>
      simp only [map_inv, toAdd_inv, ih, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    | mul x y hx hy =>
      simp only [map_mul, toAdd_mul, hx, hy, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact Multiplicative.toAdd.injective (by rw [key, key, h])

/-- A loop that is a deep pure braid has no exponent sums. -/
theorem loopExponent_eq_one_of_mem {z : FreeGroup (Fin n)}
    (hz : FreeGroup.lift (lastLoop n) z ∈ ⁅pureBraidGroup (n + 1), pureBraidGroup (n + 1)⁆) :
    loopExponent z = 1 :=
  Multiplicative.toAdd.injective <| funext fun j => by
    have h := (crossingCount_lift_lastLoop z).1 j
    rw [crossingCount_eq_zero_of_mem_commutator hz] at h
    simp only [toAdd_one, Pi.zero_apply]
    omega

/-- A deep pure factor after a braid that carries the last position to the one before changes
what is left by a deep pure braid and keeps the numbers. -/
theorem exists_merged_mul (b : BraidGroup (n + 1)) (z : FreeGroup (Fin (n + 1)))
    (φ : Fin (n + 2) → ℤ) {x : BraidGroup (n + 2)}
    (hx : x ∈ (pureBraidGroup (n + 2)).lowerCentralSeries (k + 1)) :
    ∃ b' z', natGen (n + 2) n * inclusion (n + 1).le_succ b *
          FreeGroup.lift (lastLoop (n + 1)) z * x =
        natGen (n + 2) n * inclusion (n + 1).le_succ b' * FreeGroup.lift (lastLoop (n + 1)) z' ∧
      mergedFraming b' z' φ = mergedFraming b z φ ∧
      (mergedBraid b z)⁻¹ * mergedBraid b' z' ∈
        (pureBraidGroup (n + 3)).lowerCentralSeries (k + 1) := by
  set c : pureBraidGroup (n + 2) := ⟨x, lowerCentralSeries_le_pure _ _ hx⟩
  obtain ⟨w, hw⟩ := exists_pureLoop_mul_deleteLast c
  set y : BraidGroup (n + 1) := (deleteLast (n + 1) c : BraidGroup (n + 1))
  have hy : y ∈ (pureBraidGroup (n + 1)).lowerCentralSeries (k + 1) :=
    deleteLast_mem_lowerCentralSeries (c := c) hx
  have hyp : toPerm y = 1 := MonoidHom.mem_ker.1 (deleteLast (n + 1) c).2
  have hxe : x = FreeGroup.lift (lastLoop (n + 1)) w * inclusion (n + 1).le_succ y := by
    simpa [c, y, coe_pureLoop, coe_pureInclusion] using congrArg Subtype.val hw
  have hwd : FreeGroup.lift (lastLoop (n + 1)) w ∈
      (pureBraidGroup (n + 2)).lowerCentralSeries (k + 1) := by
    rw [eq_mul_inv_of_mul_eq hxe.symm]
    exact mul_mem hx (inv_mem (inclusion_mem_lowerCentralSeries _ hy))
  have hw1 : loopExponent w = 1 := loopExponent_eq_one_of_mem (by
    have := Subgroup.lowerCentralSeries_antitone (pureBraidGroup (n + 2)) (Nat.le_add_left 1 k) hwd
    rwa [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero] at this)
  refine ⟨b * y, loopAction y⁻¹ (z * w), ?_, ?_, ?_⟩
  · rw [hxe, map_mul (inclusion _), mul_assoc, ← mul_assoc (FreeGroup.lift _ z), ← map_mul,
      lift_lastLoop_mul_inclusion]
    group
  · have hπ : toPerm (natGen (n + 2) n * inclusion (n + 1).le_succ (b * y)) =
        toPerm (natGen (n + 2) n * inclusion (n + 1).le_succ b) := by
      rw [map_mul (inclusion _), map_mul, map_mul, map_mul, toPerm_inclusion _ _ hyp, mul_one]
    have he : loopExponent (loopAction y⁻¹ (z * w)) = loopExponent z := by
      rw [loopExponent_loopAction_of_pure (by rw [map_inv, hyp, inv_one]), map_mul, hw1, mul_one]
    have hwind : loopWinding (natGen (n + 2) n * inclusion (n + 1).le_succ (b * y))
          (loopAction y⁻¹ (z * w)) =
        loopWinding (natGen (n + 2) n * inclusion (n + 1).le_succ b) z := by
      rw [loopWinding_congr he, loopWinding, loopWinding, hπ]
    simp only [mergedFraming, hπ, hwind]
  · -- the loops change by a deep braid, and so does the braid before them
    set L := fun u : FreeGroup (Fin (n + 1)) => FreeGroup.lift (lastLoop (n + 1)) u
    set Y := inclusion (n + 1).le_succ y
    have hd : (L z)⁻¹ * L (loopAction y⁻¹ (z * w)) ∈
        (pureBraidGroup (n + 2)).lowerCentralSeries (k + 1) := by
      have h : L (loopAction y⁻¹ (z * w)) = Y⁻¹ * (L z * L w) * Y := by
        show FreeGroup.lift (lastLoop (n + 1)) (loopAction y⁻¹ (z * w)) = _
        rw [inclusion_conj, map_inv (inclusion (n + 1).le_succ), inv_inv,
          map_mul (FreeGroup.lift (lastLoop (n + 1)))]
      rw [show (L z)⁻¹ * L (loopAction y⁻¹ (z * w)) =
          (L z)⁻¹ * Y⁻¹ * L z * L w * Y by rw [h]; group]
      refine mul_mem (mul_mem ?_ hwd) (inclusion_mem_lowerCentralSeries _ hy)
      simpa using conj_mem_lowerCentralSeries
        (inv_mem (inclusion_mem_lowerCentralSeries (n + 1).le_succ hy)) (L z)⁻¹
    set s := natGen (n + 3) (n + 1)
    have hmap : ∀ u, FreeGroup.lift (lastLoop (n + 2)) (FreeGroup.map Fin.castSucc u) =
        s * inclusion (n + 2).le_succ (L u) * s⁻¹ := lift_lastLoop_map_castSucc
    set M := s ^ 2 * (s * inclusion (n + 2).le_succ (L z) * s⁻¹)
    rw [show (mergedBraid b z)⁻¹ * mergedBraid (b * y) (loopAction y⁻¹ (z * w)) =
        M⁻¹ * inclusion (n + 2).le_succ Y * M⁻¹⁻¹ *
          (s * inclusion (n + 2).le_succ ((L z)⁻¹ * L (loopAction y⁻¹ (z * w))) * s⁻¹) by
      rw [mergedBraid, mergedBraid, hmap, hmap, map_mul (inclusion (n + 1).le_succ) b y,
        ← mul_assoc _ _ Y, map_mul (inclusion (n + 2).le_succ) _ Y,
        map_mul (inclusion _) (L z)⁻¹,
        map_inv (inclusion (n + 2).le_succ) (L z)]
      simp only [M, Y, s]
      group]
    exact mul_mem (conj_mem_lowerCentralSeries
      (inclusion_mem_lowerCentralSeries _ (inclusion_mem_lowerCentralSeries _ hy)) _)
      (conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries _ hd) _)

/-- The braid with the loop handed over, turned so that the strand to destabilise comes last. -/
private theorem destabilised_form (b : BraidGroup (n + 1)) (z : FreeGroup (Fin (n + 1))) :
    let a := natGen (n + 4) n
    let c := natGen (n + 4) (n + 1)
    let d := natGen (n + 4) (n + 2)
    let B := inclusion (show n + 1 ≤ n + 4 by omega) b
    let A := inclusion (n + 3).le_succ
      (FreeGroup.lift (lastLoop (n + 2)) (FreeGroup.map Fin.castSucc z))
    let G := c * a * c
    (d⁻¹ * c⁻¹) * ((c ^ 2)⁻¹ * FreeGroup.lift (lastLoop (n + 3))
          (FreeGroup.map (fun i => i.castSucc.castSucc) z) * d ^ 2 * (a * B)) *
        (d⁻¹ * c⁻¹)⁻¹ =
      A * (G * d * G⁻¹) * ((a ^ 2)⁻¹ * B * c ^ 2) := by
  intro a c d B A G
  have hcd : c * d * c = d * c * d := natGen_braid (by omega)
  have hac : a * c * a = c * a * c := natGen_braid (by omega)
  have hBc : Commute B c := inclusion_commute_natGen _ le_rfl _
  have hBd : Commute B d := inclusion_commute_natGen _ (by omega) _
  have had : Commute a d := commute_natGen (Or.inl (by omega))
  set L₂ := inclusion (show n + 2 ≤ n + 4 by omega) (FreeGroup.lift (lastLoop (n + 1)) z)
  have hA : A = c * L₂ * c⁻¹ := by
    simp only [A, lift_lastLoop_map_castSucc, map_mul, map_inv, inclusion_inclusion,
      inclusion_natGen (n + 3).le_succ (show n + 1 < n + 3 - 1 by omega)]
    rfl
  have hLd : Commute L₂ d := inclusion_commute_natGen _ le_rfl _
  have hL : FreeGroup.lift (lastLoop (n + 3))
      (FreeGroup.map (fun i => i.castSucc.castSucc) z) = d * A * d⁻¹ := by
    rw [show (fun i : Fin (n + 1) => i.castSucc.castSucc) = Fin.castSucc ∘ Fin.castSucc from rfl,
      ← FreeGroup.map.comp, lift_lastLoop_map_castSucc]
  have hdc : d⁻¹ * c * d = c * d * c⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, hcd]
  have hcL : Commute c (d * A * d⁻¹) := by
    rw [hA, Commute, SemiconjBy]
    calc c * (d * (c * L₂ * c⁻¹) * d⁻¹) = (c * d * c) * L₂ * c⁻¹ * d⁻¹ := by group
      _ = d * c * (d * L₂) * c⁻¹ * d⁻¹ := by rw [hcd]; group
      _ = d * c * L₂ * (d * c⁻¹ * d⁻¹) := by rw [← hLd.eq]; group
      _ = d * c * L₂ * (c⁻¹ * d⁻¹ * c) := by
        congr 1
        calc d * c⁻¹ * d⁻¹ = c⁻¹ * (c * d * c⁻¹) * d⁻¹ := by group
          _ = c⁻¹ * (d⁻¹ * c * d) * d⁻¹ := by rw [hdc]
          _ = c⁻¹ * d⁻¹ * c := by group
      _ = _ := by group
  have hac' : c⁻¹ * a * c = a * c * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, hac]
  rw [hL]
  set h := d⁻¹ * c⁻¹
  have hd' : h * d * h⁻¹ = c := by
    calc h * d * h⁻¹ = d⁻¹ * c⁻¹ * (d * c * d) := by simp only [h]; group
      _ = _ := by rw [← hcd]; group
  have hc' : h * c * h⁻¹ = c * d * c⁻¹ := by rw [← hdc]; simp only [h]; group
  have ha' : h * a * h⁻¹ = a * (c * d * c⁻¹) * a⁻¹ := by
    calc h * a * h⁻¹ = d⁻¹ * (c⁻¹ * a * c) * d := by simp only [h]; group
      _ = d⁻¹ * a * c * a⁻¹ * d := by rw [hac']; group
      _ = a * (d⁻¹ * c) * (a⁻¹ * d) := by rw [(had.inv_right).eq.symm]; group
      _ = a * (d⁻¹ * c * d) * a⁻¹ := by rw [had.inv_left.eq]; group
      _ = _ := by rw [hdc]
  have hB' : h * B * h⁻¹ = B := by
    have : Commute B h := (hBd.inv_right).mul_right hBc.inv_right
    rw [← this.eq, mul_inv_cancel_right]
  have hA' : h * (d * A * d⁻¹) * h⁻¹ = A := by
    calc h * (d * A * d⁻¹) * h⁻¹ = d⁻¹ * (c⁻¹ * (d * A * d⁻¹) * c) * d := by
          simp only [h]; group
      _ = _ := by rw [mul_assoc c⁻¹, ← hcL.eq, inv_mul_cancel_left]; group
  have core : (c * d * c⁻¹) ^ (-2 : ℤ) * (a * (c * d * c⁻¹) * a⁻¹) =
      G * d * G⁻¹ * (a ^ 2)⁻¹ := by
    have e₁ : d⁻¹ * (c * d * c⁻¹) = c * d * (c ^ 2)⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, hdc, pow_two]; group
    rw [conj_zpow]
    calc c * d ^ (-2 : ℤ) * c⁻¹ * (a * (c * d * c⁻¹) * a⁻¹)
        = c * (d⁻¹ * d⁻¹) * (c⁻¹ * a * c) * d * c⁻¹ * a⁻¹ := by group
      _ = c * (d⁻¹ * d⁻¹ * a) * c * (a⁻¹ * d) * c⁻¹ * a⁻¹ := by rw [hac']; group
      _ = c * a * (d⁻¹ * (d⁻¹ * c * d)) * a⁻¹ * c⁻¹ * a⁻¹ := by
        rw [had.inv_left.eq, ((had.inv_right.mul_right had.inv_right)).eq.symm]; group
      _ = c * a * (c * d * (c ^ 2)⁻¹) * a⁻¹ * c⁻¹ * a⁻¹ := by rw [hdc, e₁]
      _ = (c * a * c) * d * (c⁻¹ * (c * a * c)⁻¹ * a⁻¹) := by simp only [pow_two]; group
      _ = (c * a * c) * d * (c⁻¹ * (a * c * a)⁻¹ * a⁻¹) := by rw [hac]
      _ = _ := by simp only [G, pow_two]; group
  calc h * ((c ^ 2)⁻¹ * (d * A * d⁻¹) * d ^ 2 * (a * B)) * h⁻¹
      = h * (d * A * d⁻¹ * (c ^ 2)⁻¹ * (a * B * d ^ 2)) * h⁻¹ := by
        rw [((hcL.pow_left 2).inv_left).eq, mul_assoc (d * A * d⁻¹ * (c ^ 2)⁻¹) (d ^ 2),
          ((had.mul_left hBd).pow_right 2).eq]
    _ = (h * (d * A * d⁻¹) * h⁻¹) * ((h * c * h⁻¹) ^ (-2 : ℤ) * (h * a * h⁻¹)) *
          (h * B * h⁻¹) * (h * d * h⁻¹) ^ (2 : ℕ) := by
        rw [conj_zpow, conj_pow]; group
    _ = A * (G * d * G⁻¹ * (a ^ 2)⁻¹) * B * c ^ 2 := by rw [hA', hc', ha', hB', hd', core]
    _ = _ := by simp only [mul_assoc]

namespace SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] (V : SurgeryValuation K Q)

/-- The strand passing to the position before it hands over its loop and is destabilised. -/
theorem val_merged (b : BraidGroup (n + 1)) (z : FreeGroup (Fin (n + 1))) (φ : Fin (n + 2) → ℤ)
    (hφ : φ ∘ toPerm (natGen (n + 2) n * inclusion (n + 1).le_succ b) = φ) :
    V.val (natGen (n + 2) n * inclusion (n + 1).le_succ b *
        FreeGroup.lift (lastLoop (n + 1)) z) φ =
      V.val (mergedBraid b z) (mergedFraming b z φ) := by
  classical
  rw [← V.val_meridian (n := n + 1) _ z φ 0]
  set W := natGen (n + 2) n * inclusion (n + 1).le_succ b
  set χ := meridianFraming W z φ 0
  set a := natGen (n + 4) n
  set c := natGen (n + 4) (n + 1)
  set d := natGen (n + 4) (n + 2)
  set B := inclusion (show n + 1 ≤ n + 4 by omega) b
  set A := inclusion (n + 3).le_succ
    (FreeGroup.lift (lastLoop (n + 2)) (FreeGroup.map Fin.castSucc z))
  set G := c * a * c with hG
  set L := FreeGroup.lift (lastLoop (n + 3))
    (FreeGroup.map (fun i => i.castSucc.castSucc) z)
  set h := d⁻¹ * c⁻¹ with hh
  set C := (a ^ 2)⁻¹ * B * c ^ 2 with hC
  have hW : inclusion (n + 3).le_succ (inclusion (n + 2).le_succ W *
      (natGen (n + 3) (n + 1) ^ 2)⁻¹)
      * L * d ^ 2 = (a * B) * ((c ^ 2)⁻¹ * L * d ^ 2) := by
    simp only [W, map_mul, map_inv, map_pow, inclusion_inclusion,
      inclusion_natGen (show n + 2 ≤ n + 4 by omega) (show n < n + 2 - 1 by omega),
      inclusion_natGen (show n + 3 ≤ n + 4 by omega) (show n + 1 < n + 3 - 1 by omega), a, c, B,
      mul_assoc]
  have hpa : toPerm a = Equiv.swap (⟨n, by omega⟩ : Fin (n + 4)) ⟨n + 1, by omega⟩ :=
    toPerm_natGen (n := n + 3) (by omega)
  have hpc : toPerm c = Equiv.swap (⟨n + 1, by omega⟩ : Fin (n + 4)) ⟨n + 2, by omega⟩ :=
    toPerm_natGen (n := n + 3) (by omega)
  have hpd : toPerm d = Equiv.swap (⟨n + 2, by omega⟩ : Fin (n + 4)) ⟨n + 3, by omega⟩ :=
    toPerm_natGen (n := n + 3) (by omega)
  have hc2 : toPerm (c ^ 2) = 1 := by rw [map_pow, hpc, pow_two, Equiv.swap_mul_self]
  have hWp : ∀ q : Fin (n + 2), toPerm (a * B) q.castSucc.castSucc =
      (toPerm W q).castSucc.castSucc := fun q => by
    simp only [W, a, B, ← inclusion_natGen (show n + 2 ≤ n + 4 by omega)
        (show n < n + 2 - 1 by omega), ← inclusion_inclusion (n + 1).le_succ
        (show n + 2 ≤ n + 4 by omega), ← map_mul (inclusion (show n + 2 ≤ n + 4 by omega))]
    rw [← inclusion_inclusion (n + 2).le_succ (n + 3).le_succ, toPerm_inclusion_castSucc,
      toPerm_inclusion_castSucc]
  have hfix : ∀ q : Fin (n + 4), n + 2 ≤ (q : ℕ) → toPerm (a * B) q = q := fun q hq => by
    simp only [a, B, ← inclusion_natGen (show n + 2 ≤ n + 4 by omega)
        (show n < n + 2 - 1 by omega), ← inclusion_inclusion (n + 1).le_succ
        (show n + 2 ≤ n + 4 by omega), ← map_mul (inclusion (show n + 2 ≤ n + 4 by omega))]
    rw [← inclusion_inclusion (n + 2).le_succ (n + 3).le_succ]
    induction q using Fin.lastCases with
    | last => rw [toPerm_inclusion_last]
    | cast q =>
      induction q using Fin.lastCases with
      | last => rw [toPerm_inclusion_castSucc, toPerm_inclusion_last]
      | cast q => simp only [Fin.val_castSucc] at hq; omega
  have hWlast : toPerm W (Fin.last (n + 1)) = (Fin.last n).castSucc := by
    rw [map_mul, Equiv.Perm.mul_apply, toPerm_inclusion_last, toPerm_natGen _ (Nat.lt_succ_self n)]
    exact (Equiv.swap_apply_right _ _).trans (Fin.ext rfl)
  have hχ : χ ∘ toPerm (a * B) = χ := by
    funext q
    rw [Function.comp_apply]
    induction q using Fin.lastCases with
    | last => rw [hfix _ (by simp)]
    | cast q =>
      induction q using Fin.lastCases with
      | last => rw [hfix _ (by simp)]
      | cast q =>
        rw [hWp]
        simp only [χ, meridianFraming, Fin.snoc_castSucc, ← congrFun hφ q, Function.comp_apply]
        congr 1
        exact if_congr Equiv.Perm.sameCycle_apply_right rfl rfl
  have e₁ := V.val_mul_comm (a * B) ((c ^ 2)⁻¹ * L * d ^ 2) χ
  rw [hχ] at e₁
  have e₂ := V.val_conj_comp ((c ^ 2)⁻¹ * L * d ^ 2 * (a * B)) h (χ ∘ toPerm h⁻¹)
  rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one,
    Equiv.Perm.coe_one, Function.comp_id, hh, destabilised_form b z] at e₂
  rw [hW, ← e₁, ← e₂, ← hh, ← hC,
    ← V.val_conj _ (C⁻¹ * G) (χ ∘ toPerm h⁻¹)]
  set ψ := χ ∘ toPerm h⁻¹ ∘ toPerm (C⁻¹ * G) with hψ
  have hCp : toPerm C⁻¹ = toPerm B⁻¹ := by
    simp [hC, map_mul, hpa, hpc, pow_two]
  -- the numbers are constant on the component, so they do not see the braid of the others
  have hχa : χ ∘ toPerm a = χ := by
    have h₀ : χ (Fin.last n).castSucc.castSucc.castSucc =
        χ (Fin.last (n + 1)).castSucc.castSucc := by
      have := congrFun hχ (Fin.last (n + 1)).castSucc.castSucc
      rwa [Function.comp_apply, hWp, hWlast] at this
    funext q
    rw [Function.comp_apply, hpa]
    rcases eq_or_ne q ⟨n, by omega⟩ with rfl | h₁
    · rw [Equiv.swap_apply_left]
      exact h₀.symm
    rcases eq_or_ne q ⟨n + 1, by omega⟩ with rfl | h₂
    · rw [Equiv.swap_apply_right]
      exact h₀
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hχB : χ ∘ toPerm B = χ := by
    funext q
    have := congrFun hχ q
    rw [map_mul, Function.comp_apply, Equiv.Perm.mul_apply] at this
    exact ((congrFun hχa _).symm.trans this)
  have hBh : Commute B h := (inclusion_commute_natGen _ (show n + 1 ≤ n + 2 by omega) _).inv_right
    |>.mul_right (inclusion_commute_natGen _ le_rfl _).inv_right
  have hψ' : ψ = χ ∘ toPerm (h⁻¹ * G) := by
    funext q
    rw [hψ, Function.comp_apply, Function.comp_apply, map_mul, hCp, ← Equiv.Perm.mul_apply,
      ← map_mul, ← map_mul, ← mul_assoc,
      (hBh.inv_left.inv_right).eq.symm, mul_assoc, map_mul, Equiv.Perm.mul_apply]
    obtain ⟨r, hr⟩ := (toPerm B).surjective (toPerm (h⁻¹ * G) q)
    rw [Function.comp_apply, ← hr, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact (congrFun hχB r).symm
  set a₀ := natGen (n + 3) n with ha₀
  set c₀ := natGen (n + 3) (n + 1) with hc₀
  set A₀ := FreeGroup.lift (lastLoop (n + 2)) (FreeGroup.map Fin.castSucc z)
  have hι : inclusion (n + 3).le_succ a₀ = a ∧ inclusion (n + 3).le_succ c₀ = c :=
    ⟨inclusion_natGen _ (by omega), inclusion_natGen _ (by omega)⟩
  set G₀ := c₀ * a₀ * c₀ with hG₀
  have hGG : inclusion (n + 3).le_succ G₀ = G := by rw [hG₀, hG, map_mul, map_mul, hι.1, hι.2]
  have hM : mergedBraid b z = (a₀ ^ 2)⁻¹ * inclusion (show n + 1 ≤ n + 3 by omega) b *
      c₀ ^ 2 * A₀ := by
    simp only [mergedBraid, map_mul, map_inv, map_pow, inclusion_inclusion, a₀, c₀, A₀,
      inclusion_natGen (n + 2).le_succ (show n < n + 2 - 1 by omega)]
  have hd : d = σ (⟨n + 3 - 1, by omega⟩ : Fin (n + 3 + 1 - 1)) :=
    natGen_of_lt (show n + 2 < n + 4 - 1 by omega)
  have hbr : (C⁻¹ * G)⁻¹ * (A * (G * d * G⁻¹) * C) * (C⁻¹ * G) =
      stabilization (n + 2).succ_pos (G₀⁻¹ * mergedBraid b z * G₀) true := by
    rw [stabilization, cond_true, ← hd, hM]
    simp only [map_mul, map_inv, map_pow, hGG, hι.1, hι.2, inclusion_inclusion, C, A, A₀, B]
    group
  have hp : ∀ q : Fin (n + 3), toPerm G q.castSucc = (toPerm G₀ q).castSucc := fun q => by
    rw [← hGG, toPerm_inclusion_castSucc]
  have hv : ∀ r : Fin (n + 3), χ (toPerm h⁻¹ r.castSucc) = mergedFraming b z φ r := by
    intro r
    rw [hh, mul_inv_rev, inv_inv, inv_inv, map_mul, hpc, hpd, Equiv.Perm.mul_apply]
    induction r using Fin.lastCases with
    | last =>
      rw [show (Fin.last (n + 2)).castSucc = (⟨n + 2, by omega⟩ : Fin (n + 4)) from rfl,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff])]
      exact (Fin.snoc_last (α := fun _ => ℤ) _ _).trans
        (Fin.snoc_last (α := fun _ => ℤ) _ _).symm
    | cast r =>
      induction r using Fin.lastCases with
      | last =>
        rw [Equiv.swap_apply_of_ne_of_ne (a := (⟨n + 2, _⟩ : Fin (n + 4))) 
          (by simp [Fin.ext_iff])
          (by simp [Fin.ext_iff]),
          show (Fin.last (n + 1)).castSucc.castSucc =
            (⟨n + 1, by omega⟩ : Fin (n + 4)) from rfl,
          Equiv.swap_apply_left,
          show (⟨n + 2, by omega⟩ : Fin (n + 4)) = (Fin.last (n + 2)).castSucc from rfl]
        simp [χ, meridianFraming, mergedFraming]
      | cast q =>
        have hq := q.isLt
        rw [Equiv.swap_apply_of_ne_of_ne (a := (⟨n + 2, _⟩ : Fin (n + 4)))
            (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
            (by simp [Fin.ext_iff]; omega)]
        simp [χ, meridianFraming, mergedFraming, W]
  have hlast : ψ (Fin.last (n + 2)).castSucc = ψ (Fin.last (n + 3)) := by
    have hne : (⟨n, by omega⟩ : Fin (n + 4)) ≠ ⟨n + 1, by omega⟩ ∧
        (⟨n, by omega⟩ : Fin (n + 4)) ≠ ⟨n + 2, by omega⟩ ∧
        (⟨n, by omega⟩ : Fin (n + 4)) ≠ ⟨n + 3, by omega⟩ ∧
        (⟨n + 3, by omega⟩ : Fin (n + 4)) ≠ ⟨n + 1, by omega⟩ ∧
        (⟨n + 3, by omega⟩ : Fin (n + 4)) ≠ ⟨n + 2, by omega⟩ ∧
        (⟨n + 3, by omega⟩ : Fin (n + 4)) ≠ ⟨n, by omega⟩ := by
      simp [Fin.ext_iff]
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hne
    simp only [hψ', hh, hG, Function.comp_apply, mul_inv_rev, inv_inv, map_mul, hpa, hpc, hpd,
      Equiv.Perm.mul_apply,
      show (Fin.last (n + 2)).castSucc = (⟨n + 2, by omega⟩ : Fin (n + 4)) from rfl,
      show Fin.last (n + 3) = (⟨n + 3, by omega⟩ : Fin (n + 4)) from rfl,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h₀ h₁,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne h₃ h₄,
      Equiv.swap_apply_of_ne_of_ne h₅ h₃]
    have := congrFun hχa ⟨n + 1, by omega⟩
    rwa [Function.comp_apply, hpa, Equiv.swap_apply_right] at this
  have hsn : (Fin.snoc (mergedFraming b z φ ∘ toPerm G₀)
      ((mergedFraming b z φ ∘ toPerm G₀) (Fin.last (n + 2))) : Fin (n + 4) → ℤ) = ψ := by
    have key : ∀ q : Fin (n + 3), ψ q.castSucc = mergedFraming b z φ (toPerm G₀ q) :=
        fun q => by
      rw [hψ', Function.comp_apply, map_mul, Equiv.Perm.mul_apply, hp, hv]
    funext q
    induction q using Fin.lastCases with
    | last => rw [Fin.snoc_last, Function.comp_apply, ← key, hlast]
    | cast q => rw [Fin.snoc_castSucc, Function.comp_apply, key]
  rw [hbr, show (χ ∘ toPerm h⁻¹) ∘ toPerm (C⁻¹ * G) = ψ from hψ.symm, ← hsn,
    V.val_stabilization,
    V.val_conj]

/-- Deep pure braids change the values of pure braids by units only. -/
def PureNegligible (k : ℕ) : Prop :=
  ∀ {n : ℕ} {β : BraidGroup n}, β ∈ pureBraidGroup n → ∀ {x : BraidGroup n},
    x ∈ (pureBraidGroup n).lowerCentralSeries k → ∀ φ : Fin n → ℤ,
      Associated (V.val (β * x) φ) (V.val β φ)

/-- One strand framed zero presents nothing. -/
private theorem val_one_strand_zero : V.val (1 : BraidGroup 1) (fun _ => 0) = 0 := by
  by_contra h
  exact not_isUnit_zero (M₀ := ℤ) (by
    simpa using (V.val_ne_zero_iff (one_mem _) (A := (0 : Matrix (Fin 1) (Fin 1) ℤ))
      (fun _ => rfl) fun p q hpq => absurd (Subsingleton.elim p q) hpq).1 h)

/-- A braid and one that differs by a deep pure factor have the values of pure braids that differ
by a deep factor. -/
theorem exists_pure_val_eq_mul (k : ℕ) : ∀ (s : ℕ) {n : ℕ} (β : BraidGroup n)
    {x : BraidGroup n},
    x ∈ (pureBraidGroup n).lowerCentralSeries (k + 1) → ∀ φ : Fin n → ℤ,
    (toPerm β).support.card ≤ s → φ ∘ toPerm β = φ →
    ∃ (N : ℕ) (γ y : BraidGroup N) (ψ : Fin N → ℤ), γ ∈ pureBraidGroup N ∧
      y ∈ (pureBraidGroup N).lowerCentralSeries (k + 1) ∧
      V.val γ ψ = V.val β φ ∧ V.val (γ * y) ψ = V.val (β * x) φ
  | 0, n, β, x, hx, φ, hs, _ => ⟨n, β, x, φ, MonoidHom.mem_ker.2
      (Equiv.Perm.support_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hs))),
      hx, rfl, rfl⟩
  | s + 1, n, β, x, hx, φ, hs, hφ => by
    by_cases hβ : toPerm β = 1
    · exact ⟨n, β, x, φ, MonoidHom.mem_ker.2 hβ, hx, rfl, rfl⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
      rcases n with _ | _ | n
      · exact absurd (Equiv.ext fun i => i.elim0) hβ
      · exact absurd (Equiv.ext fun i => Fin.ext (by omega)) hβ
      · omega⟩
    obtain ⟨g, hg⟩ := exists_conj_apply_last hβ
    obtain ⟨b, z, hb⟩ := exists_eq_crossing_mul_loop hg
    have hx' : g⁻¹ * x * g ∈ (pureBraidGroup (m + 2)).lowerCentralSeries (k + 1) := by
      simpa using conj_mem_lowerCentralSeries hx g⁻¹
    obtain ⟨b', z', hb', hfr, hdeep⟩ := exists_merged_mul b z (φ ∘ toPerm g) hx'
    have hxp : toPerm x = 1 := MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure _ _ hx)
    have hg' : g⁻¹ * (β * x) * g = natGen (m + 2) m * inclusion (m + 1).le_succ b' *
        FreeGroup.lift (lastLoop (m + 1)) z' := by
      rw [← hb', ← hb]
      group
    have hcons : ∀ (c : BraidGroup (m + 1)) (u : FreeGroup (Fin (m + 1)))
        (γ : BraidGroup (m + 2)),
        g⁻¹ * γ * g =
          natGen (m + 2) m * inclusion (m + 1).le_succ c * FreeGroup.lift (lastLoop (m + 1)) u →
        toPerm γ = toPerm β →
        (φ ∘ toPerm g) ∘ toPerm (natGen (m + 2) m * inclusion (m + 1).le_succ c) =
          φ ∘ toPerm g := by
      intro c u γ h hγ
      have e : toPerm (natGen (m + 2) m * inclusion (m + 1).le_succ c) =
          (toPerm g)⁻¹ * toPerm β * toPerm g := by
        have := congrArg toPerm h
        rw [map_mul _ _ (FreeGroup.lift (lastLoop (m + 1)) u),
          toPerm_lift_lastLoop, mul_one] at this
        rw [← this, map_mul, map_mul, map_inv, hγ]
      funext q
      simp only [e, Function.comp_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.apply_symm_apply]
      exact congrFun hφ _
    have h₁ := V.val_merged b z _ (hcons b z β hb rfl)
    have h₂ := V.val_merged b' z' _ (hcons b' z' (β * x) hg' (by simp [hxp]))
    rw [← hb, V.val_conj] at h₁
    rw [← hg', V.val_conj, hfr,
      ← mul_inv_cancel_left (mergedBraid b z) (mergedBraid b' z')] at h₂
    have hlt : (toPerm (mergedBraid b z)).support.card ≤ s := by
      have := card_support_merged_lt b z z
      rw [← hb, map_mul, map_mul, map_inv] at this
      have e := Equiv.Perm.card_support_conj (σ := (toPerm g)⁻¹) (τ := toPerm β)
      rw [inv_inv] at e
      omega
    by_cases hc : mergedFraming b z (φ ∘ toPerm g) ∘ toPerm (mergedBraid b z) =
        mergedFraming b z (φ ∘ toPerm g)
    · obtain ⟨N, γ, y, ψ, hγ, hy, e₁, e₂⟩ := exists_pure_val_eq_mul k s _ hdeep _ hlt hc
      exact ⟨N, γ, y, ψ, hγ, hy, e₁.trans h₁.symm, e₂.trans h₂.symm⟩
    · -- both values are zero, as that of one unlinked strand framed zero
      have hz : ∀ (c : BraidGroup (m + 3)), toPerm c = toPerm (mergedBraid b z) →
          V.val c (mergedFraming b z (φ ∘ toPerm g)) =
            V.val (1 : BraidGroup 1) (fun _ => 0) := by
        intro c hc'
        rw [V.val_eq_zero (hc' ▸ hc), V.val_one_strand_zero]
      refine ⟨1, 1, 1, fun _ => 0, one_mem _, one_mem _, ?_, ?_⟩
      · rw [h₁, hz _ rfl]
      · rw [h₂, mul_one, hz]
        rw [map_mul, MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure _ _ hdeep), mul_one]

/-- Every value is the value of a pure braid. -/
theorem exists_pure_val_eq {n : ℕ} (β : BraidGroup n) (φ : Fin n → ℤ) :
    ∃ (N : ℕ) (γ : BraidGroup N) (ψ : Fin N → ℤ),
      γ ∈ pureBraidGroup N ∧ V.val γ ψ = V.val β φ := by
  by_cases hφ : φ ∘ toPerm β = φ
  · obtain ⟨N, γ, -, ψ, hγ, -, e, -⟩ :=
      V.exists_pure_val_eq_mul 0 _ β (one_mem _) φ le_rfl hφ
    exact ⟨N, γ, ψ, hγ, e⟩
  · refine ⟨1, 1, fun _ => 0, one_mem _, ?_⟩
    rw [V.val_eq_zero hφ, V.val_one_strand_zero]

variable {V} in
/-- Deep pure braids are negligible as soon as they are negligible after pure braids. -/
theorem PureNegligible.negligible {k : ℕ} (h : V.PureNegligible (k + 1)) :
    V.Negligible (k + 1) := fun {n} β x hx φ => by
  by_cases hφ : φ ∘ toPerm β = φ
  · obtain ⟨N, γ, y, ψ, hγ, hy, e₁, e₂⟩ :=
      V.exists_pure_val_eq_mul k _ β hx φ le_rfl hφ
    rw [← e₁, ← e₂]
    exact h hγ hy ψ
  · rw [V.val_eq_zero hφ, V.val_eq_zero]
    rwa [map_mul, MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure _ _ hx), mul_one]

end SurgeryValuation

end Canon.BraidGroup

end
