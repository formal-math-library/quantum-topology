import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Block
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.StrandLoop

/-!
# One slot of a block read as its last strand

A slot of a block, turned to be its last strand, is described by the braid of the other strands
and a loop. In these terms the elementary slides of the slot read: a blow-up, a slide over a
strand that it does not link, a slide over a meridian framed `±1`, and the passage of the slot
through a slide of another strand over a blown-up one.

## Main definitions

* `Canon.BraidGroup.SurgeryValuation.slotVal`: the value of a block with one slot read last.

## Main results

* `Canon.BraidGroup.SurgeryValuation.slotVal_slide`, `slotVal_slide_meridian`,
  `slotVal_slide_end`: the slides.
-/

noncomputable section

namespace Canon.BraidGroup.SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] (V : SurgeryValuation K Q)
  {m n r : ℕ} {R : BraidGroup (m + r)} {ψ : Fin m → ℤ}

/-- The value of the block whose slot `i` is the last strand of `β`, the numbers in the order
of `β`. -/
def slotVal (R : BraidGroup (m + r)) (ψ : Fin m → ℤ) (h : r ≤ n + 1) (i : Fin (n + 1))
    (β : BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ) : Q :=
  V.blockVal R ψ h ((toLast n i)⁻¹ * β * toLast n i) (φ ∘ toPerm (toLast n i))

/-- Every value of a block is one with a given slot read last. -/
theorem blockVal_eq_slotVal (h : r ≤ n + 1) (i : Fin (n + 1)) (W : BraidGroup (n + 1))
    (φ : Fin (n + 1) → ℤ) :
    V.blockVal R ψ h W φ =
      V.slotVal R ψ h i (toLast n i * W * (toLast n i)⁻¹) (φ ∘ toPerm (toLast n i)⁻¹) := by
  rw [slotVal]
  congr 1
  · group
  · funext p
    simp

/-- The crossing of the last two strands turns the slot to the last but one position. -/
private theorem slotVal_castSucc (h : r ≤ n + 2) (i : Fin (n + 1)) (β : BraidGroup (n + 2))
    (φ : Fin n → ℤ) (x y : ℤ) :
    V.slotVal R ψ h i.castSucc β (Fin.snoc (Fin.snoc φ x) y) =
      V.blockVal R ψ h ((inclusion (n + 1).le_succ (toLast n i))⁻¹ *
          ((natGen (n + 2) n)⁻¹ * β * natGen (n + 2) n) * inclusion (n + 1).le_succ (toLast n i))
        ((Fin.snoc (Fin.snoc φ y) x : Fin (n + 2) → ℤ) ∘
          toPerm (inclusion (n + 1).le_succ (toLast n i))) := by
  rw [slotVal, Fin.val_castSucc, toLast_succ_left (Nat.le_of_lt_succ i.2)]
  congr 1
  · group
  · rw [map_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc, snoc_snoc_comp_toPerm_natGen]

/-- The slot is the last but one before it is turned back. -/
private theorem update_slot (i : Fin (n + 1)) (φ : Fin n → ℤ) (x y a : ℤ) :
    Function.update ((Fin.snoc (Fin.snoc φ x) y : Fin (n + 2) → ℤ) ∘
        toPerm (inclusion (n + 1).le_succ (toLast n i))) i.castSucc a =
      (Fin.snoc (Fin.snoc φ a) y : Fin (n + 2) → ℤ) ∘
        toPerm (inclusion (n + 1).le_succ (toLast n i)) := by
  funext p
  have ht : toPerm (inclusion (n + 1).le_succ (toLast n i)) i.castSucc =
      (Fin.last n).castSucc := by rw [toPerm_inclusion_castSucc, toPerm_toLast]
  rw [Function.update_apply, Function.comp_apply, Function.comp_apply]
  by_cases hp : p = i.castSucc
  · subst hp
    rw [if_pos rfl, ht, Fin.snoc_castSucc, Fin.snoc_last]
  · rw [if_neg hp]
    have hne : toPerm (inclusion (n + 1).le_succ (toLast n i)) p ≠ (Fin.last n).castSucc :=
      fun e => hp ((toPerm _).injective (e.trans ht.symm))
    generalize toPerm (inclusion (n + 1).le_succ (toLast n i)) p = q at hne ⊢
    induction q using Fin.lastCases with
    | last => simp
    | cast q =>
      induction q using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast q => simp

/-- A split strand framed `±1` next to the slot is a blow-up. -/
theorem slotVal_inclusion (h : r ≤ n + 1) (i : Fin (n + 1)) (X : BraidGroup n)
    (z : FreeGroup (Fin n)) (φ : Fin n → ℤ) (fv : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
        (inclusion (n + 1).le_succ (inclusion n.le_succ X) *
          FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.map Fin.castSucc z))
        (Fin.snoc (Fin.snoc φ ε) fv) =
      V.slotVal R ψ h i (inclusion n.le_succ X * FreeGroup.lift (lastLoop n) z)
        (Fin.snoc φ fv) := by
  have hc : Commute (inclusion (n + 1).le_succ (inclusion n.le_succ X)) (natGen (n + 2) n) := by
    rw [inclusion_inclusion]
    exact inclusion_commute_natGen _ le_rfl X
  rw [V.slotVal_castSucc, snoc_comp_toPerm_inclusion, slotVal,
    ← V.blockVal_inclusion h _ _ hε]
  congr 1
  rw [lift_lastLoop_map_castSucc, map_mul, map_mul, map_mul, map_inv,
    ← mul_assoc (natGen (n + 2) n)⁻¹, hc.inv_right.eq.symm]
  group

/-- A braid of the other strands beyond the overlap may conjugate. -/
theorem slotVal_conj (h : r ≤ n + 1) (i : Fin (n + 1)) (hi : (i : ℕ) < r) {g : BraidGroup n}
    (hg : g ∈ upperSubgroup n (r - 1)) (β : BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ) :
    V.slotVal R ψ h i ((inclusion n.le_succ g)⁻¹ * β * inclusion n.le_succ g)
        (φ ∘ toPerm (inclusion n.le_succ g)) = V.slotVal R ψ h i β φ := by
  set t := toLast n i
  have hc : Commute (inclusion (Nat.add_le_add_left h m) R)
      (shift m le_rfl (t⁻¹ * inclusion n.le_succ g * t)) := by
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨j, hj, rfl⟩ := hg
      have hj' := j.2
      rw [inclusion_σ, ← natGen_of_lt, mul_assoc,
        natGen_mul_toLast n (show (i : ℕ) ≤ j by omega) (show (j : ℕ) + 1 < n by omega),
        inv_mul_cancel_left, shift_natGen _ (show (j : ℕ) + 1 < n + 1 - 1 by omega)]
      exact inclusion_commute_natGen _ (by omega) R
    | one => simp
    | mul a b _ _ ha hb =>
      have e : t⁻¹ * inclusion n.le_succ (a * b) * t =
          (t⁻¹ * inclusion n.le_succ a * t) * (t⁻¹ * inclusion n.le_succ b * t) := by
        rw [map_mul]; group
      rw [e, map_mul]
      exact ha.mul_right hb
    | inv a _ ha =>
      have e : t⁻¹ * inclusion n.le_succ a⁻¹ * t = (t⁻¹ * inclusion n.le_succ a * t)⁻¹ := by
        rw [map_inv]; group
      rw [e, map_inv]
      exact ha.inv_right
  rw [slotVal, slotVal, ← V.blockVal_conj h (t⁻¹ * β * t) _ (φ ∘ toPerm t) hc]
  congr 1
  · simp only [t]
    group
  · funext p
    simp [t]

/-- The slot slides over the strand before it, which it does not link: it gains the exponent sums
of the loop of that strand and its framing number. -/
theorem slotVal_slide (hR : toPerm R = 1) (h : r ≤ n + 1) (i : Fin (n + 1)) {Y : BraidGroup n}
    (hY : toPerm Y = 1) (y u : FreeGroup (Fin n)) (φ : Fin n → ℤ) (fa fv : ℤ) :
    ∃ z z' : FreeGroup (Fin (n + 1)),
      (loopExponent z).toAdd = Fin.snoc (loopExponent y).toAdd 0 ∧
      (loopExponent z').toAdd =
        Fin.snoc ((loopExponent y).toAdd + (loopExponent u).toAdd) fa ∧
      V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
          (inclusion (n + 1).le_succ (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u) *
            FreeGroup.lift (lastLoop (n + 1)) z')
          (Fin.snoc (Fin.snoc φ fa) (fv + fa)) =
        V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
          (inclusion (n + 1).le_succ (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u) *
            FreeGroup.lift (lastLoop (n + 1)) z)
          (Fin.snoc (Fin.snoc φ fa) fv) := by
  set s := natGen (n + 2) n with hs
  set L := FreeGroup.lift (lastLoop n) u
  have hL : toPerm L⁻¹ = 1 := by rw [map_inv, toPerm_lift_lastLoop, inv_one]
  obtain ⟨z₀, hz₀, he₀⟩ := conj_outerLoop u
  obtain ⟨z₁, hz₁, he₁⟩ := conj_pairLoop u
  set t := toLast n i
  have hc : Commute (inclusion (n + 1).le_succ (inclusion n.le_succ Y)) s := by
    rw [inclusion_inclusion]
    exact inclusion_commute_natGen _ le_rfl Y
  set v := FreeGroup.map Fin.castSucc y
  refine ⟨loopAction L⁻¹ v * z₀,
    loopAction L⁻¹ v * z₁ * FreeGroup.of (Fin.last n) ^ fa, ?_, ?_, ?_⟩
  · rw [map_mul, toAdd_mul, loopExponent_loopAction_of_pure hL, he₀, add_zero,
      loopExponent_map_castSucc]
  · simp only [map_mul, toAdd_mul]
    rw [loopExponent_loopAction_of_pure hL, he₁,
      loopExponent_map_castSucc, map_zpow, toAdd_zpow, loopExponent_of]
    funext j
    induction j using Fin.lastCases <;> simp
  have hs2 : FreeGroup.lift (lastLoop (n + 1)) (FreeGroup.of (Fin.last n) ^ fa) = s ^ (2 * fa) := by
    rw [map_zpow, FreeGroup.lift_apply_of, lastLoop_of_succ_eq (by simp), zpow_mul]
    norm_cast
  have hmove : ∀ Z, inclusion (n + 1).le_succ (inclusion n.le_succ Y * L) *
      (FreeGroup.lift (lastLoop (n + 1)) (loopAction L⁻¹ v) * Z) =
      s * inclusion (n + 1).le_succ (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) y) * s⁻¹ *
        (inclusion (n + 1).le_succ L * Z) := fun Z => by
    rw [map_mul, mul_assoc, ← mul_assoc (inclusion _ L), ← lift_lastLoop_mul_inclusion,
      lift_lastLoop_map_castSucc, map_mul, ← mul_assoc s, hc.eq.symm]
    simp only [s]
    group
  rw [map_mul (FreeGroup.lift (lastLoop (n + 1))), map_mul (FreeGroup.lift (lastLoop (n + 1))),
    map_mul (FreeGroup.lift (lastLoop (n + 1))), hs2,
    mul_assoc (FreeGroup.lift (lastLoop (n + 1)) _), hmove,
    hmove, ← hz₀, ← mul_assoc (inclusion _ L), ← hz₁, V.slotVal_castSucc, slotVal_castSucc]
  have key := V.blockVal_slide (ψ := ψ) hR h t⁻¹
    (Y := inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) y)
    (by rw [map_mul, toPerm_inclusion _ Y hY, toPerm_lift_lastLoop, one_mul]) u
    ((Fin.snoc (Fin.snoc φ fv) fa : Fin (n + 2) → ℤ) ∘
      toPerm (inclusion (n + 1).le_succ t))
  have hp : toPerm t⁻¹ (Fin.last n) = i := by
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, toPerm_toLast]
  have hlast : ((Fin.snoc (Fin.snoc φ fv) fa : Fin (n + 2) → ℤ) ∘
      toPerm (inclusion (n + 1).le_succ t)) (Fin.last (n + 1)) = fa := by
    rw [Function.comp_apply, toPerm_inclusion_last, Fin.snoc_last]
  have hi : ((Fin.snoc (Fin.snoc φ fv) fa : Fin (n + 2) → ℤ) ∘
      toPerm (inclusion (n + 1).le_succ t)) i.castSucc = fv := by
    rw [Function.comp_apply, toPerm_inclusion_castSucc, toPerm_toLast, Fin.snoc_castSucc,
      Fin.snoc_last]
  rw [hp, hlast, hi, update_slot, map_inv] at key
  convert key using 2 <;> simp only [s, t] <;> group

/-- The slot slides over a meridian of it framed `ε = ±1` that links nothing else. -/
theorem slotVal_slide_meridian (hR : toPerm R = 1) (h : r ≤ n + 1) (i : Fin (n + 1))
    {X : BraidGroup n} (hX : toPerm X = 1) (z : FreeGroup (Fin n)) (φ : Fin n → ℤ) (fv : ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
        (inclusion (n + 1).le_succ (inclusion n.le_succ X) * FreeGroup.lift (lastLoop (n + 1))
          (FreeGroup.map Fin.castSucc z * FreeGroup.of (Fin.last n) ^ (2 * ε)))
        (Fin.snoc (Fin.snoc φ ε) (fv + 3 * ε)) =
      V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
        (inclusion (n + 1).le_succ (inclusion n.le_succ X) * FreeGroup.lift (lastLoop (n + 1))
          (FreeGroup.map Fin.castSucc z * FreeGroup.of (Fin.last n) ^ ε))
        (Fin.snoc (Fin.snoc φ ε) fv) := by
  set s := natGen (n + 2) n
  set t := toLast n i
  have hc : Commute (inclusion (n + 1).le_succ (inclusion n.le_succ X)) s := by
    rw [inclusion_inclusion]
    exact inclusion_commute_natGen _ le_rfl X
  have hform : ∀ k : ℤ, inclusion (n + 1).le_succ (inclusion n.le_succ X) *
      FreeGroup.lift (lastLoop (n + 1))
        (FreeGroup.map Fin.castSucc z * FreeGroup.of (Fin.last n) ^ k) =
      s * (inclusion (n + 1).le_succ (inclusion n.le_succ X * FreeGroup.lift (lastLoop n) z) *
        s ^ (2 * k)) * s⁻¹ := fun k => by
    rw [map_mul, map_zpow, FreeGroup.lift_apply_of, lastLoop_of_succ_eq (by simp),
      lift_lastLoop_map_castSucc, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      hc.eq, ← zpow_natCast, ← zpow_mul]
    simp only [s, Fin.val_last, Nat.cast_ofNat]
    group
  rw [hform, hform, V.slotVal_castSucc, V.slotVal_castSucc,
    show 2 * (2 * ε) = 4 * ε by ring]
  have key := V.blockVal_slide_meridian (ψ := ψ) hR h t⁻¹
    (Y := inclusion n.le_succ X * FreeGroup.lift (lastLoop n) z)
    (by rw [map_mul, toPerm_inclusion _ X hX, toPerm_lift_lastLoop, one_mul])
    ((Fin.snoc (Fin.snoc φ fv) ε : Fin (n + 2) → ℤ) ∘
      toPerm (inclusion (n + 1).le_succ t)) hε
    (by rw [Function.comp_apply, toPerm_inclusion_last, Fin.snoc_last])
  have hp : toPerm t⁻¹ (Fin.last n) = i := by
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, toPerm_toLast]
  have hi : ((Fin.snoc (Fin.snoc φ fv) ε : Fin (n + 2) → ℤ) ∘
      toPerm (inclusion (n + 1).le_succ t)) i.castSucc = fv := by
    rw [Function.comp_apply, toPerm_inclusion_castSucc, toPerm_toLast, Fin.snoc_castSucc,
      Fin.snoc_last]
  rw [hp, hi, update_slot, map_inv] at key
  convert key using 2 <;> simp only [s, t] <;> group

/-- The last strand but one slides over a split strand that the slot links `l` times: the slot
links it `l` times more. -/
theorem slotVal_slide_end (hR : toPerm R = 1) (h : r ≤ n + 2) (i : Fin (n + 2))
    {X : BraidGroup (n + 1)} (hX : toPerm X = 1) (z : FreeGroup (Fin (n + 1))) (l : ℤ)
    (φ : Fin n → ℤ) (fa f fv : ℤ) :
    ∃ z' : FreeGroup (Fin (n + 2)),
      (loopExponent z').toAdd =
        Fin.snoc ((loopExponent z).toAdd + Pi.single (Fin.last n) l) l ∧
      V.slotVal R ψ (h.trans (n + 2).le_succ) i.castSucc
          (inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X *
              natGen (n + 2) n ^ (2 * f)) * FreeGroup.lift (lastLoop (n + 2)) z')
          (Fin.snoc (Fin.snoc (Fin.snoc φ (fa + f)) f) fv) =
        V.slotVal R ψ (h.trans (n + 2).le_succ) i.castSucc
          (inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X) *
            FreeGroup.lift (lastLoop (n + 2))
              (FreeGroup.map Fin.castSucc z * FreeGroup.of (Fin.last (n + 1)) ^ l))
          (Fin.snoc (Fin.snoc (Fin.snoc φ fa) f) fv) := by
  set a := natGen (n + 3) n with ha
  set b := natGen (n + 3) (n + 1) with hb
  set a₀ := natGen (n + 2) n with ha₀
  set t := toLast (n + 1) i
  have hbr : a * b * a = b * a * b := natGen_braid (by omega)
  have hi₀ : inclusion (n + 2).le_succ a₀ = a := inclusion_natGen _ (by omega)
  have hsq : toPerm (a₀ ^ (2 * f)) = 1 := by
    rw [map_zpow, zpow_mul, ha₀, natGen_of_lt (by omega), toPerm_σ, zpow_two,
      Equiv.swap_mul_self, one_zpow]
  set Q := inclusion (n + 1).le_succ X * FreeGroup.lift (lastLoop (n + 1)) z with hQ
  have hc : Commute (inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X)) b := by
    rw [inclusion_inclusion]
    exact inclusion_commute_natGen _ le_rfl X
  have hxa : lastLoop (n + 2) (Fin.last n).castSucc = b * a ^ 2 * b⁻¹ := by
    rw [lastLoop_castSucc, lastLoop_of_succ_eq (by simp), map_pow,
      inclusion_natGen _ (show ((Fin.last n : Fin (n + 1)) : ℕ) < n + 2 - 1 by simp)]
    rfl
  have hxe : lastLoop (n + 2) (Fin.last (n + 1)) = b ^ 2 := lastLoop_of_succ_eq rfl
  have k₁ : a * (b * a ^ 2 * b⁻¹) * a⁻¹ = b ^ 2 := by
    calc a * (b * a ^ 2 * b⁻¹) * a⁻¹ = a * b * a * a * b⁻¹ * a⁻¹ := by
          simp [pow_two, mul_assoc]
      _ = b * a * b * a * b⁻¹ * a⁻¹ := by rw [hbr]
      _ = b * (a * b * a) * b⁻¹ * a⁻¹ := by group
      _ = b * (b * a * b) * b⁻¹ * a⁻¹ := by rw [hbr]
      _ = _ := by simp [pow_two, mul_assoc]
  have k₂ : b * (a * b * a⁻¹) * b⁻¹ = a :=
    calc b * (a * b * a⁻¹) * b⁻¹ = b * a * b * a⁻¹ * b⁻¹ := by simp [mul_assoc]
      _ = a * b * a * a⁻¹ * b⁻¹ := by rw [hbr]
      _ = a := by simp
  have k₃ : ∀ p : ℤ, b * (a * b ^ p * a⁻¹) * b⁻¹ = a ^ p := fun p => by
    rw [← conj_zpow, ← conj_zpow, k₂]
  have k₄ : b * (a * (a ^ 2 * (b * a ^ 2 * b⁻¹)) ^ l * a⁻¹) * b⁻¹ =
      ((b * a ^ 2 * b⁻¹) * b ^ 2) ^ l := by
    rw [← conj_zpow, ← conj_zpow]
    congr 1
    calc b * (a * (a ^ 2 * (b * a ^ 2 * b⁻¹)) * a⁻¹) * b⁻¹ =
        b * a ^ 2 * (a * (b * a ^ 2 * b⁻¹) * a⁻¹) * b⁻¹ := by simp [pow_two, mul_assoc]
      _ = _ := by rw [k₁]; simp [pow_two, mul_assoc]
  set v := FreeGroup.map Fin.castSucc z *
    (FreeGroup.of (Fin.last n).castSucc * FreeGroup.of (Fin.last (n + 1))) ^ l with hv
  refine ⟨loopAction (a₀ ^ (2 * f))⁻¹ v, ?_, ?_⟩
  · rw [loopExponent_loopAction_of_pure (by rw [map_inv, hsq, inv_one]), hv]
    simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, loopExponent_map_castSucc,
      loopExponent_of]
    funext j
    induction j using Fin.lastCases <;> simp [Pi.single_apply]
  have e₀ : inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X) *
        FreeGroup.lift (lastLoop (n + 2))
          (FreeGroup.map Fin.castSucc z * FreeGroup.of (Fin.last (n + 1)) ^ l) =
      b * (a * (inclusion (n + 2).le_succ (a₀⁻¹ * Q * a₀) * (b * a ^ 2 * b⁻¹) ^ l) * a⁻¹) *
        b⁻¹ := by
    have e : a * (b * a ^ 2 * b⁻¹) ^ l * a⁻¹ = (b ^ 2) ^ l := by rw [← conj_zpow, k₁]
    calc _ = b * inclusion (n + 2).le_succ Q * b⁻¹ * (b ^ 2) ^ l := by
          rw [hQ, map_mul, map_zpow, FreeGroup.lift_apply_of, hxe, lift_lastLoop_map_castSucc,
            map_mul, ← mul_assoc b, ← hc.eq]
          simp only [b]
          group
      _ = b * inclusion (n + 2).le_succ Q * (a * (b * a ^ 2 * b⁻¹) ^ l * a⁻¹) * b⁻¹ := by
          rw [e]; group
      _ = _ := by simp only [map_mul, map_inv, hi₀]; group
  have e₁ : inclusion (n + 2).le_succ (inclusion (n + 1).le_succ X * a₀ ^ (2 * f)) *
        FreeGroup.lift (lastLoop (n + 2)) (loopAction (a₀ ^ (2 * f))⁻¹ v) =
      b * (a * (inclusion (n + 2).le_succ (a₀⁻¹ * Q * a₀) *
        (a ^ 2 * (b * a ^ 2 * b⁻¹)) ^ l * b ^ (2 * f)) * a⁻¹) * b⁻¹ := by
    calc _ = b * inclusion (n + 2).le_succ Q * b⁻¹ *
          ((b * a ^ 2 * b⁻¹) * b ^ 2) ^ l * a ^ (2 * f) := by
          rw [map_mul, mul_assoc, ← lift_lastLoop_mul_inclusion, hv, map_mul, map_zpow, map_mul,
            FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hxa, hxe, lift_lastLoop_map_castSucc,
            map_zpow, hi₀, hQ, map_mul, ← mul_assoc b, ← hc.eq]
          simp only [b]
          group
      _ = _ := by
          rw [← k₃, ← k₄]
          simp only [map_mul, map_inv, hi₀]
          group
  rw [e₀, e₁, V.slotVal_castSucc, slotVal_castSucc]
  have key := V.blockVal_slide (ψ := ψ) hR h (t⁻¹ * a₀) (Y := a₀⁻¹ * Q * a₀)
    (by simp [hQ, toPerm_inclusion _ X hX, toPerm_lift_lastLoop])
    (FreeGroup.of (Fin.last n) ^ l)
    ((Fin.snoc (Fin.snoc (Fin.snoc φ fa) fv) f : Fin (n + 3) → ℤ) ∘
      toPerm (inclusion (n + 2).le_succ t))
  have hpos : toPerm (inclusion (n + 2).le_succ t)
      (toPerm (t⁻¹ * a₀) (Fin.last (n + 1))).castSucc = (Fin.last n).castSucc.castSucc := by
    rw [toPerm_inclusion_castSucc, map_mul, map_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.apply_symm_apply, ha₀, toPerm_natGen _ (Nat.lt_succ_self n)]
    exact congrArg Fin.castSucc ((Equiv.swap_apply_right _ _).trans (Fin.ext rfl))
  have hlast : ((Fin.snoc (Fin.snoc (Fin.snoc φ fa) fv) f : Fin (n + 3) → ℤ) ∘
      toPerm (inclusion (n + 2).le_succ t)) (Fin.last (n + 2)) = f := by
    rw [Function.comp_apply, toPerm_inclusion_last, Fin.snoc_last]
  have hupd : Function.update ((Fin.snoc (Fin.snoc (Fin.snoc φ fa) fv) f : Fin (n + 3) → ℤ) ∘
        toPerm (inclusion (n + 2).le_succ t)) (toPerm (t⁻¹ * a₀) (Fin.last (n + 1))).castSucc
        (fa + f) = (Fin.snoc (Fin.snoc (Fin.snoc φ (fa + f)) fv) f : Fin (n + 3) → ℤ) ∘
        toPerm (inclusion (n + 2).le_succ t) := by
    rw [← Function.update_comp_eq_of_injective _ (toPerm _).injective, hpos]
    congr 1
    funext q
    induction q using Fin.lastCases with
    | last => simp [Fin.ext_iff]
    | cast q =>
      induction q using Fin.lastCases with
      | last => simp [Fin.ext_iff]
      | cast q =>
        induction q using Fin.lastCases with
        | last => simp
        | cast q =>
          rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
          simp
  rw [hlast, show ((Fin.snoc (Fin.snoc (Fin.snoc φ fa) fv) f : Fin (n + 3) → ℤ) ∘
      toPerm (inclusion (n + 2).le_succ t))
        (toPerm (t⁻¹ * a₀) (Fin.last (n + 1))).castSucc = fa by
      rw [Function.comp_apply, hpos]; simp, hupd, map_mul, map_inv, hi₀, map_zpow, map_zpow,
    pairLoop_of, outerLoop_of, hxa,
    lastLoop_of_succ_eq (k := Fin.last n) (by simp), map_pow,
    inclusion_natGen _ (show ((Fin.last n : Fin (n + 1)) : ℕ) < n + 2 - 1 by simp)] at key
  convert key using 2 <;> simp only [a, b, t, Fin.val_last] <;> group

end Canon.BraidGroup.SurgeryValuation

end
