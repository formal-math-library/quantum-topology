import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Slot

/-!
# Slides at every linking number

Let a slot of the overlap of a block cross the other strands of the block freely at constant
exponent sums, up to units. Then it may slide over any strand beyond the overlap, whatever their
linking number: blowing up a strand and sliding both over it moves that linking number by one, and
the slide over a meridian makes up for the two routes.

## Main definitions

* `Canon.BraidGroup.SurgeryValuation.IsSlotFree`: crossings at constant exponent sums are free.

## Main results

* `Canon.BraidGroup.SurgeryValuation.IsSlotFree.associated_slide`: the slide.
-/

noncomputable section

namespace Canon.BraidGroup.SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q} {m n r : ℕ}
  {R : BraidGroup (m + r)} {ψ : Fin m → ℤ}

/-- Beside the fixed braid `R`, a loop of a slot of the overlap with all exponent sums zero changes
the value of a pure block by a unit only. -/
def IsSlotFree (V : SurgeryValuation K Q) (R : BraidGroup (m + r)) (ψ : Fin m → ℤ) : Prop :=
  ∀ ⦃n : ℕ⦄ (h : r ≤ n + 1) (i : Fin (n + 1)), (i : ℕ) < r →
    ∀ (W : BraidGroup (n + 1)), toPerm W = 1 → ∀ z : FreeGroup (Fin n), loopExponent z = 1 →
      ∀ φ : Fin (n + 1) → ℤ,
        Associated (V.blockVal R ψ h (W * strandLoop i z) φ) (V.blockVal R ψ h W φ)

namespace IsSlotFree

variable (hE : V.IsSlotFree R ψ)

include hE

/-- Only the exponent sums of the loop of a slot count. -/
theorem associated_loop (h : r ≤ n + 1) (i : Fin (n + 1)) (hi : (i : ℕ) < r) {X : BraidGroup n}
    (hX : toPerm X = 1) {z z' : FreeGroup (Fin n)}
    (he : (loopExponent z).toAdd = (loopExponent z').toAdd) (φ : Fin (n + 1) → ℤ) :
    Associated (V.slotVal R ψ h i (inclusion n.le_succ X * FreeGroup.lift (lastLoop n) z) φ)
      (V.slotVal R ψ h i (inclusion n.le_succ X * FreeGroup.lift (lastLoop n) z') φ) := by
  have hz : loopExponent (z'⁻¹ * z) = 1 := by
    rw [map_mul, map_inv, Multiplicative.toAdd.injective he, inv_mul_cancel]
  have := hE h i hi ((toLast n i)⁻¹ * (inclusion n.le_succ X * FreeGroup.lift (lastLoop n) z') *
    toLast n i) (by simp [toPerm_inclusion _ X hX, toPerm_lift_lastLoop]) _ hz
    (φ ∘ toPerm (toLast n i))
  rw [slotVal, slotVal]
  convert this using 2
  rw [strandLoop_apply, map_mul, map_inv]
  group

variable (hR : toPerm R = 1)

include hR

/-- The slot slides over the strand before it at every linking number `l`: it gains the exponent
sums of the loop of that strand and its number, and its number grows by that number and `2 * l`. -/
theorem associated_slide (h : r ≤ n + 1) (i : Fin (n + 1)) (hi : (i : ℕ) < r) {Y : BraidGroup n}
    (hY : toPerm Y = 1) (u : FreeGroup (Fin n)) {z z' : FreeGroup (Fin (n + 1))} (φ : Fin n → ℤ)
    (fa fv : ℤ) (he : (loopExponent z').toAdd =
      (loopExponent z).toAdd + Fin.snoc (loopExponent u).toAdd fa) :
    Associated
      (V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
        (inclusion (n + 1).le_succ (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u) *
          FreeGroup.lift (lastLoop (n + 1)) z')
        (Fin.snoc (Fin.snoc φ fa) (fv + fa + 2 * (loopExponent z).toAdd (Fin.last n))))
      (V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
        (inclusion (n + 1).le_succ (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u) *
          FreeGroup.lift (lastLoop (n + 1)) z)
        (Fin.snoc (Fin.snoc φ fa) fv)) := by
  suffices key : ∀ (N : ℕ) {n : ℕ} (h : r ≤ n + 1) (i : Fin (n + 1)), (i : ℕ) < r →
      ∀ {Y : BraidGroup n}, toPerm Y = 1 → ∀ (u : FreeGroup (Fin n))
        {z z' : FreeGroup (Fin (n + 1))} (φ : Fin n → ℤ) (fa fv : ℤ),
      ((loopExponent z).toAdd (Fin.last n)).natAbs = N →
      (loopExponent z').toAdd = (loopExponent z).toAdd + Fin.snoc (loopExponent u).toAdd fa →
      Associated
        (V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
          (inclusion (n + 1).le_succ (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u) *
            FreeGroup.lift (lastLoop (n + 1)) z')
          (Fin.snoc (Fin.snoc φ fa) (fv + fa + 2 * (loopExponent z).toAdd (Fin.last n))))
        (V.slotVal R ψ (h.trans (n + 1).le_succ) i.castSucc
          (inclusion (n + 1).le_succ (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u) *
            FreeGroup.lift (lastLoop (n + 1)) z)
          (Fin.snoc (Fin.snoc φ fa) fv)) from
    key _ h i hi hY u φ fa fv rfl he
  clear he hY hi
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
  intro n h i hi Y hY u z z' φ fa fv hN he
  set e := (loopExponent z).toAdd with hedef
  set l := e (Fin.last n) with hl
  set c := (loopExponent u).toAdd with hc
  have hX : toPerm (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u) = 1 := by
    rw [map_mul, toPerm_inclusion _ Y hY, toPerm_lift_lastLoop, one_mul]
  by_cases hl0 : l = 0
  · obtain ⟨w, w', hw, hw', hval⟩ :=
      V.slotVal_slide (ψ := ψ) hR h i hY (loopWord fun b => e b.castSucc) u φ fa fv
    rw [loopExponent_loopWord] at hw hw'
    have h1 : (loopExponent w).toAdd = e := by
      rw [hw]
      funext j
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hl0.symm
      | cast b => rw [Fin.snoc_castSucc]
    have h2 : (loopExponent w').toAdd = (loopExponent z').toAdd := by
      rw [hw', he]
      funext j
      induction j using Fin.lastCases with
      | last => rw [Pi.add_apply, Fin.snoc_last, Fin.snoc_last, ← hl, hl0, zero_add]
      | cast b => simp [c]
    rw [hl0, mul_zero, add_zero]
    have a := hE.associated_loop (h.trans (n + 1).le_succ) i.castSucc hi hX h2.symm
      (Fin.snoc (Fin.snoc φ fa) (fv + fa))
    rw [hval] at a
    exact a.trans (hE.associated_loop _ i.castSucc hi hX h1 _)
  -- a strand framed `ε` is blown up
  obtain ⟨ε, hε, hlt⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (l + ε).natAbs < N := by
    rcases lt_or_gt_of_ne hl0 with h' | h'
    · exact ⟨1, .inl rfl, by omega⟩
    · exact ⟨-1, .inr rfl, by omega⟩
  set X := inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u
  set a := FreeGroup.of (Fin.last n)
  set s := natGen (n + 2) n with hs
  set X₁ := inclusion (n + 1).le_succ X * s ^ (2 * ε) with hX₁def
  have h2 : r ≤ n + 2 := h.trans (n + 1).le_succ
  have h3 : r ≤ n + 3 := h2.trans (n + 2).le_succ
  have hi' : (i.castSucc.castSucc : ℕ) < r := hi
  have hs2 : s ^ (2 * ε) = FreeGroup.lift (lastLoop (n + 1)) (a ^ ε) := by
    rw [map_zpow, FreeGroup.lift_apply_of, lastLoop_of_succ_eq (by simp), zpow_mul]
    norm_cast
  have hX' : toPerm (inclusion (n + 1).le_succ X) = 1 := toPerm_inclusion _ X hX
  have hX₁ : toPerm X₁ = 1 := by rw [hX₁def, map_mul, hX', hs2, toPerm_lift_lastLoop, one_mul]
  let slot := fun (Z : BraidGroup (n + 2)) (w : FreeGroup (Fin (n + 2))) (x y v : ℤ) =>
    V.slotVal R ψ h3 i.castSucc.castSucc
      (inclusion (n + 2).le_succ Z * FreeGroup.lift (lastLoop (n + 2)) w)
      (Fin.snoc (Fin.snoc (Fin.snoc φ x) y) v)
  have hloop : ∀ {Z : BraidGroup (n + 2)}, toPerm Z = 1 → ∀ {w w' : FreeGroup (Fin (n + 2))},
      (loopExponent w).toAdd = (loopExponent w').toAdd → ∀ x y v,
      Associated (slot Z w x y v) (slot Z w' x y v) := fun hZ _ _ hw _ _ _ =>
    hE.associated_loop h3 _ hi' hZ hw _
  -- the slot and the strand before it slide over it
  obtain ⟨za, hza, ha⟩ :=
    V.slotVal_slide_end (ψ := ψ) hR h2 i.castSucc hX z 0 φ fa ε fv
  rw [zpow_zero, mul_one, V.slotVal_inclusion h2 i.castSucc X z (Fin.snoc φ fa) fv hε] at ha
  rw [Pi.single_zero, add_zero] at hza
  obtain ⟨z₁, z₁', hz₁, hz₁', hs₁⟩ := V.slotVal_slide (ψ := ψ) hR h2 i.castSucc hX (loopWord e)
    (a ^ ε) (Fin.snoc φ (fa + ε)) ε fv
  rw [← hs2] at hs₁
  rw [loopExponent_loopWord] at hz₁ hz₁'
  have hreal : Associated (slot X₁ z₁' (fa + ε) ε (fv + ε))
      (V.slotVal R ψ h2 i.castSucc (inclusion (n + 1).le_succ X *
        FreeGroup.lift (lastLoop (n + 1)) z) (Fin.snoc (Fin.snoc φ fa) fv)) := by
    rw [← ha]
    show Associated (V.slotVal R ψ h3 _ _ _) _
    rw [hs₁]
    exact hloop hX₁ (hz₁.trans hza.symm) _ _ _
  -- the target slides over it twice, then the strand before it
  obtain ⟨z₂, z₂', hz₂, hz₂', hs₂⟩ := V.slotVal_slide (ψ := ψ) hR h2 i.castSucc hX
    (loopWord (loopExponent z').toAdd) 1 (Fin.snoc φ fa) ε (fv + fa + 2 * l)
  rw [map_one, mul_one] at hs₂
  rw [loopExponent_loopWord] at hz₂ hz₂'
  have hm := V.slotVal_slide_meridian (ψ := ψ) hR h2 i.castSucc hX z' (Fin.snoc φ fa)
    (fv + fa + 2 * l + ε) hε
  obtain ⟨zb, hzb, hb⟩ := V.slotVal_slide_end (ψ := ψ) hR h2 i.castSucc hX z' (2 * ε) φ fa ε
    (fv + fa + 2 * l + ε + 3 * ε)
  have htarget : Associated (slot X₁ zb (fa + ε) ε (fv + fa + 2 * l + ε + 3 * ε))
      (V.slotVal R ψ h2 i.castSucc (inclusion (n + 1).le_succ X *
        FreeGroup.lift (lastLoop (n + 1)) z') (Fin.snoc (Fin.snoc φ fa) (fv + fa + 2 * l))) := by
    rw [← V.slotVal_inclusion h2 i.castSucc X z' (Fin.snoc φ fa) (fv + fa + 2 * l) hε]
    show Associated (V.slotVal R ψ h3 _ _ _) _
    rw [hb, hm]
    refine (hloop hX' (w' := z₂') ?_ fa ε (fv + fa + 2 * l + ε)).trans ?_
    · rw [map_mul, toAdd_mul, loopExponent_map_castSucc, map_zpow, toAdd_zpow, loopExponent_of,
        hz₂']
      funext j
      induction j using Fin.lastCases <;> simp
    · show Associated (V.slotVal R ψ h3 _ _ _) _
      rw [hs₂]
      exact hloop hX' (by rw [hz₂, loopExponent_map_castSucc]) _ _ _
  -- the smaller slide joins the two
  have hg : s ∈ upperSubgroup (n + 2) (r - 1) := by
    rw [hs, natGen_of_lt (by omega)]
    exact Subgroup.subset_closure ⟨⟨n, by omega⟩, show r - 1 ≤ n by omega, rfl⟩
  have hswap : ∀ x y v : ℤ, (Fin.snoc (Fin.snoc (Fin.snoc φ x) y) v : Fin (n + 3) → ℤ) ∘
      toPerm (inclusion (n + 2).le_succ s) = Fin.snoc (Fin.snoc (Fin.snoc φ y) x) v :=
    fun x y v => by
    rw [snoc_comp_toPerm_inclusion, hs, snoc_snoc_comp_toPerm_natGen]
  set u₂ : FreeGroup (Fin (n + 1)) := a⁻¹ * FreeGroup.map Fin.castSucc u * a * a ^ ε with hu₂
  have hu₂' : (loopExponent u₂).toAdd = Fin.snoc c ε := by
    rw [hu₂]
    simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, a, loopExponent_of,
      loopExponent_map_castSucc, ← hc]
    funext j
    induction j using Fin.lastCases <;> simp
  have hX₂ : s⁻¹ * X₁ * s = inclusion (n + 1).le_succ (inclusion n.le_succ Y) *
      FreeGroup.lift (lastLoop (n + 1)) u₂ := by
    have hcY : Commute (inclusion (n + 1).le_succ (inclusion n.le_succ Y)) s := by
      rw [inclusion_inclusion]
      exact inclusion_commute_natGen _ le_rfl Y
    rw [hX₁def, hu₂, map_mul, map_mul, map_mul, map_mul, ← hs2, map_inv, FreeGroup.lift_apply_of,
      lastLoop_of_succ_eq (by simp), lift_lastLoop_map_castSucc, Fin.val_last, ← hs,
      ← mul_assoc s⁻¹, ← mul_assoc s⁻¹, ← hcY.inv_right.eq]
    group
  have hturn : ∀ w x y v, slot (s⁻¹ * X₁ * s) (loopAction s⁻¹ w) y x v = slot X₁ w x y v := by
    intro w x y v
    show V.slotVal R ψ h3 _ _ _ = V.slotVal R ψ h3 _ _ _
    rw [← V.slotVal_conj h3 i.castSucc.castSucc hi' hg
      (inclusion (n + 2).le_succ X₁ * FreeGroup.lift (lastLoop (n + 2)) w), hswap,
      inclusion_conj, map_inv]
    congr 1
    simp only [map_mul, map_inv]
    group
  have hperm : ∀ (w : FreeGroup (Fin (n + 2))) (j : Fin (n + 2)),
      (loopExponent (loopAction s⁻¹ w)).toAdd j = (loopExponent w).toAdd (toPerm s j) :=
    fun w j => by
      have := loopExponent_loopAction s⁻¹ w (toPerm s j)
      simpa using this
  have hsl : toPerm s (Fin.last (n + 1)) = (Fin.last n).castSucc ∧
      toPerm s (Fin.last n).castSucc = Fin.last (n + 1) ∧
      ∀ b : Fin n, toPerm s b.castSucc.castSucc = b.castSucc.castSucc := by
    rw [hs, toPerm_natGen _ (Nat.lt_succ_self n)]
    exact ⟨(Equiv.swap_apply_right _ _).trans (Fin.ext rfl),
      (Equiv.swap_apply_left _ _).trans (Fin.ext rfl), fun b =>
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
          (Fin.ne_of_val_ne (by simp; omega))⟩
  have hl₁ : (loopExponent (loopAction s⁻¹ z₁')).toAdd (Fin.last (n + 1)) = l + ε := by
    rw [hperm, hsl.1, hz₁']
    simp [a, ← hl]
  have hsum : (loopExponent (loopAction s⁻¹ zb)).toAdd =
      (loopExponent (loopAction s⁻¹ z₁')).toAdd +
        Fin.snoc (loopExponent u₂).toAdd (fa + ε) := by
    funext j
    rw [Pi.add_apply, hperm, hperm, hzb, hz₁', hu₂', he]
    induction j using Fin.lastCases with
    | last => rw [hsl.1]; simp [a]; ring
    | cast j =>
      induction j using Fin.lastCases with
      | last => rw [hsl.2.1]; simp; ring
      | cast b => rw [hsl.2.2]; simp [a]
  have hmain := ih _ hlt h2 i.castSucc hi (Y := inclusion n.le_succ Y)
    (toPerm_inclusion _ Y hY) u₂ (Fin.snoc φ ε) (fa + ε) (fv + ε) (by rw [hl₁]) hsum
  rw [hl₁, ← hX₂] at hmain
  change Associated (slot _ _ _ _ _) (slot _ _ _ _ _) at hmain
  rw [hturn, hturn, show fv + ε + (fa + ε) + 2 * (l + ε) = fv + fa + 2 * l + ε + 3 * ε by ring]
    at hmain
  exact htarget.symm.trans (hmain.trans hreal)

end IsSlotFree

end Canon.BraidGroup.SurgeryValuation

end
