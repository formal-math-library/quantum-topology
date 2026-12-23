import Canon.Other.Proofs.Lemmas.Braid.FarClasp
import Canon.Other.Proofs.Lemmas.Braid.Word.ShiftPerm
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.MeridianSlide

/-!
# A block of strands beside fixed strands

A fixed braid on the first positions times a braid on a block of positions that overlaps its last
strands has a value that follows the braid of the block under conjugation away from the overlap,
blow-ups at its end and slides inside it.

## Main definitions

* `Canon.BraidGroup.SurgeryValuation.blockVal`: the value of the product.

## Main results

* `Canon.BraidGroup.SurgeryValuation.blockVal_slide`: a slide inside the block.
-/

noncomputable section

namespace Canon.BraidGroup

variable {m n r T : ℕ}

/-- Shifting and adding straight strands on the right commute. -/
theorem shift_inclusion_comm {l a : ℕ} (h : l ≤ a) (h' : m + a ≤ T) {b : ℕ} (h'' : m + l ≤ b)
    (hb : b ≤ T) (g : BraidGroup l) :
    shift m h' (inclusion h g) = inclusion hb (shift m h'' g) := by
  induction g using induction_on with
  | one => simp
  | σ_mul i g ih => simp [ih]
  | inv_σ_mul i g ih => simp [ih]

theorem shift_toLast {j : ℕ} (hj : j ≤ n) :
    shift m (le_refl (m + (n + 1))) (toLast n j) = toLast (m + n) (m + j) := by
  rcases eq_or_lt_of_le hj with rfl | h
  · rw [toLast_of_le _ le_rfl, toLast_of_le _ le_rfl, map_one]
  · rw [toLast_succ _ h, map_mul, shift_toLast (j := j + 1) h,
      shift_natGen _ (show j < n + 1 - 1 by omega), toLast_succ _ (show m + j < m + n by omega)]
    rfl
termination_by n - j

theorem shift_lastLoop (k : Fin n) :
    shift m (le_refl (m + (n + 1))) (lastLoop n k) = lastLoop (m + n) (Fin.natAdd m k) := by
  rw [lastLoop, lastLoop, map_mul, map_mul, map_pow, map_inv,
    shift_toLast (show (k : ℕ) + 1 ≤ n from k.2),
    shift_natGen _ (show (k : ℕ) < n + 1 - 1 by omega)]
  rfl

theorem shift_outerLoop (u : FreeGroup (Fin n)) :
    shift m (le_refl (m + (n + 2))) (outerLoop n u) =
      outerLoop (m + n) (FreeGroup.map (Fin.natAdd m) u) := by
  refine DFunLike.congr_fun (f := (shift m (le_refl (m + (n + 2)))).comp (outerLoop n))
    (g := (outerLoop (m + n)).comp (FreeGroup.map (Fin.natAdd m)))
    (FreeGroup.ext_hom _ _ fun k => ?_) u
  simp only [MonoidHom.comp_apply, FreeGroup.map.of, outerLoop_of]
  exact shift_lastLoop (n := n + 1) k.castSucc

theorem shift_pairLoop (u : FreeGroup (Fin n)) :
    shift m (le_refl (m + (n + 2))) (pairLoop n u) =
      pairLoop (m + n) (FreeGroup.map (Fin.natAdd m) u) := by
  refine DFunLike.congr_fun (f := (shift m (le_refl (m + (n + 2)))).comp (pairLoop n))
    (g := (pairLoop (m + n)).comp (FreeGroup.map (Fin.natAdd m)))
    (FreeGroup.ext_hom _ _ fun k => ?_) u
  simp only [MonoidHom.comp_apply, FreeGroup.map.of, pairLoop_of, map_mul]
  refine congrArg₂ (· * ·) ?_ (shift_lastLoop (n := n + 1) k.castSucc)
  rw [shift_inclusion_comm (b := m + (n + 1)) (n + 1).le_succ _ le_rfl (by omega), shift_lastLoop]

/-- The permutation of a shifted braid moves the numbers of its block alone. -/
theorem append_comp_toPerm_shift {α : Type*} (ψ : Fin m → α) (φ : Fin T → α) (g : BraidGroup T) :
    Fin.append ψ φ ∘ toPerm (shift m le_rfl g) = Fin.append ψ (φ ∘ toPerm g) := by
  funext p
  rw [Function.comp_apply, toPerm_shift]
  induction p using Fin.addCases with
  | left p =>
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨y, hy⟩ => by
      have := congrArg Fin.val hy; simp at this; omega, Fin.append_left, Fin.append_left]
  | right p =>
    rw [show Fin.natAdd m p = shiftPlace m le_rfl p from Fin.ext rfl,
      Equiv.Perm.viaEmbedding_apply]
    exact (Fin.append_right ψ φ _).trans (Fin.append_right ψ (φ ∘ toPerm g) p).symm

namespace SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] (V : SurgeryValuation K Q)

/-- A split strand framed `-1` has value one. -/
theorem val_one_strand_neg : V.val (1 : BraidGroup 1) (fun _ => -1) = 1 := by
  set s := natGen 2 0
  have hsw : ∀ x y : ℤ, (![x, y] : Fin 2 → ℤ) ∘ toPerm s = ![y, x] := fun x y => by
    funext p
    rw [Function.comp_apply, toPerm_natGen 1 Nat.zero_lt_one]
    fin_cases p <;> simp
  have h := V.val_slide (n := 0) 1 1 ![-1, 1]
  have hf : slideFraming (1 : BraidGroup 1) (1 : FreeGroup (Fin 0)) ![-1, 1] = ![0, 1] := by
    refine funext fun p => Fin.lastCases ?_ (fun q => ?_) p
    · rw [slideFraming, Fin.lastCases_last]
      rfl
    · simp only [slideFraming, Fin.lastCases_castSucc, map_one, toAdd_one, mul_zero, add_zero]
      rw [Subsingleton.elim q 0, if_pos (.refl _ _)]
      rfl
  rw [hf, map_one, map_one, map_one, one_mul, one_mul,
    show (![-1, 1] : Fin 2 → ℤ) (Fin.last 1) = 1 from rfl] at h
  have h' := V.val_conj (s ^ (2 * (1 : ℤ))) s ![0, 1]
  rw [hsw, show s⁻¹ * s ^ (2 * (1 : ℤ)) * s = s ^ 2 by group] at h'
  have hp := V.val_pair (1 : BraidGroup 0) Fin.elim0 1 1
  rw [map_one, map_one, one_mul, map_one, one_mul, V.val_empty,
    show (Fin.snoc (Fin.snoc Fin.elim0 1) 0 : Fin 2 → ℤ) = ![1, 0] by
      funext p; fin_cases p <;> rfl] at hp
  have hs := V.val_sideBySide (1 : BraidGroup 1) (fun _ => -1) (1 : BraidGroup 1) (fun _ => 1)
  rw [map_one, map_one, one_mul, V.val_one_strand, mul_one,
    show Fin.append (fun _ : Fin 1 => (-1 : ℤ)) (fun _ : Fin 1 => 1) = ![-1, 1] by
      funext p; fin_cases p <;> rfl] at hs
  exact hs.symm.trans (h.symm.trans (h'.symm.trans hp))

/-- A split strand framed `±1` is a blow-up. -/
theorem val_inclusion (β : BraidGroup n) (φ : Fin n → ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    V.val (inclusion n.le_succ β) (Fin.snoc φ ε) = V.val β φ := by
  have h := V.val_sideBySide β φ (1 : BraidGroup 1) (fun _ => ε)
  rw [map_one, mul_one, Fin.append_right_eq_snoc] at h
  rw [h]
  rcases hε with rfl | rfl
  · rw [V.val_one_strand, mul_one]
  · rw [V.val_one_strand_neg, mul_one]

/-- The value of a fixed braid `R` on the first positions times the braid `W` of a block of `T`
positions that starts at position `m`. -/
def blockVal (R : BraidGroup (m + r)) (ψ : Fin m → ℤ) (h : r ≤ T) (W : BraidGroup T)
    (φ : Fin T → ℤ) : Q :=
  V.val (inclusion (Nat.add_le_add_left h m) R * shift m le_rfl W) (Fin.append ψ φ)

variable {V} {R : BraidGroup (m + r)} {ψ : Fin m → ℤ}

variable (V)

/-- A braid of the block that commutes with the fixed part conjugates the block. -/
theorem blockVal_conj (h : r ≤ T) (W g : BraidGroup T) (φ : Fin T → ℤ)
    (hg : Commute (inclusion (Nat.add_le_add_left h m) R) (shift m le_rfl g)) :
    V.blockVal R ψ h (g⁻¹ * W * g) (φ ∘ toPerm g) = V.blockVal R ψ h W φ := by
  rw [blockVal, blockVal, ← append_comp_toPerm_shift, map_mul, map_mul, map_inv,
    ← V.val_conj (inclusion _ R * shift m le_rfl W) (shift m le_rfl g) (Fin.append ψ φ)]
  congr 1
  rw [← mul_assoc, ← mul_assoc, hg.inv_right.eq]
  simp [mul_assoc]

/-- A split strand framed `±1` at the end of the block is a blow-up. -/
theorem blockVal_inclusion (h : r ≤ T) (W : BraidGroup T) (φ : Fin T → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    V.blockVal R ψ (h.trans T.le_succ) (inclusion T.le_succ W) (Fin.snoc φ ε) =
      V.blockVal R ψ h W φ := by
  rw [blockVal, blockVal, Fin.append_snoc, shift_inclusion_comm (b := m + T) T.le_succ _ le_rfl
      (by omega), ← inclusion_inclusion (Nat.add_le_add_left h m) (Nat.le_succ (m + T)) R,
    ← map_mul]
  exact V.val_inclusion _ _ hε

/-- Moving the block by a braid of all its strands but the last. -/
private theorem blockVal_inclusion_conj (h : r ≤ n + 1) (k₀ : BraidGroup (n + 1))
    (W : BraidGroup (n + 2)) (φ : Fin (n + 2) → ℤ) :
    V.blockVal R ψ (h.trans (n + 1).le_succ)
        (inclusion (n + 1).le_succ k₀ * W * (inclusion (n + 1).le_succ k₀)⁻¹) φ =
      V.val (inclusion (m + n + 1).le_succ ((shift m (le_refl (m + (n + 1))) k₀)⁻¹ *
          inclusion (Nat.add_le_add_left h m) R * shift m (le_refl (m + (n + 1))) k₀) *
        shift m (le_refl (m + (n + 2))) W)
        (Fin.append ψ (φ ∘ toPerm (inclusion (n + 1).le_succ k₀))) := by
  have hK : shift m (le_refl (m + (n + 2))) (inclusion (n + 1).le_succ k₀) =
      inclusion (m + n + 1).le_succ (shift m (le_refl (m + (n + 1))) k₀) :=
    shift_inclusion_comm _ _ _ _ _
  rw [blockVal, ← V.val_conj _ (shift m le_rfl (inclusion (n + 1).le_succ k₀)),
    append_comp_toPerm_shift]
  congr 1
  simp only [map_mul, map_inv, inclusion_inclusion, hK]
  group

/-- The numbers after a slide, read before the block is moved back. -/
private theorem update_comp_toPerm_inclusion (k₀ : BraidGroup (n + 1)) (φ : Fin (n + 2) → ℤ)
    (a : ℤ) :
    Function.update φ (toPerm k₀ (Fin.last n)).castSucc a ∘
        toPerm (inclusion (n + 1).le_succ k₀) =
      Function.update (φ ∘ toPerm (inclusion (n + 1).le_succ k₀)) (Fin.last n).castSucc a := by
  rw [Function.update_comp_equiv, ← toPerm_inclusion_castSucc, Equiv.symm_apply_apply]

/-- Appending numbers and changing one of them. -/
private theorem append_update (φ : Fin T → ℤ) (p : Fin T) (a : ℤ) :
    Fin.append ψ (Function.update φ p a) =
      Function.update (Fin.append ψ φ) (Fin.natAdd m p) a := by
  funext q
  induction q using Fin.addCases with
  | left q =>
    rw [Fin.append_left, Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)),
      Fin.append_left]
  | right q => simp [Function.update_apply, Fin.natAdd_inj]

/-- The position `toPerm k₀ (Fin.last n)` slides over the last strand of the block, whose loop
avoids it. -/
theorem blockVal_slide (hR : toPerm R = 1) (h : r ≤ n + 1) (k₀ : BraidGroup (n + 1))
    {Y : BraidGroup (n + 1)} (hY : toPerm Y = 1) (u : FreeGroup (Fin n)) (φ : Fin (n + 2) → ℤ) :
    V.blockVal R ψ (h.trans (n + 1).le_succ)
        (inclusion (n + 1).le_succ k₀ * (inclusion (n + 1).le_succ Y * pairLoop n u *
          natGen (n + 2) n ^ (2 * φ (Fin.last (n + 1)))) * (inclusion (n + 1).le_succ k₀)⁻¹)
        (Function.update φ (toPerm k₀ (Fin.last n)).castSucc
          (φ (toPerm k₀ (Fin.last n)).castSucc + φ (Fin.last (n + 1)))) =
      V.blockVal R ψ (h.trans (n + 1).le_succ)
        (inclusion (n + 1).le_succ k₀ * (inclusion (n + 1).le_succ Y * outerLoop n u) *
          (inclusion (n + 1).le_succ k₀)⁻¹) φ := by
  rw [V.blockVal_inclusion_conj h, V.blockVal_inclusion_conj h, update_comp_toPerm_inclusion]
  set f := φ (Fin.last (n + 1))
  set k := shift m (le_refl (m + (n + 1))) k₀
  set X : BraidGroup (m + n + 1) :=
    k⁻¹ * inclusion (Nat.add_le_add_left h m) R * k * shift m (le_refl (m + (n + 1))) Y with hX
  set φ' := φ ∘ toPerm (inclusion (n + 1).le_succ k₀)
  have hXp : toPerm X = 1 := by
    have hY' : toPerm (shift m (le_refl (m + (n + 1))) Y) = 1 :=
      MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ (MonoidHom.mem_ker.2 hY))
    simp [X, toPerm_inclusion _ R hR, hY']
  have hlast : φ' (Fin.last (n + 1)) = f := congrArg φ (toPerm_inclusion_last _ _)
  have hp : φ' (Fin.last n).castSucc = φ (toPerm k₀ (Fin.last n)).castSucc :=
    congrArg φ (toPerm_inclusion_castSucc _ _ _)
  let Φ : Fin (m + n + 2) → ℤ := Fin.append (m := m) (n := n + 2) ψ φ'
  have hΦ : Φ (Fin.last (m + n + 1)) = f :=
    (Fin.append_right ψ φ' (Fin.last (n + 1))).trans hlast
  have := V.val_slide X (FreeGroup.map (Fin.natAdd m) u) Φ
  rw [hΦ] at this
  have hY₂ : inclusion (m + n + 1).le_succ (shift m (le_refl (m + (n + 1))) Y) =
      shift m (le_refl (m + (n + 2))) (inclusion (n + 1).le_succ Y) :=
    (shift_inclusion_comm _ _ _ _ _).symm
  have hs : shift m (le_refl (m + (n + 2))) (natGen (n + 2) n) = natGen (m + n + 2) (m + n) :=
    shift_natGen _ (by omega)
  convert this using 2
  · simp only [map_mul, map_zpow, hs, shift_pairLoop, hX, ← hY₂, mul_assoc]
  · have hw : ∀ v, loopWinding X v = 1 := fun v => by
      refine DFunLike.congr_fun (g := 1) (FreeGroup.ext_hom _ _ fun q => ?_) v
      rw [loopWinding, FreeGroup.lift_apply_of, hXp, if_neg]
      · rfl
      · rw [Equiv.Perm.sameCycle_one]
        exact (Fin.castSucc_ne_last q).symm
    rw [append_update, ← hp]
    refine funext fun q : Fin (m + n + 2) => ?_
    show Function.update Φ (Fin.natAdd m (Fin.last n).castSucc : Fin (m + n + 2))
      (φ' (Fin.last n).castSucc + f) q = slideFraming X (FreeGroup.map (Fin.natAdd m) u) Φ q
    induction q using Fin.lastCases with
    | last =>
      rw [slideFraming, Fin.lastCases_last, Function.update_of_ne
        (Fin.ne_of_val_ne (by simp))]
    | cast q =>
      rw [slideFraming, Fin.lastCases_castSucc, hw, toAdd_one, mul_zero, add_zero, hXp,
        Function.update_apply]
      simp only [Equiv.Perm.sameCycle_one]
      have hval : (Fin.natAdd m (Fin.last n).castSucc : Fin (m + n + 2)) =
          (Fin.last (m + n)).castSucc := Fin.ext rfl
      rw [hΦ]
      by_cases hq : q = Fin.last (m + n)
      · subst hq
        rw [if_pos hval.symm, if_pos rfl]
        exact congrArg (· + f) (Fin.append_right ψ φ' (Fin.last n).castSucc).symm
      · rw [if_neg (fun e => hq (Fin.castSucc_injective _ (e.trans hval))),
          if_neg (Ne.symm hq), add_zero]
  · simp only [map_mul, shift_outerLoop, hX, ← hY₂, mul_assoc]

/-- The position `toPerm k₀ (Fin.last n)` slides over the last strand of the block, which is a
meridian of it framed `ε = ±1`. -/
theorem blockVal_slide_meridian (hR : toPerm R = 1) (h : r ≤ n + 1) (k₀ : BraidGroup (n + 1))
    {Y : BraidGroup (n + 1)} (hY : toPerm Y = 1) (φ : Fin (n + 2) → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hφ : φ (Fin.last (n + 1)) = ε) :
    V.blockVal R ψ (h.trans (n + 1).le_succ)
        (inclusion (n + 1).le_succ k₀ * (inclusion (n + 1).le_succ Y *
          natGen (n + 2) n ^ (4 * ε)) * (inclusion (n + 1).le_succ k₀)⁻¹)
        (Function.update φ (toPerm k₀ (Fin.last n)).castSucc
          (φ (toPerm k₀ (Fin.last n)).castSucc + 3 * ε)) =
      V.blockVal R ψ (h.trans (n + 1).le_succ)
        (inclusion (n + 1).le_succ k₀ * (inclusion (n + 1).le_succ Y *
          natGen (n + 2) n ^ (2 * ε)) * (inclusion (n + 1).le_succ k₀)⁻¹) φ := by
  rw [V.blockVal_inclusion_conj h, V.blockVal_inclusion_conj h, update_comp_toPerm_inclusion]
  set k := shift m (le_refl (m + (n + 1))) k₀
  set X : BraidGroup (m + n + 1) :=
    k⁻¹ * inclusion (Nat.add_le_add_left h m) R * k * shift m (le_refl (m + (n + 1))) Y with hX
  set φ' := φ ∘ toPerm (inclusion (n + 1).le_succ k₀)
  have hXp : toPerm X = 1 := by
    have hY' : toPerm (shift m (le_refl (m + (n + 1))) Y) = 1 :=
      MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ (MonoidHom.mem_ker.2 hY))
    simp [X, toPerm_inclusion _ R hR, hY']
  have hlast : φ' (Fin.last (n + 1)) = ε :=
    (congrArg φ (toPerm_inclusion_last _ _)).trans hφ
  have hp : φ' (Fin.last n).castSucc = φ (toPerm k₀ (Fin.last n)).castSucc :=
    congrArg φ (toPerm_inclusion_castSucc _ _ _)
  let Φ : Fin (m + n + 2) → ℤ := Fin.append (m := m) (n := n + 2) ψ φ'
  have hΦ : Φ (Fin.last (m + n + 1)) = ε :=
    (Fin.append_right ψ φ' (Fin.last (n + 1))).trans hlast
  have hv : Φ (Fin.last (m + n)).castSucc = φ' (Fin.last n).castSucc :=
    Fin.append_right ψ φ' (Fin.last n).castSucc
  have hY₂ : inclusion (m + n + 1).le_succ (shift m (le_refl (m + (n + 1))) Y) =
      shift m (le_refl (m + (n + 2))) (inclusion (n + 1).le_succ Y) :=
    (shift_inclusion_comm _ _ _ _ _).symm
  have hs : shift m (le_refl (m + (n + 2))) (natGen (n + 2) n) = natGen (m + n + 2) (m + n) :=
    shift_natGen _ (by omega)
  have := V.val_slide_meridian X (by rw [hXp]; rfl)
    (fun q => Φ q.castSucc.castSucc) (Φ (Fin.last (m + n)).castSucc) hε
  have e : (Fin.snoc (Fin.snoc (fun q => Φ q.castSucc.castSucc) (Φ (Fin.last (m + n)).castSucc))
      ε : Fin (m + n + 2) → ℤ) = Φ := by
    funext q
    induction q using Fin.lastCases with
    | last => rw [Fin.snoc_last, hΦ]
    | cast q => induction q using Fin.lastCases <;> simp
  rw [e] at this
  convert this using 2
  · simp only [map_mul, map_zpow, hs, hX, ← hY₂, mul_assoc]
  · rw [append_update, ← hp, ← hv]
    refine funext fun q : Fin (m + n + 2) => ?_
    show Function.update Φ ((Fin.last (m + n)).castSucc) _ q = _
    induction q using Fin.lastCases with
    | last => rw [Fin.snoc_last, Function.update_of_ne (Fin.ne_of_val_ne (by simp)), hΦ]
    | cast q =>
      induction q using Fin.lastCases with
      | last => simp
      | cast q =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc,
          Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
  · simp only [map_mul, map_zpow, hs, hX, ← hY₂, mul_assoc]

end SurgeryValuation

end Canon.BraidGroup

end
