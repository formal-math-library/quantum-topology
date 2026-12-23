import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.DeepPure
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Reduction

/-!
# Unimodular values are units

Deep pure braids cost units, depth by depth, so commutators of pure braids are negligible and
only the linking matrix of a pure braid counts up to units. Give each strand of a unimodular block
a meridian framed zero: deleting the pairs leaves the empty braid, while pushing the meridians off
the block splits the block off. So the value of the block is a unit.

## Main results

* `Canon.BraidGroup.SurgeryValuation.Negligible.associated_of_crossingCount`
* `Canon.BraidGroup.SurgeryValuation.Negligible.isUnit_val_of_pure`
* `Canon.BraidGroup.SurgeryValuation.negligible_one`
* `Canon.BraidGroup.SurgeryValuation.isUnit_val`
-/

noncomputable section

open scoped commutatorElement

namespace Canon.BraidGroup.SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q} {n : ℕ}

/-- A pure braid with the crossings of another differs from it by a commutator of pure braids. -/
private theorem inv_mul_mem_lowerCentralSeries_one {β β' : BraidGroup n} (hβ : toPerm β = 1)
    (hβ' : toPerm β' = 1)
    (h : ∀ x y : Fin n, x ≠ y → crossingCount β id s(x, y) = crossingCount β' id s(x, y)) :
    β⁻¹ * β' ∈ (pureBraidGroup n).lowerCentralSeries 1 := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
  exact inv_mul_mem_commutator (p := ⟨β, MonoidHom.mem_ker.2 hβ⟩)
    (q := ⟨β', MonoidHom.mem_ker.2 hβ'⟩) fun z hz => by
    induction z using Sym2.ind with
    | _ x y => exact h x y (by simpa using hz)

/-- Pure braids with the same crossings have associated values. -/
theorem Negligible.associated_of_crossingCount (hV : V.Negligible 1) {β β' : BraidGroup n}
    (hβ : toPerm β = 1) (hβ' : toPerm β' = 1)
    (h : ∀ x y : Fin n, x ≠ y → crossingCount β id s(x, y) = crossingCount β' id s(x, y))
    (φ : Fin n → ℤ) : Associated (V.val β φ) (V.val β' φ) := by
  simpa using (hV β (inv_mul_mem_lowerCentralSeries_one hβ hβ' h) φ).symm

/-- Every slot is free when commutators of pure braids are negligible. -/
theorem Negligible.isSlotFree (hV : V.Negligible 1) {m r : ℕ} (R : BraidGroup (m + r))
    (ψ : Fin m → ℤ) : V.IsSlotFree R ψ := by
  intro T h i _ W _ z hz φ
  have hmem : strandLoop i z ∈ (pureBraidGroup (T + 1)).lowerCentralSeries 1 := by
    have hcount : ∀ x y : Fin (T + 1), x ≠ y →
        crossingCount (1 : BraidGroup (T + 1)) id s(x, y) =
          crossingCount (strandLoop i z) id s(x, y) := by
      intro x y hxy
      rw [← ofWord_nil, crossingCount_ofWord]
      rcases eq_or_ne x i with rfl | hx
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hxy)
        simp [(crossingCount_strandLoop x z).1, hz, BraidWord.crossingLabelSum]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hx
        rcases eq_or_ne y i with rfl | hy
        · rw [Sym2.eq_swap]
          simp [(crossingCount_strandLoop y z).1, hz, BraidWord.crossingLabelSum]
        · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hy
          simp [(crossingCount_strandLoop i z).2, BraidWord.crossingLabelSum]
    simpa using inv_mul_mem_lowerCentralSeries_one (map_one _) (toPerm_strandLoop i z) hcount
  rw [blockVal, blockVal, map_mul, ← mul_assoc]
  exact hV _ (shift_mem_lowerCentralSeries _ hmem) _

/-- Strands framed zero, each a meridian of one strand of a block, present the empty braid. -/
private theorem associated_val_paired (hV : V.Negligible 1) :
    ∀ (r N : ℕ), N = r + r → ∀ (β : BraidGroup N), toPerm β = 1 → ∀ φ : Fin N → ℤ,
      (∀ x : Fin N, (x : ℕ) < r → φ x = 0) →
      (∀ x y : Fin N, (x : ℕ) < r → x ≠ y →
        crossingCount β id s(x, y) = if (y : ℕ) = r + x then 2 else 0) →
      Associated (V.val β φ) 1
  | 0, N, hN, β, _, φ, _, _ => by
    obtain rfl : N = 0 := hN
    rw [show β = 1 by induction β using induction_on with
        | one => rfl
        | σ_mul j => exact j.elim0
        | inv_σ_mul j => exact j.elim0, Subsingleton.elim φ Fin.elim0, V.val_empty]
  | r + 1, N, hN, β, hβ, φ, hφ, hc => by
    obtain rfl : N = r + r + 2 := by omega
    set p : Fin (r + r + 2) := ⟨r, by omega⟩
    set t := toLast (r + r + 1) p with ht
    have hp : toPerm t p = Fin.last _ := toPerm_toLast _ p
    have ha : ∀ a, toPerm t (p.succAbove a) = a.castSucc := toPerm_toLast_succAbove p
    have hval : ∀ a : Fin (r + r + 1),
        (p.succAbove a : ℕ) = if (a : ℕ) < r then (a : ℕ) else a + 1 := fun a => by
      rw [Fin.succAbove]
      simp only [p, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> rfl
    set β' := t * β * t⁻¹ with hβ'
    have hcc : ∀ x y, crossingCount β' id s(toPerm t x, toPerm t y) =
        crossingCount β id s(x, y) := crossingCount_conj_id t hβ
    have hβ'p : toPerm β' = 1 := by simp [hβ', hβ]
    set χ : Fin (r + r + 2) → ℤ := φ ∘ ⇑(toPerm t)⁻¹ with hχ
    have hχt : χ ∘ toPerm t = φ := by
      funext x
      simp [hχ]
    obtain ⟨X, z, hXz⟩ := exists_eq_inclusion_mul_loop (g := β') (by rw [hβ'p]; rfl)
    have hX : toPerm X = 1 := toPerm_eq_one_of_inclusion_mul_loop (by rw [← hXz]; exact hβ'p)
    obtain ⟨γ, v, hγv⟩ := exists_eq_inclusion_mul_loop (g := X) (by rw [hX]; rfl)
    have hγ : toPerm γ = 1 := toPerm_eq_one_of_inclusion_mul_loop (by rw [← hγv]; exact hX)
    have hz : ∀ a : Fin (r + r + 1),
        (loopExponent z).toAdd a = if (a : ℕ) = r + r then 1 else 0 := fun a => by
      have e := hcc p (p.succAbove a)
      rw [hp, ha, hXz, crossingCount_inclusion_mul_loop_last hX,
        hc p _ (by simp [p]) (Fin.succAbove_ne p a).symm, hval] at e
      simp only [p] at e
      split_ifs at e ⊢ <;> omega
    set Z := inclusion (r + r + 1).le_succ X *
      FreeGroup.lift (lastLoop (r + r + 1)) (FreeGroup.of (Fin.last (r + r))) with hZ
    have hass : Associated (V.val β' χ) (V.val Z χ) := by
      refine hV.associated_of_crossingCount hβ'p
        (by simp [hZ, toPerm_inclusion _ X hX, toPerm_lastLoop]) (fun x y hxy => ?_) χ
      rw [hXz, hZ, crossingCount_mul_of_pure (toPerm_inclusion _ X hX),
        crossingCount_mul_of_pure (toPerm_inclusion _ X hX)]
      congr 1
      induction x using Fin.lastCases with
      | last =>
        induction y using Fin.lastCases with
        | last => exact absurd rfl hxy
        | cast b =>
          rw [(crossingCount_lift_lastLoop _).1, (crossingCount_lift_lastLoop _).1, hz,
            loopExponent_of]
          simp [Pi.single_apply, Fin.ext_iff]
      | cast a =>
        induction y using Fin.lastCases with
        | last =>
          rw [Sym2.eq_swap, (crossingCount_lift_lastLoop _).1, (crossingCount_lift_lastLoop _).1,
            hz, loopExponent_of]
          simp [Pi.single_apply, Fin.ext_iff]
        | cast b => rw [(crossingCount_lift_lastLoop _).2, (crossingCount_lift_lastLoop _).2]
    set χ₁ : Fin (r + r) → ℤ := fun x => χ x.castSucc.castSucc
    have hsplit : χ = Fin.snoc (Fin.snoc χ₁ (χ (Fin.last (r + r)).castSucc)) 0 := by
      funext x
      induction x using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, ← hp, show χ (toPerm t p) = φ p from congrFun hχt p]
        exact hφ p (Nat.lt_succ_self r)
      | cast x => induction x using Fin.lastCases <;> simp [χ₁]
    have hpair : V.val Z χ = V.val γ χ₁ := by
      rw [hZ, FreeGroup.lift_apply_of, lastLoop_of_succ_eq (by simp), Fin.val_last, hγv, hsplit,
        V.val_pair γ χ₁ v]
    have hold : V.val β' χ = V.val β φ := by rw [hβ', V.val_conj_comp, hχt]
    rw [← hold]
    refine hass.trans (hpair ▸ associated_val_paired hV r _ rfl γ hγ χ₁ (fun x hx => ?_)
      fun x y hx hxy => ?_)
    · show χ x.castSucc.castSucc = 0
      rw [← ha x.castSucc, show χ (toPerm t (p.succAbove x.castSucc)) = φ _ from congrFun hχt _]
      refine hφ _ ?_
      rw [hval, Fin.val_castSucc, if_pos hx]
      omega
    · have e := hcc (p.succAbove x.castSucc) (p.succAbove y.castSucc)
      rw [ha, ha, hXz, crossingCount_inclusion_mul_loop hX, hγv,
        crossingCount_inclusion_mul_loop hγ] at e
      rw [e, hc _ _ (by rw [hval, Fin.val_castSucc, if_pos hx]; omega)
        (fun h => hxy (Fin.castSucc_injective _ (Fin.succAbove_right_injective h))),
        hval, hval, Fin.val_castSucc, Fin.val_castSucc, if_pos hx]
      split_ifs <;> omega

/-- A meridian for each strand of a block, on the free slots. -/
private theorem exists_meridians (l : ℕ) :
    ∀ d ≤ l + 1, ∃ q ∈ markedLoops (l + 1) (l + 1 + l),
      (∀ x y : Fin (l + 1 + l + 1), x ≠ y → crossingCount q id s(x, y) =
        if ((x : ℕ) < d ∧ (y : ℕ) = l + 1 + x) ∨ ((y : ℕ) < d ∧ (x : ℕ) = l + 1 + y) then 2
        else 0) ∧ ∀ x : Fin (l + 1 + l + 1), d ≤ (x : ℕ) → crossingCount q id s(x, x) = 0
  | 0, _ => ⟨1, one_mem _, fun x y _ => by
    rw [← ofWord_nil, crossingCount_ofWord]
    simp [BraidWord.crossingLabelSum], fun x _ => by
    rw [← ofWord_nil, crossingCount_ofWord]
    rfl⟩
  | d + 1, hd => by
    obtain ⟨q, hq, hc, hdiag⟩ := exists_meridians l d (Nat.le_of_succ_le hd)
    set i : Fin (l + 1 + l + 1) := ⟨d, by omega⟩
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq
      (show (⟨l + 1 + d, by omega⟩ : Fin (l + 1 + l + 1)) ≠ i from
        fun e => by simp [i, Fin.ext_iff] at e)
    refine ⟨q * strandLoop i (FreeGroup.of a), mul_mem hq (Subgroup.subset_closure
      ⟨i, show (i : ℕ) < l + 1 by simp [i]; omega, _, rfl⟩), fun x y hxy => ?_, fun x hx => ?_⟩
    swap
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq
        (show x ≠ i from fun e => by simp [i, e] at hx)
      rw [crossingCount_mul_of_pure (toPerm_eq_one_of_mem_markedLoops hq),
        hdiag _ (Nat.le_of_succ_le hx), (crossingCount_strandLoop i _).2, add_zero]
    rw [crossingCount_mul_of_pure (toPerm_eq_one_of_mem_markedLoops hq), hc x y hxy]
    have hav : (i.succAbove a : ℕ) = l + 1 + d := by rw [ha]
    have hi : (i : ℕ) = d := rfl
    have hne : ∀ b : Fin (l + 1 + l), (i.succAbove b : ℕ) ≠ d := fun b e =>
      Fin.succAbove_ne i b (Fin.ext e)
    have heq : ∀ b : Fin (l + 1 + l), b = a ↔ (i.succAbove b : ℕ) = l + 1 + d := fun b => by
      rw [← hav, ← Fin.ext_iff, Fin.succAbove_right_inj]
    have hloop := crossingCount_strandLoop i (FreeGroup.of a)
    rcases eq_or_ne x i with rfl | hx
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hxy)
      rw [hloop.1, loopExponent_of, Pi.single_apply]
      simp only [heq]
      have := hne b
      split_ifs <;> omega
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hx
      rcases eq_or_ne y i with rfl | hy
      · rw [Sym2.eq_swap, hloop.1, loopExponent_of, Pi.single_apply]
        simp only [heq]
        have := hne b
        split_ifs <;> omega
      · obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hy
        rw [hloop.2]
        have := hne b
        have := hne b'
        split_ifs <;> omega

/-- When commutators of pure braids are negligible, a pure braid with a unimodular linking matrix
has a unit value. -/
theorem Negligible.isUnit_val_of_pure (hV : V.Negligible 1) {w : BraidGroup n}
    (hw : w ∈ pureBraidGroup n) (φ : Fin n → ℤ) (h0 : V.val w φ ≠ 0) : IsUnit (V.val w φ) := by
  classical
  rcases n with _ | l
  · rw [← associated_one_iff_isUnit]
    exact associated_val_paired hV 0 0 rfl w (MonoidHom.mem_ker.1 hw) φ (fun x => x.elim0)
      fun x => x.elim0
  obtain ⟨N, hN, -⟩ := ofMul_of_eq_sum ⟨w, hw⟩
  set A : Matrix (Fin (l + 1)) (Fin (l + 1)) ℤ :=
    Matrix.of fun p q => if p = q then φ p else N s(p, q) with hA
  have hd : ∀ p, A p p = φ p := fun p => by simp [hA]
  have ho : ∀ p q, p ≠ q → 2 * A p q = crossingCount w id s(p, q) := fun p q hpq => by
    rw [hA, Matrix.of_apply, if_neg hpq]
    exact (hN _).symm
  have hdet := (V.val_ne_zero_iff hw hd ho).1 h0
  obtain ⟨q, hq, hc, hdiag⟩ := exists_meridians l (l + 1) le_rfl
  have hT : l + 1 + (l + 1) = l + 1 + l + 1 := rfl
  set χ : Fin (l + 1 + l + 1) → ℤ := Fin.append (m := l + 1) (n := l + 1) 0 φ with hχ
  have hχ' : ∀ j, χ (shiftPlace (l + 1) hT.le j) = φ j := fun j => by
    rw [show shiftPlace (l + 1) hT.le j = Fin.natAdd (l + 1) j from Fin.ext (by simp; omega)]
    exact Fin.append_right (m := l + 1) (n := l + 1) _ _ j
  have hw1 : toPerm w = 1 := MonoidHom.mem_ker.1 hw
  have hq1 := toPerm_eq_one_of_mem_markedLoops hq
  obtain ⟨x, -, χ', hχ'', hass⟩ :=
    (hV.isSlotFree (1 : BraidGroup (0 + (l + 1))) (Fin.elim0 : Fin 0 → ℤ)).exists_split
      (map_one _) hT hq hw1
      (fun p p' hp hp' => by
        rcases eq_or_ne p p' with rfl | hne
        · exact hdiag p hp
        · rw [hc p p' hne, if_neg (by omega)])
      χ (fun j => (hd j).trans (hχ' j).symm) ho hdet
  have hblock : ∀ (W : BraidGroup (l + 1 + l + 1)) (ψ : Fin (l + 1 + l + 1) → ℤ)
      (h : l + 1 ≤ l + 1 + l + 1),
      V.blockVal (1 : BraidGroup (0 + (l + 1))) (Fin.elim0 : Fin 0 → ℤ) h W ψ = V.val W ψ := by
    intro W ψ h
    have e := V.val_sideBySide (1 : BraidGroup 0) Fin.elim0 W ψ
    rw [V.val_empty, one_mul, map_one, one_mul] at e
    rw [blockVal, map_one, one_mul, e]
  rw [hblock, hblock] at hass
  have hone : Associated (V.val (q * shift (l + 1) hT.le w) χ) 1 := by
    refine associated_val_paired hV (l + 1) _ hT.symm _
      (by rw [map_mul, hq1, one_mul]; exact MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ hw))
      χ (fun x hx => ?_) fun x y hx hxy => ?_
    · rw [hχ, show x = Fin.castAdd (l + 1) ⟨x, hx⟩ from Fin.ext rfl]
      exact Fin.append_left (0 : Fin (l + 1) → ℤ) φ _
    · rw [crossingCount_mul_of_pure hq1, hc x y hxy, crossingCount_shift, Function.id_comp,
        crossingCount_eq_zero_of_forall_ne w _ (Sym2.mem_mk_left x y)
          (fun j hj => by have := congrArg Fin.val hj; simp at this; omega), add_zero]
      split_ifs <;> omega
  have hval : V.val (inclusion (show l + 1 ≤ l + 1 + l + 1 by omega) x * shift (l + 1) hT.le w) χ' =
      V.val x (fun p => χ' (Fin.castAdd (l + 1) p)) * V.val w φ := by
    rw [← V.val_sideBySide x (fun p => χ' (Fin.castAdd (l + 1) p)) w φ]
    congr 1
    refine funext (Fin.addCases (m := l + 1) (n := l + 1)
      (fun p => (Fin.append_left (fun p => χ' (Fin.castAdd (l + 1) p)) φ p).symm) fun p => ?_)
    rw [Fin.append_right,
      ← show shiftPlace (l + 1) hT.le p = Fin.natAdd (l + 1) p from Fin.ext (by simp; omega),
      hχ'' _ (by simp), hχ']
  rw [hval] at hass
  exact isUnit_of_mul_isUnit_right (associated_one_iff_isUnit.1 (hass.symm.trans hone))

variable (V)

/-- Commutators of pure braids change values by units only. -/
theorem negligible_one : V.Negligible 1 := by
  suffices h : ∀ d k, 1 ≤ k → K ≤ k + d → V.Negligible k from
    fun {n} => h K 1 le_rfl (by omega)
  intro d
  induction d with
  | zero =>
    intro k _ hk n β x hx φ
    exact V.negligible_depth β (Subgroup.lowerCentralSeries_antitone _ hk hx) φ
  | succ d ih =>
    intro k hk hd
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine PureNegligible.negligible fun {n β} hβ {x} hx φ => ?_
    exact Negligible.associated_val_mul (ih (j + 2) (by omega) (by omega)) hk
      (MonoidHom.mem_ker.1 hβ) hx φ

/-- A value that is not zero is a unit. -/
theorem isUnit_val {m : ℕ} (β : BraidGroup m) (φ : Fin m → ℤ) (h : V.val β φ ≠ 0) :
    IsUnit (V.val β φ) := by
  obtain ⟨N, γ, ψ, hγ, e⟩ := V.exists_pure_val_eq β φ
  rw [← e] at h ⊢
  exact Negligible.isUnit_val_of_pure (fun {n} => V.negligible_one) hγ ψ h

end Canon.BraidGroup.SurgeryValuation

end
