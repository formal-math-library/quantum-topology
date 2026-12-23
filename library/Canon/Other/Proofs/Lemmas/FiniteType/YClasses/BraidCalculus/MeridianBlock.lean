import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Localisation
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.MarkedLoop

/-!
# Blocks of meridian pairs

A braid on `j` strands followed by `j` slots, each the meridian of one of them, is built by adding
one pair at a time. Every slot then crosses everything freely at constant exponent sums, also
beside a deep braid off the slots, and the pairs alone have value one.

## Main definitions

* `Canon.BraidGroup.SurgeryValuation.IsMeridianBlock`: these two properties.

## Main results

* `Canon.BraidGroup.SurgeryValuation.IsMeridianBlock.cons`: one more pair.
* `Canon.BraidGroup.SurgeryValuation.IsMeridianBlock.isSlotFree`: free slots.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n j N M : ℕ}

namespace SurgeryValuation

variable {K k : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q}

/-- The value in an equal number of strands. -/
theorem val_inclusion_of_eq (e : N = M) (β : BraidGroup N) (φ : Fin N → ℤ) :
    V.val (inclusion e.le β) (φ ∘ Fin.cast e.symm) = V.val β φ := by
  subst e
  rw [inclusion_le_refl]
  rfl

/-- A braid on `j` strands and `j` slots whose slots cross freely at constant exponent sums beside
deep braids off the slots and whose value is one beside any pure braid of the slots. -/
structure IsMeridianBlock (V : SurgeryValuation K Q) (k : ℕ) (R : BraidGroup (j + j)) : Prop where
  /-- The block is pure. -/
  pure : toPerm R = 1
  /-- Beside a pure braid of the slots the value is one. -/
  val_eq_one : ∀ x : BraidGroup j, toPerm x = 1 → ∀ φ : Fin j → ℤ,
    V.blockVal R 0 le_rfl x φ = 1
  /-- The slots cross freely at constant exponent sums. -/
  free : ∀ ⦃n : ℕ⦄ (h : j ≤ n + 1) (i : Fin (n + 1)), (i : ℕ) < j →
    ∀ W : BraidGroup (n + 1), toPerm W = 1 → ∀ z : FreeGroup (Fin n), loopExponent z = 1 →
    ∀ ⦃S : Finset (Fin (j + (n + 1)))⦄ ⦃c : BraidGroup (j + (n + 1))⦄, c ∈ supported k S →
    (∀ p ∈ S, (p : ℕ) < j ∨ j + j ≤ (p : ℕ)) → ∀ φ : Fin (n + 1) → ℤ,
      Associated
        (V.val (inclusion (Nat.add_le_add_left h j) R * shift j le_rfl (W * strandLoop i z) * c)
          (Fin.append 0 φ))
        (V.val (inclusion (Nat.add_le_add_left h j) R * shift j le_rfl W * c) (Fin.append 0 φ))

variable (V k) in
/-- No pairs. -/
theorem isMeridianBlock_zero : V.IsMeridianBlock k (1 : BraidGroup (0 + 0)) where
  pure := map_one _
  val_eq_one x _ φ := by
    have hx : x = 1 := by
      induction x using induction_on with
      | one => rfl
      | σ_mul i => exact i.elim0
      | inv_σ_mul i => exact i.elim0
    rw [blockVal, hx, map_one, map_one, one_mul]
    convert V.val_empty using 2
    funext p
    exact p.elim0
  free _ _ i hi := absurd hi (Nat.not_lt_zero _)

/-- The block with one more pair, the last of the strands and of the slots, seen from the passage
of these two to the end. -/
theorem conj_cons {R : BraidGroup (j + j)} (hj : j ≤ n) (X : BraidGroup (n + 1)) :
    pairToLast (j + n) j (j + j) *
        (inclusion (show j + j + 2 ≤ j + n + 2 by omega) (meridianPair j (j + j) R) *
          shift (j + 1) (show j + 1 + (n + 1) ≤ j + n + 2 by omega) X) *
        (pairToLast (j + n) j (j + j))⁻¹ =
      inclusion (show j + j ≤ j + n + 2 by omega) R * natGen (j + n + 2) (j + n) ^ 2 *
        inclusion (j + n + 1).le_succ
          (shift j le_rfl (toLast n j * X * (toLast n j)⁻¹)) := by
  set G := pairToLast (j + n) j (j + j) with hG
  have h1 : G * shift (j + 1) (show j + 1 + (n + 1) ≤ j + n + 2 by omega) X * G⁻¹ =
      inclusion (j + n + 1).le_succ (shift j le_rfl (toLast n j * X * (toLast n j)⁻¹)) := by
    rw [hG, pairToLast, ← shift_toLast (m := j) hj, map_mul, map_mul, map_inv, map_mul, map_mul,
      map_inv, ← conj_toLast_shift (le_refl j) (show j + (n + 1) ≤ j + n + 1 by omega) X]
    group
  have hm : inclusion (show j + j + 2 ≤ j + n + 2 by omega) (meridianPair j (j + j) R) =
      meridianPair j (j + j) (inclusion (show j + j ≤ j + n by omega) R) :=
    inclusion_meridianPair (by omega) (le_refl _) (show j + j ≤ j + n by omega) R
  rw [hm, ← h1]
  calc G * (meridianPair j (j + j) (inclusion _ R) * shift (j + 1) _ X) * G⁻¹
      = G * meridianPair j (j + j) (inclusion (show j + j ≤ j + n by omega) R) * G⁻¹ *
          (G * shift (j + 1) (show j + 1 + (n + 1) ≤ j + n + 2 by omega) X * G⁻¹) := by group
    _ = _ := by rw [hG, pairToLast_mul_meridianPair, inclusion_inclusion]

/-- Beside a deep braid on the strands the slots are free. -/
theorem IsMeridianBlock.isSlotFree {R : BraidGroup (j + j)} (hR : V.IsMeridianBlock k R)
    {z : BraidGroup j} (hz : z ∈ (pureBraidGroup j).lowerCentralSeries k) :
    V.IsSlotFree (R * inclusion (Nat.le_add_right j j) z) (0 : Fin j → ℤ) := by
  intro n h i hi W hW u hu φ
  have key : ∀ X : BraidGroup (n + 1),
      V.blockVal (R * inclusion (Nat.le_add_right j j) z) 0 h X φ =
        V.val (inclusion (Nat.add_le_add_left h j) R * shift j le_rfl X *
          inclusion (Nat.le_add_right j (n + 1)) z) (Fin.append 0 φ) := fun X => by
    rw [blockVal, map_mul, inclusion_inclusion]
    congr 1
    rw [mul_assoc, mul_assoc, (commute_inclusion_shift (le_refl j) _ le_rfl z X).eq]
  rw [key, key]
  exact hR.free h i hi W hW u hu
    (inclusion_mem_supported (Nat.le_add_right j (n + 1)) (mem_supported_univ hz))
    (fun p hp => Or.inl (by
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hp
      simp)) φ

/-- One more pair, the last of the strands and of the slots. -/
theorem IsMeridianBlock.cons (hV : V.Negligible (k + 1)) {R : BraidGroup (j + j)}
    (hR : V.IsMeridianBlock k R) :
    V.IsMeridianBlock k (inclusion (show j + j + 2 ≤ j + 1 + (j + 1) by omega)
      (meridianPair j (j + j) R)) where
  pure := toPerm_inclusion _ _ (toPerm_meridianPair hR.pure)
  val_eq_one x hx φ := by
    have e : j + 1 + (j + 1) = j + j + 2 := by omega
    rw [blockVal, inclusion_le_refl, ← val_inclusion_of_eq e, map_mul, inclusion_inclusion,
      inclusion_shift_eq]
    set G := pairToLast (j + j) j (j + j) with hG
    set t := toLast j j
    obtain ⟨Y, a, hYa⟩ := exists_eq_inclusion_mul_loop (g := t * x * t⁻¹) (by simp [hx])
    have hY : toPerm Y = 1 := toPerm_eq_one_of_inclusion_mul_loop (by rw [← hYa]; simp [hx])
    set φ' := (Fin.append 0 φ ∘ Fin.cast e.symm) ∘ toPerm G⁻¹ with hφ'
    rw [show Fin.append 0 φ ∘ Fin.cast e.symm = φ' ∘ toPerm G by
        rw [hφ', Function.comp_assoc _ (toPerm G⁻¹) (toPerm G), ← Equiv.Perm.coe_mul, ← map_mul,
          inv_mul_cancel, map_one, Equiv.Perm.coe_one, Function.comp_id],
      ← V.val_conj_comp _ G φ']
    rw [show (inclusion (_ : j + j + 2 ≤ j + j + 2) (meridianPair j (j + j) R)) =
      inclusion (show j + j + 2 ≤ j + j + 2 from le_rfl) (meridianPair j (j + j) R) from rfl,
      conj_cons (le_refl j) x, hYa, map_mul, map_mul, shift_inclusion_comm (b := j + j) _ _ le_rfl
        (j + j).le_succ, ← lift_lastLoop_map_natAdd rfl]
    set X := shift j (le_refl (j + j)) Y
    set L := FreeGroup.lift (lastLoop (j + j))
      (FreeGroup.map (fun a => Fin.cast rfl (Fin.natAdd j a)) a)
    have hc : Commute (inclusion (show j + j ≤ j + j + 2 by omega) X)
        (natGen (j + j + 2) (j + j) ^ 2) := (inclusion_commute_natGen _ le_rfl X).pow_right 2
    rw [inclusion_inclusion, ← mul_assoc, mul_assoc _ (natGen _ _ ^ 2) (inclusion _ X), ← hc.eq,
      ← mul_assoc, ← map_mul, V.val_clasp_comm]
    have hG₁ := toPerm_pairToLast (n := j + j) ⟨j, by omega⟩ ⟨j + j, by omega⟩
    have hlast : φ' (Fin.last (j + j + 1)) = 0 := by
      rw [hφ', Function.comp_apply, map_inv, Equiv.Perm.inv_eq_iff_eq.2 hG₁.1.symm,
        Function.comp_apply]
      exact Fin.append_left (0 : Fin (j + 1) → ℤ) φ ⟨j, j.lt_succ_self⟩
    rw [show φ' = Fin.snoc (Fin.snoc (Fin.init (Fin.init φ')) (Fin.init φ' (Fin.last _))) 0 by
      rw [Fin.snoc_init_self, ← hlast, Fin.snoc_init_self]]
    rw [V.val_pair]
    have hψ : Fin.init (Fin.init φ') =
        Fin.append (0 : Fin j → ℤ) (Fin.init (Fin.init φ') ∘ Fin.natAdd j) := by
      funext p
      induction p using Fin.addCases with
      | right p => rw [Fin.append_right]; rfl
      | left p =>
        rw [Fin.append_left, Fin.init, Fin.init, hφ', Function.comp_apply,
          show (Fin.castAdd j p).castSucc.castSucc = (p.castLE (show j ≤ j + j + 2 by omega)) from
            rfl, map_inv, Equiv.Perm.inv_eq_iff_eq.2 (?_ : _ = toPerm G (p.castLE (by omega))),
          Function.comp_apply]
        · exact Fin.append_left (0 : Fin (j + 1) → ℤ) φ ⟨p, by omega⟩
        · refine ((congrArg (toPerm G) (Fin.ext ?_)).trans (hG₁.2.2 (Fin.castAdd j p))).symm
          rw [val_succAbove_succAbove]
          simp [show (p : ℕ) < j + j by omega]
    rw [hψ]
    have := hR.val_eq_one Y hY (Fin.init (Fin.init φ') ∘ Fin.natAdd j)
    rw [blockVal, inclusion_le_refl] at this
    exact this
  free n h i hi W hW z hz S c hc hS φ := by
    have e : j + 1 + (n + 1) = j + n + 2 := by omega
    have hjn : j ≤ n := by omega
    set G := pairToLast (j + n) j (j + j) with hG
    set c' := G * inclusion e.le c * G⁻¹ with hc'
    set S' := (S.map (Fin.castLEEmb e.le)).map (toPerm G).toEmbedding
    have hc'S : c' ∈ supported k S' :=
      conj_mem_supported G (inclusion_mem_supported e.le hc)
    set φ' := (Fin.append 0 φ ∘ Fin.cast e.symm) ∘ toPerm G⁻¹ with hφ'
    have key : ∀ X : BraidGroup (n + 1),
        V.val (inclusion (Nat.add_le_add_left h (j + 1))
            (inclusion (show j + j + 2 ≤ j + 1 + (j + 1) by omega) (meridianPair j (j + j) R)) *
          shift (j + 1) le_rfl X * c) (Fin.append 0 φ) =
        V.val (inclusion (show j + j ≤ j + n + 2 by omega) R *
          natGen (j + n + 2) (j + n) ^ 2 * inclusion (j + n + 1).le_succ
            (shift j le_rfl (toLast n j * X * (toLast n j)⁻¹)) * c') φ' := fun X => by
      rw [← val_inclusion_of_eq e, map_mul, map_mul, inclusion_inclusion, inclusion_inclusion,
        inclusion_shift_eq, show Fin.append 0 φ ∘ Fin.cast e.symm = φ' ∘ toPerm G by
          rw [hφ', Function.comp_assoc _ (toPerm G⁻¹) (toPerm G), ← Equiv.Perm.coe_mul, ← map_mul,
            inv_mul_cancel, map_one, Equiv.Perm.coe_one, Function.comp_id],
        ← V.val_conj_comp _ G φ', ← conj_cons hjn X, hc', hG]
      congr 1
      group
    rw [key, key]
    obtain ⟨hG₁, hG₂, hG₃⟩ :=
      toPerm_pairToLast (n := j + n) ⟨j, by omega⟩ ⟨j + j, by omega⟩
    rw [← hG] at hG₁ hG₂ hG₃
    have hlast : φ' (Fin.last (j + n + 1)) = 0 := by
      rw [hφ', Function.comp_apply, map_inv, Equiv.Perm.inv_eq_iff_eq.2 hG₁.symm,
        Function.comp_apply]
      exact Fin.append_left (0 : Fin (j + 1) → ℤ) φ ⟨j, j.lt_succ_self⟩
    have hS' : ∀ x ∈ S', (x : ℕ) ≠ j + n ∧ ((x : ℕ) < j ∨ j + j ≤ (x : ℕ)) := by
      intro x hx
      simp only [S', Finset.mem_map, Equiv.coe_toEmbedding, Fin.castLEEmb_apply] at hx
      obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
      have hp' := hS p hp
      refine ⟨fun hx => ?_, ?_⟩
      · have := congrArg Fin.val ((toPerm G).injective
          ((Fin.ext hx : _ = (Fin.last (j + n)).castSucc).trans hG₂.symm))
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_castLE] at this
        split_ifs at this <;> simp only [Fin.val_castSucc, Fin.val_succ] at this <;> omega
      · by_contra hx
        push Not at hx
        have := (toPerm G).injective ((hG₃ ⟨_, show (toPerm G (Fin.castLE e.le p) : ℕ) < j + n by
          omega⟩).trans (Fin.ext rfl : _ = toPerm G (Fin.castLE e.le p)))
        rw [Fin.ext_iff, val_succAbove_succAbove] at this
        simp only [Fin.val_castLE] at this
        split_ifs at this <;> omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hij | hij
    · -- the new slot
      obtain ⟨Y, a, hYa⟩ := exists_eq_inclusion_mul_loop (g := toLast n j * W * (toLast n j)⁻¹)
        (by simp [hW])
      have hY : toPerm Y = 1 :=
        toPerm_eq_one_of_inclusion_mul_loop (by rw [← hYa]; simp [hW])
      rw [show toLast n j * (W * strandLoop i z) * (toLast n j)⁻¹ =
          inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) (a * z) by
        rw [strandLoop_apply, hij, map_mul, ← mul_assoc (inclusion _ Y), ← hYa]; group, hYa]
      have hT : ∀ u : FreeGroup (Fin n),
          inclusion (show j + j ≤ j + n + 2 by omega) R * natGen (j + n + 2) (j + n) ^ 2 *
            inclusion (j + n + 1).le_succ
              (shift j le_rfl (inclusion n.le_succ Y * FreeGroup.lift (lastLoop n) u)) =
          inclusion ((j + n).le_add_right 2) (inclusion (show j + j ≤ j + n by omega) R *
              shift j le_rfl Y) * natGen (j + n + 2) (j + n) ^ 2 *
            inclusion (j + n + 1).le_succ
              (FreeGroup.lift (lastLoop (j + n)) (FreeGroup.map (Fin.natAdd j) u)) := fun u => by
        rw [map_mul, map_mul, map_mul, shift_inclusion_comm (b := j + n) _ _ le_rfl
            (j + n).le_succ, inclusion_inclusion, inclusion_inclusion,
          show FreeGroup.map (Fin.natAdd j) u =
            FreeGroup.map (fun a => Fin.cast rfl (Fin.natAdd j a)) u from rfl,
          lift_lastLoop_map_natAdd rfl]
        have hc : Commute (inclusion (show j + n ≤ j + n + 2 by omega) (shift j le_rfl Y))
            (natGen (j + n + 2) (j + n) ^ 2) := (inclusion_commute_natGen _ le_rfl _).pow_right 2
        rw [← mul_assoc, mul_assoc _ (natGen _ _ ^ 2), ← hc.eq, ← mul_assoc]
      have hW' : toPerm (inclusion (show j + j ≤ j + n by omega) R * shift j le_rfl Y) = 1 := by
        rw [map_mul, toPerm_inclusion _ R hR.pure, one_mul]
        exact MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ (MonoidHom.mem_ker.2 hY))
      rw [hT, hT]
      have hcd := supported_le k _ hc'S
      refine ((hV.clasp_comm _ hcd _).trans ?_).trans (hV.clasp_comm _ hcd _).symm
      exact Negligible.val_markedLoop_congr hV hW'
        (map_eq_map_of_loopExponent_eq (loopExponent.comp (FreeGroup.map (Fin.natAdd j)))
          (by rw [map_mul, hz, mul_one]))
        (fun x hx => (hS' x hx).1) hc'S φ' hlast
    · -- an older slot
      obtain ⟨z', hz', he'⟩ := exists_conj_strandLoop (toLast n j) (i := i) (j := i)
        (toPerm_toLast_of_lt hij) z
      have hsplit : ∀ X : BraidGroup (n + 1),
          inclusion (show j + j ≤ j + n + 2 by omega) R * natGen (j + n + 2) (j + n) ^ 2 *
            inclusion (j + n + 1).le_succ (shift j le_rfl X) =
          inclusion (Nat.add_le_add_left (show j ≤ n + 2 by omega) j) R *
            shift j le_rfl (natGen (n + 2) n ^ 2 * inclusion (n + 1).le_succ X) := fun X => by
        rw [map_mul, map_pow, shift_natGen _ (by omega),
          shift_inclusion_comm (b := j + (n + 1)) _ _ le_rfl (j + (n + 1)).le_succ, mul_assoc]
        rfl
      have hexp : loopExponent (FreeGroup.map Fin.castSucc z') = 1 := by
        have := map_eq_map_of_loopExponent_eq (loopExponent.comp (FreeGroup.map Fin.castSucc))
          (show loopExponent z' = loopExponent 1 by rw [he' hz, map_one])
        simpa using this
      rw [show toLast n j * (W * strandLoop i z) * (toLast n j)⁻¹ =
          toLast n j * W * (toLast n j)⁻¹ * strandLoop i z' by rw [← hz']; group, hsplit, hsplit,
        map_mul (inclusion (n + 1).le_succ), ← strandLoop_castSucc,
        ← mul_assoc (natGen (n + 2) n ^ 2)]
      have hφ2 : φ' =
          Fin.append (0 : Fin j → ℤ) (fun p : Fin (n + 2) => φ' (Fin.natAdd j p)) := by
        funext p
        induction p using Fin.addCases (m := j) (n := n + 2) with
        | right p => rw [Fin.append_right]
        | left p =>
          rw [Fin.append_left, hφ', Function.comp_apply,
            show Fin.castAdd (n + 2) p = (p.castLE (show j ≤ j + n by omega)).castSucc.castSucc
              from rfl,
            map_inv, Equiv.Perm.inv_eq_iff_eq.2 (hG₃ (p.castLE (by omega))).symm,
            Function.comp_apply]
          refine Eq.trans (congrArg _ (Fin.ext ?_ : _ = Fin.castAdd (n + 1) ⟨p, by omega⟩))
            (Fin.append_left (0 : Fin (j + 1) → ℤ) φ ⟨p, by omega⟩)
          rw [Fin.val_cast, val_succAbove_succAbove]
          simp [show (p : ℕ) < j + j by omega]
      rw [hφ2]
      exact hR.free (show j ≤ n + 2 by omega) i.castSucc hij _
        (by rw [map_mul, toPerm_natGen_sq, one_mul, toPerm_inclusion _ _ (by simp [hW])])
        _ hexp hc'S (fun x hx => (hS' x hx).2) _

end SurgeryValuation

end Canon.BraidGroup

end
