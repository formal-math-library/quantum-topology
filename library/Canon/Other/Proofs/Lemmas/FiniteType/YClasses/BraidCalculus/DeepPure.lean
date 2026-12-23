import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Compose
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.MeridianBlock

/-!
# A deep braid costs a unit

If pure braids one step deeper change values by units only, then so do deep pure braids beside a
pure braid: position by position they leave for meridians, the meridians are pushed off, and what
is left has an inverse.

## Main results

* `Canon.BraidGroup.SurgeryValuation.Negligible.exists_associated_mul`
* `Canon.BraidGroup.SurgeryValuation.Negligible.associated_val_mul`
-/

noncomputable section

namespace Canon.BraidGroup

variable {n r t : ℕ}

/-- The loops of the first slots do not cross the others among themselves. -/
theorem crossingCount_markedLoops {q : BraidGroup (n + 1)} (hq : q ∈ markedLoops r n)
    {p p' : Fin (n + 1)} (hp : r ≤ (p : ℕ)) (hp' : r ≤ (p' : ℕ)) :
    crossingCount q id s(p, p') = 0 := by
  induction hq using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, z, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (show p ≠ i from fun e => by subst e; omega)
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (show p' ≠ i from fun e => by subst e; omega)
    exact (crossingCount_strandLoop i z).2 a b
  | one => rw [← ofWord_nil, crossingCount_ofWord]; rfl
  | mul a b ha hb iha ihb =>
    rw [crossingCount_mul_of_pure (toPerm_eq_one_of_mem_markedLoops ha), iha, ihb, add_zero]
  | inv a ha iha =>
    have hap := toPerm_eq_one_of_mem_markedLoops ha
    have h := crossingCount_mul_of_pure hap a⁻¹ id s(p, p')
    rw [mul_inv_cancel, iha, zero_add, ← ofWord_nil, crossingCount_ofWord] at h
    exact h.symm

/-- A slot inserted after the first slots keeps their loops among those of the first slots. -/
theorem conj_toLast_mem_markedLoops {q : BraidGroup (n + 1)}
    (hq : q ∈ markedLoops t n) :
    (toLast (n + 1) t)⁻¹ * inclusion (n + 1).le_succ q * toLast (n + 1) t ∈
      markedLoops (t + 1) (n + 1) := by
  induction hq using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, z, rfl⟩ := hx
    have hfix : toPerm (toLast (n + 1) t)⁻¹ i.castSucc = i.castSucc := by
      rw [map_inv, Equiv.Perm.inv_eq_iff_eq, toPerm_toLast_of_lt (by simpa using hi)]
    obtain ⟨z', hz', -⟩ :=
      exists_conj_strandLoop _ hfix (FreeGroup.map Fin.castSucc z)
    rw [← strandLoop_castSucc, inv_inv] at *
    exact Subgroup.subset_closure ⟨i.castSucc, by simp; omega, z', hz'.symm⟩
  | one => simp
  | mul a b _ _ ha hb => simpa [mul_assoc] using mul_mem ha hb
  | inv a _ ha => simpa [mul_assoc] using inv_mem ha

/-- The loops of the first slots in an equal number of strands. -/
theorem inclusion_mem_markedLoops_of_eq {m : ℕ} (e : n = m) {q : BraidGroup (n + 1)}
    (hq : q ∈ markedLoops r n) :
    inclusion (show n + 1 ≤ m + 1 by omega) q ∈ markedLoops r m := by
  subst e
  rwa [inclusion_le_refl]

/-- A new slot, looping backwards once around the strand at `a`, joins the loops of the first
slots. -/
theorem exists_markedLoops_insert (ht : t ≤ n + 1) {q : BraidGroup (n + 1)}
    (hq : q ∈ markedLoops t n) {L : ℕ} (hL : t + L = n + 1) {w : BraidGroup L} (hw : toPerm w = 1)
    (a : Fin (n + 1)) :
    ∃ q' ∈ markedLoops (t + 1) (n + 1),
      (toLast (n + 1) t)⁻¹ * (inclusion (n + 1).le_succ (q * shift t hL.le w) *
          (lastLoop (n + 1) a)⁻¹) * toLast (n + 1) t =
        q' * shift (t + 1) (show t + 1 + L ≤ n + 1 + 1 by omega) w := by
  set T := toLast (n + 1) t with hT
  set s := shift (t + 1) (show t + 1 + L ≤ n + 1 + 1 by omega) w
  have hs : toPerm s = 1 :=
    MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ (MonoidHom.mem_ker.2 hw))
  have hsl : strandLoop (⟨t, by omega⟩ : Fin (n + 2)) (FreeGroup.of a)⁻¹ =
      T⁻¹ * (lastLoop (n + 1) a)⁻¹ * T := by
    rw [strandLoop_apply, map_inv, FreeGroup.lift_apply_of]
  refine ⟨T⁻¹ * inclusion (n + 1).le_succ q * T * (s * (T⁻¹ * (lastLoop (n + 1) a)⁻¹ * T) * s⁻¹),
    mul_mem (conj_toLast_mem_markedLoops hq) (conj_mem_markedLoops hs ?_), ?_⟩
  · rw [← hsl]
    exact Subgroup.subset_closure ⟨⟨t, by omega⟩, Nat.lt_succ_self t, _, rfl⟩
  · rw [map_mul, ← conj_toLast_shift (le_refl t) (show t + L ≤ n + 1 by omega) w, ← hT]
    simp only [s]
    group

/-- The numbers zero on two blocks, read off at a position. -/
theorem append_zero_append_zero (φ : Fin n → ℤ) (x : Fin (r + (t + n))) :
    Fin.append (0 : Fin r → ℤ) (Fin.append (0 : Fin t → ℤ) φ) x =
      if h : r + t ≤ (x : ℕ) then φ ⟨(x : ℕ) - (r + t), by omega⟩ else 0 := by
  induction x using Fin.addCases with
  | left x => rw [Fin.append_left, dif_neg (by simp; omega)]; rfl
  | right x =>
    rw [Fin.append_right]
    induction x using Fin.addCases with
    | left x => rw [Fin.append_left, dif_neg (by simp)]; rfl
    | right x =>
      rw [Fin.append_right, dif_pos (by simp)]
      exact congrArg φ (Fin.ext (by simp; omega))

namespace SurgeryValuation

variable {K k : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q}

/-- Deep pure braids do not change the linking matrix, so they keep unimodularity. -/
theorem val_mul_ne_zero_iff (hk : 1 ≤ k) {w c : BraidGroup n} (hw : toPerm w = 1)
    (hc : c ∈ (pureBraidGroup n).lowerCentralSeries k) (φ : Fin n → ℤ) :
    V.val (w * c) φ ≠ 0 ↔ V.val w φ ≠ 0 := by
  classical
  obtain ⟨N, hN, -⟩ := ofMul_of_eq_sum ⟨w, MonoidHom.mem_ker.2 hw⟩
  have hc' : c ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ :=
    Subgroup.lowerCentralSeries_antitone _ hk hc
  let A : Matrix (Fin n) (Fin n) ℤ := fun p q => if p = q then φ p else N s(p, q)
  have hd : ∀ p, A p p = φ p := fun p => if_pos rfl
  have ho : ∀ p q, p ≠ q → 2 * A p q = crossingCount w id s(p, q) := fun p q h => by
    rw [show A p q = N s(p, q) from if_neg h]
    exact (hN _).symm
  rw [V.val_ne_zero_iff (MonoidHom.mem_ker.2 hw) hd ho,
    V.val_ne_zero_iff (mul_mem (MonoidHom.mem_ker.2 hw) (lowerCentralSeries_le_pure _ _ hc)) hd
      fun p q h => by
        rw [crossingCount_mul_of_pure hw, crossingCount_eq_zero_of_mem_commutator hc', add_zero,
          ho p q h]]

/-- A pair handed over at the end becomes the last pair of the block. -/
theorem Negligible.val_cons {N : ℕ} (hV : V.Negligible (k + 1)) (hN : t ≤ N)
    (R : BraidGroup (t + t))
    (Y : BraidGroup N) (a : Fin N) {c : BraidGroup (t + N + 2)}
    (hc : c ∈ (pureBraidGroup (t + N + 2)).lowerCentralSeries k) (φ : Fin (t + N + 2) → ℤ) :
    Associated
      (V.val (inclusion (t + N + 1).le_succ (inclusion (t + N).le_succ
          (inclusion (show t + t ≤ t + N by omega) R * shift t le_rfl Y) *
            (lastLoop (t + N) (Fin.natAdd t a))⁻¹) * natGen (t + N + 2) (t + N) ^ 2 * c) φ)
      (V.val (inclusion (show t + t + 2 ≤ t + N + 2 by omega) (meridianPair t (t + t) R) *
          shift (t + 1) (show t + 1 + (N + 1) ≤ t + N + 2 by omega)
            ((toLast N t)⁻¹ * (inclusion N.le_succ Y * (lastLoop N a)⁻¹) * toLast N t) *
          ((pairToLast (t + N) t (t + t))⁻¹ * c * pairToLast (t + N) t (t + t)))
        (φ ∘ toPerm (pairToLast (t + N) t (t + t)))) := by
  set G := pairToLast (t + N) t (t + t) with hG
  set T := toLast N t
  set X := T⁻¹ * (inclusion N.le_succ Y * (lastLoop N a)⁻¹) * T with hX
  have h := hV.clasp_comm (W := inclusion (show t + t ≤ t + N by omega) R * shift t le_rfl Y)
    (FreeGroup.of (Fin.natAdd t a : Fin (t + N)))⁻¹ hc φ
  rw [map_inv, FreeGroup.lift_apply_of] at h
  refine h.symm.trans (Associated.of_eq ?_)
  rw [← V.val_conj_comp _ G φ]
  congr 1
  have hGX := conj_cons (R := R) hN X
  rw [← hG, show T * X * T⁻¹ = inclusion N.le_succ Y * (lastLoop N a)⁻¹ by rw [hX]; group] at hGX
  clear_value X
  rw [
    map_mul (shift t le_rfl), map_inv (shift t le_rfl),
    shift_inclusion_comm (b := t + N) _ _ le_rfl (t + N).le_succ,
    shift_lastLoop] at hGX
  have hc : Commute (inclusion (show t + N ≤ t + N + 2 by omega) (shift t le_rfl Y))
      (natGen (t + N + 2) (t + N) ^ 2) := (inclusion_commute_natGen _ le_rfl _).pow_right 2
  rw [map_mul, map_inv, inclusion_inclusion] at hGX
  rw [map_mul, map_inv, inclusion_inclusion]
  set x := inclusion (show t + N ≤ t + N + 2 by omega) (shift t le_rfl Y)
  set M := inclusion (show t + t + 2 ≤ t + N + 2 by omega) (meridianPair t (t + t) R) *
    shift (t + 1) (show t + 1 + (N + 1) ≤ t + N + 2 by omega) X
  rw [show G * (M * (G⁻¹ * c * G)) * G⁻¹ = G * M * G⁻¹ * c by group, hGX, mul_assoc _ x, hc.eq]
  group

/-- The deep braid leaves the first `t` positions for meridian pairs. -/
theorem Negligible.exists_meridianBlock (hV : V.Negligible (k + 1)) {w : BraidGroup (n + 1)}
    (hw : toPerm w = 1) {c : BraidGroup (n + 1)}
    (hc : c ∈ (pureBraidGroup (n + 1)).lowerCentralSeries k) (φ : Fin (n + 1) → ℤ) :
    ∀ t ≤ n + 1, ∃ R : BraidGroup (t + t), V.IsMeridianBlock k R ∧
      ∃ q ∈ markedLoops t (t + n), ∃ (S : Finset (Fin (t + (t + (n + 1)))))
        (c' : BraidGroup (t + (t + (n + 1)))), c' ∈ supported k S ∧
        (∀ x ∈ S, (x : ℕ) < t ∨ t + t + t ≤ (x : ℕ)) ∧
        Associated (V.val (w * c) φ)
          (V.val (inclusion (show t + t ≤ t + (t + (n + 1)) by omega) R *
            shift t le_rfl (q * shift t le_rfl w) * c') (Fin.append 0 (Fin.append 0 φ))) := by
  intro t
  induction t with
  | zero =>
    intro _
    have e : n + 1 = 0 + (0 + (n + 1)) := by omega
    refine ⟨1, V.isMeridianBlock_zero k, 1, one_mem _, _, inclusion e.le c,
      inclusion_mem_supported e.le (mem_supported_univ hc), fun x _ => Or.inr (by simp), ?_⟩
    rw [map_one, one_mul, one_mul, shift_shift, ← val_inclusion_of_eq e (w * c) φ]
    refine Associated.of_eq (congrArg₂ V.val ?_ (funext fun x => ?_))
    · rw [map_mul, ← inclusion_le_refl (le_refl (n + 1)) w, ← shift_zero (show 0 + (n + 1) ≤ n + 1
        by omega) w, inclusion_shift_eq, shift_shift]
    · rw [append_zero_append_zero, dif_pos (by simp)]
      exact congrArg φ (Fin.ext (by simp))
  | succ t ih =>
    intro ht
    obtain ⟨R, hR, q, hq, S, c', hc', hS, hass⟩ := ih (Nat.le_of_succ_le ht)
    set a : Fin (t + (n + 1)) := ⟨t + t, by omega⟩
    obtain ⟨c₁, hc₁, hstep⟩ := hV.exists_meridian (n := t + (t + n)) hc' (Fin.natAdd t a)
    have hW : toPerm (inclusion (show t + t ≤ t + (t + (n + 1)) by omega) R *
        shift t le_rfl (q * shift t le_rfl w)) = 1 := by
      have h1 : toPerm (q * shift t (le_refl (t + (n + 1))) w) = 1 := by
        rw [map_mul, toPerm_eq_one_of_mem_markedLoops hq, one_mul]
        exact MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ (MonoidHom.mem_ker.2 hw))
      rw [map_mul, toPerm_inclusion _ R hR.pure, one_mul]
      exact MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ (MonoidHom.mem_ker.2 h1))
    obtain ⟨q', hq', hq''⟩ : ∃ q' ∈ markedLoops (t + 1) (t + (n + 1)),
        (toLast (t + (n + 1)) t)⁻¹ * (inclusion (t + (n + 1)).le_succ (q * shift t le_rfl w) *
          (lastLoop (t + (n + 1)) a)⁻¹) * toLast (t + (n + 1)) t =
        q' * shift (t + 1) (show t + 1 + (n + 1) ≤ t + (n + 1) + 1 by omega) w :=
      exists_markedLoops_insert (n := t + n) (by omega) hq rfl hw a
    have e : t + (t + (n + 1)) + 2 = t + 1 + (t + 1 + (n + 1)) := by omega
    have e₁ : t + (n + 1) = t + 1 + n := by omega
    set G := pairToLast (t + (t + (n + 1))) t (t + t) with hG
    have hc₁' := inclusion_mem_supported e.le (conj_mem_supported G⁻¹ hc₁)
    rw [inv_inv] at hc₁'
    obtain ⟨hG₁, hG₂, hG₃⟩ :=
      toPerm_pairToLast (n := t + (t + (n + 1))) ⟨t, by omega⟩ ⟨t + t, by omega⟩
    rw [← hG] at hG₁ hG₂ hG₃
    refine ⟨_, IsMeridianBlock.cons hV hR, _, inclusion_mem_markedLoops_of_eq e₁ hq', _, _,
      hc₁', ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.castLEEmb_apply, Finset.mem_insert,
        Finset.mem_erase] at hx
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
      rcases hy with rfl | ⟨y, ⟨hy, hyS⟩, rfl⟩
      · left
        rw [map_inv, show Fin.last (t + (t + n) + 2) = Fin.last (t + (t + (n + 1)) + 1) from rfl,
          Equiv.Perm.inv_eq_iff_eq.2 hG₁.symm]
        simp
      · have hy' := hS y hyS
        have hne : (y : ℕ) ≠ t + (t + t) := fun h => hy (Fin.ext (by simpa [a] using h))
        rw [map_inv, show Fin.castLE _ y = y.castSucc.castSucc from rfl,
          Equiv.Perm.inv_eq_iff_eq.2 (hG₃ y).symm, Fin.val_castLE, val_succAbove_succAbove]
        simp only
        split_ifs <;> omega
    refine hass.trans ((hstep _ hW _).trans ?_)
    refine (hV.val_cons (show t ≤ t + (n + 1) by omega) R (q * shift t le_rfl w) a
      (supported_le k _ hc₁) _).trans (Associated.of_eq ?_)
    rw [hq'', ← val_inclusion_of_eq e]
    refine congrArg₂ V.val ?_ (funext fun y => ?_)
    · simp only [map_mul, map_inv, inclusion_inclusion, inclusion_shift_eq, shift_inclusion,
        shift_shift, hG]
    · obtain ⟨y, rfl⟩ : ∃ y', Fin.cast e y' = y := ⟨Fin.cast e.symm y, rfl⟩
      simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
      rw [append_zero_append_zero]
      rcases eq_or_ne y ⟨t, by omega⟩ with rfl | hy
      · rw [hG₁, dif_neg (by simp; omega)]
        exact Fin.snoc_last _ _
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hy
      rcases eq_or_ne y ⟨t + t, by omega⟩ with rfl | hy'
      · rw [hG₂, Fin.snoc_castSucc, dif_neg]
        · exact Fin.snoc_last _ _
        · simp only [Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
          split_ifs <;> simp <;> omega
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hy'
      rw [hG₃, Fin.snoc_castSucc, Fin.snoc_castSucc, append_zero_append_zero]
      simp only [Fin.val_cast, val_succAbove_succAbove]
      split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

/-- Up to units a deep pure braid splits off: what it leaves is a value that becomes one without
it. -/
theorem Negligible.exists_associated_mul (hV : V.Negligible (k + 1)) {w : BraidGroup (n + 1)}
    (hw : toPerm w = 1) {c : BraidGroup (n + 1)}
    (hc : c ∈ (pureBraidGroup (n + 1)).lowerCentralSeries k) (φ : Fin (n + 1) → ℤ)
    (h0 : V.val w φ ≠ 0) :
    ∃ (m : ℕ) (R : BraidGroup m) (c' : BraidGroup m) (ψ : Fin m → ℤ), toPerm R = 1 ∧
      c' ∈ (pureBraidGroup m).lowerCentralSeries k ∧ V.val R ψ = 1 ∧
      Associated (V.val (w * c) φ) (V.val (R * c') ψ * V.val w φ) := by
  classical
  obtain ⟨R, hR, q, hq, S, c', hc', hS, hass⟩ :=
    Negligible.exists_meridianBlock hV hw hc φ (n + 1) le_rfl
  obtain ⟨z, hz, hzd⟩ := exists_conj_inclusion_of_mem_supported
    (show (n + 1) ≤ n + 1 + (n + 1 + (n + 1)) by omega) (g := 1)
    (fun x hx => ⟨⟨x, by have := hS x hx; have := x.2; omega⟩, by simp⟩) hc'
  simp only [one_mul, inv_one, mul_one] at hzd
  have hzp : toPerm z = 1 := MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure _ _ hz)
  have hfree : V.IsSlotFree (R * inclusion (Nat.le_add_right (n + 1) (n + 1)) z)
      (0 : Fin (n + 1) → ℤ) :=
    hR.isSlotFree hz
  have hR' : toPerm (R * inclusion (Nat.le_add_right (n + 1) (n + 1)) z) = 1 := by
    rw [map_mul, hR.pure, toPerm_inclusion _ z hzp, one_mul]
  obtain ⟨N, hN, -⟩ := ofMul_of_eq_sum ⟨w, MonoidHom.mem_ker.2 hw⟩
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun p p' => if p = p' then φ p else N s(p, p')
  have hd : ∀ p, A p p = φ p := fun p => if_pos rfl
  have ho : ∀ p p', p ≠ p' → 2 * A p p' = crossingCount w id s(p, p') := fun p p' h => by
    rw [show A p p' = N s(p, p') from if_neg h]
    exact (hN _).symm
  have hA : IsUnit A.det := (V.val_ne_zero_iff (MonoidHom.mem_ker.2 hw) hd ho).1 h0
  obtain ⟨x, hx, φ', hφ', hsplit⟩ := hfree.exists_split hR' (n := n + 1 + n) (L := n + 1) rfl hq hw
    (fun p p' hp hp' => crossingCount_markedLoops hq hp hp')
    (Fin.append (0 : Fin (n + 1) → ℤ) φ : Fin (n + 1 + (n + 1)) → ℤ) (A := A)
    (fun j => by
      rw [hd, show shiftPlace (n + 1) (le_refl (n + 1 + (n + 1))) j = Fin.natAdd (n + 1) j from
          Fin.ext rfl,
        Fin.append_right]) ho hA
  refine ⟨n + 1 + (n + 1), R * shift (n + 1) le_rfl x,
    inclusion (Nat.le_add_right (n + 1) (n + 1)) z,
    Fin.append 0 (fun p => φ' (Fin.castAdd (n + 1) p)), ?_, inclusion_mem_lowerCentralSeries _ hz,
    ?_, ?_⟩
  · rw [map_mul, hR.pure, one_mul]
    exact MonoidHom.mem_ker.1 (shift_mem_pureBraidGroup _ (MonoidHom.mem_ker.2 hx))
  · have := hR.val_eq_one x hx (fun p => φ' (Fin.castAdd (n + 1) p))
    rwa [blockVal, inclusion_le_refl] at this
  set Z := inclusion (show (n + 1) ≤ n + 1 + (n + 1 + (n + 1)) by omega) z with hZ
  have hbig : Associated (V.val (w * c) φ)
      (V.blockVal (R * inclusion (Nat.le_add_right (n + 1) (n + 1)) z) 0
        (Nat.le_add_right (n + 1) (n + 1))
        (q * shift (n + 1) le_rfl w) (Fin.append 0 φ)) := by
    refine hass.trans ?_
    have h1 := hV.congr
      (inclusion (show n + 1 + (n + 1) ≤ n + 1 + (n + 1 + (n + 1)) by omega) R *
      shift (n + 1) le_rfl (q * shift (n + 1) le_rfl w)) 1 hzd (Fin.append 0 (Fin.append 0 φ))
    rw [mul_one, mul_one] at h1
    refine h1.trans (Associated.of_eq ?_)
    rw [blockVal, map_mul (inclusion _) R, inclusion_inclusion]
    congr 1
    rw [mul_assoc, ← (commute_inclusion_shift (le_refl (n + 1)) _ le_rfl z _).eq, ← mul_assoc]
  refine hbig.trans (hsplit.trans (Associated.of_eq ?_))
  have e : n + 1 + (n + 1) + (n + 1) = n + 1 + (n + 1 + (n + 1)) := Nat.add_assoc _ _ _
  have hφ'' : Fin.append (0 : Fin (n + 1) → ℤ) φ' =
      Fin.append (Fin.append (0 : Fin (n + 1) → ℤ) fun p => φ' (Fin.castAdd (n + 1) p)) φ ∘
        Fin.cast e.symm := by
    rw [Fin.append_assoc, Function.comp_assoc]
    have hsplit : φ' = Fin.append (fun p => φ' (Fin.castAdd (n + 1) p)) φ := funext fun p => by
      induction p using Fin.addCases (m := n + 1) (n := n + 1) with
      | left p => rw [Fin.append_left]
      | right p =>
        rw [Fin.append_right]
        exact (hφ' _ (by simp)).trans (Fin.append_right _ φ p)
    conv_lhs => rw [hsplit]
    rfl
  rw [← V.val_sideBySide, blockVal, hφ'', ← val_inclusion_of_eq e]
  congr 1
  simp only [map_mul, inclusion_inclusion, inclusion_shift_eq, shift_inclusion, shift_shift]
  rw [← mul_assoc, mul_assoc (inclusion _ R) (inclusion _ z),
    (commute_inclusion_shift (le_refl (n + 1)) _
      (show n + 1 + (n + 1) ≤ n + 1 + (n + 1 + (n + 1)) by omega) z x).eq,
    ← mul_assoc]

/-- Deep pure braids beside a pure braid change values by units only. -/
theorem Negligible.associated_val_mul (hV : V.Negligible (k + 1)) (hk : 1 ≤ k) {w : BraidGroup n}
    (hw : toPerm w = 1) {c : BraidGroup n} (hc : c ∈ (pureBraidGroup n).lowerCentralSeries k)
    (φ : Fin n → ℤ) : Associated (V.val (w * c) φ) (V.val w φ) := by
  by_cases h0 : V.val w φ = 0
  · have : V.val (w * c) φ = 0 := by
      by_contra h
      exact (val_mul_ne_zero_iff hk hw hc φ).1 h h0
    rw [h0, this]
  -- the braid without strands is alone
  have hone : ∀ x : BraidGroup 0, x = 1 := fun x => by
    induction x using induction_on with
    | one => rfl
    | σ_mul i => exact i.elim0
    | inv_σ_mul i => exact i.elim0
  have hsplit : ∀ {m : ℕ} {w : BraidGroup m}, toPerm w = 1 → ∀ {c : BraidGroup m},
      c ∈ (pureBraidGroup m).lowerCentralSeries k → ∀ φ : Fin m → ℤ, V.val w φ ≠ 0 →
      ∃ (l : ℕ) (R : BraidGroup l) (c' : BraidGroup l) (ψ : Fin l → ℤ), toPerm R = 1 ∧
        c' ∈ (pureBraidGroup l).lowerCentralSeries k ∧ V.val R ψ = 1 ∧
        Associated (V.val (w * c) φ) (V.val (R * c') ψ * V.val w φ) := by
    intro m w hw c hc φ h0
    rcases m with _ | m
    · refine ⟨0, 1, 1, Fin.elim0, map_one _, one_mem _, V.val_empty, ?_⟩
      rw [one_mul, V.val_empty, one_mul, hone c, mul_one]
    · exact Negligible.exists_associated_mul hV hw hc φ h0
  obtain ⟨l, R, c', ψ, hR, hc', hR1, hass⟩ := hsplit hw hc φ h0
  have hRc : toPerm (R * c') = 1 := by
    rw [map_mul, hR, MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure _ _ hc'), mul_one]
  have hunit : IsUnit (V.val (R * c') ψ) := by
    have hne : V.val (R * c') ψ ≠ 0 := by
      rw [val_mul_ne_zero_iff hk hR hc' ψ, hR1]
      intro h10
      exact h0 (by rw [← mul_one (V.val w φ), h10, mul_zero])
    obtain ⟨l', R', c'', ψ', -, -, -, hass'⟩ := hsplit hRc (inv_mem hc') ψ hne
    rw [mul_inv_cancel_right, hR1] at hass'
    exact (IsUnit.mul_iff.1 (hass'.isUnit isUnit_one)).2
  exact hass.trans (associated_unit_mul_left _ _ hunit)

end SurgeryValuation

end Canon.BraidGroup

end
