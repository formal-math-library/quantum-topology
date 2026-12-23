import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Meridian
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Supported

/-!
# A slide over the meridian of a leaf

Let the strand `t` have a meridian `u` that carries a deep pure braid off `t` and off a
neighbour `b`. The neighbour, stabilised, may slide over `u`: up to units this adds the clasp of
`b` and `t` before or after the meridian and lets a deep pure braid take the place of the first.
So conjugating a leaf by that clasp costs only a unit.

## Main results

* `Canon.BraidGroup.doubleLast_lift_lastLoop`: doubled loops are pair loops.
* `Canon.BraidGroup.SurgeryValuation.Negligible.exists_band`: the two forms of the slide.
-/

noncomputable section

open scoped commutatorElement

namespace Canon.BraidGroup

variable {n m k : ℕ}

/-- A double of loops of the last strand is the pair loop. -/
theorem doubleLast_lift_lastLoop (u : FreeGroup (Fin n)) :
    doubleLast n (FreeGroup.lift (lastLoop n) u) = pairLoop n u := by
  have hfix : ∀ v : FreeGroup (Fin n),
      toPerm (FreeGroup.lift (lastLoop n) v) (Fin.last n) = Fin.last n := fun v => by
    rw [toPerm_lift_lastLoop]; rfl
  suffices key : ∀ d (i : Fin n), (i : ℕ) + d + 1 = n →
      doubleLast n (lastLoop n i) = pairLoop n (FreeGroup.of i) by
    induction u using FreeGroup.induction_on with
    | C1 => simp [doubleLast_one]
    | of i => rw [FreeGroup.lift_apply_of]; exact key (n - i - 1) i (by omega)
    | inv_of i ih =>
      rw [map_inv, map_inv, doubleLast_inv (hfix _), ih]
    | mul x y hx hy => rw [map_mul, map_mul, doubleLast_mul _ (hfix y), hx, hy]
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain rfl : i = Fin.last j := Fin.ext (by simp; omega)
    rw [lastLoop_of_succ_eq (by simp), pairLoop_of, Fin.val_last, doubleLast_natGen_sq,
      lastLoop_castSucc, lastLoop_of_succ_eq (by simp), map_pow, Fin.val_last,
      inclusion_natGen _ (show j < j + 1 + 1 - 1 by omega)]
    set a := natGen (j + 1 + 2) j
    set b := natGen (j + 1 + 2) (j + 1)
    have hb : b * a * b = a * b * a := (natGen_braid (by omega)).symm
    have e : b * a * b⁻¹ = a⁻¹ * b * a := by
      rw [eq_comm, eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul,
        ← mul_assoc, ← mul_assoc, hb]
    calc a * b ^ 2 * a = a ^ 2 * ((a⁻¹ * b * a) * (a⁻¹ * b * a)) := by
          simp only [pow_two]; group
      _ = _ := by rw [← e]; simp only [pow_two]; group
  | succ d ih =>
    intro i hi
    have h : (i : ℕ) + 1 < n := by omega
    have hg : natGen (n + 1) i = inclusion n.le_succ (natGen n i) := by
      rw [inclusion_natGen _ (show (i : ℕ) < n - 1 by omega)]
    have h' := ih ⟨i + 1, h⟩ (by dsimp only; omega)
    have hfix' : toPerm (lastLoop n ⟨i + 1, h⟩) (Fin.last n) = Fin.last n := by
      rw [toPerm_lastLoop]; rfl
    rw [lastLoop_eq_conj_succ h, hg, ← map_inv,
      doubleLast_mul _ (toPerm_inclusion_last n _), doubleLast_mul _ hfix', doubleLast_inclusion,
      doubleLast_inclusion, h', pairLoop_of, pairLoop_of, lastLoop_eq_conj_succ h,
      lastLoop_eq_conj_succ (show (i.castSucc : ℕ) + 1 < n + 1 by simp)]
    simp only [inclusion_inclusion, map_inv, map_mul, Fin.val_castSucc, Fin.castSucc_mk,
      inclusion_natGen (show n + 1 ≤ n + 2 by omega) (show (i : ℕ) < n + 1 - 1 by omega),
      inclusion_natGen (show n ≤ n + 1 + 1 by omega) (show (i : ℕ) < n - 1 by omega)]
    group

/-- The numbers after the first of the last three strands has slid over the last. -/
def bandFraming (φ : Fin (m + 3) → ℤ) : Fin (m + 3) → ℤ :=
  φ + Pi.single ⟨m, by omega⟩ (φ (Fin.last (m + 2)))

section Relations

variable {G : Type*} [Group G] {a s r : G}

/-- A braid relation read as two conjugations. -/
private theorem conj_of_braid (h : r * s * r = s * r * s) :
    r * s * r⁻¹ = s⁻¹ * r * s ∧ r⁻¹ * s * r = s * r * s⁻¹ := by
  constructor
  · rw [mul_assoc s⁻¹, eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← mul_assoc,
      h.symm]
  · rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul,
      ← mul_assoc, ← mul_assoc, ← h]

/-- Three braid generators: the middle one turned by the first carries the last to itself. -/
private theorem band_carry (hbr : s * a * s = a * s * a) (hbr' : r * s * r = s * r * s)
    (har : Commute a r) :
    r * (s * a * s⁻¹ * r * (s * a * s⁻¹)⁻¹) * r⁻¹ = s * a * s⁻¹ := by
  set γ := s * a * s⁻¹ with hγ
  have e : r * γ * r = γ * r * γ := by
    have e₁ : s⁻¹ * r * s = r * s * r⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
        ← mul_assoc, hbr']
    have hb2 : a * (s⁻¹ * r * s) * a = (s⁻¹ * r * s) * a * (s⁻¹ * r * s) := by
      rw [e₁]
      calc a * (r * s * r⁻¹) * a = (a * r) * s * (r⁻¹ * a) := by group
        _ = (r * a) * s * (a * r⁻¹) := by rw [har.eq, har.symm.inv_left.eq]
        _ = r * (a * s * a) * r⁻¹ := by group
        _ = r * (s * a * s) * r⁻¹ := by rw [hbr]
        _ = r * s * (r⁻¹ * (r * a)) * s * r⁻¹ := by group
        _ = r * s * (r⁻¹ * (a * r)) * s * r⁻¹ := by rw [har.eq]
        _ = _ := by group
    calc r * γ * r = s * ((s⁻¹ * r * s) * a * (s⁻¹ * r * s)) * s⁻¹ := by rw [hγ]; group
      _ = s * (a * (s⁻¹ * r * s) * a) * s⁻¹ := by rw [hb2]
      _ = γ * r * γ := by rw [hγ]; group
  rw [show r * (γ * r * γ⁻¹) * r⁻¹ = r * γ * r * γ⁻¹ * r⁻¹ by group]
  calc r * γ * r * γ⁻¹ * r⁻¹ = γ * r * γ * γ⁻¹ * r⁻¹ := by rw [e]
    _ = γ := by group

/-- Three braid generators: the turn of the first is the last. -/
private theorem band_turn (hbr : s * a * s = a * s * a) (hbr' : r * s * r = s * r * s) :
    s * r * a * s * a * (s * r * a * s)⁻¹ = r := by
  calc s * r * a * s * a * (s * r * a * s)⁻¹
      = s * r * ((a * s * a) * s⁻¹ * a⁻¹) * r⁻¹ * s⁻¹ := by group
    _ = s * r * s * r⁻¹ * s⁻¹ := by rw [← hbr]; group
    _ = r := by rw [← hbr']; group

/-- Three braid generators: the meridian passes the slid strand. -/
private theorem band_flip (hbr : s * a * s = a * s * a) (hbr' : r * s * r = s * r * s)
    (har : Commute a r) : a * s * a * (r * s ^ 2 * r⁻¹) = r⁻¹ * s ^ 2 * r * (a * s * a) := by
  obtain ⟨e₁, e₂⟩ := conj_of_braid hbr'
  calc a * s * a * (r * s ^ 2 * r⁻¹) = a * s * a * ((r * s * r⁻¹) * (r * s * r⁻¹)) := by
        simp only [pow_two]; group
    _ = (s * a * s) * (s⁻¹ * r ^ 2 * s) := by rw [hbr, e₁]; simp only [pow_two]; group
    _ = s * (a * r ^ 2) * s := by simp only [pow_two]; group
    _ = s * r ^ 2 * (a * s) := by rw [(har.pow_right 2).eq]; group
    _ = ((s * r * s⁻¹) * (s * r * s⁻¹)) * (s * a * s) := by simp only [pow_two]; group
    _ = _ := by rw [← e₂, hbr]; simp only [pow_two]; group

/-- The permutation under the slid strands. -/
private theorem band_passage (hbr : s * a * s = a * s * a) (hbr' : r * s * r = s * r * s)
    (har : Commute a r) (hss : s * s = 1) (haa : a * a = 1) :
    a * s * a * (s * r * a * s) = r * s * r ∧ r * (a * s * r * s) = a * s * r := by
  constructor
  · calc a * s * a * (s * r * a * s) = (s * a * s) * s * r * a * s := by rw [hbr]; group
      _ = s * a * (s * s) * r * a * s := by group
      _ = s * (a * r) * a * s := by rw [hss]; group
      _ = s * r * (a * a) * s := by rw [har.eq]; group
      _ = s * r * s := by rw [haa]; group
      _ = r * s * r := hbr'.symm
  · calc r * (a * s * r * s) = (r * a) * s * r * s := by group
      _ = a * r * s * r * s := by rw [har.eq]
      _ = a * (r * s * r) * s := by group
      _ = a * s * r * (s * s) := by rw [hbr']; group
      _ = a * s * r := by rw [hss, mul_one]

end Relations

/-- The transposition of a generator, on values. -/
private theorem toPerm_natGen_val {N i : ℕ} (hi : i + 1 < N) (p : Fin N) :
    (toPerm (natGen N i) p : ℕ) =
      if (p : ℕ) = i then i + 1 else if (p : ℕ) = i + 1 then i else p := by
  rw [natGen_of_lt (show i < N - 1 by omega), toPerm_σ, Equiv.swap_apply_def]
  simp only [left, right, Fin.ext_iff]
  split_ifs <;> rfl

/-- The three generators that move the strands of a band, their relations and permutations. -/
private theorem band_relations (m : ℕ) :
    (natGen (m + 4) (m + 1) * natGen (m + 4) m * natGen (m + 4) (m + 1) =
      natGen (m + 4) m * natGen (m + 4) (m + 1) * natGen (m + 4) m) ∧
    (natGen (m + 4) (m + 2) * natGen (m + 4) (m + 1) * natGen (m + 4) (m + 2) =
      natGen (m + 4) (m + 1) * natGen (m + 4) (m + 2) * natGen (m + 4) (m + 1)) ∧
    Commute (natGen (m + 4) m) (natGen (m + 4) (m + 2)) :=
  ⟨(natGen_braid (by omega)).symm, (natGen_braid (by omega)).symm,
    commute_natGen (Or.inl (by omega))⟩

/-- A generator is an involution on the positions. -/
private theorem inv_toPerm_natGen {N i : ℕ} (hi : i + 1 < N) :
    (toPerm (natGen N i))⁻¹ = toPerm (natGen N i) ∧
      toPerm (natGen N i) * toPerm (natGen N i) = 1 := by
  rw [natGen_of_lt (show i < N - 1 by omega), toPerm_σ]
  exact ⟨Equiv.swap_inv _ _, Equiv.swap_mul_self _ _⟩

/-- The braid that slides: the strand passes under the meridian, then the loop of the deep braid. -/
private def bandBraid (W : BraidGroup (m + 2)) (z' : BraidGroup m) : BraidGroup (m + 3) :=
  inclusion (show m + 2 ≤ m + 3 by omega) W *
    (natGen (m + 3) (m + 1) * natGen (m + 3) m * (natGen (m + 3) (m + 1))⁻¹) *
    inclusion (show m ≤ m + 3 by omega) z'

/-- The loop of the slide. -/
private def bandLoop (y : FreeGroup (Fin m)) : FreeGroup (Fin (m + 2)) :=
  FreeGroup.of (Fin.last (m + 1)) * FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc y)

/-- The numbers before the slide. -/
private def bandStart (φ : Fin (m + 3) → ℤ) : Fin (m + 4) → ℤ :=
  Fin.snoc φ (φ ⟨m, by omega⟩) ∘ toPerm (natGen (m + 4) (m + 2))⁻¹

/-- The braid after the slide. -/
private def bandSlid (W z₂ : BraidGroup (m + 2)) : BraidGroup (m + 4) :=
  inclusion (show m + 2 ≤ m + 4 by omega) W *
    (natGen (m + 4) m * natGen (m + 4) (m + 1) * natGen (m + 4) m) *
    (natGen (m + 4) (m + 2) * natGen (m + 4) (m + 1) ^ 2 * (natGen (m + 4) (m + 2))⁻¹) *
    (natGen (m + 4) (m + 1) * natGen (m + 4) (m + 2) * natGen (m + 4) m * natGen (m + 4) (m + 1) *
      inclusion (show m + 2 ≤ m + 4 by omega) z₂ *
      (natGen (m + 4) (m + 1) * natGen (m + 4) (m + 2) * natGen (m + 4) m *
        natGen (m + 4) (m + 1))⁻¹)

/-- The numbers after the slide. -/
private def bandSlidFraming (φ : Fin (m + 3) → ℤ) : Fin (m + 4) → ℤ :=
  Fin.snoc (bandFraming φ) (bandFraming φ ⟨m, by omega⟩) ∘ toPerm (natGen (m + 4) (m + 2))

/-- The numbers of the slide. -/
private theorem bandStart_last (φ : Fin (m + 3) → ℤ) :
    bandStart φ (Fin.last (m + 3)) = φ (Fin.last (m + 2)) := by
  rw [bandStart, map_inv, (inv_toPerm_natGen (show m + 2 + 1 < m + 4 by omega)).1,
    Function.comp_apply,
    show toPerm (natGen (m + 4) (m + 2)) (Fin.last (m + 3)) = (Fin.last (m + 2)).castSucc from
      Fin.ext (by
        rw [toPerm_natGen_val (by omega), Fin.val_last, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega), Fin.snoc_castSucc]

/-- The numbers after the slide are those of `bandFraming`, stabilised. -/
private theorem slideFraming_band {W : BraidGroup (m + 2)} (hW : toPerm W = 1) {z' : BraidGroup m}
    (hz' : toPerm z' = 1) (y : FreeGroup (Fin m)) (φ : Fin (m + 3) → ℤ) :
    slideFraming (bandBraid W z') (bandLoop y) (bandStart φ) = bandSlidFraming φ := by
  set W₃ := inclusion (m + 2).le_succ W
  have hW1 : toPerm W₃ = 1 := toPerm_inclusion _ _ hW
  set r := natGen (m + 4) (m + 2)
  set R := toPerm r with hR
  have hinvR : R⁻¹ = R := (inv_toPerm_natGen (show m + 2 + 1 < m + 4 by omega)).1
  set q := φ (Fin.last (m + 2)) with hq
  set φ₅ := bandStart φ with hφ₅
  have hq₅ : φ₅ (Fin.last (m + 3)) = q := bandStart_last φ
  set y₂ := FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc y) with hy₂
  set x := FreeGroup.of (Fin.last (m + 1)) with hx
  set φ' := bandFraming φ with hφ'
  set χ : Fin (m + 4) → ℤ := Fin.snoc φ' (φ' ⟨m, by omega⟩) with hχ
  set X := bandBraid W z' with hX
  have hXp : toPerm X = Equiv.swap (⟨m, by omega⟩ : Fin (m + 3)) (Fin.last (m + 2)) := by
    rw [hX, bandBraid, map_mul, map_mul, hW1, one_mul, toPerm_inclusion _ _ hz', mul_one,
      map_mul, map_mul,
      map_inv, natGen_of_lt (show m + 1 < m + 3 - 1 by omega), toPerm_σ, Equiv.swap_inv,
      ← toPerm_σ, ← natGen_of_lt]
    refine Equiv.ext fun p => Fin.ext ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, toPerm_natGen_val (by omega),
      toPerm_natGen_val (by omega),
      toPerm_natGen_val (by omega), Equiv.swap_apply_def]
    simp only [Fin.ext_iff, Fin.val_last, apply_ite Fin.val]
    split_ifs <;> omega
  have hwind : (loopWinding X (x * y₂)).toAdd = 0 := by
    have hout : ∀ i : Fin (m + 2), (i : ℕ) ≠ m →
        ¬(toPerm X).SameCycle (Fin.last (m + 2)) i.castSucc := fun i hi h => by
      rw [hXp] at h
      obtain ⟨e, he⟩ := h.symm
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (Equiv.swap_apply_of_ne_of_ne
        (fun h => hi (congrArg Fin.val h)) (Fin.castSucc_ne_last i)) e] at he
      exact Fin.castSucc_ne_last i he
    have h : ((loopWinding X).comp (FreeGroup.map Fin.castSucc)).comp (FreeGroup.map Fin.castSucc)
        = (1 : FreeGroup (Fin m) →* Multiplicative ℤ) :=
      FreeGroup.ext_hom _ _ fun i => by
        simp [loopWinding, hout i.castSucc.castSucc (by simp; omega)]
    rw [map_mul, hy₂, show loopWinding X (FreeGroup.map Fin.castSucc
      (FreeGroup.map Fin.castSucc y)) = 1 from DFunLike.congr_fun h y, mul_one, hx]
    simp [loopWinding, hout (Fin.last (m + 1)) (by simp)]
  have hcyc : ∀ p, (toPerm X).SameCycle (Fin.last (m + 2)) p ↔
      p = ⟨m, by omega⟩ ∨ p = Fin.last (m + 2) := fun p => by
    rw [hXp]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hp
      rw [not_or] at hp
      obtain ⟨e, he⟩ := h.symm
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self
        (Equiv.swap_apply_of_ne_of_ne hp.1 hp.2) e] at he
      exact hp.2 he
    · rintro (rfl | rfl)
      · exact ⟨1, by simp⟩
      · exact Equiv.Perm.SameCycle.refl _ _
  rw [show bandSlidFraming φ = χ ∘ R from rfl, show bandLoop y = x * y₂ from rfl]
  funext p
  induction p using Fin.lastCases with
  | last =>
    rw [slideFraming, Fin.lastCases_last, hq₅, Function.comp_apply,
      show toPerm r (Fin.last (m + 3)) = (Fin.last (m + 2)).castSucc from Fin.ext (by
        rw [toPerm_natGen_val (by omega), Fin.val_last, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega), hχ, Fin.snoc_castSucc, hφ', bandFraming]
    simp [Fin.ext_iff, hq]
  | cast p =>
    rw [slideFraming, Fin.lastCases_castSucc, hq₅, hwind, mul_zero, add_zero, hφ₅, bandStart,
      map_inv,
      hinvR, Function.comp_apply, Function.comp_apply, hχ, hR]
    simp only [hcyc]
    induction p using Fin.lastCases with
    | last =>
      rw [if_pos (Or.inr rfl), show toPerm r (Fin.last (m + 2)).castSucc = Fin.last (m + 3) from
        Fin.ext (by
          rw [toPerm_natGen_val (by omega), Fin.val_last, Fin.val_castSucc, Fin.val_last]
          split_ifs <;> omega), Fin.snoc_last, Fin.snoc_last, hφ', bandFraming]
      simp [hq]
    | cast p =>
      rw [show toPerm r p.castSucc.castSucc = p.castSucc.castSucc from Fin.ext (by
        rw [toPerm_natGen_val (by omega), Fin.val_castSucc, Fin.val_castSucc]
        split_ifs <;> omega), Fin.snoc_castSucc, Fin.snoc_castSucc, hφ', bandFraming]
      simp [Pi.single_apply, hq, Fin.castSucc_ne_last]

namespace SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q}

/-- One destabilisation of the band. -/
private theorem val_band_stabilisation (ψ : Fin (m + 3) → ℤ) {g Q₀ : BraidGroup (m + 3)}
    {β h : BraidGroup (m + 4)} (hβ : h⁻¹ * β * h = stabilization (m + 2).succ_pos Q₀ true)
    (hh : toPerm h =
      toPerm (inclusion (show m + 3 ≤ m + 4 by omega) g * natGen (m + 4) (m + 2)))
    (hg : toPerm g (Fin.last (m + 2)) = ⟨m, by omega⟩) :
    V.val β (Fin.snoc ψ (ψ ⟨m, by omega⟩)) = V.val Q₀ (ψ ∘ toPerm g) := by
  set ι₄ := inclusion (show m + 3 ≤ m + 4 by omega) with hι₄
  set r := natGen (m + 4) (m + 2)
  rw [← V.val_conj β h, hβ, hh, ← V.val_stabilization Q₀ (ψ ∘ toPerm g) true]
  congr 1
  funext p
  rw [Function.comp_apply, map_mul, Equiv.Perm.mul_apply]
  induction p using Fin.lastCases with
  | last =>
    rw [show toPerm r (Fin.last (m + 3)) = (Fin.last (m + 2)).castSucc from Fin.ext (by
      rw [toPerm_natGen_val (by omega), Fin.val_last, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega), hι₄, toPerm_inclusion_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Function.comp_apply]
  | cast p =>
    rw [Fin.snoc_castSucc, Function.comp_apply]
    induction p using Fin.lastCases with
    | last =>
      rw [show toPerm r (Fin.last (m + 2)).castSucc = Fin.last (m + 3) from Fin.ext (by
        rw [toPerm_natGen_val (by omega), Fin.val_last, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega), hι₄, toPerm_inclusion_last, Fin.snoc_last, hg]
    | cast p =>
      rw [show toPerm r p.castSucc.castSucc = p.castSucc.castSucc from Fin.ext (by
        rw [toPerm_natGen_val (by omega), Fin.val_castSucc, Fin.val_castSucc]
        split_ifs <;> omega), hι₄, toPerm_inclusion_castSucc, Fin.snoc_castSucc]

/-- Before the slide, the band is the stabilised strand. -/
private theorem val_band_unslid {W : BraidGroup (m + 2)} (hW : toPerm W = 1)
    {z : BraidGroup (m + 1)} {z' : BraidGroup m} {y : FreeGroup (Fin m)}
    (hzy : z = inclusion m.le_succ z' * FreeGroup.lift (lastLoop m) y) (φ : Fin (m + 3) → ℤ) :
    V.val (inclusion (m + 3).le_succ (bandBraid W z') * outerLoop (m + 2) (bandLoop y))
        (bandStart φ) =
      V.val (inclusion (m + 2).le_succ W * natGen (m + 3) (m + 1) ^ 2 *
        (natGen (m + 3) (m + 1) * natGen (m + 3) m *
          inclusion (show m + 1 ≤ m + 3 by omega) z *
          (natGen (m + 3) (m + 1) * natGen (m + 3) m)⁻¹)) φ := by
  set a₃ := natGen (m + 3) m with ha₃
  set s₃ := natGen (m + 3) (m + 1) with hs₃
  set W₃ := inclusion (m + 2).le_succ W with hW₃
  have hW1 : toPerm W₃ = 1 := toPerm_inclusion _ _ hW
  set ι₄ := inclusion (show m + 3 ≤ m + 4 by omega) with hι₄
  set a := natGen (m + 4) m with ha
  set s := natGen (m + 4) (m + 1) with hs
  set r := natGen (m + 4) (m + 2) with hr
  have hιa : ι₄ a₃ = a := inclusion_natGen _ (show m < m + 3 - 1 by omega)
  have hιs : ι₄ s₃ = s := inclusion_natGen _ (show m + 1 < m + 3 - 1 by omega)
  set P := inclusion (show m ≤ m + 4 by omega) z' with hP
  have hPa : Commute P a := inclusion_commute_natGen _ le_rfl _
  have hPs : Commute P s := inclusion_commute_natGen _ (by omega) _
  have hPr : Commute P r := inclusion_commute_natGen _ (by omega) _
  set W₄ := inclusion (show m + 2 ≤ m + 4 by omega) W
  have hWr : Commute W₄ r := inclusion_commute_natGen _ le_rfl _
  have hιW : ι₄ W₃ = W₄ := inclusion_inclusion _ _ W
  obtain ⟨hbr, hbr', har⟩ : s * a * s = a * s * a ∧ r * s * r = s * r * s ∧ Commute a r :=
    band_relations m
  set y₂ := FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc y) with hy₂
  set x := FreeGroup.of (Fin.last (m + 1)) with hx
  have hL : outerLoop (m + 2) y₂ =
      r * s * a * inclusion (show m + 1 ≤ m + 4 by omega) (FreeGroup.lift (lastLoop m) y) *
        (r * s * a)⁻¹ := by
    rw [outerLoop_eq_lift, hy₂, lift_lastLoop_map_castSucc, lift_lastLoop_map_castSucc,
      lift_lastLoop_map_castSucc]
    simp only [map_mul, map_inv, inclusion_inclusion,
      inclusion_natGen (show m + 1 + 2 ≤ m + 2 + 2 by omega) (show m + 1 < m + 1 + 2 - 1 by omega),
      inclusion_natGen (show m + 2 ≤ m + 2 + 2 by omega) (show m < m + 2 - 1 by omega), ← ha,
      ← hs, ← hr]
    group
  set Y := r * s ^ 2 * r⁻¹ with hY
  have hLx : outerLoop (m + 2) x = Y := by
    rw [hx, outerLoop_of, lastLoop_castSucc, lastLoop_of_succ_eq (k := Fin.last (m + 1)) rfl,
      map_pow, Fin.val_last, inclusion_natGen _ (show m + 1 < m + 2 + 1 - 1 by omega)]
  set γ := s * a * s⁻¹ with hγ
  have hγr : r * (γ * r * γ⁻¹) * r⁻¹ = γ := band_carry hbr hbr' har
  set φ₅ := bandStart φ with hφ₅
  set X := bandBraid W z' with hX
  have hXι : ι₄ X = W₄ * γ * P := by
    rw [hX, bandBraid, hP, hγ, ← hιW, ← hιa, ← hιs, hι₄]
    simp only [map_mul, map_inv, inclusion_inclusion, hW₃, ha₃, hs₃]
  have hγlast : toPerm (s₃ * a₃ * s₃⁻¹) (Fin.last (m + 2)) = ⟨m, by omega⟩ := by
    refine Fin.ext ?_
    rw [map_mul, map_mul, map_inv, ha₃, hs₃,
      natGen_of_lt (show m + 1 < m + 3 - 1 by omega), toPerm_σ, Equiv.swap_inv,
      ← toPerm_σ, ← natGen_of_lt, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      toPerm_natGen_val (by omega),
      toPerm_natGen_val (by omega), toPerm_natGen_val (by omega), Fin.val_last]
    dsimp only
    split_ifs <;> omega
  rw [show bandLoop y = x * y₂ from rfl]
  set c' := s₃ * a₃ * inclusion (show m + 1 ≤ m + 3 by omega) z * (s₃ * a₃)⁻¹ with hc'
  set Q₀ := (s₃ * a₃ * s₃⁻¹)⁻¹ * (s₃ ^ 2 * c') * W₃ * (s₃ * a₃ * s₃⁻¹) with hQ₀
  have hι : ι₄ (s₃ ^ 2 * c') = s ^ 2 * (s * a *
      inclusion (show m + 1 ≤ m + 4 by omega) z * (s * a)⁻¹) := by
    rw [← hιs, ← hιa]
    simp only [hc', map_mul, map_inv, map_pow, hι₄, inclusion_inclusion]
  have hb : inclusion (m + 3).le_succ X * outerLoop (m + 2) (x * y₂) =
      r * (W₄ * (γ * r * γ⁻¹) * ι₄ (s₃ ^ 2 * c')) * r⁻¹ := by
    rw [hι, hzy, map_mul (inclusion (show m + 1 ≤ m + 4 by omega)), inclusion_inclusion,
      ← hP, map_mul (outerLoop _), hLx, hL, ← hι₄, hXι]
    calc W₄ * γ * P * (Y * (r * s * a *
          inclusion (show m + 1 ≤ m + 4 by omega) (FreeGroup.lift (lastLoop m) y) * (r * s * a)⁻¹))
        = W₄ * γ * (P * r) * s ^ 2 * (s * a *
            inclusion (show m + 1 ≤ m + 4 by omega) (FreeGroup.lift (lastLoop m) y) *
            (s * a)⁻¹) * r⁻¹ := by rw [hY]; group
      _ = W₄ * γ * r * (P * s ^ 2) * (s * a *
            inclusion (show m + 1 ≤ m + 4 by omega) (FreeGroup.lift (lastLoop m) y) * (s * a)⁻¹) *
              r⁻¹ := by
        rw [hPr.eq]; group
      _ = W₄ * γ * r * s ^ 2 * (P * (s * a)) *
            inclusion (show m + 1 ≤ m + 4 by omega) (FreeGroup.lift (lastLoop m) y) *
            (s * a)⁻¹ * r⁻¹ := by rw [(hPs.pow_right 2).eq]; group
      _ = W₄ * (r * (γ * r * γ⁻¹) * r⁻¹) * r * s ^ 2 * (s * a * (P *
            inclusion (show m + 1 ≤ m + 4 by omega) (FreeGroup.lift (lastLoop m) y))) * (s * a)⁻¹ *
          r⁻¹ := by
        rw [hγr, (hPs.mul_right hPa).eq]; group
      _ = W₄ * r * (γ * r * γ⁻¹) * s ^ 2 * (s * a * (P *
            inclusion (show m + 1 ≤ m + 4 by omega) (FreeGroup.lift (lastLoop m) y))) * (s * a)⁻¹ *
          r⁻¹ := by group
      _ = _ := by rw [hWr.eq]; group
  have hQ : (W₄ * γ * r)⁻¹ * (W₄ * (γ * r * γ⁻¹) * ι₄ (s₃ ^ 2 * c')) * (W₄ * γ * r) =
      stabilization (m + 2).succ_pos Q₀ true := by
    rw [stabilization, cond_true,
      show σ (⟨(m + 2).succ - 1, by omega⟩ : Fin (m + 4 - 1)) = r from
        (natGen_of_lt (show m + 2 < m + 4 - 1 by omega)).symm,
      show inclusion (m + 2).succ.le_succ Q₀ = ι₄ Q₀ from rfl, hQ₀]
    simp only [map_mul, map_inv, hιW, hιa, hιs, ← hγ]
    group
  rw [hb, hφ₅, bandStart, map_inv, V.val_conj_comp, Function.comp_assoc, ← Equiv.Perm.coe_mul,
    inv_mul_cancel, Equiv.Perm.coe_one, Function.comp_id,
    val_band_stabilisation φ (g := W₃ * (s₃ * a₃ * s₃⁻¹)) hQ
      (by simp only [← hι₄, ← hr, map_mul, map_inv, hιW, hιa, hιs, hγ])
      (by rw [map_mul, hW1, one_mul, hγlast]),
    ← V.val_conj (W₃ * s₃ ^ 2 * c') (W₃ * (s₃ * a₃ * s₃⁻¹)) φ]
  congr 1
  rw [hQ₀]; group

/-- The slide of the band. -/
private theorem bandBraid_slide {W : BraidGroup (m + 2)}
    {z : BraidGroup (m + 1)} {z' : BraidGroup m} {y : FreeGroup (Fin m)}
    (hzy : z = inclusion m.le_succ z' * FreeGroup.lift (lastLoop m) y) (φ : Fin (m + 3) → ℤ) :
    inclusion (m + 3).le_succ (bandBraid W z') * pairLoop (m + 2) (bandLoop y) *
        natGen (m + 4) (m + 2) ^ (2 * bandStart φ (Fin.last (m + 3))) =
      bandSlid W (doubleLast m z * natGen (m + 2) m ^ (2 * φ (Fin.last (m + 2)))) := by
  set a₃ := natGen (m + 3) m with ha₃
  set s₃ := natGen (m + 3) (m + 1) with hs₃
  set W₃ := inclusion (m + 2).le_succ W with hW₃
  set ι₄ := inclusion (show m + 3 ≤ m + 4 by omega) with hι₄
  set a := natGen (m + 4) m with ha
  set s := natGen (m + 4) (m + 1) with hs
  set r := natGen (m + 4) (m + 2) with hr
  have hιa : ι₄ a₃ = a := inclusion_natGen _ (show m < m + 3 - 1 by omega)
  have hιs : ι₄ s₃ = s := inclusion_natGen _ (show m + 1 < m + 3 - 1 by omega)
  set P := inclusion (show m ≤ m + 4 by omega) z' with hP
  have hPa : Commute P a := inclusion_commute_natGen _ le_rfl _
  have hPs : Commute P s := inclusion_commute_natGen _ (by omega) _
  have hPr : Commute P r := inclusion_commute_natGen _ (by omega) _
  set W₄ := inclusion (show m + 2 ≤ m + 4 by omega) W
  have hιW : ι₄ W₃ = W₄ := inclusion_inclusion _ _ W
  obtain ⟨hbr, hbr', har⟩ : s * a * s = a * s * a ∧ r * s * r = s * r * s ∧ Commute a r :=
    band_relations m
  set y₂ := FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc y) with hy₂
  set x := FreeGroup.of (Fin.last (m + 1)) with hx
  set q := φ (Fin.last (m + 2))
  set z₂ := doubleLast m z * natGen (m + 2) m ^ (2 * q) with hz₂def
  set Y := r * s ^ 2 * r⁻¹
  have hLx : outerLoop (m + 2) x = Y := by
    rw [hx, outerLoop_of, lastLoop_castSucc, lastLoop_of_succ_eq (k := Fin.last (m + 1)) rfl,
      map_pow, Fin.val_last, inclusion_natGen _ (show m + 1 < m + 2 + 1 - 1 by omega)]
  set γ := s * a * s⁻¹ with hγ
  set φ₅ := bandStart φ
  have hq₅ : φ₅ (Fin.last (m + 3)) = q := bandStart_last φ
  set X := bandBraid W z' with hX
  have hXι : ι₄ X = W₄ * γ * P := by
    rw [hX, bandBraid, hP, hγ, ← hιW, ← hιa, ← hιs, hι₄]
    simp only [map_mul, map_inv, inclusion_inclusion, hW₃, ha₃, hs₃]
  set Γ := s * r * a * s with hΓ
  set Z := inclusion (show m + 2 ≤ m + 4 by omega) z₂ with hZdef
  set D' := Γ * Z * Γ⁻¹ with hD'
  have hΓa : Γ * a * Γ⁻¹ = r := band_turn hbr hbr'
  have hPΓ : Commute P Γ := ((hPs.mul_right hPr).mul_right hPa).mul_right hPs
  rw [show bandSlid W z₂ = W₄ * (a * s * a) * Y * D' from rfl,
    show bandLoop y = x * y₂ from rfl]
  have hpair₁ : pairLoop (m + 2) x = s ^ 2 * Y := by
    rw [hx, pairLoop_of, ← hLx, hx, outerLoop_of, lastLoop_of_succ_eq (k := Fin.last (m + 1)) rfl,
      map_pow, Fin.val_last, inclusion_natGen _ (show m + 1 < m + 2 + 1 - 1 by omega)]
  have hpair₂ : pairLoop (m + 2) y₂ =
      Γ * inclusion (show m + 2 ≤ m + 4 by omega) (pairLoop m y) * Γ⁻¹ := by
    have h₁ := conj_pairLoop_map_castSucc (n := m + 1) (FreeGroup.map Fin.castSucc y)
    have h₂ := congrArg (inclusion (show m + 3 ≤ m + 4 by omega))
      (conj_pairLoop_map_castSucc (n := m) y)
    rw [inclusion_inclusion, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, ← hι₄,
      hιa, hιs] at h₂
    rw [← h₂]
    rw [← hy₂] at h₁
    simp only [← hs, ← hr] at h₁
    rw [show ι₄ (pairLoop (m + 1) (FreeGroup.map Fin.castSucc y)) =
      r⁻¹ * (s⁻¹ * pairLoop (m + 2) y₂ * s) * r from h₁.symm, hΓ]
    group
  have hz₂Z : Γ⁻¹ * (P * pairLoop (m + 2) y₂ * r ^ (2 * q)) * Γ = Z := by
    rw [hpair₂, hZdef, hz₂def, hzy, doubleLast_mul _ (by rw [toPerm_lift_lastLoop]; rfl),
      doubleLast_inclusion, doubleLast_lift_lastLoop, inclusion_inclusion, map_mul, map_mul,
      inclusion_inclusion, ← hP, map_zpow,
      inclusion_natGen _ (show m < m + 2 - 1 by omega), ← ha, ← hΓa, conj_zpow]
    calc Γ⁻¹ * (P * (Γ * inclusion _ (pairLoop m y) * Γ⁻¹) * (Γ * a ^ (2 * q) * Γ⁻¹)) * Γ
        = Γ⁻¹ * (P * Γ) * inclusion (show m + 2 ≤ m + 4 by omega) (pairLoop m y) *
            a ^ (2 * q) := by group
      _ = _ := by rw [hPΓ.eq]; group
  rw [hq₅, map_mul (pairLoop _), hpair₁, hXι, hD', ← hz₂Z]
  have hPY : Commute P Y := (hPr.mul_right (hPs.pow_right 2)).mul_right hPr.inv_right
  calc W₄ * γ * P * (s ^ 2 * Y * pairLoop (m + 2) y₂) * r ^ (2 * q)
      = W₄ * γ * (P * (s ^ 2 * Y)) * pairLoop (m + 2) y₂ * r ^ (2 * q) := by group
    _ = W₄ * γ * (s ^ 2 * Y) * P * pairLoop (m + 2) y₂ * r ^ (2 * q) := by
      rw [((hPs.pow_right 2).mul_right hPY).eq]; group
    _ = W₄ * (s * a * s) * Y * (P * pairLoop (m + 2) y₂ * r ^ (2 * q)) := by
      rw [hγ]; simp only [pow_two]; group
    _ = _ := by rw [hbr]; group

/-- The slide over the meridian, exactly. -/
private theorem val_band {W : BraidGroup (m + 2)} (hW : toPerm W = 1)
    {z : BraidGroup (m + 1)} {z' : BraidGroup m} {y : FreeGroup (Fin m)}
    (hzy : z = inclusion m.le_succ z' * FreeGroup.lift (lastLoop m) y) (φ : Fin (m + 3) → ℤ)
    (hzp : toPerm z = 1) :
    V.val (inclusion (m + 2).le_succ W * natGen (m + 3) (m + 1) ^ 2 *
        (natGen (m + 3) (m + 1) * natGen (m + 3) m *
          inclusion (show m + 1 ≤ m + 3 by omega) z *
          (natGen (m + 3) (m + 1) * natGen (m + 3) m)⁻¹)) φ =
      V.val (bandSlid W (doubleLast m z * natGen (m + 2) m ^ (2 * φ (Fin.last (m + 2)))))
        (bandSlidFraming φ) := by
  have hz' : toPerm z' = 1 := toPerm_eq_one_of_inclusion_mul_loop (u := y) (hzy ▸ hzp)
  rw [← val_band_unslid hW hzy φ, ← bandBraid_slide hzy φ, ← V.val_slide,
    slideFraming_band hW hz' y φ]

/-- The deep braid after the slide is, one step deeper, a conjugate of the new one by any braid
that exchanges the last two positions. -/
private theorem band_congr {z₂ : BraidGroup (m + 2)}
    (hz₂ : z₂ ∈ (pureBraidGroup (m + 2)).lowerCentralSeries k) {δ : BraidGroup (m + 4)}
    (hδ : toPerm δ = toPerm (natGen (m + 4) (m + 2))) :
    natGen (m + 4) m * natGen (m + 4) (m + 1) * natGen (m + 4) m *
        (natGen (m + 4) (m + 1) * natGen (m + 4) (m + 2) * natGen (m + 4) m *
          natGen (m + 4) (m + 1) * inclusion (show m + 2 ≤ m + 4 by omega) z₂ *
          (natGen (m + 4) (m + 1) * natGen (m + 4) (m + 2) * natGen (m + 4) m *
            natGen (m + 4) (m + 1))⁻¹) *
        (natGen (m + 4) m * natGen (m + 4) (m + 1) * natGen (m + 4) m)⁻¹ *
      (δ * inclusion (show m + 3 ≤ m + 4 by omega) (natGen (m + 3) (m + 1) *
        inclusion (m + 2).le_succ z₂ * (natGen (m + 3) (m + 1))⁻¹) * δ⁻¹)⁻¹ ∈
      (pureBraidGroup (m + 4)).lowerCentralSeries (k + 1) := by
  set a₃ := natGen (m + 3) m
  set s₃ := natGen (m + 3) (m + 1)
  set ι₄ := inclusion (show m + 3 ≤ m + 4 by omega) with hι₄
  set a := natGen (m + 4) m
  set s := natGen (m + 4) (m + 1)
  set r := natGen (m + 4) (m + 2)
  have hιs : ι₄ s₃ = s := inclusion_natGen _ (show m + 1 < m + 3 - 1 by omega)
  obtain ⟨hbr, hbr', har⟩ : s * a * s = a * s * a ∧ r * s * r = s * r * s ∧ Commute a r :=
    band_relations m
  set R := toPerm r with hR
  set S₁ := toPerm s with hS₁
  set A₁ := toPerm a with hA₁
  have hperm := band_passage (a := A₁) (s := S₁) (r := R)
    (by simpa using congrArg toPerm hbr) (by simpa using congrArg toPerm hbr')
    (by simpa [Commute, SemiconjBy] using congrArg toPerm har.eq)
    (inv_toPerm_natGen (by omega)).2 (inv_toPerm_natGen (by omega)).2
  set Z := inclusion (show m + 2 ≤ m + 4 by omega) z₂ with hZdef
  have hZr : Commute Z r := inclusion_commute_natGen _ le_rfl _
  have hZmem : Z ∈ (pureBraidGroup (m + 4)).lowerCentralSeries k :=
    inclusion_mem_lowerCentralSeries _ hz₂
  set D := s₃ * inclusion (m + 2).le_succ z₂ * s₃⁻¹ with hD
  set Γ := s * r * a * s with hΓ
  set D' := Γ * Z * Γ⁻¹ with hD'
  have hp : toPerm (a * s * a * Γ) = toPerm (δ * s * r) := by
    simp only [hΓ, map_mul, ← hR, ← hS₁, ← hA₁, hδ]
    exact hperm.1
  have h := conj_congr_lowerCentralSeries hp hZmem
  have hD4 : ι₄ D = s * Z * s⁻¹ := by
    rw [← hιs]
    simp only [hD, map_mul, map_inv, hZdef, hι₄, inclusion_inclusion]
  convert h using 1
  rw [hD', hD4]
  calc a * s * a * (Γ * Z * Γ⁻¹) * (a * s * a)⁻¹ * (δ * (s * Z * s⁻¹) * δ⁻¹)⁻¹
      = a * s * a * (Γ * Z * Γ⁻¹) * (a * s * a)⁻¹ *
          (δ * s * (Z * r) * r⁻¹ * s⁻¹ * δ⁻¹)⁻¹ := by group
    _ = _ := by rw [hZr.eq]; group

/-- After the slide the clasp comes before or after the meridian. -/
private theorem val_bandSlid (hV : V.Negligible (k + 1)) {W z₂ : BraidGroup (m + 2)}
    (hW : W ∈ pureBraidGroup (m + 2))
    (hz₂ : z₂ ∈ (pureBraidGroup (m + 2)).lowerCentralSeries k) (φ : Fin (m + 3) → ℤ) :
    Associated (V.val (bandSlid W z₂) (bandSlidFraming φ))
      (V.val (inclusion (m + 2).le_succ W * natGen (m + 3) m ^ 2 *
        natGen (m + 3) (m + 1) ^ 2 * (natGen (m + 3) (m + 1) *
        inclusion (m + 2).le_succ z₂ * (natGen (m + 3) (m + 1))⁻¹)) (bandFraming φ)) ∧
    Associated (V.val (bandSlid W z₂) (bandSlidFraming φ))
      (V.val (inclusion (m + 2).le_succ W * natGen (m + 3) (m + 1) ^ 2 *
      natGen (m + 3) m ^ 2 * (natGen (m + 3) (m + 1) *
      inclusion (m + 2).le_succ z₂ * (natGen (m + 3) (m + 1))⁻¹)) (bandFraming φ)) := by
  set a₃ := natGen (m + 3) m with ha₃
  set s₃ := natGen (m + 3) (m + 1) with hs₃
  set W₃ := inclusion (m + 2).le_succ W
  have hW1 : toPerm W₃ = 1 := toPerm_inclusion _ _ (MonoidHom.mem_ker.1 hW)
  set ι₄ := inclusion (show m + 3 ≤ m + 4 by omega) with hι₄
  set a := natGen (m + 4) m
  set s := natGen (m + 4) (m + 1) with hs
  set r := natGen (m + 4) (m + 2) with hr
  have hιa : ι₄ a₃ = a := inclusion_natGen _ (show m < m + 3 - 1 by omega)
  have hιs : ι₄ s₃ = s := inclusion_natGen _ (show m + 1 < m + 3 - 1 by omega)
  set W₄ := inclusion (show m + 2 ≤ m + 4 by omega) W
  have hWr : Commute W₄ r := inclusion_commute_natGen _ le_rfl _
  have hιW : ι₄ W₃ = W₄ := inclusion_inclusion _ _ W
  obtain ⟨hbr, hbr', har⟩ : s * a * s = a * s * a ∧ r * s * r = s * r * s ∧ Commute a r :=
    band_relations m
  set D := s₃ * inclusion (m + 2).le_succ z₂ * s₃⁻¹
  have hDk : D ∈ (pureBraidGroup (m + 3)).lowerCentralSeries k :=
    conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries _ hz₂) _
  have hDp : toPerm D = 1 := MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure k _ hDk)
  set R := toPerm r with hR
  set S₁ := toPerm s with hS₁
  set A₁ := toPerm a with hA₁
  have hinv : R⁻¹ = R ∧ S₁⁻¹ = S₁ :=
    ⟨(inv_toPerm_natGen (by omega)).1, (inv_toPerm_natGen (by omega)).1⟩
  have hperm := band_passage (a := A₁) (s := S₁) (r := R)
    (by simpa using congrArg toPerm hbr) (by simpa using congrArg toPerm hbr')
    (by simpa [Commute, SemiconjBy] using congrArg toPerm har.eq)
    (inv_toPerm_natGen (by omega)).2 (inv_toPerm_natGen (by omega)).2
  have hP₄ : toPerm W₄ = 1 := toPerm_inclusion _ _ (MonoidHom.mem_ker.1 hW)
  have hιD : toPerm (ι₄ D) = 1 := toPerm_inclusion _ _ hDp
  set φ' := bandFraming φ
  set χ : Fin (m + 4) → ℤ := Fin.snoc φ' (φ' ⟨m, by omega⟩)
  set Y := r * s ^ 2 * r⁻¹ with hY
  have hYp : toPerm Y = 1 := by
    rw [hY, map_mul, map_mul, map_inv, hs, toPerm_natGen_sq, mul_one, mul_inv_cancel]
  set D' := s * r * a * s * inclusion (show m + 2 ≤ m + 4 by omega) z₂ * (s * r * a * s)⁻¹
  have hD'k : D' ∈ (pureBraidGroup (m + 4)).lowerCentralSeries k :=
    conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries _ hz₂) _
  set J := a * s * a * D' * (a * s * a)⁻¹ with hJ
  have hWp : toPerm (a₃ ^ 2) = 1 ∧ toPerm (s₃ ^ 2) = 1 :=
    ⟨toPerm_natGen_sq _ _, toPerm_natGen_sq _ _⟩
  rw [show bandSlid W z₂ = W₄ * (a * s * a) * Y * D' from rfl,
    show bandSlidFraming φ = χ ∘ R from rfl]
  constructor
  · have h₁ : Associated (V.val (W₄ * (a * s * a) * Y * D') (χ ∘ toPerm r))
        (V.val (W₄ * (a * s * a) * D' * Y) (χ ∘ toPerm r)) := by
      simpa using (hV.comm (W₄ * (a * s * a)) 1 (x := D') hD'k (MonoidHom.mem_ker.2 hYp) _).symm
    have h₂ := hV.congr W₄ ((a * s * a) * Y) (x := J) (band_congr hz₂ hR.symm) (χ ∘ toPerm r)
    rw [show W₄ * (a * s * a) * D' * Y = W₄ * J * ((a * s * a) * Y) by rw [hJ]; group] at h₁
    refine h₁.trans (h₂.trans ?_)
    set Q₁ := s₃⁻¹ * (a₃ * s₃ ^ 2 * W₃ * D * a₃) * s₃ with hQ₁
    set g₁ := W₄ * (r * ι₄ D * r⁻¹) * a * s * r * s with hg₁
    have hQ : (r * g₁)⁻¹ *
        (r * (W₄ * (r * ι₄ D * r⁻¹) * (a * s * a * Y)) * r⁻¹) * (r * g₁) =
        stabilization (m + 2).succ_pos Q₁ true := by
      rw [stabilization, cond_true,
        show σ (⟨(m + 2).succ - 1, by omega⟩ : Fin (m + 4 - 1)) = r from
          (natGen_of_lt (show m + 2 < m + 4 - 1 by omega)).symm,
        show inclusion (m + 2).succ.le_succ Q₁ = ι₄ Q₁ from rfl, hQ₁]
      simp only [map_mul, map_inv, map_pow, hιW, hιa, hιs]
      calc (r * g₁)⁻¹ * (r * (W₄ * (r * ι₄ D * r⁻¹) * (a * s * a * Y)) * r⁻¹) * (r * g₁)
          = s⁻¹ * ((r⁻¹ * a) * r * s ^ 2 * (r⁻¹ * W₄ * r) * ι₄ D * (r⁻¹ * a * r)) *
              (r⁻¹ * s * r) * s := by rw [hg₁, hY]; group
        _ = s⁻¹ * (a * s ^ 2 * W₄ * ι₄ D * a) * (s * r * s⁻¹) * s := by
          rw [har.symm.inv_left.eq, show r⁻¹ * W₄ * r = W₄ by rw [mul_assoc, hWr.eq]; group,
            (conj_of_braid hbr').2]
          group
        _ = _ := by group
    rw [← V.val_conj_comp, val_band_stabilisation φ' (g := W₃ * D * a₃ * s₃) hQ ?_ ?_]
    · rw [show V.val Q₁ (φ' ∘ toPerm (W₃ * D * a₃ * s₃)) =
          V.val (W₃ * D * (a₃ ^ 2 * s₃ ^ 2)) φ' by
        rw [← V.val_conj (W₃ * D * (a₃ ^ 2 * s₃ ^ 2)) (W₃ * D * a₃ * s₃) φ', hQ₁]
        simp only [pow_two]
        group]
      have h := hV.comm W₃ 1 hDk
        (y := a₃ ^ 2 * s₃ ^ 2) (MonoidHom.mem_ker.2 (by rw [map_mul, hWp.1, hWp.2, one_mul])) φ'
      rwa [mul_one, mul_one, ← mul_assoc W₃ (a₃ ^ 2)] at h
    · simp only [hg₁, ← hι₄, ← hr, map_mul, map_inv, hιW, hιa, hιs, hP₄, hιD, ← hR, ← hS₁,
        ← hA₁, one_mul,
        mul_one, mul_inv_cancel]
      exact hperm.2
    · rw [map_mul, map_mul, map_mul, hW1, hDp, one_mul, one_mul, Equiv.Perm.mul_apply]
      refine Fin.ext ?_
      rw [ha₃, hs₃, toPerm_natGen_val (by omega),
      toPerm_natGen_val (by omega), Fin.val_last]
      dsimp only
      split_ifs <;> omega
  · set Y' := r⁻¹ * s ^ 2 * r with hY'
    have hflip : a * s * a * Y = Y' * (a * s * a) := band_flip hbr hbr' har
    have hY'p : toPerm Y' = 1 := by
      rw [hY', map_mul, map_mul, map_inv, hs, toPerm_natGen_sq, mul_one, inv_mul_cancel]
    have h₂ := hV.congr (W₄ * Y') (a * s * a) (x := J)
      (band_congr hz₂ (δ := r⁻¹) (by rw [map_inv, hinv.1])) (χ ∘ toPerm r)
    rw [show W₄ * (a * s * a) * Y * D' = W₄ * Y' * J * (a * s * a) by
      rw [mul_assoc W₄ (a * s * a) Y, hflip, hJ]; group, inv_inv] at *
    refine h₂.trans ?_
    set Q₂ := s₃ * (a₃ * W₃ * s₃ ^ 2 * D * a₃) * s₃⁻¹ with hQ₂
    set g₂ := W₄ * Y' * (r⁻¹ * ι₄ D * r) * a * s * r⁻¹ * s⁻¹ with hg₂
    have hQ : (r * g₂)⁻¹ *
        (r * (W₄ * Y' * (r⁻¹ * ι₄ D * r) * (a * s * a)) * r⁻¹) * (r * g₂) =
        stabilization (m + 2).succ_pos Q₂ true := by
      rw [stabilization, cond_true,
        show σ (⟨(m + 2).succ - 1, by omega⟩ : Fin (m + 4 - 1)) = r from
          (natGen_of_lt (show m + 2 < m + 4 - 1 by omega)).symm,
        show inclusion (m + 2).succ.le_succ Q₂ = ι₄ Q₂ from rfl, hQ₂]
      simp only [map_mul, map_inv, map_pow, hιW, hιa, hιs]
      calc (r * g₂)⁻¹ * (r * (W₄ * Y' * (r⁻¹ * ι₄ D * r) * (a * s * a)) * r⁻¹) * (r * g₂)
          = s * ((r * a) * (W₄ * r⁻¹) * s ^ 2 * ι₄ D * (r * a)) * s * r⁻¹ * s⁻¹ := by
            rw [hg₂, hY']; group
        _ = s * (a * (r * W₄ * r⁻¹) * s ^ 2 * ι₄ D * a) * (r * s * r⁻¹) * s⁻¹ := by
          rw [← har.eq]; group
        _ = s * (a * W₄ * s ^ 2 * ι₄ D * a) * (s⁻¹ * r * s) * s⁻¹ := by
          rw [show r * W₄ * r⁻¹ = W₄ by rw [← hWr.eq, mul_inv_cancel_right],
            (conj_of_braid hbr').1]
        _ = _ := by group
    rw [← V.val_conj_comp, val_band_stabilisation φ' (g := W₃ * s₃ ^ 2 * D * a₃ * s₃⁻¹) hQ ?_ ?_]
    · rw [show V.val Q₂ (φ' ∘ toPerm (W₃ * s₃ ^ 2 * D * a₃ * s₃⁻¹)) =
          V.val (W₃ * s₃ ^ 2 * D * a₃ ^ 2) φ' by
        rw [← V.val_conj (W₃ * s₃ ^ 2 * D * a₃ ^ 2) (W₃ * s₃ ^ 2 * D * a₃ * s₃⁻¹) φ', hQ₂]
        simp only [pow_two]
        group]
      simpa using hV.comm (W₃ * s₃ ^ 2) 1 hDk (y := a₃ ^ 2) (MonoidHom.mem_ker.2 hWp.1) φ'
    · simp only [hg₂, ← hι₄, ← hr, map_mul, map_inv,
        show toPerm (ι₄ (s₃ ^ 2)) = 1 from toPerm_inclusion _ _
        hWp.2, hιW, hιa, hιs, hP₄, hY'p, hιD, ← hR, ← hS₁,
        ← hA₁, one_mul, mul_one, hinv.1, hinv.2,
        show R * R = 1 from (inv_toPerm_natGen (by omega)).2]
      exact hperm.2
    · rw [map_mul, map_mul, map_mul, map_mul, hW1, hDp, hWp.2, one_mul, one_mul, one_mul,
        Equiv.Perm.mul_apply, map_inv]
      refine Fin.ext ?_
      rw [ha₃, hs₃, natGen_of_lt (show m + 1 < m + 3 - 1 by omega), toPerm_σ, Equiv.swap_inv,
        ← toPerm_σ, ← natGen_of_lt, toPerm_natGen_val (by omega),
      toPerm_natGen_val (by omega), Fin.val_last]
      dsimp only
      split_ifs <;> omega

/-- The strand before a leaf slides over its meridian: up to units the clasp of the two comes
before or after the meridian, and one deep braid takes the place of the old one. -/
theorem Negligible.exists_band (hV : V.Negligible (k + 1)) {c : BraidGroup (m + 3)}
    {S : Finset (Fin (m + 3))} (hS : ∀ p ∈ S, (p : ℕ) ≠ m ∧ (p : ℕ) ≠ m + 1)
    (hc : c ∈ supported k S) (φ : Fin (m + 3) → ℤ) (hu : k = 0 ∨ φ (Fin.last (m + 2)) = 0) :
    ∃ D ∈ (pureBraidGroup (m + 3)).lowerCentralSeries k,
      ∀ W ∈ pureBraidGroup (m + 2),
        Associated (V.val (inclusion (m + 2).le_succ W * natGen (m + 3) (m + 1) ^ 2 * c) φ)
            (V.val (inclusion (m + 2).le_succ W * natGen (m + 3) m ^ 2 *
              natGen (m + 3) (m + 1) ^ 2 * D) (bandFraming φ)) ∧
          Associated (V.val (inclusion (m + 2).le_succ W * natGen (m + 3) (m + 1) ^ 2 * c) φ)
            (V.val (inclusion (m + 2).le_succ W * natGen (m + 3) (m + 1) ^ 2 *
              natGen (m + 3) m ^ 2 * D) (bandFraming φ)) := by
  -- the deep braid brought to the first `m + 1` strands
  obtain ⟨z, hz, hcz⟩ := exists_conj_inclusion_of_mem_supported (m := m + 1)
    (show m + 1 ≤ m + 3 by omega) (g := natGen (m + 3) (m + 1) * natGen (m + 3) m)
    (fun p hp => by
      obtain ⟨h₁, h₂⟩ := hS p hp
      by_cases hpm : (p : ℕ) < m
      · refine ⟨⟨p, by omega⟩, Fin.ext ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, toPerm_natGen_val (by omega),
      toPerm_natGen_val (by omega), Fin.val_castLE]
        dsimp only
        split_ifs <;> omega
      · refine ⟨Fin.last m, Fin.ext ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, toPerm_natGen_val (by omega),
      toPerm_natGen_val (by omega), Fin.val_castLE,
          Fin.val_last]
        split_ifs <;> omega) hc
  have hzp := MonoidHom.mem_ker.1 (lowerCentralSeries_le_pure k _ hz)
  obtain ⟨z', y, hzy⟩ := exists_eq_inclusion_mul_loop
    (show toPerm z (Fin.last m) = Fin.last m by rw [hzp]; rfl)
  set q := φ (Fin.last (m + 2)) with hq
  set z₂ := doubleLast m z * natGen (m + 2) m ^ (2 * q) with hz₂def
  have hz₂ : z₂ ∈ (pureBraidGroup (m + 2)).lowerCentralSeries k := by
    refine mul_mem (doubleLast_mem_lowerCentralSeries hz) ?_
    rcases hu with rfl | hu
    · rw [Subgroup.lowerCentralSeries_zero]
      exact MonoidHom.mem_ker.2 (by
        rw [zpow_mul, map_zpow, zpow_ofNat, toPerm_natGen_sq, one_zpow])
    · rw [hu, mul_zero, zpow_zero]; exact one_mem _
  refine ⟨natGen (m + 3) (m + 1) * inclusion (m + 2).le_succ z₂ * (natGen (m + 3) (m + 1))⁻¹,
    conj_mem_lowerCentralSeries (inclusion_mem_lowerCentralSeries _ hz₂) _, fun W hW => ?_⟩
  have he : Associated
      (V.val (inclusion (m + 2).le_succ W * natGen (m + 3) (m + 1) ^ 2 * c) φ)
      (V.val (bandSlid W z₂) (bandSlidFraming φ)) := by
    rw [hz₂def, hq, ← val_band (MonoidHom.mem_ker.1 hW) hzy φ hzp]
    simpa using hV.congr (inclusion (m + 2).le_succ W * natGen (m + 3) (m + 1) ^ 2) 1 hcz φ
  obtain ⟨h₁, h₂⟩ := val_bandSlid hV hW hz₂ φ
  exact ⟨he.trans h₁, he.trans h₂⟩

end SurgeryValuation

end Canon.BraidGroup

end
