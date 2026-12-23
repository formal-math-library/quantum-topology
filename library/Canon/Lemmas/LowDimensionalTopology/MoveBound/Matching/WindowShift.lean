/-
Parallel tiles move in parallel to their neighbours.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Breaks

/-!
# Parallel tiles move in parallel

A change of flags *transports* kinds with a sign when it takes good flags to good ones and takes the
flags of one kind between two good ones to one kind, multiplying the differences of heights by the
sign.  The changes of the end and of the side do so with the sign `-1`.  So the step to a
neighbouring tile, a turn around a point between two transports, takes good tiles of one kind to
good tiles of one kind at the same distance, unless a break lies between them.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.Transports`: respecting the kinds.

## Main results

* `LowDimensionalTopology.Matching.Sheet.transports_saddleSide`, `transports_endTurn`: the two changes.
* `LowDimensionalTopology.Matching.Sheet.shift_or_exists_mem_turnBreaks`: **the step to a neighbour**.
-/

namespace LowDimensionalTopology.Matching

open Equiv Finset

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R) [NeZero n]

/-- The change takes good flags to good ones and respects kinds between good flags, with the
differences of heights multiplied by `σ`. -/
def Transports (f : S.Saddle → S.Saddle) (σ : ℤ) : Prop :=
  (∀ u, S.IsGood u → S.IsGood (f u)) ∧ ∀ u v w : S.Saddle, S.IsGood u → S.IsGood v →
    S.tileKind v.1 = S.tileKind u.1 → S.tileKind w.1 = S.tileKind u.1 →
    min (S.height u.1) (S.height v.1) ≤ S.height w.1 →
    S.height w.1 ≤ max (S.height u.1) (S.height v.1) →
      S.tileKind (f w).1 = S.tileKind (f u).1 ∧
        S.height (f w).1 - S.height (f u).1 = σ * (S.height w.1 - S.height u.1)

variable {S}

/-- Doing nothing transports. -/
theorem transports_id : S.Transports id 1 :=
  ⟨fun _ h => h, fun _ _ _ _ _ _ hw _ _ => ⟨hw, (one_mul _).symm⟩⟩

/-- One transport after another. -/
theorem Transports.comp {f g : S.Saddle → S.Saddle} {σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hg : S.Transports g τ) (hf : S.Transports f σ) : S.Transports (g ∘ f) (σ * τ) := by
  refine ⟨fun u hu => hg.1 _ (hf.1 u hu), fun u v w hu hv hkv hkw h₁ h₂ => ?_⟩
  obtain ⟨kv, ev⟩ := hf.2 u v v hu hv hkv hkv (min_le_right _ _) (le_max_right _ _)
  obtain ⟨kw, ew⟩ := hf.2 u v w hu hv hkv hkw h₁ h₂
  obtain ⟨k, e⟩ := hg.2 (f u) (f v) (f w) (hf.1 u hu) (hf.1 v hv) kv kw
    (by rcases hσ with rfl | rfl <;> omega) (by rcases hσ with rfl | rfl <;> omega)
  exact ⟨k, by rw [Function.comp_apply, Function.comp_apply, e, ew]; ring⟩

/-- The change of the end transports. -/
theorem transports_endTurn (hS : S.NoGapChord) : S.Transports S.endTurn (-1) := by
  refine ⟨fun u hu => hu.endTurn, fun u v w hu _ _ hw _ _ => ⟨tileKind_changeEnd_eq hw, ?_⟩⟩
  obtain ⟨ha, he, -⟩ := tileKind_eq_iff.1 hw
  have := height_changeEnd hS hu.isTile.1 hu.isTile.2.1 ha he
  simp only [Sheet.endTurn, Perm.subtypePerm_apply]
  omega

/-- The change of the side transports. -/
theorem transports_saddleSide (hS : S.NoGapChord) : S.Transports S.saddleSide (-1) := by
  refine ⟨fun u hu => hu.saddleSide, fun u v w hu hv hkv hkw h₁ h₂ => ?_⟩
  have ha := (tileKind_eq_iff.1 hkw).1
  have e₁ := height_changeSide hu.isTile.1
  have e₂ := height_changeSide (hu.isTile.1.of_site ha.2.2)
  have e₃ := height_changeSide hv.isTile.1
  simp only [Sheet.saddleSide, Perm.subtypePerm_apply]
  refine ⟨tileKind_of_between hS hu.saddleSide.isTile (hu.tileKind_saddleSide_eq hv hkv)
    ha.changeSide ?_ ?_, by omega⟩
  all_goals simp only [Sheet.saddleSide, Perm.subtypePerm_apply]
  all_goals omega

omit [NeZero n] in
/-- The turn within a polygon is the change of the side and then of the end. -/
theorem coe_polyTurn : ⇑S.polyTurn = S.endTurn ∘ S.saddleSide :=
  rfl

omit [NeZero n] in
/-- The turn back within a polygon is the change of the end and then of the side. -/
theorem coe_polyTurn_symm : ⇑S.polyTurn.symm = S.saddleSide ∘ S.endTurn := by
  funext u
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  simp [Sheet.polyTurn, Sheet.saddleSide, Sheet.endTurn, S.isBorderedSurface.invol₀,
    S.isBorderedSurface.invol₁]

/-- The turn within a polygon transports. -/
theorem transports_polyTurn (hS : S.NoGapChord) : S.Transports S.polyTurn 1 := by
  rw [coe_polyTurn]
  exact (transports_endTurn hS).comp (Or.inr rfl) (transports_saddleSide hS)

/-- The turn back within a polygon transports. -/
theorem transports_polyTurn_symm (hS : S.NoGapChord) : S.Transports S.polyTurn.symm 1 := by
  rw [coe_polyTurn_symm]
  exact (transports_saddleSide hS).comp (Or.inr rfl) (transports_endTurn hS)

/-- Turning around an interior point keeps the height. -/
theorem height_pointTurn {u : S.Saddle} (h : S.IsInner u.1) :
    S.height (S.pointTurn u).1 = S.height u.1 := by
  obtain ⟨m, -, hm, -⟩ := exists_returnTo S.flagTurn (fun x => ¬ S.InBigon x) u
  rw [show (S.pointTurn u).1 = S.flagTurn^[m] u.1 from hm]
  have key : ∀ j, S.IsInner (S.flagTurn^[j] u.1) ∧
      S.height (S.flagTurn^[j] u.1) = S.height u.1 := fun j => by
    induction j with
    | zero => exact ⟨h, rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(flagTurn_spec ih.1).1, (flagTurn_spec ih.1).2.1.trans ih.2⟩
  exact (key m).2

/-- Between two flags of one kind the turns around the points agree, or there is a break. -/
theorem tileKind_pointTurn_or_exists (hS : S.NoGapChord) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    {u v : S.Saddle} {d : ℕ} (hu : S.IsTile u.1) (hF : S.IsTile (S.pointTurn u).1)
    (hk : S.tileKind v.1 = S.tileKind u.1) (hh : S.height v.1 = S.height u.1 + δ * d) :
    S.tileKind (S.pointTurn v).1 = S.tileKind (S.pointTurn u).1 ∨
      ∃ w ∈ S.turnBreaks δ, S.tileKind w.1 = S.tileKind u.1 ∧
        ∃ j : ℕ, j < d ∧ S.height w.1 = S.height u.1 + δ * j := by
  induction d generalizing v with
  | zero =>
    left
    have := eq_of_height_eq hu.1 (tileKind_eq_iff.1 hk).1 (by simpa using hh)
    rw [Subtype.ext this]
  | succ d ih =>
    obtain ⟨w, hwa, hwh⟩ := exists_height_eq hu.1 (tileKind_eq_iff.1 hk).1
      (j := S.height u.1 + δ * d)
      (by rcases hδ with rfl | rfl <;> omega) (by rcases hδ with rfl | rfl <;> omega)
    have hwk : S.tileKind w = S.tileKind u.1 := tileKind_of_between hS hu hk hwa
      (by rcases hδ with rfl | rfl <;> omega) (by rcases hδ with rfl | rfl <;> omega)
    have hwb : ¬ S.InBigon w := fun hb =>
      u.2 (InBigon.of_tileKind hS (hu.of_tileKind hwk) hb hwk.symm)
    rcases ih (v := ⟨w, hwb⟩) hwk hwh with h | ⟨t, ht, htk, j, hj, hjh⟩
    · by_cases hv : S.tileKind (S.pointTurn v).1 = S.tileKind (S.pointTurn u).1
      · exact Or.inl hv
      · refine Or.inr ⟨⟨w, hwb⟩, ⟨hu.of_tileKind hwk, hF.of_tileKind h, v, hk.trans hwk.symm,
          ?_, fun e => hv (e.trans h)⟩, hwk, d, d.lt_succ_self, hwh⟩
        rw [hh]
        show _ = S.height w + δ
        rw [hwh]
        push_cast
        ring
    · exact Or.inr ⟨t, ht, htk, j, by omega, hjh⟩

/-- **The step to a neighbour.** A turn around a point between two transports takes good flags of
one kind to good flags of one kind with the same difference of heights, unless a break lies
between them. -/
theorem shift_or_exists_mem_turnBreaks (hS : S.NoGapChord) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    {β β' α : S.Saddle → S.Saddle} (hβ : S.Transports β δ) (hβ' : S.Transports β' δ)
    (hinv : ∀ u, β' (β u) = u) (hinv' : ∀ u, β (β' u) = u) (hα : S.Transports α δ)
    {u v : S.Saddle} (hu : S.IsGood u) (hv : S.IsGood v) (hk : S.tileKind v.1 = S.tileKind u.1)
    (hle : S.height u.1 ≤ S.height v.1) (hFu : S.IsGood (S.pointTurn (β u)))
    (hFv : S.IsGood (S.pointTurn (β v))) :
    (S.tileKind (α (S.pointTurn (β v))).1 = S.tileKind (α (S.pointTurn (β u))).1 ∧
      S.height (α (S.pointTurn (β v))).1 - S.height (α (S.pointTurn (β u))).1 =
        S.height v.1 - S.height u.1) ∨
    ∃ w, β w ∈ S.turnBreaks δ ∧ S.tileKind w.1 = S.tileKind u.1 ∧
      S.height u.1 ≤ S.height w.1 ∧ S.height w.1 < S.height v.1 := by
  obtain ⟨kv, ev⟩ := hβ.2 u v v hu hv hk hk (min_le_right _ _) (le_max_right _ _)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, S.height v.1 - S.height u.1 = d :=
    ⟨(S.height v.1 - S.height u.1).toNat, by omega⟩
  have hgU := hβ.1 u hu
  rw [hd] at ev
  rcases tileKind_pointTurn_or_exists hS hδ (d := d) hgU.isTile hFu.isTile kv (by omega) with
    h | ⟨w, hw, hwk, j, hj, hjh⟩
  · left
    obtain ⟨ka, ea⟩ := hα.2 _ _ _ hFu hFv h h (min_le_right _ _) (le_max_right _ _)
    refine ⟨ka, ?_⟩
    rw [ea, height_pointTurn (hβ.1 v hv).isTile.1, height_pointTurn hgU.isTile.1, hd, ev,
      ← mul_assoc]
    rcases hδ with rfl | rfl <;> simp
  · right
    obtain ⟨k', e'⟩ := hβ'.2 (β u) (β v) w hgU (hβ.1 v hv) kv hwk
      (by rcases hδ with rfl | rfl <;> omega) (by rcases hδ with rfl | rfl <;> omega)
    rw [hinv] at k' e'
    refine ⟨β' w, by rwa [hinv'], k', ?_, ?_⟩ <;> rcases hδ with rfl | rfl <;> omega

end Sheet

end LowDimensionalTopology.Matching
