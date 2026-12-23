/-
Contracting a chord inside one gap.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Band
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Erase

/-!
# Contraction

When some level joins two interior points of one gap, an innermost such chord can be copied to
every level by bands, and then the two points carry a sphere that can be left out.  So a lightest
surface of discs and spheres joins no two interior points of one gap.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.IsMinimal`: lightest among the surfaces of discs and spheres.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_weight_add_two_le_of_gap_chord`: the contraction.
* `LowDimensionalTopology.Matching.Sheet.IsMinimal.mate_inl_ne`: no chord inside a gap.
-/

namespace LowDimensionalTopology.Matching

variable {n : ℕ} {R : Rim n}

namespace Rim

variable (R)

/-- A point between two interior points of one gap is an interior point of that gap. -/
theorem exists_inl_of_between {g : Fin n} {i j : ℤ} {p : Point n}
    (h₁ : R.key (.inl (g, i)) < R.key p) (h₂ : R.key p < R.key (.inl (g, j))) :
    ∃ l, p = .inl (g, l) ∧ i < l ∧ l < j := by
  rcases p with ⟨a, l⟩ | ⟨a, l⟩ <;>
    simp only [Rim.key, Prod.Lex.toLex_lt_toLex] at h₁ h₂
  · obtain rfl : a = g := Fin.ext (by omega)
    exact ⟨l, rfl, by omega, by omega⟩
  · omega

end Rim

namespace Sheet

variable {S : Sheet R}

/-- The surface is as light as a surface of discs and spheres can be. -/
def IsMinimal (S : Sheet R) : Prop :=
  S.IsSpherical ∧ ∀ S' : Sheet R, S'.IsSpherical → S.weight ≤ S'.weight

/-- Some surface of discs and spheres is lightest. -/
theorem exists_isMinimal (h : ∃ S : Sheet R, S.IsSpherical) : ∃ S : Sheet R, S.IsMinimal := by
  classical
  have hex : ∃ w, ∃ S : Sheet R, S.IsSpherical ∧ S.weight = w :=
    h.elim fun S hS => ⟨_, S, hS, rfl⟩
  obtain ⟨S, hS, hw⟩ := Nat.find_spec hex
  exact ⟨S, hS, fun S' hS' => hw ▸ Nat.find_min' hex ⟨S', hS', rfl⟩⟩

/-- Two points of one gap with none of the surface between them may be joined by a band. -/
theorem canBand_of_adjacent {g : Fin n} {i j : ℤ} (hi : (g, i) ∈ S.pts) (hj : (g, j) ∈ S.pts)
    (hij : i < j) (hgap : ∀ l, (g, l) ∈ S.pts → ¬ (i < l ∧ l < j)) {k : ZMod n}
    (hne : S.mate k (.inl (g, i)) ≠ .inl (g, j)) :
    S.CanBand k (.inl (g, i)) (.inl (g, j)) := by
  have ha : (.inl (g, i) : Point n) ∈ R.levelPts S.pts k := (R.inl_mem_levelPts S.pts k).2 hi
  have hb : (.inl (g, j) : Point n) ∈ R.levelPts S.pts k := (R.inl_mem_levelPts S.pts k).2 hj
  have hout : ∀ q ∈ R.levelPts S.pts k, q ≠ .inl (g, i) → q ≠ .inl (g, j) →
      R.side (.inl (g, i)) (.inl (g, j)) q = false := by
    intro q hq hqa hqb
    rw [Bool.eq_false_iff, Ne, R.side_eq_true_iff hqa hqb]
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> obtain ⟨l, rfl, hl⟩ := R.exists_inl_of_between h₁ h₂
    · exact hgap l ((R.inl_mem_levelPts S.pts k).1 hq) hl
    · omega
  have hxb : S.mate k (.inl (g, j)) ≠ .inl (g, i) := fun e => hne (by
    rw [← e, S.mate_mate k _ hb])
  refine ⟨ha, hb, R.meets_inl _, R.meets_inl _, ?_, hne, fun q hq h₁ h₂ h₃ h₄ => ?_, ?_⟩
  · simp [hij.ne]
  · rw [hout q hq h₁ h₂, hout _ (S.mate_mem k q hq) (fun e => h₃ ?_) fun e => h₄ ?_] <;>
      rw [← e, S.mate_mate k q hq]
  · rw [hout _ (S.mate_mem k _ ha) (S.mate_ne k _ ha) hne,
      hout _ (S.mate_mem k _ hb) hxb (S.mate_ne k _ hb)]

/-- The chord between two neighbours of one gap spreads to any number of following levels. -/
theorem exists_spread [NeZero n] (hS : S.IsSpherical) {g : Fin n} {i j : ℤ}
    (hi : (g, i) ∈ S.pts) (hj : (g, j) ∈ S.pts) (hij : i < j)
    (hgap : ∀ l, (g, l) ∈ S.pts → ¬ (i < l ∧ l < j)) {k : ZMod n}
    (hk : S.mate k (.inl (g, i)) = .inl (g, j)) (m : ℕ) :
    ∃ S' : Sheet R, S'.pts = S.pts ∧ S'.IsSpherical ∧ S'.mate k = S.mate k ∧
      (∀ t, ∀ q ∈ R.levelPts S.pts t, q ≠ .inl (g, i) → q ≠ .inl (g, j) →
        S.mate t q ≠ .inl (g, i) → S.mate t q ≠ .inl (g, j) → S'.mate t q = S.mate t q) ∧
      (∀ t, (∀ u ≤ m, t ≠ k + u) → S'.mate t = S.mate t) ∧
      (∀ u ≤ m, S.mate (k + u) (.inl (g, i)) ≠ .inl (g, j) →
        S'.mate (k + u) (S.mate (k + u) (.inl (g, i))) = S.mate (k + u) (.inl (g, j))) ∧
      ∀ u ≤ m, S'.mate (k + u) (.inl (g, i)) = .inl (g, j) := by
  induction m with
  | zero => exact ⟨S, rfl, hS, rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ => rfl,
      fun u hu e => absurd (by simpa [Nat.le_zero.1 hu] using hk) e,
      fun u hu => by simpa [Nat.le_zero.1 hu] using hk⟩
  | succ m ih =>
    obtain ⟨T, hpts, hT, hfix, hkeep, hfar, hjoin, hall⟩ := ih
    by_cases hc : T.mate (k + (m + 1 : ℕ)) (.inl (g, i)) = .inl (g, j)
    · refine ⟨T, hpts, hT, hfix, hkeep, fun t ht => hfar t fun u hu => ht u (hu.trans m.le_succ),
        fun u hu he => ?_, fun u hu => (Nat.le_succ_iff.1 hu).elim (hall u) (fun e => e ▸ hc)⟩
      by_cases hnew : ∀ v ≤ m, (k + u : ZMod n) ≠ k + v
      · obtain rfl : u = m + 1 := (Nat.le_succ_iff.1 hu).resolve_left fun h => hnew u h rfl
        exact absurd (by rw [← hfar _ hnew]; exact hc) he
      · push Not at hnew
        obtain ⟨v, hv, e⟩ := hnew
        rw [e] at he ⊢
        exact hjoin v hv he
    have hiT : (g, i) ∈ T.pts := hpts ▸ hi
    have hjT : (g, j) ∈ T.pts := hpts ▸ hj
    have hb := canBand_of_adjacent hiT hjT hij (hpts ▸ hgap) hc
    set φ : R.Flag T.pts := ⟨(k + (m + 1 : ℕ), .inl (g, i), false), hb.mem_left, hb.meets_left _⟩
    set ψ : R.Flag T.pts := ⟨(k + (m + 1 : ℕ), .inl (g, j), false), hb.mem_right, hb.meets_right _⟩
    have hlevel : (k + (m + 1 : ℕ) : ZMod n) - 1 = k + m := by push_cast; ring
    have hcup : T.changeEnd (R.changeSide T.pts φ) = R.changeSide T.pts ψ := by
      refine Subtype.ext ?_
      simp only [changeEnd_val, Rim.changeSide_val, φ, ψ, Rim.stepFlag, next_symm_inl, hlevel,
        hall m le_rfl]
    have hne : k ≠ k + (m + 1 : ℕ) := fun e => hc (by rw [← e, hfix, hk])
    refine ⟨T.band _ _ _ hb, hpts, isSpherical_band hT hb (φ := φ) (ψ := ψ) rfl rfl hcup,
      (funext fun p => CanBand.bandMate_of_ne fun e => absurd e hne).trans hfix,
      fun t q hq h₁ h₂ h₃ h₄ => ?_, fun t ht => ?_, fun u hu he => ?_, fun u hu => ?_⟩
    · have e := hkeep t q hq h₁ h₂ h₃ h₄
      show T.bandMate _ _ _ t q = _
      rw [CanBand.bandMate_of_ne fun et => ⟨h₁, h₂, fun e' => h₃ ?_, fun e' => h₄ ?_⟩, e]
      all_goals
        rw [← e, e', et]
        first | exact T.mate_mate _ _ hb.mem_left | exact T.mate_mate _ _ hb.mem_right
    · rw [← hfar t fun u hu => ht u (hu.trans m.le_succ)]
      exact funext fun p => CanBand.bandMate_of_ne fun e => absurd e (ht _ le_rfl)
    · show T.bandMate _ _ _ (k + (u : ZMod n)) _ = _
      by_cases e : (k + u : ZMod n) = k + (m + 1 : ℕ)
      · have hold := hfar (k + (m + 1 : ℕ)) fun v hv ev => hc (ev.symm ▸ hall v hv)
        rw [e, ← hold]
        exact hb.bandMate_apply.2.2.1
      · rw [CanBand.bandMate_of_ne fun e' => absurd e' e]
        exact hjoin u ((Nat.le_succ_iff.1 hu).resolve_right fun h => e (by rw [h])) he
    show T.bandMate _ _ _ (k + (u : ZMod n)) (Sum.inl (g, i)) = _
    by_cases he : (k + u : ZMod n) = k + (m + 1 : ℕ)
    · rw [he]; exact hb.bandMate_apply.1
    · rw [CanBand.bandMate_of_ne fun e => absurd e he]
      exact (Nat.le_succ_iff.1 hu).elim (hall u) fun e => absurd (by rw [e]) he

/-- Two neighbours of one gap with a chord between them can be left out. -/
theorem exists_weight_add_two_of_adjacent [NeZero n] (hS : S.IsSpherical) {g : Fin n} {i j : ℤ}
    (hi : (g, i) ∈ S.pts) (hj : (g, j) ∈ S.pts) (hij : i < j)
    (hgap : ∀ l, (g, l) ∈ S.pts → ¬ (i < l ∧ l < j)) {k : ZMod n}
    (hk : S.mate k (.inl (g, i)) = .inl (g, j)) :
    ∃ S' : Sheet R, S'.IsSpherical ∧ S'.pts = S.pts \ {(g, i), (g, j)} ∧
      S'.mate k = S.mate k ∧
      (∀ t, ∀ q ∈ R.levelPts S.pts t, q ≠ .inl (g, i) → q ≠ .inl (g, j) →
        S.mate t q ≠ .inl (g, i) → S.mate t q ≠ .inl (g, j) → S'.mate t q = S.mate t q) ∧
      (∀ t, S.mate t (.inl (g, i)) ≠ .inl (g, j) →
        S'.mate t (S.mate t (.inl (g, i))) = S.mate t (.inl (g, j))) ∧
      S'.weight + 2 = S.weight := by
  obtain ⟨T, hpts, hT, hfix, hkeep, -, hjoin, hall⟩ := exists_spread hS hi hj hij hgap hk n
  have hsub : {(g, i), (g, j)} ⊆ T.pts := by
    rw [hpts]
    exact Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)
  have hX : T.IsClosedPart {(g, i), (g, j)} := by
    refine ⟨hsub, fun l x hx => ?_⟩
    have hl : T.mate l (.inl (g, i)) = .inl (g, j) := by
      have := hall (l - k).val (ZMod.val_lt _).le
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨(g, j), by simp, hl⟩
    · obtain rfl := Finset.mem_singleton.1 hx
      exact ⟨(g, i), by simp, by
        rw [← hl, T.mate_mate l _ ((R.inl_mem_levelPts T.pts l).2 (hpts ▸ hi))]⟩
  refine ⟨T.erase _ hX, isSpherical_erase hT hX, by rw [← hpts], hfix, hkeep,
    fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ : ∃ u ≤ n, k + (u : ZMod n) = t :=
      ⟨(t - k).val, (ZMod.val_lt _).le, by rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩
    exact hjoin u hu ht
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_pair (by simp [hij.ne]), hpts] at hcard
  show (T.pts \ _).card + 2 = _
  rw [hpts]
  exact hcard

/-- Under a chord inside a gap lies one between two neighbours of the gap. -/
theorem exists_adjacent_of_gap_chord {k : ZMod n} {g : Fin n} {i j : ℤ} (hi : (g, i) ∈ S.pts)
    (hj : (g, j) ∈ S.pts) (hij : i < j) (hk : S.mate k (.inl (g, i)) = .inl (g, j)) :
    ∃ l l', (g, l) ∈ S.pts ∧ (g, l') ∈ S.pts ∧ l < l' ∧
      (∀ z, (g, z) ∈ S.pts → ¬ (l < z ∧ z < l')) ∧ S.mate k (.inl (g, l)) = .inl (g, l') := by
  induction hd : (j - i).toNat using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    by_cases hgap : ∀ l, (g, l) ∈ S.pts → ¬ (i < l ∧ l < j)
    · exact ⟨i, j, hi, hj, hij, hgap, hk⟩
    push Not at hgap
    obtain ⟨l, hl, hil, hlj⟩ := hgap
    have ha := (R.inl_mem_levelPts S.pts k).2 hi
    have hq := (R.inl_mem_levelPts S.pts k).2 hl
    obtain ⟨h₁, h₂⟩ := S.noncrossing k _ ha _ hq (by simp [Rim.key, Prod.Lex.toLex_lt_toLex, hil])
      (by simp [hk, Rim.key, Prod.Lex.toLex_lt_toLex, hlj])
    rw [hk] at h₂
    obtain ⟨l', hl', hil', hlj'⟩ := R.exists_inl_of_between h₁ h₂
    have hmem : (g, l') ∈ S.pts := (R.inl_mem_levelPts S.pts k).1 (hl' ▸ S.mate_mem k _ hq)
    rcases lt_trichotomy l l' with hll | hll | hll
    · exact ih _ (by omega) hl hmem hll hl' rfl
    · exact absurd (hll ▸ hl') (S.mate_ne k _ hq)
    · exact ih _ (by omega) hmem hl hll (by rw [← hl', S.mate_mate k _ hq]) rfl

/-- **Contraction.** A chord between two interior points of one gap gives a surface of discs and
spheres with two interior points less, all of them among the old ones. -/
theorem exists_weight_add_two_le_of_gap_chord [NeZero n] (hS : S.IsSpherical) {k : ZMod n}
    {g : Fin n} {i j : ℤ} (hi : (g, i) ∈ S.pts)
    (hk : S.mate k (.inl (g, i)) = .inl (g, j)) :
    ∃ S' : Sheet R, S'.IsSpherical ∧ S'.pts ⊆ S.pts ∧ S'.weight + 2 = S.weight := by
  have ha : (.inl (g, i) : Point n) ∈ R.levelPts S.pts k := (R.inl_mem_levelPts S.pts k).2 hi
  have hj : (g, j) ∈ S.pts := (R.inl_mem_levelPts S.pts k).1 (hk ▸ S.mate_mem k _ ha)
  suffices h : ∀ i j, (g, i) ∈ S.pts → (g, j) ∈ S.pts → i < j →
      S.mate k (.inl (g, i)) = .inl (g, j) →
      ∃ S' : Sheet R, S'.IsSpherical ∧ S'.pts ⊆ S.pts ∧ S'.weight + 2 = S.weight by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact h i j hi hj hij hk
    · exact absurd (hij ▸ hk) (S.mate_ne k _ ha)
    · exact h j i hj hi hij (by rw [← hk, S.mate_mate k _ ha])
  intro i j hi hj hij hk
  obtain ⟨l, l', hl, hl', hll, hgap, hml⟩ := exists_adjacent_of_gap_chord hi hj hij hk
  obtain ⟨S', h₁, h₂, -, -, -, h₃⟩ := exists_weight_add_two_of_adjacent hS hl hl' hll hgap hml
  exact ⟨S', h₁, h₂ ▸ Finset.sdiff_subset, h₃⟩

/-- **A lightest surface has no chord inside a gap.** -/
theorem IsMinimal.mate_inl_ne [NeZero n] (h : S.IsMinimal) {k : ZMod n} {g : Fin n} {i : ℤ}
    (hi : (g, i) ∈ S.pts) (j : ℤ) : S.mate k (.inl (g, i)) ≠ .inl (g, j) := fun e => by
  obtain ⟨S', h₁, -, h₂⟩ := exists_weight_add_two_le_of_gap_chord h.1 hi e
  have := h.2 S' h₁
  omega

end Sheet

end LowDimensionalTopology.Matching
