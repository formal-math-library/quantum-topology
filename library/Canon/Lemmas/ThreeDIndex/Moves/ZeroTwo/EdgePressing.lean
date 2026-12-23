/-
The second pressing of the pillow of a 0–2 move: near the edge whose two copies it joins.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.FacePressing
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.ThinChart

/-!
# Pressing what is left of the pillow near the edge

The pillow of a 0–2 move has been pressed flat but for the lower parts of the columns near
`w = 1 / 2`, which join the two copies of an old edge.  Above them lies half of the tube around one
of the copies.  Stretching the upper parts of the columns and that half of the tube downwards, while
the upper end of the half tube stays where it is, presses the lower parts to their lower ends and
brings the two copies of the edge together.

## Main results

* `SpineCalculus.Pillow.exists_pressing_below`: pressing the lower parts of columns to their lower
  ends.
* `SpineCalculus.Pillow.exists_edge_pressing`: the pressing near the edge, with the points that it
  brings together.
-/

noncomputable section

open Set Topology TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus.Pillow

/-- The map of a column that presses the part below `c` to its lower end and stretches the rest. -/
def stretch (c : ℝ) (h : I) : I :=
  projIcc 0 1 zero_le_one ((h - c) / (1 - c))

/-- Only the part below `c` goes to the lower end. -/
theorem stretch_eq_zero {c : ℝ} (hc : c < 1) {h : I} : stretch c h = 0 ↔ h ≤ c := by
  have : (0 : I) = ⟨0, left_mem_Icc.2 zero_le_one⟩ := rfl
  rw [stretch, this, projIcc_eq_left zero_lt_one, div_nonpos_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩) <;> linarith
  · intro h
    exact .inr ⟨by linarith, by linarith⟩

/-- Above `c` the map is affine. -/
theorem stretch_of_le {c : ℝ} (hc : c < 1) {h : I} (hh : c ≤ h) :
    (stretch c h : ℝ) = (h - c) / (1 - c) := by
  have h1 : 0 < 1 - c := sub_pos.2 hc
  rw [stretch, projIcc_of_mem zero_le_one
    ⟨div_nonneg (sub_nonneg.2 hh) h1.le, (div_le_one h1).2 (by linarith [h.2.2])⟩]

section General

variable {M B : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace B]
  [CompactSpace B]

/-- **Pressing the lower parts of columns to their lower ends.**  Let `φ` fill a part of the space
with columns, injectively and openly over `U` except at the ends of the columns, and with different
lower ends.  A motion of the space through homeomorphisms presses the part below `c b` of each
column `b` to its lower end, and brings no other points together. -/
theorem exists_pressing_below {φ : B × I → M} (hφ : Continuous φ) {U : Set B}
    (hinj : ∀ b ∈ U, ∀ h, 0 < h → h < 1 → ∀ q, φ q = φ (b, h) → q = (b, h))
    (hopen : IsOpen (φ '' (U ×ˢ Ioo 0 1))) (hlow : ∀ b ∈ U, ∀ c ∈ U, φ (b, 0) = φ (c, 0) → b = c)
    {c : B → ℝ} (hc : Continuous c) (hc0 : ∀ b, 0 ≤ c b) (hc1 : ∀ b, c b < 1)
    (hout : ∀ b ∉ U, c b = 0) :
    ∃ H : C(I × M, M), IsPressing H ∧ (∀ b, ∀ h : I, h ≤ c b → H (1, φ (b, h)) = φ (b, 0)) ∧
      ∀ p q, H (1, p) = H (1, q) → p = q ∨
        ∃ b ∈ U, ∃ h k : I, h ≤ c b ∧ k ≤ c b ∧ φ (b, h) = p ∧ φ (b, k) = q := by
  have h0 : ∀ b, stretch (c b) 0 = 0 := fun b => (stretch_eq_zero (hc1 b)).2 (hc0 b)
  have hlt : ∀ b, ∀ h < 1, stretch (c b) h < 1 := fun b h hh => by
    show (stretch (c b) h : ℝ) < 1
    by_cases hk : h ≤ c b
    · rw [(stretch_eq_zero (hc1 b)).2 hk]
      exact zero_lt_one
    · rw [stretch_of_le (hc1 b) (not_le.1 hk).le, div_lt_one (sub_pos.2 (hc1 b))]
      exact sub_lt_sub_right (show (h : ℝ) < 1 from hh) _
  have hm : Continuous fun x : B × I => stretch (c x.1) x.2 :=
    continuous_projIcc.comp (((continuous_subtype_val.comp continuous_snd).sub
      (hc.comp continuous_fst)).div (continuous_const.sub (hc.comp continuous_fst))
      fun x => (sub_pos.2 (hc1 _)).ne')
  obtain ⟨H, h1, h2, h3⟩ := exists_pressing_of_columns hφ hinj hopen hm
    (fun b h k hk => monotone_projIcc _
      (div_le_div_of_nonneg_right (sub_le_sub_right (show (h : ℝ) ≤ k from hk) _)
        (sub_pos.2 (hc1 b)).le)) h0
    (fun b => Subtype.ext ((stretch_of_le (hc1 b) (hc1 b).le).trans
      (div_self (sub_pos.2 (hc1 b)).ne')))
    fun b hb => .inl fun h => Subtype.ext ((stretch_of_le (hc1 b)
      (by rw [hout b hb]; exact h.2.1)).trans (by simp [hout b hb]))
  refine ⟨H, h1, fun b h hh => ?_, fun p q hpq => ?_⟩
  · rw [h2]
    exact congrArg (fun k => φ (b, k)) ((stretch_eq_zero (hc1 b)).2 hh)
  obtain h | ⟨b, hb, h, k, e1, e2, e3⟩ := eq_or_exists_column_of_eq
    (m := fun x => stretch (c x.1) x.2) hinj hlow h0 (fun b _ => hlt b) h2 (h3 1) hpq
  · exact .inl h
  have hhk : h ≤ c b ↔ k ≤ c b := by
    rw [← stretch_eq_zero (hc1 b), ← stretch_eq_zero (hc1 b)]
    exact ⟨e3.symm.trans, e3.trans⟩
  by_cases hk : h ≤ c b
  · exact .inr ⟨b, hb, h, k, hk, hhk.1 hk, e1, e2⟩
  · have e4 := congrArg Subtype.val e3
    change (stretch (c b) h : ℝ) = stretch (c b) k at e4
    rw [stretch_of_le (hc1 b) (not_le.1 hk).le, stretch_of_le (hc1 b)
      (not_le.1 fun h' => hk (hhk.2 h')).le, div_left_inj' (sub_pos.2 (hc1 b)).ne',
      sub_left_inj] at e4
    exact .inl (by rw [← e1, ← e2, Subtype.ext e4])

end General

/-- Far from `w = 1 / 2` nothing of the columns is left. -/
theorem thin_eq_zero {w : ℝ} (hw : w ∉ Ioo (31 / 64 : ℝ) (33 / 64)) : thin w = 0 := by
  refine max_eq_left ?_
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hw
  obtain hw | hw := hw
  · linarith [neg_abs_le (w - 1 / 2)]
  · linarith [le_abs_self (w - 1 / 2)]

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- **The pressing near the edge**: it presses the lower parts of the columns near `w = 1 / 2` to
their lower ends and brings no other points together. -/
theorem exists_edge_pressing (hI : ∀ t a, T'.ideal t a)
    (hrev : ∀ t b c, b ≠ c → ¬Relation.EqvGen T'.DirectedEdgeStep (t, b, c) (t, c, b)) :
    ∃ F : C(I × GluedSpace T'.side T'.perm T'.ideal, GluedSpace T'.side T'.perm T'.ideal),
      IsPressing F ∧
        (∀ z w h, (z, w) ∈ base → h ∈ Icc 0 (2 * len z w * thin w) →
          F (1, column m z w h) = F (1, column m z w 0)) ∧
        ∀ p q, F (1, p) = F (1, q) → p = q ∨
          ∃ z w h h', (z, w) ∈ base ∧ h ∈ Icc 0 (2 * len z w * thin w) ∧
            h' ∈ Icc 0 (2 * len z w * thin w) ∧ p = column m z w h ∧ q = column m z w h' := by
  have := t2Space T'
  have := T'.homeo.symm.t2Space
  have := T'.fintypeTet
  have : CompactSpace (GluedSpace T'.side T'.perm T'.ideal) :=
    ComparisonTheorems.IdealTriangulation.compactSpace_gluedSpace
  have : CompactSpace thinBase := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨φ, hφ, hcol, hinj, hopen, hlow⟩ := exists_thinChart m hI hrev
  have hlen : ∀ b : thinBase, 0 ≤ 2 * len b.1.1 b.1.2 := fun b =>
    mul_nonneg zero_le_two (mem_base_of_thin b.2).2.2
  have hle : ∀ b : thinBase, 2 * len b.1.1 b.1.2 * thin b.1.2 ≤ 2 * len b.1.1 b.1.2 := fun b =>
    mul_le_of_le_one_right (hlen b) (thin_mem _).2
  have htop : ∀ b : thinBase, 2 * len b.1.1 b.1.2 < thinTop b.1.1 b.1.2 := fun b =>
    two_mul_len_lt_thinTop b.2
  have hpos : ∀ b : thinBase, 0 < thinTop b.1.1 b.1.2 := fun b => (hlen b).trans_lt (htop b)
  -- the part of a column, the half tube included, that is pressed to its lower end
  let c : thinBase → ℝ := fun b => 2 * len b.1.1 b.1.2 * thin b.1.2 / thinTop b.1.1 b.1.2
  have hc : Continuous c := by
    have h1 := (continuous_subtype_val (p := (· ∈ thinBase))).snd
    have h2 : Continuous fun b : thinBase => 2 * len b.1.1 b.1.2 :=
      continuous_const.mul (continuous_len continuous_subtype_val.fst h1)
    exact (h2.mul (continuous_thin.comp h1)).div
      (h2.add (continuous_const.sub (continuous_bot.comp h1))) fun b => (hpos b).ne'
  obtain ⟨F, h1, h2, h3⟩ := exists_pressing_below hφ hinj hopen hlow hc
    (fun b => div_nonneg (mul_nonneg (hlen b) (thin_mem _).1) (hpos b).le)
    (fun b => (div_lt_one (hpos b)).2 ((hle b).trans_lt (htop b))) fun b hb => by
      have : thin b.1.2 = 0 := thin_eq_zero hb
      simp only [c, this, mul_zero, zero_div]
  have h4 : ∀ b : thinBase, ∀ h : I, h ≤ c b →
      φ (b, h) = column m b.1.1 b.1.2 (h * thinTop b.1.1 b.1.2) := fun b h hh =>
    hcol b h (((le_div_iff₀ (hpos b)).1 hh).trans (hle b))
  refine ⟨F, h1, fun z w h hb hh => ?_, fun p q hpq => ?_⟩
  · by_cases hw : w ∈ Ioo (31 / 64 : ℝ) (33 / 64)
    · let b : thinBase := ⟨(z, w), hb.1, Ioo_subset_Icc_self hw⟩
      have key : ∀ k ∈ Icc 0 (2 * len z w * thin w), F (1, column m z w k) = φ (b, 0) := by
        intro k hk
        have hk' : k / thinTop z w ≤ c b := div_le_div_of_nonneg_right hk.2 (hpos b).le
        have e := h2 b ⟨k / thinTop z w, div_nonneg hk.1 (hpos b).le,
          (div_le_one (hpos b)).2 (hk.2.trans ((hle b).trans (htop b).le))⟩ hk'
        rw [h4 b _ hk'] at e
        rw [← e]
        simp only [b]
        rw [div_mul_cancel₀ _ (hpos b).ne']
      rw [key h hh, key 0 ⟨le_rfl, hh.1.trans hh.2⟩]
    · rw [thin_eq_zero hw, mul_zero, Icc_self] at hh
      rw [hh]
  · obtain h | ⟨b, -, h, k, hh, hk, rfl, rfl⟩ := h3 p q hpq
    · exact .inl h
    · exact .inr ⟨b.1.1, b.1.2, h * thinTop b.1.1 b.1.2, k * thinTop b.1.1 b.1.2,
        mem_base_of_thin b.2, ⟨mul_nonneg h.2.1 (hpos b).le, (le_div_iff₀ (hpos b)).1 hh⟩,
        ⟨mul_nonneg k.2.1 (hpos b).le, (le_div_iff₀ (hpos b)).1 hk⟩, h4 b h hh, h4 b k hk⟩

end SpineCalculus.Pillow

end
