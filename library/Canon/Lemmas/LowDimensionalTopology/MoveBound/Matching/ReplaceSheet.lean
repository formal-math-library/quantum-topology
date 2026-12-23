/-
The surface after a replacement has no crossings.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Replace
import Mathlib.Tactic.Linarith

/-!
# The surface after a replacement

The kept, copied and short chords of a level do not cross, so they give a surface on the rim.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.Replacement.result`: the new surface.

## Main results

* `LowDimensionalTopology.Matching.Sheet.Replacement.weight_result`: its weight.
-/

namespace LowDimensionalTopology.Matching

variable {n : ℕ} {R : Rim n}

namespace Rim

/-- An interior point next to another is on the same side of every third point. -/
theorem key_lt_iff_of_adjacent {pts : Finset (Fin n × ℤ)} {k : ZMod n} {x t : Fin n × ℤ} {d : ℤ}
    (hd : d = 1 ∨ d = -1) (hg : t.1 = x.1) (hdir : 0 < d * (t.2 - x.2))
    (hnone : ∀ i, (x.1, i) ∈ pts → ¬ (0 < d * (i - x.2) ∧ 0 < d * (t.2 - i))) {p : Point n}
    (hp : p ∈ R.levelPts pts k) (hpx : p ≠ .inl x) (hpt : p ≠ .inl t) :
    (R.key (.inl t) < R.key p ↔ R.key (.inl x) < R.key p) ∧
      (R.key p < R.key (.inl t) ↔ R.key p < R.key (.inl x)) := by
  rcases p with ⟨a, i⟩ | ⟨a, i⟩
  · simp only [Rim.key, Prod.Lex.toLex_lt_toLex, hg]
    by_cases ha : a = x.1
    · subst ha
      have h₀ := hnone i ((R.inl_mem_levelPts pts k).1 hp)
      have h₁ : i ≠ x.2 := fun e => hpx (by rw [e])
      have h₂ : i ≠ t.2 := fun e => hpt (by rw [e, ← hg])
      rcases hd with rfl | rfl <;> simp only [one_mul, neg_mul] at h₀ hdir <;>
        constructor <;> constructor <;> rintro (h | ⟨-, h⟩) <;>
        omega
    · have : (a : ℤ) ≠ x.1 := fun e => ha (Fin.ext (by omega))
      constructor <;> constructor <;> rintro (h | ⟨h, -⟩) <;> first | exact Or.inl h | omega
  · simp only [Rim.key, Prod.Lex.toLex_lt_toLex, hg]
    constructor <;> constructor <;> rintro (h | ⟨h, -⟩) <;> first | exact Or.inl h | omega

/-- The finer places keep sides. -/
theorem side_shift {u v q : Point n} {r r' r'' : ℤ} (h₁ : -1 ≤ r ∧ r ≤ 1) (h₂ : -1 ≤ r' ∧ r' ≤ 1)
    (h₃ : -1 ≤ r'' ∧ r'' ≤ 1) (hu : q ≠ u) (hv : q ≠ v) :
    R.side (shift u r) (shift v r') (shift q r'') = R.side u v q := by
  simp only [Rim.side, R.key_shift_lt_iff u q h₁.1 h₁.2 h₃.1 h₃.2 hu.symm,
    R.key_shift_lt_iff v q h₂.1 h₂.2 h₃.1 h₃.2 hv.symm]

end Rim

namespace Sheet

namespace Replacement

variable {S : Sheet R} {D : S.Replacement}

/-- A place of a copy: the point itself moved, or its neighbour. -/
theorem image_cases {k : ZMod n} {x : Fin n × ℤ} (hx : x ∈ D.copied k) :
    (x ∈ D.fresh ∧ D.image x = shift (.inl x) (D.dir x) ∧ -1 ≤ D.dir x ∧ D.dir x ≤ 1) ∨
      (x ∉ D.fresh ∧ D.image x = shift (.inl (D.target x)) 0) := by
  obtain ⟨b₁, b₂, -⟩ := dir_bounds (Finset.mem_union_left (D.turns k) hx)
  by_cases h : x ∈ D.fresh
  · exact Or.inl ⟨h, if_pos h, b₁, b₂⟩
  · exact Or.inr ⟨h, if_neg h⟩

/-- The neighbour on the side of a copy. -/
theorem key_target {k : ZMod n} {x : Fin n × ℤ}
    (hx : x ∈ D.turns k ∨ (x ∈ D.copied k ∧ x ∉ D.fresh))
    {p : Point n} (hp : p ∈ R.levelPts S.pts k) (hpx : p ≠ .inl x) (hpt : p ≠ .inl (D.target x)) :
    (R.key (.inl (D.target x)) < R.key p ↔ R.key (.inl x) < R.key p) ∧
      (R.key p < R.key (.inl (D.target x)) ↔ R.key p < R.key (.inl x)) := by
  obtain ⟨a₁, a₂, a₃⟩ := D.adjacent k x hx
  exact R.key_lt_iff_of_adjacent (D.dir_eq k x (by
    rcases hx with h | h
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ h.1)) a₁ a₂ a₃ hp hpx hpt

/-- A copy is on the side of other points on which its origin is. -/
theorem key_image {k : ZMod n} {x : Fin n × ℤ} (hx : x ∈ D.copied k) {p : Point n}
    (hp : p ∈ R.levelPts S.pts k) (hpx : p ≠ .inl x)
    (hpt : x ∉ D.fresh → p ≠ .inl (D.target x)) {r : ℤ} (hr : -1 ≤ r ∧ r ≤ 1) :
    (R.key (D.image x) < R.key (shift p r) ↔ R.key (.inl x) < R.key p) ∧
      (R.key (shift p r) < R.key (D.image x) ↔ R.key p < R.key (.inl x)) := by
  rcases image_cases hx with ⟨-, e, b₁, b₂⟩ | ⟨hf, e⟩
  · rw [e]
    exact ⟨R.key_shift_lt_iff _ _ b₁ b₂ hr.1 hr.2 hpx.symm,
      R.key_shift_lt_iff _ _ hr.1 hr.2 b₁ b₂ hpx⟩
  · rw [e, R.key_shift_lt_iff _ _ (by norm_num) (by norm_num) hr.1 hr.2 (hpt hf).symm,
      R.key_shift_lt_iff _ _ hr.1 hr.2 (by norm_num) (by norm_num) (hpt hf)]
    exact key_target (Or.inr ⟨hx, hf⟩) hp hpx (hpt hf)

/-- The order of the finer places of one interior point. -/
theorem key_shift_same (x : Fin n × ℤ) (r r' : ℤ) :
    R.key (shift (.inl x) r) < R.key (shift (.inl x) r') ↔ r < r' := by
  simp only [shift, Rim.key, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨-, h⟩) <;> omega
  · exact fun h => Or.inr ⟨trivial, by omega⟩

/-- A copy is beside its origin on the chosen side. -/
theorem key_image_self {k : ZMod n} {x : Fin n × ℤ} (hx : x ∈ D.copied k) :
    (R.key (D.image x) < R.key (shift (.inl x) 0) ↔ D.dir x = -1) := by
  rcases image_cases hx with ⟨-, e, -⟩ | ⟨hf, e⟩
  · rw [e, key_shift_same]
    rcases D.dir_eq k x (Finset.mem_union_left _ hx) with h | h <;> omega
  · obtain ⟨a₁, a₂, -⟩ := D.adjacent k x (Or.inr ⟨hx, hf⟩)
    rw [e]
    simp only [shift, Rim.key, Prod.Lex.toLex_lt_toLex, a₁]
    rcases D.dir_eq k x (Finset.mem_union_left _ hx) with h | h <;>
      simp only [h, one_mul, neg_mul] at a₂ ⊢ <;>
      constructor <;> intro h' <;> first | trivial | omega | exact Or.inr ⟨trivial, by omega⟩

/-- Copies keep the order of the copied points of a level. -/
theorem key_image_image {k : ZMod n} {x y : Fin n × ℤ} (hx : x ∈ D.copied k) (hy : y ∈ D.copied k)
    (hne : x ≠ y) :
    R.key (D.image x) < R.key (D.image y) ↔ R.key (.inl x) < R.key (.inl y) := by
  have hxl := (R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hx)
  have hyl := (R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hy)
  have hne' : (Sum.inl x : Point n) ≠ .inl y := fun e => hne (Sum.inl_injective e)
  rcases image_cases hy with ⟨-, e, b⟩ | ⟨hf, e⟩
  · rw [e]
    by_cases ht : x ∉ D.fresh ∧ y = D.target x
    · obtain ⟨hfx, rfl⟩ := ht
      have hd : D.dir (D.target x) = D.dir x :=
        D.dir_target k k x (Or.inr ⟨hx, hfx⟩) (Finset.mem_union_left _ hy)
      obtain ⟨a₁, a₂, -⟩ := D.adjacent k x (Or.inr ⟨hx, hfx⟩)
      rw [image, if_neg hfx, key_shift_same, hd]
      simp only [Rim.key, Prod.Lex.toLex_lt_toLex, a₁]
      rcases D.dir_eq k x (Finset.mem_union_left _ hx) with h | h <;>
        simp only [h, one_mul, neg_mul] at a₂ ⊢ <;>
        constructor <;> intro h' <;> first | omega | exact Or.inr ⟨trivial, by omega⟩
    · exact (key_image hx hyl hne'.symm (fun hfx e => ht ⟨hfx, Sum.inl_injective e⟩) b).1
  · by_cases ht : x ∉ D.fresh → D.target y ≠ D.target x
    · have htl : (Sum.inl (D.target y) : Point n) ∈ R.levelPts S.pts k :=
        (R.inl_mem_levelPts S.pts k).2
          (D.removed_subset k (D.target_mem k y (Or.inr ⟨hy, hf⟩)).1)
      rw [e]
      by_cases hxt : x = D.target y
      · subst hxt
        have hd := D.dir_target k k y (Or.inr ⟨hy, hf⟩) (Finset.mem_union_left _ hx)
        obtain ⟨a₁, a₂, -⟩ := D.adjacent k y (Or.inr ⟨hy, hf⟩)
        rw [key_image_self hx, hd]
        simp only [Rim.key, Prod.Lex.toLex_lt_toLex, a₁]
        rcases D.dir_eq k y (Finset.mem_union_left _ hy) with h | h <;>
          simp only [h, one_mul, neg_mul] at a₂ ⊢ <;>
          constructor <;> intro h' <;> first | trivial | omega | exact Or.inr ⟨trivial, by omega⟩
      · rw [(key_image hx htl (fun e => hxt (Sum.inl_injective e).symm)
          (fun hfx e => ht hfx (Sum.inl_injective e)) (by norm_num)).1]
        exact (key_target (Or.inr ⟨hy, hf⟩) hxl hne' fun e => hxt (Sum.inl_injective e)).2
    · push Not at ht
      obtain ⟨hfx, ht⟩ := ht
      have h₁ := (D.target_mem k x (Or.inr ⟨hx, hfx⟩)).2.2
      have h₂ := (D.target_mem k y (Or.inr ⟨hy, hf⟩)).2.2
      exact absurd (by rw [← h₁, ← h₂, ht]) hne

/-- A kept chord and a copied one do not cross. -/
theorem side_image_kept {k : ZMod n} {x y : Fin n × ℤ} (hx : x ∈ D.copied k)
    (hy : y ∈ D.copied k) (hxy : S.mate k (.inl x) = .inl y) {p : Point n}
    (hp : p ∈ R.levelPts S.pts k) (hk : ∀ z ∈ D.removed k, p ≠ .inl z) :
    R.side (D.image x) (D.image y) (shift (S.mate k p) 0) =
      R.side (D.image x) (D.image y) (shift p 0) := by
  have hxl := (R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hx)
  have hyl := (R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hy)
  have hyx : S.mate k (.inl y) = .inl x := by rw [← hxy, S.mate_mate k _ hxl]
  have hm : ∀ z ∈ D.removed k, S.mate k p ≠ .inl z := fun z hz e => by
    obtain ⟨w, hw, hzw⟩ := D.mate_removed k z hz
    exact hk w hw (by rw [← hzw, ← e, S.mate_mate k p hp])
  have hone : ∀ q ∈ R.levelPts S.pts k, (∀ z ∈ D.removed k, q ≠ .inl z) →
      ∀ {z}, z ∈ D.copied k → z ∉ D.fresh → q ≠ .inl (D.target z) := fun q _ hq z hz hf =>
    hq _ (D.target_mem k z (Or.inr ⟨hz, hf⟩)).1
  have h0 : (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 := by norm_num
  have gen : ∀ q ∈ R.levelPts S.pts k, (∀ z ∈ D.removed k, q ≠ .inl z) → q ≠ .inl x → q ≠ .inl y →
      R.side (D.image x) (D.image y) (shift q 0) = R.side (.inl x) (.inl y) q := by
    intro q hq hqk hqx hqy
    simp only [Rim.side, (key_image hx hq hqx (hone q hq hqk hx) h0).1,
      (key_image hy hq hqy (hone q hq hqk hy) h0).1]
  -- the chord that is both kept and copied
  have both : ∀ {x y}, x ∈ D.copied k → y ∈ D.copied k → S.mate k (.inl x) = .inl y →
      (∀ z ∈ D.removed k, (.inl x : Point n) ≠ .inl z) →
      (∀ z ∈ D.removed k, (.inl y : Point n) ≠ .inl z) →
      R.side (D.image x) (D.image y) (shift (.inl y) 0) =
        R.side (D.image x) (D.image y) (shift (.inl x) 0) := by
    intro x y hx hy hxy hkx hky
    have hxl := (R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hx)
    have hyl := (R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hy)
    have hne : (Sum.inl x : Point n) ≠ .inl y := fun e => S.mate_ne k _ hxl (hxy.trans e.symm)
    have hd := D.dir_mate k x hx y hxy
    simp only [Rim.side, (key_image hx hyl hne.symm (hone _ hyl hky hx) h0).1,
      (key_image hy hxl hne (hone _ hxl hkx hy) h0).1, key_image_self hx, key_image_self hy, hd]
    rcases (R.key_injective.ne hne).lt_or_gt with h | h <;>
      rcases D.dir_eq k x (Finset.mem_union_left _ hx) with h' | h' <;>
        simp [h, h.not_gt, h']
  by_cases c₁ : p = .inl x
  · subst c₁
    rw [hxy] at hm ⊢
    exact both hx hy hxy hk hm
  by_cases c₂ : p = .inl y
  · subst c₂
    rw [hyx] at hm ⊢
    exact (both hx hy hxy hm hk).symm
  have d₁ : S.mate k p ≠ .inl x := fun e => c₂ (by rw [← hxy, ← e, S.mate_mate k p hp])
  have d₂ : S.mate k p ≠ .inl y := fun e => c₁ (by rw [← hyx, ← e, S.mate_mate k p hp])
  rw [gen _ (S.mate_mem k p hp) hm d₁ d₂, gen p hp hk c₁ c₂, ← hxy]
  exact S.side_mate hxl hp c₁ (hxy ▸ c₂)

/-- Nothing is between the ends of a short chord. -/
theorem side_turn {k : ZMod n} {x : Fin n × ℤ} (hx : x ∈ D.turns k) {W : Point n}
    (hW : W ∈ R.levelPts D.newPts k) (h₁ : W ≠ shift (.inl x) (D.dir x))
    (h₂ : W ≠ shift (.inl (D.target x)) 0) :
    R.side (shift (.inl x) (D.dir x)) (shift (.inl (D.target x)) 0) W = false := by
  obtain ⟨a₁, a₂, -⟩ := D.adjacent k x (Or.inl hx)
  obtain ⟨b₁, b₂, b₀⟩ := dir_bounds (Finset.mem_union_right (D.copied k) hx)
  have hd := D.dir_eq k x (Finset.mem_union_right _ hx)
  simp only [Rim.side, bne_eq_false_iff_eq, decide_eq_decide]
  -- a point at some place, other than the two
  have gen : ∀ q ∈ R.levelPts S.pts k, ∀ {r : ℤ}, -1 ≤ r ∧ r ≤ 1 → q ≠ .inl x →
      q ≠ .inl (D.target x) →
      (R.key (shift (.inl x) (D.dir x)) < R.key (shift q r) ↔
        R.key (shift (.inl (D.target x)) 0) < R.key (shift q r)) := fun q hq r hr hqx hqt => by
    rw [R.key_shift_lt_iff _ _ b₁ b₂ hr.1 hr.2 hqx.symm,
      R.key_shift_lt_iff _ _ (by norm_num) (by norm_num) hr.1 hr.2 hqt.symm]
    exact (key_target (Or.inl hx) hq hqx hqt).1.symm
  rcases mem_levelPts_newPts.1 hW with ⟨q, hq, -, rfl⟩ | ⟨z, hz, rfl⟩
  · by_cases hqx : q = .inl x
    · subst hqx
      rw [key_shift_same]
      simp only [shift, Rim.key, Prod.Lex.toLex_lt_toLex, a₁]
      rcases hd with h | h <;> simp only [h, one_mul, neg_mul] at a₂ ⊢ <;>
        constructor <;> intro h' <;> first | omega | exact Or.inr ⟨trivial, by omega⟩
    · exact gen q hq (by norm_num) hqx fun e => h₂ (by rw [e])
  · obtain ⟨c₁, c₂, -⟩ := dir_bounds (fresh_mem k hz)
    by_cases hzx : z = x
    · exact absurd (by rw [hzx]) h₁
    by_cases hzt : z = D.target x
    · subst hzt
      rw [D.dir_target k k x (Or.inl hx) (fresh_mem k hz), key_shift_same]
      simp only [shift, Rim.key, Prod.Lex.toLex_lt_toLex, a₁]
      rcases hd with h | h <;> simp only [h, one_mul, neg_mul] at a₂ ⊢ <;>
        constructor <;> intro h' <;> first | omega | exact Or.inr ⟨trivial, by omega⟩
    · exact gen _ ((R.inl_mem_levelPts S.pts k).2 (D.fresh_subset hz)) ⟨c₁, c₂⟩
        (fun e => hzx (Sum.inl_injective e)) fun e => hzt (Sum.inl_injective e)

/-- **New chords do not cross.** -/
theorem side_newMate {k : ZMod n} {P P' Q Q' : Point n} (hP : D.IsChord k P P')
    (hQ : D.IsChord k Q Q') (h₁ : Q ≠ P) (h₂ : Q ≠ P') :
    R.side P P' Q' = R.side P P' Q := by
  have h₃ : Q' ≠ P := fun e => h₂ (by rw [← hP.newMate_eq, ← e, hQ.symm.newMate_eq])
  have h₄ : Q' ≠ P' := fun e => h₁ (by rw [← hP.symm.newMate_eq, ← e, hQ.symm.newMate_eq])
  have swap : R.side Q Q' P' = R.side Q Q' P → R.side P P' Q' = R.side P P' Q := fun h =>
    (R.side_eq_side_swap h₁.symm h₃.symm h₂.symm h₄.symm h.symm).symm
  cases hP with
  | turn x hx => rw [side_turn hx hQ.symm.mem h₃ h₄, side_turn hx hQ.mem h₁ h₂]
  | turn' x hx =>
    rw [R.side_comm (shift (.inl (D.target x)) 0), R.side_comm (shift (.inl (D.target x)) 0),
      side_turn hx hQ.symm.mem h₄ h₃, side_turn hx hQ.mem h₂ h₁]
  | kept p hp hk =>
    cases hQ with
    | kept q hq hqk =>
      have e₁ : q ≠ p := fun e => h₁ (by rw [e])
      have e₂ : q ≠ S.mate k p := fun e => h₂ (by rw [e])
      have e₃ : S.mate k q ≠ p := fun e => h₃ (by rw [e])
      have e₄ : S.mate k q ≠ S.mate k p := fun e => h₄ (by rw [e])
      have h0 : (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 := by norm_num
      rw [R.side_shift h0 h0 h0 e₁ e₂, R.side_shift h0 h0 h0 e₃ e₄, S.side_mate hp hq e₁ e₂]
    | copied x y hx hy hxy => exact swap (side_image_kept hx hy hxy hp hk)
    | turn x hx =>
      exact swap (by rw [side_turn hx (IsChord.kept p hp hk).symm.mem h₂.symm h₄.symm,
        side_turn hx (IsChord.kept p hp hk).mem h₁.symm h₃.symm])
    | turn' x hx =>
      exact swap (by rw [R.side_comm (shift (.inl (D.target x)) 0),
        R.side_comm (shift (.inl (D.target x)) 0),
        side_turn hx (IsChord.kept p hp hk).symm.mem h₄.symm h₂.symm,
        side_turn hx (IsChord.kept p hp hk).mem h₃.symm h₁.symm])
  | copied x x' hx hx' hxx' =>
    cases hQ with
    | kept q hq hqk => exact side_image_kept hx hx' hxx' hq hqk
    | copied y y' hy hy' hyy' =>
      have hxl := (R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hx)
      have hyl := (R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hy)
      have e₁ : x ≠ y := fun e => h₁ (by rw [e])
      have e₂ : x' ≠ y := fun e => h₂ (by rw [e])
      have e₃ : x ≠ y' := fun e => h₃ (by rw [e])
      have e₄ : x' ≠ y' := fun e => h₄ (by rw [e])
      have := S.side_mate hxl hyl (fun e => e₁ (Sum.inl_injective e).symm)
        (by rw [hxx']; exact fun e => e₂ (Sum.inl_injective e).symm)
      rw [hxx', hyy'] at this
      simpa only [Rim.side, key_image_image hx hy' e₃, key_image_image hx' hy' e₄,
        key_image_image hx hy e₁, key_image_image hx' hy e₂] using this
    | turn y hy =>
      exact swap (by rw [side_turn hy (image_mem hx') h₂.symm h₄.symm,
        side_turn hy (image_mem hx) h₁.symm h₃.symm])
    | turn' y hy =>
      exact swap (by rw [R.side_comm (shift (.inl (D.target y)) 0),
        R.side_comm (shift (.inl (D.target y)) 0),
        side_turn hy (image_mem hx') h₄.symm h₂.symm, side_turn hy (image_mem hx) h₃.symm h₁.symm])

variable (D)

/-- The surface after the replacement. -/
def result : Sheet R where
  pts := D.newPts
  mate := D.newMate
  mate_mem k P hP := by
    obtain ⟨Q, h⟩ := exists_isChord hP
    rw [h.newMate_eq]; exact h.symm.mem
  mate_mate k P hP := by
    obtain ⟨Q, h⟩ := exists_isChord hP
    rw [h.newMate_eq, h.symm.newMate_eq]
  mate_ne k P hP := by
    obtain ⟨Q, h⟩ := exists_isChord hP
    rw [h.newMate_eq]
    intro e
    cases h with
    | kept p hp h =>
      have := congrArg unshift e
      rw [unshift_shift _ (by norm_num) (by norm_num),
        unshift_shift _ (by norm_num) (by norm_num)] at this
      exact S.mate_ne k p hp this
    | copied x y hx hy hxy =>
      have hne : x ≠ y := fun e' =>
        S.mate_ne k _ ((R.inl_mem_levelPts S.pts k).2 (D.copied_subset k hx)) (e' ▸ hxy)
      rcases (R.key_injective.ne (Sum.inl_injective.ne hne)).lt_or_gt with h' | h'
      · exact ((key_image_image hx hy hne).2 h').ne (congrArg R.key e.symm)
      · exact ((key_image_image hy hx hne.symm).2 h').ne (congrArg R.key e)
    | turn x hx =>
      obtain ⟨b₁, b₂, b₀⟩ := dir_bounds (Finset.mem_union_right _ hx)
      exact shift_ne b₁ b₂ b₀ e.symm
    | turn' x hx =>
      obtain ⟨b₁, b₂, b₀⟩ := dir_bounds (Finset.mem_union_right _ hx)
      exact shift_ne b₁ b₂ b₀ e
  noncrossing k p hp q hq h₁ h₂ := by
    refine R.noncrossing_of_side (fun u hu => ?_) (fun u hu v hv hvu hvm => ?_) hp hq h₁ h₂
    · obtain ⟨Q, h⟩ := exists_isChord hu
      rw [h.newMate_eq, h.symm.newMate_eq]
    · obtain ⟨U, hU⟩ := exists_isChord hu
      obtain ⟨V, hV⟩ := exists_isChord hv
      rw [hU.newMate_eq] at hvm ⊢
      rw [hV.newMate_eq]
      exact side_newMate hU hV hvu hvm
  mate_start s := by
    show shift (S.mate _ (R.startPt s)) 0 = _
    rw [S.mate_start]; rfl
  mate_end s := by
    show shift (S.mate _ (R.endPt s)) 0 = _
    rw [S.mate_end]; rfl

/-- **The weight after a replacement.** -/
theorem weight_result : D.result.weight + D.gone.card = S.weight + D.fresh.card := by
  show D.newPts.card + _ = _
  have hdisj : Disjoint ((S.pts \ D.gone).image fun x => (x.1, 3 * x.2))
      (D.fresh.image fun x => (x.1, 3 * x.2 + D.dir x)) := by
    rw [Finset.disjoint_left]
    intro z h₁ h₂
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h₂
    have := (Prod.ext_iff.1 e).2
    obtain ⟨b₁, b₂, b₀⟩ := dir_bounds (fresh_mem 0 hy)
    omega
  have hinj : Set.InjOn (fun x : Fin n × ℤ => (x.1, 3 * x.2 + D.dir x)) D.fresh := by
    rintro ⟨g, i⟩ hx ⟨g', i'⟩ hy e
    obtain ⟨b₁, b₂, -⟩ := dir_bounds (fresh_mem 0 hx)
    obtain ⟨c₁, c₂, -⟩ := dir_bounds (fresh_mem 0 hy)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    dsimp only at e₁ e₂
    subst e₁
    simp only [Prod.mk.injEq, true_and]
    omega
  have hinj' : Set.InjOn (fun x : Fin n × ℤ => (x.1, 3 * x.2)) ↑(S.pts \ D.gone) := by
    rintro ⟨g, i⟩ - ⟨g', i'⟩ - e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    dsimp only at e₁ e₂
    subst e₁
    simp only [Prod.mk.injEq, true_and]
    omega
  rw [newPts, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj',
    Finset.card_image_of_injOn hinj]
  have := Finset.card_sdiff_add_card_eq_card D.gone_subset
  show _ = S.pts.card + _
  omega

end Replacement

end Sheet

end LowDimensionalTopology.Matching
