/-
The fibres between parallel flat discs, and their agreement on glued faces.
-/
import Canon.Lemmas.NormalSurface.Gluing.Coorientation
import Canon.Lemmas.NormalSurface.Gluing.PieceArcs
import Canon.Lemmas.NormalSurfaces.Crushing.FlatSurface
import Canon.Lemmas.NormalSurfaces.Crushing.LevelMove

/-!
# The fibres across the flat discs

Parallel flat discs are crossed by straight segments: those through a corner for triangles and
those joining the two edges that squares separate for squares.  On a face such a segment and the
level along it are read from the arc there, so the segments and, up to the reversal of numbering,
their levels agree on glued faces.

## Main definitions and results

* `NormalSurfaces.discMove`: the point of the segment through a point with a given level.
* `NormalSurfaces.IsFlatCoordinates.discLevel_face`: the level on a face at an arc.
* `NormalSurfaces.IsFlatCoordinates.permPoint_discMove`: the segments agree on glued faces.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- A number, or its negative when the bit is set. -/
def signedBy (e : ZMod 2) (r : ℝ) : ℝ := if e = 0 then r else -r

/-- Two signs compose by adding. -/
theorem signedBy_signedBy (e e' : ZMod 2) (r : ℝ) :
    signedBy e (signedBy e' r) = signedBy (e + e') r := by
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) e with rfl | rfl <;>
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) e' with rfl | rfl <;>
      simp [signedBy, show (1 : ZMod 2) + 1 = 0 from rfl]

/-- Applying one sign twice changes nothing. -/
theorem signedBy_self (e : ZMod 2) (r : ℝ) : signedBy e (signedBy e r) = r := by
  rw [signedBy_signedBy, CharTwo.add_self_eq_zero]
  rfl

/-- A sign keeps the absolute value. -/
theorem abs_signedBy (e : ZMod 2) (r : ℝ) : |signedBy e r| = |r| := by
  unfold signedBy
  split_ifs <;> simp

/-- Changing a sign is continuous. -/
theorem continuous_signedBy (e : ZMod 2) : Continuous (signedBy e) := by
  unfold signedBy
  split_ifs <;> fun_prop

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The weights of the level of a type of disc. -/
noncomputable def discWeight (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (b : Fin 4) : ℝ :=
  if h : k.val < 4 then edgeGaps x t ⟨k.val, h⟩ b
  else if IsNearSide ⟨k.val - 4, by omega⟩ b then -(triangles x t b : ℝ)
    else triangles x t b + squares x t ⟨k.val - 4, by omega⟩ + 1

/-- The level is the affine function with these weights. -/
theorem discLevel_eq_sum (k : Fin 7) (y : Fin 4 → ℝ) :
    discLevel x t k y = ∑ b, y b * discWeight x t k b := by
  unfold discLevel discWeight
  split_ifs with h
  · rfl
  · simp only [squareLevel]

/-- The sides of a square. -/
theorem mem_separatedCorners_square : ∀ (l : Fin 3) (c : Fin 4),
    c ∈ separatedCorners ⟨l.val + 4, Nat.add_lt_add_right l.isLt 4⟩ ↔ IsNearSide l c := by
  decide

/-- The levels of a type split the corners. -/
theorem IsFlatCoordinates.isLevelSplit (hx : IsFlatCoordinates g x) (t : τ) (k : Fin 7) :
    IsLevelSplit (separatedCorners k) (discWeight x t k)
      ((x (t, k.castLE (by norm_num)) : ℝ) + 1) := by
  obtain ⟨k, hk7⟩ := k
  by_cases hk : k < 4
  · obtain ⟨a, rfl⟩ : ∃ a : Fin 4, a.val = k := ⟨⟨k, hk⟩, rfl⟩
    have hsep : separatedCorners ⟨a.val, hk7⟩ = {a} :=
      (by decide : ∀ (a : Fin 4) (h : a.val < 7), separatedCorners ⟨a.val, h⟩ = {a}) a hk7
    refine ⟨fun b hb => ?_, fun b hb => ?_, by positivity⟩
    · rw [hsep, Finset.mem_singleton] at hb
      subst hb
      simp [discWeight, hk, edgeGaps_self]
    · rw [hsep, Finset.mem_singleton] at hb
      simp only [discWeight, dif_pos hk]
      have : triangles x t a + 1 ≤ edgeGaps x t a b := by
        rw [hx.edgeGaps_eq (Ne.symm hb)]
        omega
      exact_mod_cast this
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    refine ⟨fun b hb => ?_, fun b hb => ?_, by positivity⟩
    · simp only [discWeight, dif_neg hk, Nat.add_sub_cancel,
        if_pos ((mem_separatedCorners_square l b).1 hb)]
      exact neg_nonpos.2 (Nat.cast_nonneg _)
    · simp only [discWeight, dif_neg hk, Nat.add_sub_cancel,
        if_neg fun h => hb ((mem_separatedCorners_square l b).2 h)]
      show (squares x t l : ℝ) + 1 ≤ _
      linarith [(Nat.cast_nonneg (triangles x t b) : (0 : ℝ) ≤ _)]

/-- The level near a disc is strictly between the bounds. -/
theorem mem_Ioo_of_near {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) {r : ℝ}
    (hr : |r| < 1 / 2) :
    (j : ℝ) + 1 + r ∈ Ioo 0 ((x (t, k.castLE (by norm_num)) : ℝ) + 1) := by
  have h1 := abs_lt.1 hr
  have h2 : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast Nat.succ_le_of_lt hj
  have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  exact ⟨by linarith, by linarith⟩

open Classical in
/-- The point with level `c` on the segment through `y` across the discs of the type `k`, or `y`
where there is none. -/
noncomputable def discMove (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (c : ℝ)
    (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  if h : levelMove (separatedCorners k) (discWeight x t k) c y ∈ stdSimplex ℝ (Fin 4) then ⟨_, h⟩
  else y

/-- A vanishing coordinate stays. -/
theorem discMove_eq_zero {k : Fin 7} {c : ℝ} {y : stdSimplex ℝ (Fin 4)} {a : Fin 4}
    (hy : (y : Fin 4 → ℝ) a = 0) : (discMove x t k c y : Fin 4 → ℝ) a = 0 := by
  unfold discMove
  split_ifs with h
  · show levelMove _ _ c y a = 0
    rw [levelMove, hy, zero_mul]
  · exact hy

section

variable {k : Fin 7} {j : ℕ} {y : stdSimplex ℝ (Fin 4)} (hx : IsFlatCoordinates g x)
  (hj : j < x (t, k.castLE (by norm_num))) (hy : |discLevel x t k y - (j + 1)| < 1 / 2)

include hx hj hy

/-- A point near a disc is off both sides of the segments. -/
theorem IsFlatCoordinates.sides_pos :
    0 < ∑ i ∈ separatedCorners k, (y : Fin 4 → ℝ) i ∧
      0 < ∑ i ∈ (separatedCorners k)ᶜ, (y : Fin 4 → ℝ) i := by
  refine (hx.isLevelSplit t k).sides_pos (coord_nonneg y) (coord_sum y) ?_
  have h := mem_Ioo_of_near hj hy
  rw [discLevel_eq_sum, add_sub_cancel] at h
  exact h

/-- The coordinates of a moved point. -/
theorem IsFlatCoordinates.coe_discMove {r : ℝ} (hr : |r| < 1 / 2) :
    (discMove x t k (j + 1 + r) y : Fin 4 → ℝ) =
      levelMove (separatedCorners k) (discWeight x t k) (j + 1 + r) y := by
  obtain ⟨hu, hv⟩ := hx.sides_pos hj hy
  have h : levelMove (separatedCorners k) (discWeight x t k) (j + 1 + r) y ∈
      stdSimplex ℝ (Fin 4) :=
    (hx.isLevelSplit t k).levelMove_mem (coord_nonneg y) hu hv
      (Ioo_subset_Icc_self (mem_Ioo_of_near hj hr))
  simp only [discMove, dif_pos h]
  rfl

/-- A moved point has its level. -/
theorem IsFlatCoordinates.discLevel_discMove {r : ℝ} (hr : |r| < 1 / 2) :
    discLevel x t k (discMove x t k (j + 1 + r) y) = j + 1 + r := by
  obtain ⟨hu, hv⟩ := hx.sides_pos hj hy
  rw [hx.coe_discMove hj hy hr, discLevel_eq_sum]
  exact (hx.isLevelSplit t k).sum_levelMove (coord_nonneg y) hu hv

/-- Moving twice is moving to the last level. -/
theorem IsFlatCoordinates.discMove_discMove {r r' : ℝ} (hr : |r| < 1 / 2) (hr' : |r'| < 1 / 2) :
    discMove x t k (j + 1 + r) (discMove x t k (j + 1 + r') y) =
      discMove x t k (j + 1 + r) y := by
  have hy' : |discLevel x t k (discMove x t k (j + 1 + r') y) - (j + 1)| < 1 / 2 := by
    rw [hx.discLevel_discMove hj hy hr', add_sub_cancel_left]
    exact hr'
  obtain ⟨hu, hv⟩ := hx.sides_pos hj hy
  refine DFunLike.coe_injective ?_
  rw [hx.coe_discMove hj hy' hr, hx.coe_discMove hj hy hr, hx.coe_discMove hj hy hr']
  exact (hx.isLevelSplit t k).levelMove_levelMove (coord_nonneg y) hu hv (mem_Ioo_of_near hj hr')
    (Ioo_subset_Icc_self (mem_Ioo_of_near hj hr))

/-- A point is moved to its own level by staying. -/
theorem IsFlatCoordinates.discMove_self :
    discMove x t k (j + 1 + (discLevel x t k y - (j + 1))) y = y := by
  obtain ⟨hu, hv⟩ := hx.sides_pos hj hy
  refine DFunLike.coe_injective ?_
  rw [hx.coe_discMove hj hy hy, add_sub_cancel, discLevel_eq_sum]
  exact (hx.isLevelSplit t k).levelMove_self (coord_nonneg y) (coord_sum y) hu hv

end

/-- The reversal and the side of the corner at an arc. -/
theorem separatedCorners_of_arcNumber : ∀ (k : Fin 7) (a b c : Fin 4),
    arcNumber (k.castLE (by norm_num)) a b = 1 → c ≠ a →
      (c ∈ separatedCorners k ↔ (c = b ↔ layerReversal (k.castLE (by norm_num)) b = 0)) := by
  decide

/-- A square has its arc at the paired corner. -/
theorem eq_squareMate_of_arcNumber : ∀ (l : Fin 3) (a b : Fin 4),
    arcNumber ⟨l.val + 4, by omega⟩ a b = 1 → b = squareMate l a ∧
      layerReversal ⟨l.val + 4, by omega⟩ b = if IsNearSide l a then 0 else 1 := by
  decide

/-- **The level on a face is read from the arc there.** -/
theorem IsFlatCoordinates.discLevel_face (hx : IsFlatCoordinates g x) {k : Fin 7} {j : ℕ}
    {a b : Fin 4} {i : ℕ} (hp : IsPieceArc x (t, k.castLE (by norm_num), j) a b i)
    {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) a = 0) :
    discLevel x t k y - (j + 1) =
      signedBy (layerReversal (k.castLE (by norm_num)) b) (cornerLevel x t b y - (i + 1)) := by
  obtain ⟨k, hk7⟩ := k
  obtain ⟨hj, harc, hi⟩ := hp
  by_cases hk : k < 4
  · obtain ⟨d, rfl⟩ : ∃ d : Fin 4, d.val = k := ⟨⟨k, hk⟩, rfl⟩
    obtain rfl : d = b := (by decide : ∀ d a b : Fin 4,
      arcNumber (d.castLE (Nat.le_add_right 4 6)) a b = 1 → d = b) d a b harc
    simp only [pieceLayer, Fin.val_castLE, if_true] at hi
    subst hi
    have hrev : layerReversal ((⟨d.val, hk7⟩ : Fin 7).castLE (by norm_num)) d = 0 := by
      simp [layerReversal]
    simp only [hrev, signedBy, if_true, discLevel, dif_pos hk]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    obtain ⟨rfl, hrev⟩ := eq_squareMate_of_arcNumber l a b harc
    have hj' : j < squares x t l := hj
    have hne : squares x t l ≠ 0 := Nat.ne_zero_of_lt hj'
    simp only [discLevel, dif_neg hk, Nat.add_sub_cancel]
    rw [hx.squareLevel_face (fun m hm => hx.squares_eq_zero hne hm) hy (coord_sum y)]
    have hcond : ((l.val + 4 < 7 ∧
        ¬((squareMate l a).val = 0 ∨ (squareMate l a).val = l.val + 4 - 3)) ↔
          ¬IsNearSide l a) ∧ l.val + 4 ≠ (squareMate l a).val :=
      (by decide : ∀ (l : Fin 3) (a : Fin 4), ((l.val + 4 < 7 ∧
        ¬((squareMate l a).val = 0 ∨ (squareMate l a).val = l.val + 4 - 3)) ↔
          ¬IsNearSide l a) ∧ l.val + 4 ≠ (squareMate l a).val) l a
    simp only [pieceLayer, Fin.castLE_mk, if_neg hcond.2] at hi
    have hrev' : layerReversal ((⟨l.val + 4, hk7⟩ : Fin 7).castLE (by norm_num) : Fin 10)
        (squareMate l a) = if IsNearSide l a then 0 else 1 := hrev
    simp only [Fin.castLE_mk] at hrev' ⊢
    rw [hrev']
    by_cases hn : IsNearSide l a
    · rw [if_neg (fun h => hcond.1.1 h hn)] at hi
      rw [if_pos hn, if_pos hn, signedBy, if_pos rfl, ← hi]
      push_cast
      ring
    · rw [if_pos (hcond.1.2 hn)] at hi
      change triangles x t (squareMate l a) + (squares x t l - 1 - j) = i at hi
      rw [if_neg hn, if_neg hn, signedBy, if_neg (by decide), ← hi]
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring

/-- A square leaves an arc at the paired corner. -/
theorem arcNumber_squareMate : ∀ (l : Fin 3) (a : Fin 4),
    arcNumber ⟨l.val + 4, by omega⟩ a (squareMate l a) = 1 := by
  decide

/-- A point of a face near a disc is at an arc of it. -/
theorem IsFlatCoordinates.exists_isPieceArc_of_near (hx : IsFlatCoordinates g x) {k : Fin 7}
    {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) a = 0) (hnear : |discLevel x t k y - (j + 1)| < 1 / 2) :
    ∃ b i, b ≠ a ∧ IsPieceArc x (t, k.castLE (by norm_num), j) a b i := by
  suffices h : ∃ b, b ≠ a ∧ arcNumber (k.castLE (by norm_num)) a b = 1 from
    h.elim fun b hb => ⟨b, _, hb.1, hj, hb.2, rfl⟩
  obtain ⟨k, hk7⟩ := k
  by_cases hk : k < 4
  · obtain ⟨d, rfl⟩ : ∃ d : Fin 4, d.val = k := ⟨⟨k, hk⟩, rfl⟩
    refine ⟨d, ?_, ?_⟩
    · rintro rfl
      simp only [discLevel, dif_pos hk] at hnear
      have h1 := hx.lt_cornerLevel_of_face (t := t) hy
      have h2 : (j : ℝ) + 1 ≤ triangles x t d := by exact_mod_cast Nat.succ_le_of_lt hj
      linarith [(abs_lt.1 hnear).2]
    · have hda : d ≠ a := by
        rintro rfl
        simp only [discLevel, dif_pos hk] at hnear
        have h1 := hx.lt_cornerLevel_of_face (t := t) hy
        have h2 : (j : ℝ) + 1 ≤ triangles x t d := by exact_mod_cast Nat.succ_le_of_lt hj
        linarith [(abs_lt.1 hnear).2]
      simp [arcNumber, hk, hda.symm]
  · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.val + 4 = k := ⟨⟨k - 4, by omega⟩, by simp; omega⟩
    exact ⟨squareMate l a, squareMate_ne l a, arcNumber_squareMate l a⟩

/-- A point of a glued face near a disc is as near to the disc with the same arc across. -/
theorem IsFlatCoordinates.discLevel_partner (hx : IsFlatCoordinates g x) {a b : Fin 4} {i : ℕ}
    (hb : b ≠ a) {k k' : Fin 7} {j j' : ℕ}
    (hp : IsPieceArc x (t, k.castLE (by norm_num), j) a b i)
    (hq : IsPieceArc x ((g.partner (t, a)).1, k'.castLE (by norm_num), j') (g.partner (t, a)).2
      (g.vertexMap (t, a) b) i)
    {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) a = 0) :
    discLevel x (g.partner (t, a)).1 k' (permPoint (g.vertexMap (t, a)) y) - (j' + 1) =
      signedBy (layerReversal (k'.castLE (by norm_num)) (g.vertexMap (t, a) b) +
        layerReversal (k.castLE (by norm_num)) b) (discLevel x t k y - (j + 1)) := by
  have hy' : (permPoint (g.vertexMap (t, a)) y : Fin 4 → ℝ) (g.partner (t, a)).2 = 0 := by
    rw [← g.vertexMap_self (t, a), permPoint_apply, hy]
  rw [hx.discLevel_face hq hy', hx.cornerLevel_glued hb hy (fun c => permPoint_apply _ y c),
    hx.discLevel_face hp hy, signedBy_signedBy, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **The segments agree on glued faces.** -/
theorem IsFlatCoordinates.permPoint_discMove (hx : IsFlatCoordinates g x) {a b : Fin 4} {i : ℕ}
    (hb : b ≠ a) {k k' : Fin 7} {j j' : ℕ}
    (hp : IsPieceArc x (t, k.castLE (by norm_num), j) a b i)
    (hq : IsPieceArc x ((g.partner (t, a)).1, k'.castLE (by norm_num), j') (g.partner (t, a)).2
      (g.vertexMap (t, a) b) i)
    {y : stdSimplex ℝ (Fin 4)} (hy : (y : Fin 4 → ℝ) a = 0)
    (hnear : |discLevel x t k y - (j + 1)| < 1 / 2) {r : ℝ} (hr : |r| < 1 / 2) :
    permPoint (g.vertexMap (t, a)) (discMove x t k (j + 1 + r) y) =
      discMove x (g.partner (t, a)).1 k' (j' + 1 + signedBy
        (layerReversal (k'.castLE (by norm_num)) (g.vertexMap (t, a) b) +
          layerReversal (k.castLE (by norm_num)) b) r) (permPoint (g.vertexMap (t, a)) y) := by
  set σ := g.vertexMap (t, a)
  set e := layerReversal (k'.castLE (by norm_num)) (σ b) +
    layerReversal (k.castLE (by norm_num)) b with he
  have hj : j < x (t, k.castLE (by norm_num)) := hp.1
  have hj' : j' < x ((g.partner (t, a)).1, k'.castLE (by norm_num)) := hq.1
  have hlev := hx.discLevel_partner hb hp hq (y := y) hy
  have hnear' : |discLevel x (g.partner (t, a)).1 k' (permPoint σ y) - (j' + 1)| < 1 / 2 := by
    rw [hlev, abs_signedBy]
    exact hnear
  obtain ⟨hu', hv'⟩ := hx.sides_pos hj' hnear'
  refine DFunLike.coe_injective ?_
  rw [hx.coe_discMove hj' hnear' ((abs_signedBy e r).trans_lt hr)]
  set G := separatedCorners k
  set α := ((∑ l ∈ Gᶜ, (y : Fin 4 → ℝ) l * discWeight x t k l) -
    (j + 1 + r) * ∑ l ∈ Gᶜ, (y : Fin 4 → ℝ) l) / moveDet G (discWeight x t k) y with hα
  set β := ((j + 1 + r) * (∑ l ∈ G, (y : Fin 4 → ℝ) l) -
    ∑ l ∈ G, (y : Fin 4 → ℝ) l * discWeight x t k l) / moveDet G (discWeight x t k) y with hβ
  have hz : ∀ c, (permPoint σ (discMove x t k (j + 1 + r) y) : Fin 4 → ℝ) (σ c) =
      (y : Fin 4 → ℝ) c * if c ∈ G then α else β := fun c => by
    rw [permPoint_apply, hx.coe_discMove hj hnear hr]
    rfl
  have hside : ∀ c, c ≠ a → (σ c ∈ separatedCorners k' ↔ (c ∈ G ↔ e = 0)) := fun c hc => by
    rw [separatedCorners_of_arcNumber k' _ _ (σ c) hq.2.1 (g.vertexMap_self (t, a) ▸
        σ.injective.ne hc), separatedCorners_of_arcNumber k _ _ c hp.2.1 hc, σ.injective.eq_iff, he]
    exact (by decide : ∀ (P : Bool) (u v : ZMod 2),
      ((P = true ↔ u = 0) ↔ ((P = true ↔ v = 0) ↔ u + v = 0))) (decide (c = b)) _ _ |>
      (by simpa using ·)
  refine (hx.isLevelSplit _ k').eq_levelMove (coord_nonneg _) hu' hv'
    (α := if e = 0 then α else β) (β := if e = 0 then β else α) (fun d => ?_) (coord_sum _) ?_
  · obtain ⟨c, rfl⟩ := σ.surjective d
    rw [hz, permPoint_apply]
    rcases eq_or_ne c a with rfl | hc
    · simp [hy]
    · by_cases h0 : e = 0 <;> by_cases hcG : c ∈ G <;>
        simp [h0, hcG, hside c hc]
  · rw [← discLevel_eq_sum, ← sub_eq_iff_eq_add', hx.discLevel_partner hb hp hq
      (discMove_eq_zero hy), hx.discLevel_discMove hj hnear hr, add_sub_cancel_left]

end NormalSurfaces
