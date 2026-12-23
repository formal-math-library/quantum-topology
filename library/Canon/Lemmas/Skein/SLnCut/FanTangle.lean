/-
Families of arcs at a wall: fans at a vertex and arcs with both ends on the wall.
-/
import Canon.Lemmas.Skein.SLnCut.Staged
import Canon.Lemmas.Skein.SLnCut.PlugFamily
import Canon.Lemmas.Skein.SLnCut.Descent

/-!
# Fans and bands of arcs at a wall

A band consists of arcs given as functions of the time from one end.  In a fan these ends meet in
a vertex and the other ends are on the wall; otherwise all ends are on the wall.  Smooth families
of bands give isotopic webs.

## Main definitions

* `Skein.WallTangle.bandTangle`: a band.
* `Skein.WallTangle.IsFan`, `Skein.WallTangle.IsArcs`: the two kinds of bands.

## Main results

* `Skein.WallTangle.IsFan.isTangle`, `Skein.WallTangle.IsArcs.isTangle`: they are tangles.
* `Skein.WallTangle.IsBase.mk_plug_band_congr`: families of bands.
* `Skein.WebPicture.fan_pos`, `Skein.WebPicture.hasDerivAt_fan_zero`: the profile at a vertex.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WebPicture

/-- The profile at a vertex is smooth. -/
theorem contDiff_fan : ContDiff ℝ ∞ fan :=
  contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

/-- The profile vanishes at the vertex. -/
theorem fan_zero : fan 0 = 0 := by
  simp [fan, smoothTransition.one_of_one_le]

/-- The profile is one from time one on. -/
theorem fan_of_one_le {u : ℝ} (h : 1 ≤ u) : fan u = 1 := by
  rw [fan, smoothTransition.zero_of_nonpos (sub_nonpos.2 h), mul_zero, sub_zero]

/-- The profile is positive after time zero. -/
theorem fan_pos {u : ℝ} (h : 0 < u) : 0 < fan u := by
  rcases le_total 1 u with h1 | h1
  · rw [fan_of_one_le h1]
    exact one_pos
  · have := mul_le_mul_of_nonneg_left (smoothTransition.le_one (1 - u)) (sub_nonneg.2 h1)
    rw [fan]
    linarith

/-- The profile takes values in the unit interval. -/
theorem fan_mem {u : ℝ} (h : 0 ≤ u) : fan u ∈ Icc (0 : ℝ) 1 := by
  rcases le_total 1 u with h1 | h1
  · simp [fan_of_one_le h1]
  · have h2 := mul_le_mul_of_nonneg_left (smoothTransition.le_one (1 - u)) (sub_nonneg.2 h1)
    have h3 := mul_nonneg (sub_nonneg.2 h1) (smoothTransition.nonneg (1 - u))
    rw [fan]
    constructor <;> linarith

/-- The profile has velocity one at the vertex. -/
theorem hasDerivAt_fan_zero : HasDerivAt fan 1 0 := by
  have h : HasDerivAt smoothTransition 0 (1 - (0 : ℝ)) := by
    have h0 : IsLocalMax smoothTransition (1 - (0 : ℝ)) := Filter.Eventually.of_forall fun y => by
      rw [smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 1 - 0 by norm_num)]
      exact smoothTransition.le_one y
    have h1 := ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      (1 - (0 : ℝ))).hasDerivAt
    rwa [h0.deriv_eq_zero] at h1
  have := (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul
    (h.comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub 1))).const_sub 1
  exact this.congr_deriv (by simp [smoothTransition.one_of_one_le])

/-- The positions of the strands increase with the index. -/
theorem strandPos_lt {n : ℕ} {i j : Fin n} (h : i < j) : strandPos n i < strandPos n j := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hij : (i : ℝ) < j := by exact_mod_cast h
  exact div_lt_div_of_pos_right (by linarith) hn

/-- Different strands have different positions. -/
theorem strandPos_injective (n : ℕ) : Function.Injective (strandPos n) :=
  fun i j h => (lt_trichotomy i j).elim (fun h1 => absurd h (strandPos_lt h1).ne) fun h1 =>
    h1.elim id fun h2 => absurd h (strandPos_lt h2).ne'

/-- Reversing the index negates the position. -/
theorem strandPos_rev {n : ℕ} (i : Fin n) : strandPos n (Fin.rev i) = -strandPos n i := by
  have h : ((Fin.rev i : Fin n) : ℝ) = n - (i + 1) := by
    rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt i.isLt)]
    push_cast
    ring
  rw [strandPos, strandPos, h]
  ring

/-- The positions of the strands lie strictly between `-1` and `1`. -/
theorem abs_strandPos_lt_one {n : ℕ} (i : Fin n) : |strandPos n i| < 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [strandPos, abs_div, abs_of_pos hn, div_lt_one hn, abs_lt]
  constructor <;> linarith

end WebPicture

namespace WallTangle

open WebPicture

variable {n m : ℕ}

/-- The arcs `g a`, each a function of the time from its end `b`, with the states `sA` at these
ends and `sB` at the others. -/
def bandTangle (b : Bool) (g : Fin m → ℝ → ModelVec) (sA sB : Fin m → Fin n) : Data n 0 m :=
  vertical (Sum.elim (fun i => i.elim0) fun a τ => g a (depth b τ))
    (Sum.elim (fun i => i.elim0) fun a e => bif e == b then sA a else sB a)

/-- The sign of the direction of the arcs of a band. -/
def bandSign (b : Bool) : ℝ :=
  bif b then -1 else 1

/-- The sign of a band is nonzero. -/
theorem bandSign_ne (b : Bool) : bandSign b ≠ 0 := by
  cases b <;> norm_num [bandSign]

variable {b : Bool} {g g' : Fin m → ℝ → ModelVec} {sA sB : Fin m → Fin n}
  {side : Fin 0 → Bool} {line : Fin 0 → ℝ}

/-- The velocity of an arc of a band, with the sign of its direction. -/
theorem hasDerivAt_band (hd : ∀ a u, HasDerivAt (g a) (g' a u) u) (a : Fin m) (τ : ℝ) :
    HasDerivAt (fun τ => g a (depth b τ)) (bandSign b • g' a (depth b τ)) τ := by
  refine (hd a _).scomp τ ?_
  cases b
  · exact hasDerivAt_id τ
  · exact ((hasDerivAt_id τ).const_sub (1 : ℝ)).congr_deriv rfl

/-- The ends of an arc of a band are its values at the times zero and one. -/
theorem endPos_band (a : Fin m) (e : Bool) :
    (bandTangle b g sA sB).endPos (.inr a, e) = g a (bif e == b then 0 else 1) := by
  show g a (depth b (endTime e)) = _
  cases b <;> cases e <;> simp [depth, endTime]

/-- The velocity at the first end of an arc of a band. -/
theorem endVelocity_band (hd : ∀ a u, HasDerivAt (g a) (g' a u) u) (a : Fin m) :
    (bandTangle b g sA sB).endVelocity (.inr a, b) = bandSign b • g' a 0 := by
  show derivWithin (fun τ => g a (depth b τ)) (Icc 0 1) (endTime b) = _
  rw [(hasDerivAt_band hd a _).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc one_pos _ (endTime_mem b)), depth_endTime]

/-- Every time from an end is reached in the unit interval. -/
theorem depth_surjOn (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ τ ∈ Icc (0 : ℝ) 1, depth b τ = u := by
  cases b
  · exact ⟨u, hu, rfl⟩
  · exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp [depth]⟩

/-- The oriented framed points of a band. -/
theorem frames_band (hd : ∀ a u, HasDerivAt (g a) (g' a u) u)
    (hx : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (g a u).1 0) :
    frames (bandTangle b g sA sB) =
      ⋃ a, ⋃ u ∈ Icc (0 : ℝ) 1, upPairs (g a u) (bandSign b • g' a u) := by
  rw [bandTangle, frames_vertical
    (pos' := Sum.elim (fun i => i.elim0) fun a τ => bandSign b • g' a (depth b τ))
    (Sum.forall.2 ⟨fun i => i.elim0, fun a τ _ => (hasDerivAt_band hd a τ).hasDerivWithinAt⟩)
    (Sum.forall.2 ⟨fun i => i.elim0, fun a τ hτ => hx a _ (depth_mem hτ)⟩),
    iUnion_sum, iUnion_of_empty (s := fun a : Fin 0 => _), empty_union]
  simp only [Sum.elim_inr]
  refine iUnion_congr fun a => subset_antisymm (iUnion₂_subset fun τ hτ p hp =>
    mem_iUnion₂.2 ⟨_, depth_mem hτ, hp⟩) (iUnion₂_subset fun u hu p hp => ?_)
  obtain ⟨τ, hτ, rfl⟩ := depth_surjOn b hu
  exact mem_iUnion₂.2 ⟨τ, hτ, hp⟩

/-- The arcs `g` fan out of a common vertex at the time `0` and end on the wall at the time `1`,
where their heights differ. -/
structure IsFan (g g' : Fin m → ℝ → ModelVec) : Prop where
  deriv : ∀ a u, HasDerivAt (g a) (g' a u) u
  smooth : ∀ a, ContDiff ℝ ∞ (g a)
  common : ∀ a a', g a 0 = g a' 0
  pos : ∀ a, ∀ u ∈ Ico (0 : ℝ) 1, 0 < (g a u).1 0
  wall : ∀ a, (g a 1).1 0 = 0
  mem_box : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, g a u ∈ box
  velocity : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, (g' a u).1 ≠ 0
  injective : ∀ a a', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, g a u = g a' u' →
    (a = a' ∧ u = u') ∨ (u = 0 ∧ u' = 0)
  rays : ∀ a a', a ≠ a' → ∀ c : ℝ, 0 < c → (g' a' 0).1 ≠ c • (g' a 0).1
  height : Function.Injective fun a => (g a 1).2

namespace IsFan

/-- The arcs of a fan stay on the side of the wall. -/
theorem zero_le (hg : IsFan g g') (a : Fin m) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ (g a u).1 0 :=
  (hg.mem_box a u hu).1

/-- An end of a fan on the wall is the second end of its arc. -/
theorem eq_of_wall (hg : IsFan g g') {a : Fin m} {e : Bool}
    (h : ((bandTangle b g sA sB).endPos (.inr a, e)).1 0 = 0) : e = !b := by
  rw [endPos_band] at h
  rcases Bool.eq_or_eq_not e b with rfl | h'
  · simp only [beq_self_eq_true, cond_true] at h
    exact absurd h (hg.pos a 0 ⟨le_rfl, one_pos⟩).ne'
  · exact h'

/-- An end of a fan off the wall is the first end of its arc. -/
theorem eq_of_interior (hg : IsFan g g') {a : Fin m} {e : Bool}
    (h : 0 < ((bandTangle b g sA sB).endPos (.inr a, e)).1 0) : e = b := by
  rw [endPos_band] at h
  rcases Bool.eq_or_eq_not e b with rfl | rfl
  · rfl
  · simp [hg.wall a] at h

/-- A fan is a tangle. -/
theorem isTangle {g g' : Fin n → ℝ → ModelVec} {sA sB : Fin n → Fin n} (hg : IsFan g g') :
    IsTangle side line (bandTangle b g sA sB) where
  smooth := by
    rintro (i | a)
    · exact i.elim0
    · have hdepth : ContDiff ℝ ∞ (depth b) := by
        cases b
        · exact contDiff_id
        · exact contDiff_const.sub contDiff_id
      exact ((hg.smooth a).comp hdepth).contDiffOn
  continuous _ := continuousOn_const
  indep := by
    rintro (i | a) τ hτ
    · exact i.elim0
    · show LinearIndependent ℝ ![derivWithin (fun τ => g a (depth b τ)) (Icc 0 1) τ, (0, 1)]
      rw [(hasDerivAt_band hg.deriv a τ).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc one_pos τ hτ)]
      refine LinearIndependent.pair_iff.2 fun r s h => ?_
      have h1 : r • bandSign b • (g' a (depth b τ)).1 = 0 := by simpa using congrArg Prod.fst h
      obtain rfl := (smul_eq_zero.1 h1).resolve_right
        (smul_ne_zero (bandSign_ne b) (hg.velocity a _ (depth_mem hτ)))
      simpa using congrArg Prod.snd h
  interior := by
    rintro (i | a) τ hτ
    · exact i.elim0
    · refine hg.pos a _ ⟨(depth_mem (Ioo_subset_Icc_self hτ)).1, ?_⟩
      cases b <;> simp [depth] <;> linarith [hτ.1, hτ.2]
  germ i := i.elim0
  mem_box_inl i := i.elim0
  mem_box_inr a τ hτ := hg.mem_box a _ (depth_mem hτ)
  injective := by
    rintro (i | a) (i' | a') τ hτ τ' hτ' h
    iterate 3 first | exact i.elim0 | exact i'.elim0
    rcases hg.injective a a' _ (depth_mem hτ) _ (depth_mem hτ') h with ⟨rfl, h1⟩ | ⟨h1, h2⟩
    · exact .inl ⟨rfl, depth_injective b h1⟩
    · have hz : ∀ {t : ℝ}, depth b t = 0 → t = 0 ∨ t = 1 := fun {t} ht => by
        cases b
        · exact .inl ht
        · exact .inr (by simp only [depth, cond_true] at ht; linarith)
      refine .inr ⟨hz h1, hz h2, ?_⟩
      show 0 < (g a (depth b τ)).1 0
      rw [h1]
      exact hg.pos a 0 ⟨le_rfl, one_pos⟩
  wall_framing _ _ _ := ⟨1, one_pos, rfl⟩
  wall_height := by
    rintro ⟨i | a, e⟩ ⟨i' | a', e'⟩ _ _ hx hy h
    iterate 3 first | exact i.elim0 | exact i'.elim0
    obtain rfl := hg.eq_of_wall hx
    obtain rfl := hg.eq_of_wall hy
    rw [endPos_band, endPos_band] at h
    simp only [Bool.not_beq_self, cond_false] at h
    rw [hg.height h]
  vertex := by
    rintro ⟨i | a, e⟩ - hpos
    · exact i.elim0
    obtain rfl := hg.eq_of_interior hpos
    have h0 : ∀ a', (bandTangle e g sA sB).endPos (.inr a', e) = g a' 0 := fun a' => by
      simp [endPos_band]
    have key : ∀ y, InnerEnd side y →
        (bandTangle e g sA sB).endPos y = (bandTangle e g sA sB).endPos (.inr a, e) →
        ∃ a', y = (.inr a', e) := by
      rintro ⟨i | a', e'⟩ - hy
      · exact i.elim0
      · exact ⟨a', by rw [hg.eq_of_interior (a := a') (e := e') (hy ▸ hpos)]⟩
    refine ⟨?_, fun y hy he => ?_⟩
    · rw [show {y | InnerEnd side y ∧ (bandTangle e g sA sB).endPos y =
          (bandTangle e g sA sB).endPos (.inr a, e)} =
          range fun a' : Fin n => ((.inr a', e) : (Fin 0 ⊕ Fin n) × Bool) from ?_]
      · rw [← image_univ, ncard_image_of_injective _ fun p q h => by simpa using h,
          ncard_univ, Nat.card_fin]
      · refine Subset.antisymm (fun y hy => ?_) ?_
        · obtain ⟨a', rfl⟩ := key y hy.1 hy.2
          exact mem_range_self a'
        · rintro _ ⟨a', rfl⟩
          exact ⟨trivial, by rw [h0, h0, hg.common a' a]⟩
    · obtain ⟨a', rfl⟩ := key y hy he
      refine ⟨rfl, rfl, ?_⟩
      rcases eq_or_ne a' a with rfl | hne
      · exact .inl rfl
      refine .inr fun c r hc hv => ?_
      rw [endVelocity_band hg.deriv, endVelocity_band hg.deriv] at hv
      have h1 : bandSign e • (g' a' 0).1 = c • bandSign e • (g' a 0).1 := by
        simpa [Data.endFraming, bandTangle, vertical] using congrArg Prod.fst hv
      rw [smul_comm c] at h1
      exact hg.rays a a' hne.symm c hc (smul_right_injective _ (bandSign_ne e) h1)

/-- A fan has one vertex. -/
theorem vertices_band (hg : IsFan g g') [NeZero m] :
    vertices side (bandTangle b g sA sB) = {modelPoint (g 0 0)} := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i | a, e⟩, -, hpos, rfl⟩
    · exact i.elim0
    · obtain rfl := hg.eq_of_interior hpos
      rw [mem_singleton_iff, endPos_band, beq_self_eq_true, cond_true, hg.common a 0]
  · rintro rfl
    refine ⟨(.inr 0, b), trivial, ?_, ?_⟩ <;> rw [endPos_band, beq_self_eq_true, cond_true]
    exact hg.pos 0 0 ⟨le_rfl, one_pos⟩

/-- The end points on the wall of a fan. -/
theorem states_band (hg : IsFan g g') (l : Fin n) :
    states side (bandTangle b g sA sB) l = {p | ∃ a, sB a = l ∧ p = modelPoint (g a 1)} := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i | a, e⟩, -, h0, rfl, rfl⟩
    · exact i.elim0
    · obtain rfl := hg.eq_of_wall h0
      exact ⟨a, by simp [bandTangle, vertical], by simp [endPos_band]⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨(.inr a, !b), trivial, by simp [endPos_band, hg.wall a], by simp [endPos_band],
      by simp [bandTangle, vertical]⟩

end IsFan

/-- The arcs `g` have both ends on the wall, all at different heights, and are otherwise apart in
the interior. -/
structure IsArcs (g g' : Fin m → ℝ → ModelVec) : Prop where
  deriv : ∀ a u, HasDerivAt (g a) (g' a u) u
  smooth : ∀ a, ContDiff ℝ ∞ (g a)
  pos : ∀ a, ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (g a u).1 0
  wall : ∀ a, (g a 0).1 0 = 0 ∧ (g a 1).1 0 = 0
  mem_box : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, g a u ∈ box
  velocity : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, (g' a u).1 ≠ 0
  injective : ∀ a a', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, g a u = g a' u' →
    a = a' ∧ u = u'
  height : Function.Injective (Sum.elim (fun a => (g a 0).2) fun a => (g a 1).2)

namespace IsArcs

/-- Arcs with their ends on the wall form a tangle. -/
theorem isTangle (hg : IsArcs g g') : IsTangle side line (bandTangle b g sA sB) := by
  have hdepth : ContDiff ℝ ∞ (depth b) := by
    cases b
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  refine isTangle_vertical ?_ ?_ ?_ (fun i => i.elim0) (fun i => i.elim0)
    (fun a τ hτ => hg.mem_box a _ (depth_mem hτ)) ?_ ?_ ?_
  · rintro (i | a)
    · exact i.elim0
    · exact ((hg.smooth a).comp hdepth).contDiffOn
  · rintro (i | a) τ hτ
    · exact i.elim0
    · simp only [Sum.elim_inr]
      rw [(hasDerivAt_band hg.deriv a τ).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc one_pos τ hτ)]
      exact smul_ne_zero (bandSign_ne b) (hg.velocity a _ (depth_mem hτ))
  · rintro (i | a) τ hτ
    · exact i.elim0
    · refine hg.pos a _ ?_
      cases b <;> simp [depth] <;> constructor <;> linarith [hτ.1, hτ.2]
  · rintro (i | a) (i' | a') τ hτ τ' hτ' h
    iterate 3 first | exact i.elim0 | exact i'.elim0
    obtain ⟨rfl, h1⟩ := hg.injective a a' _ (depth_mem hτ) _ (depth_mem hτ') h
    exact ⟨rfl, depth_injective b h1⟩
  · rintro ⟨i | a, e⟩ -
    · exact i.elim0
    · show (g a (depth b (endTime e))).1 0 = 0
      obtain ⟨h0, h1⟩ := hg.wall a
      cases b <;> cases e <;> simpa [depth, endTime]
  · rintro ⟨i | a, e⟩ ⟨i' | a', e'⟩ - - h
    iterate 3 first | exact i.elim0 | exact i'.elim0
    have key : ∀ a e, (Sum.elim (fun a => (g a 0).2) fun a => (g a 1).2)
        (bif e == b then Sum.inl a else Sum.inr a) = (g a (depth b (endTime e))).2 := by
      intro a e
      cases b <;> cases e <;> simp [depth, endTime]
    have := hg.height ((key a e).trans (h.trans (key a' e').symm))
    cases b <;> cases e <;> cases e' <;> simp_all

/-- Arcs have no vertices. -/
theorem vertices_band (hg : IsArcs g g') :
    vertices side (bandTangle b g sA sB) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro p ⟨⟨i | a, e⟩, -, hpos, -⟩
  · exact i.elim0
  · rw [endPos_band] at hpos
    cases h : e == b <;> rw [h] at hpos
    · exact hpos.ne' (hg.wall a).2
    · exact hpos.ne' (hg.wall a).1

/-- The end points of arcs. -/
theorem states_band (hg : IsArcs g g') (l : Fin n) :
    states side (bandTangle b g sA sB) l = {p | ∃ a, (sA a = l ∧ p = modelPoint (g a 0)) ∨
      (sB a = l ∧ p = modelPoint (g a 1))} := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i | a, e⟩, -, -, rfl, rfl⟩
    · exact i.elim0
    · refine ⟨a, ?_⟩
      rcases Bool.eq_or_eq_not e b with rfl | rfl
      · exact .inl ⟨by simp [bandTangle, vertical], by simp [endPos_band]⟩
      · exact .inr ⟨by simp [bandTangle, vertical], by simp [endPos_band]⟩
  · rintro ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(.inr a, b), trivial, by simp [endPos_band, hg.wall a], by simp [endPos_band],
        by simp [bandTangle, vertical]⟩
    · exact ⟨(.inr a, !b), trivial, by simp [endPos_band, hg.wall a], by simp [endPos_band],
        by simp [bandTangle, vertical]⟩

end IsArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin 0 → Fin nE × Bool} {δ : Fin 0 → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- A smooth family of bands gives isotopic webs. -/
theorem IsBase.mk_plug_band_congr {line : Fin 0 → ℝ} (hB : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) {G : ℝ → Fin m → ℝ → ModelVec} {g₀ g₁ : Fin m → ℝ → ModelVec}
    (hG : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line (bandTangle b (G r) sA sB))
    (hs : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 a p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (h₀ : G 0 = g₀) (h₁ : G 1 = g₁)
    (hT₀ : IsTangle (fun i => (loc i).2) line (bandTangle b g₀ sA sB))
    (hT₁ : IsTangle (fun i => (loc i).2) line (bandTangle b g₁ sA sB)) :
    StatedSLnSkein.mk o R v (hB.plug s hT₀) = StatedSLnSkein.mk o R v (hB.plug s hT₁) := by
  subst h₀ h₁
  refine StatedSLnSkein.mk_eq_of_isotopic (.rel _ _
    (hB.deformation_plug s (T := fun r => bandTangle b (G r) sA sB) hG ?_ ?_ rfl))
  · rintro (i | a)
    · exact i.elim0
    · have hdepth : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, depth b p.2) := by
        cases b
        · exact contDiff_fst.prodMk contDiff_snd
        · exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
      exact (hs a).comp hdepth.contDiffOn fun p hp => ⟨hp.1, depth_mem hp.2⟩
  · exact fun a => continuousOn_const

end WallTangle

end Skein
