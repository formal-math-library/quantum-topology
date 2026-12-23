/-
The turns about the spots of a side along which a passage returns.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandArcs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Interleave
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.SegmentReturn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Junction
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripEnds
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwoLevels

/-!
# Turns about spots

A passage back to the side it came from encloses exactly one spot of that side, as passages do not
interleave and no piece has turns zero. So with one such passage every passage from a spot of
that side is a turn to one of the two gaps beside it. A turn encloses no point of the side from
which a passage goes on otherwise: such a point would be the start of a turn to the same spot.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsTurn`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_turn_of_spot`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.isTurn_of_mem`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.not_isTurn_of_between`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ} {right : Bool}
  {u w u' w' : ℝ} {c c' : ℝ → ℂ}

omit [T2Space M] in
/-- The side with the given flag of the strip with index `k`. -/
private theorem side_mem (k : ℤ) (right : Bool) (y : ℝ) :
    (⟨(sideSpot k right).re, y⟩ : ℂ) ∈ stripSides k := by
  cases right
  exacts [.inl rfl, .inr rfl]

variable (F) in
/-- A passage between the point of the height `y` in a gap of a side and the spot `N` of it. -/
def IsTurn (γ : C(ℝ, L)) (k : ℤ) (right : Bool) (y : ℝ) (N : ℤ) : Prop :=
  IsGap y ∧ ∃ u w c, F.IsPassage γ k u w c ∧
    (c u = ⟨(sideSpot k right).re, y⟩ ∧ c w = ⟨(sideSpot k right).re, N⟩ ∨
      c u = ⟨(sideSpot k right).re, N⟩ ∧ c w = ⟨(sideSpot k right).re, y⟩)

/-- The coordinates that make the given side the line `re = 0` of the unit strip. -/
private def sideCoord (k : ℤ) (right : Bool) (z : ℂ) : ℂ :=
  ⟨(if right then -1 else 1) * (2 * (z.re - (sideSpot k right).re)), z.im⟩

private theorem continuous_sideCoord (k : ℤ) (right : Bool) : Continuous (sideCoord k right) :=
  Complex.equivRealProdCLM.symm.continuous.comp (g := fun p : ℝ × ℝ =>
    Complex.equivRealProdCLM.symm p) (f := fun z : ℂ =>
      ((if right then -1 else 1) * (2 * (z.re - (sideSpot k right).re)), z.im)) (by fun_prop)

private theorem sideCoord_injective (k : ℤ) (right : Bool) : Injective (sideCoord k right) :=
  fun z z' h => by
    simp only [sideCoord, Complex.mk.injEq] at h
    refine Complex.ext ?_ h.2
    cases right <;> simp at h <;> linarith [h.1]

private theorem sideCoord_re_mem {z : ℂ} (h : z ∈ spotStrip k) :
    (sideCoord k right z).re ∈ Icc (0 : ℝ) 1 := by
  cases right <;> simp [sideCoord, sideSpot] <;> constructor <;> linarith [h.1, h.2]

private theorem sideCoord_re_cases {z : ℂ} (h : z ∈ stripSides k) :
    (sideCoord k right z).re = 0 ∧ z.re = (sideSpot k right).re ∨
      (sideCoord k right z).re = 1 ∧ z.re ≠ (sideSpot k right).re := by
  rcases h with g | g <;> cases right
  · exact .inl ⟨by simp [sideCoord, sideSpot, g], g⟩
  · exact .inr ⟨by simp [sideCoord, sideSpot, g]; ring, by simp [sideSpot, g]⟩
  · exact .inr ⟨by simp [sideCoord, sideSpot, g]; ring, by simp [sideSpot, g]⟩
  · exact .inl ⟨by simp [sideCoord, sideSpot, g], g⟩

omit [T2Space M] in
/-- Distinct passages with distinct ends are apart. -/
private theorem disjoint_of_ends (hγ : IsCrossingCircle (D := D) γ)
    (h : F.IsPassage γ k u w c) (h' : F.IsPassage γ k u' w' c')
    (he : ∀ x ∈ ({c u, c w} : Set ℂ), x ≠ c' u' ∧ x ≠ c' w') :
    Disjoint (c '' Icc u w) (c' '' Icc u' w') := by
  have hend : ∀ {a b : ℝ} {d : ℝ → ℂ}, F.IsPassage γ k a b d → ∀ t ∈ Icc a b,
      d t ∈ stripSides k → d t = d a ∨ d t = d b := fun hd t ht hs => by
    rcases ht.1.eq_or_lt with g | g
    · exact .inl (by rw [g])
    rcases ht.2.eq_or_lt with g' | g'
    · exact .inr (by rw [g'])
    exact absurd hs (hd.notMem_sides ⟨g, g'⟩)
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', ht''⟩
  by_cases hs : c t ∈ stripSides k
  · obtain ⟨g1, g2⟩ := he (c t) (by simpa using hend h t ht hs)
    rcases hend h' t' ht' (ht''.symm ▸ hs) with g | g <;> rw [ht''] at g
    exacts [g1 g, g2 g]
  · obtain ⟨j, hu, hw, -, hall⟩ := h.eq_of_meet hγ h' (x := t) (y := t')
      ⟨lt_of_le_of_ne ht.1 fun g => hs (g ▸ h.left_mem),
        lt_of_le_of_ne ht.2 fun g => hs (g ▸ h.right_mem)⟩
      ⟨lt_of_le_of_ne ht'.1 fun g => hs (ht'' ▸ g ▸ h'.left_mem),
        lt_of_le_of_ne ht'.2 fun g => hs (ht'' ▸ g ▸ h'.right_mem)⟩ ht''.symm
    exact (he (c u) (.inl rfl)).1 (by rw [hu, hall u (left_mem_Icc.2 h.lt.le)])

omit [T2Space M] in
/-- **No interleaving**: a passage from between the ends of one back to the side ends between
them on that side. -/
theorem IsPassage.other_end_mem (hγ : IsCrossingCircle (D := D) γ)
    (h : F.IsPassage γ k u w c) (h' : F.IsPassage γ k u' w' c') {a b y : ℝ}
    (hends : c u = ⟨(sideSpot k right).re, a⟩ ∧ c w = ⟨(sideSpot k right).re, b⟩ ∨
      c u = ⟨(sideSpot k right).re, b⟩ ∧ c w = ⟨(sideSpot k right).re, a⟩)
    (hay : a < y) (hyb : y < b) {z : ℂ}
    (hends' : c' u' = ⟨(sideSpot k right).re, y⟩ ∧ c' w' = z ∨
      c' u' = z ∧ c' w' = ⟨(sideSpot k right).re, y⟩) :
    z.re = (sideSpot k right).re ∧ z.im ∈ Icc a b := by
  set X := (sideSpot k right).re
  by_cases hza : z = ⟨X, a⟩
  · exact ⟨by rw [hza], by rw [hza]; exact ⟨le_rfl, (hay.trans hyb).le⟩⟩
  by_cases hzb : z = ⟨X, b⟩
  · exact ⟨by rw [hzb], by rw [hzb]; exact ⟨(hay.trans hyb).le, le_rfl⟩⟩
  have hne : ∀ x ∈ ({c u, c w} : Set ℂ), x ≠ c' u' ∧ x ≠ c' w' := by
    have hya : (⟨X, y⟩ : ℂ) ≠ ⟨X, a⟩ := fun g => hay.ne' (congrArg Complex.im g)
    have hyb' : (⟨X, y⟩ : ℂ) ≠ ⟨X, b⟩ := fun g => hyb.ne (congrArg Complex.im g)
    intro x hx
    obtain rfl | rfl : x = ⟨X, a⟩ ∨ x = ⟨X, b⟩ := by
      rcases hx with rfl | rfl <;> rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩ <;> simp_all
    · rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g']
      exacts [⟨hya.symm, Ne.symm hza⟩, ⟨Ne.symm hza, hya.symm⟩]
    · rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g']
      exacts [⟨hyb'.symm, Ne.symm hzb⟩, ⟨Ne.symm hzb, hyb'.symm⟩]
  have hz : z ∈ stripSides k := by
    rcases hends' with ⟨-, g⟩ | ⟨g, -⟩
    exacts [g ▸ h'.right_mem, g ▸ h'.left_mem]
  set f := sideCoord k right
  have hd : Disjoint (f '' (c '' Icc u w)) (f '' (c' '' Icc u' w')) :=
    (disjoint_image_iff (sideCoord_injective k right)).2 (disjoint_of_ends hγ h h' hne)
  have hfc : ∀ {p q : ℝ} {d : ℝ → ℂ}, F.IsPassage γ k p q d →
      IsPathConnected (f '' (d '' Icc p q)) ∧ IsCompact (f '' (d '' Icc p q)) ∧
        ∀ x ∈ f '' (d '' Icc p q), x.re ∈ Icc (0 : ℝ) 1 := fun {p q d} hd' => by
    refine ⟨?_, (isCompact_Icc.image_of_continuousOn hd'.continuousOn).image
      (continuous_sideCoord k right), ?_⟩
    · rw [← image_comp]
      exact ((convex_Icc p q).isPathConnected (nonempty_Icc.2 hd'.lt.le)).image'
        ((continuous_sideCoord k right).comp_continuousOn hd'.continuousOn)
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact sideCoord_re_mem (hd'.mem_spotStrip ht)
  obtain ⟨hA, hAc, hAs⟩ := hfc h
  obtain ⟨hB, hBc, hBs⟩ := hfc h'
  have hmA : f ⟨X, a⟩ ∈ f '' (c '' Icc u w) ∧ f ⟨X, b⟩ ∈ f '' (c '' Icc u w) := by
    rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [← g, ← g']
    exacts [⟨⟨_, mem_image_of_mem c (left_mem_Icc.2 h.lt.le), rfl⟩,
      ⟨_, mem_image_of_mem c (right_mem_Icc.2 h.lt.le), rfl⟩⟩,
      ⟨⟨_, mem_image_of_mem c (right_mem_Icc.2 h.lt.le), rfl⟩,
      ⟨_, mem_image_of_mem c (left_mem_Icc.2 h.lt.le), rfl⟩⟩]
  have hmB : f ⟨X, y⟩ ∈ f '' (c' '' Icc u' w') ∧ f z ∈ f '' (c' '' Icc u' w') := by
    rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [← g, ← g']
    exacts [⟨⟨_, mem_image_of_mem c' (left_mem_Icc.2 h'.lt.le), rfl⟩,
      ⟨_, mem_image_of_mem c' (right_mem_Icc.2 h'.lt.le), rfl⟩⟩,
      ⟨⟨_, mem_image_of_mem c' (right_mem_Icc.2 h'.lt.le), rfl⟩,
      ⟨_, mem_image_of_mem c' (left_mem_Icc.2 h'.lt.le), rfl⟩⟩]
  have h0 : ∀ t : ℝ, (f ⟨X, t⟩).re = 0 := fun t => by simp [f, sideCoord, X]
  rcases sideCoord_re_cases (right := right) hz with ⟨hz0, hzX⟩ | ⟨hz1, -⟩
  · refine ⟨hzX, not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · exact not_interleaved hB hBc hA.isConnected.isPreconnected hAc hBs hAs hd.symm hmB.1 hmB.2
        hmA.1 hmA.2 (h0 y) (h0 a) hay (.inl hz0) (.inl (h0 b)) (fun _ => hlt) (fun _ => hyb)
        fun g => by simp [show (f z).re = 0 from hz0] at g
    · exact not_interleaved hA hAc hB.isConnected.isPreconnected hBc hAs hBs hd hmA.2 hmA.1
        hmB.1 hmB.2 (h0 b) (h0 y) hyb (.inl (h0 a)) (.inl hz0) (fun _ => hay) (fun _ => hlt)
        fun g => by simp [h0] at g
  · exact (not_interleaved hA hAc hB.isConnected.isPreconnected hBc hAs hBs hd hmA.2 hmA.1
      hmB.1 hmB.2 (h0 b) (h0 y) hyb (.inl (h0 a)) (.inr hz1) (fun _ => hay)
      (fun g => by simp [show (f z).re = 1 from hz1] at g) fun g => by simp [h0] at g).elim

namespace IsTautCircle

variable (hT : F.IsTautCircle γ)
include hT

/-- **No passage back into its own gap**: its turns would be zero. -/
theorem floor_ne (h : F.IsPassage γ k u w c) {a b : ℝ}
    (hu : c u = ⟨(sideSpot k right).re, a⟩) (hw : c w = ⟨(sideSpot k right).re, b⟩)
    (ha : IsGap a) (hb : IsGap b) : ⌊a⌋ ≠ ⌊b⌋ := fun hfl => by
  have hi : stripPart k ≠ 0 := by unfold stripPart; split_ifs <;> decide
  obtain ⟨W, G, R, hM⟩ := F.exists_isPartMap hi
  have hoff : ∀ t ∈ Icc u w, c t ∉ spots := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | g
    · rw [hu]; exact notMem_spots_of_isGap ha
    rcases ht.2.eq_or_lt with rfl | g'
    · rw [hw]; exact notMem_spots_of_isGap hb
    exact h.notMem_spots ⟨g, g'⟩
  have hval : ∀ t ∈ Icc u w, (γ t : M) = F.chart (c t) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | g
    · exact h.eq_chart_end (.inl rfl) (hoff u ht)
    rcases ht.2.eq_or_lt with rfl | g'
    · exact h.eq_chart_end (.inr rfl) (hoff t ht)
    exact (h.lift t ⟨g, g'⟩).symm
  have hx : ∀ y : ℝ, ((⟨(sideSpot k right).re, y⟩ : ℂ)).re =
      ((k : ℝ) + ((if right then 1 else 0 : ℤ) : ℝ)) / 2 := fun y => by
    cases right <;> simp [sideSpot]
  obtain ⟨θ, hθ, hθG, he⟩ := F.exists_closed_lift_of_passage hM.continuousOn
    (fun x hx hx' => (hM.eq_one_iff x hx).2 hx') rfl h.lt h.continuousOn hoff h.re_mem
    (x := if right then 1 else 0) (by cases right <;> simp) (by rw [hu, hx]) (by rw [hw, hx])
    (by rw [hu, hw]; exact hfl)
  have hD' : ∀ t ∈ Icc u w, ((γ t : M) ∈ D' ↔ t = u ∨ t = w) := fun t ht => by
    rw [hval t ht, F.chart_mem_dividing _ (hoff t ht)]
    refine ⟨fun ⟨m, hm⟩ => ?_, ?_⟩
    · rcases ht.1.eq_or_lt with g | g
      · exact .inl g.symm
      rcases ht.2.eq_or_lt with g' | g'
      · exact .inr g'
      obtain ⟨h1, h2⟩ := h.re_mem t ⟨g, g'⟩
      rw [hm] at h1 h2
      have e1 : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
      have e2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < k + 1 by linarith)
      omega
    · rintro (rfl | rfl) <;> refine ⟨k + (if right then 1 else 0), ?_⟩
      · rw [hu, hx]; push_cast; ring
      · rw [hw, hx]; push_cast; ring
  have hshort : w ≤ u + 1 := by
    by_contra hlt
    have hm : u + 1 ∈ Icc u w := ⟨by linarith, by linarith⟩
    have hp : (γ (u + 1) : M) ∈ D' := by
      rw [hT.isCrossingCircle.periodic u]
      exact (hD' u (left_mem_Icc.2 h.lt.le)).2 (.inl rfl)
    rcases (hD' _ hm).1 hp with g | g <;> linarith
  refine hT.essential _ hi G hM.continuousOn hM.eq_one_iff hM.injOn hM.image_eq hM.fst_eq_one u w
    ⟨h.lt, (continuous_subtype_val.comp γ.continuous).continuousOn, fun t ht => ?_,
      (hD' u (left_mem_Icc.2 h.lt.le)).2 (.inl rfl), (hD' w (right_mem_Icc.2 h.lt.le)).2 (.inr rfl),
      fun t ht hd => ?_⟩ hshort θ hθ (fun t ht => by rw [hval t ht]; exact hθG t ht) he
  · show (γ t : M) ∈ _
    rw [hval t ht]
    exact ⟨F.image_strip k ⟨_, ⟨h.mem_spotStrip ht, hoff t ht⟩, rfl⟩,
      (F.chart_mem (hoff t ht)).1⟩
  · rcases (hD' t (Ioo_subset_Icc_self ht)).1 hd with g | g
    exacts [ht.1.ne' g, ht.2.ne g]

variable {a b : ℝ}

/-- **A return encloses one spot.** -/
theorem floor_eq_of_return (h : F.IsPassage γ k u w c)
    (hends : c u = ⟨(sideSpot k right).re, a⟩ ∧ c w = ⟨(sideSpot k right).re, b⟩ ∨
      c u = ⟨(sideSpot k right).re, b⟩ ∧ c w = ⟨(sideSpot k right).re, a⟩)
    (ha : IsGap a) (hb : IsGap b) (hab : a < b) : ⌊b⌋ = ⌊a⌋ + 1 := by
  have hne : ⌊a⌋ ≠ ⌊b⌋ := by
    rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩
    exacts [hT.floor_ne h g g' ha hb, (hT.floor_ne h g g' hb ha).symm]
  have hmono := Int.floor_mono hab.le
  by_contra hbad
  have hlt : a + 1 < b := by
    have h2 : (⌊a⌋ : ℝ) + 2 ≤ ⌊b⌋ := by exact_mod_cast (show ⌊a⌋ + 2 ≤ ⌊b⌋ by omega)
    linarith [Int.lt_floor_add_one a, Int.floor_le b]
  have hn : ∀ y : ℝ, (⟨(sideSpot k right).re, y⟩ : ℂ) + ((1 : ℤ) : ℂ) * Complex.I =
      ⟨(sideSpot k right).re, y + 1⟩ := fun y => Complex.ext (by simp) (by simp)
  obtain ⟨-, -, h2⟩ := h.other_end_mem hT.isCrossingCircle (h.add_height 1) hends
    (y := a + 1) (by linarith) hlt (z := ⟨(sideSpot k right).re, b + 1⟩) (by
      rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩
      exacts [.inl ⟨by rw [g, hn], by rw [g', hn]⟩, .inr ⟨by rw [g, hn], by rw [g', hn]⟩])
  simp only at h2
  linarith

/-- **Each passage from a spot of the side of a return is a turn to a gap beside it.** -/
theorem exists_turn_of_spot (h : F.IsPassage γ k u w c)
    (hends : c u = ⟨(sideSpot k right).re, a⟩ ∧ c w = ⟨(sideSpot k right).re, b⟩ ∨
      c u = ⟨(sideSpot k right).re, b⟩ ∧ c w = ⟨(sideSpot k right).re, a⟩)
    (ha : IsGap a) (hb : IsGap b) (hab : a < b) (h' : F.IsPassage γ k u' w' c') {N : ℤ} {z : ℂ}
    (hends' : c' u' = ⟨(sideSpot k right).re, N⟩ ∧ c' w' = z ∨
      c' u' = z ∧ c' w' = ⟨(sideSpot k right).re, N⟩) :
    z.re = (sideSpot k right).re ∧ F.IsTurn γ k right z.im N ∧
      (⌊z.im⌋ = N ∨ ⌊z.im⌋ + 1 = N) := by
  have hfl := hT.floor_eq_of_return h hends ha hb hab
  set n := N - ⌊b⌋
  have hn : ∀ y : ℝ, (⟨(sideSpot k right).re, y⟩ : ℂ) + (n : ℂ) * Complex.I =
      ⟨(sideSpot k right).re, y + n⟩ := fun y => Complex.ext (by simp) (by simp)
  have hlo : a + n < N := by
    have : (⌊a⌋ : ℝ) + 1 + n = N := by exact_mod_cast (show ⌊a⌋ + 1 + n = N by omega)
    linarith [Int.lt_floor_add_one a]
  have hhi : (N : ℝ) < b + n := by
    have : (⌊b⌋ : ℝ) + n = N := by exact_mod_cast (show ⌊b⌋ + n = N by omega)
    have := (show (⌊b⌋ : ℝ) < b from hb)
    linarith
  obtain ⟨hre, hlo', hhi'⟩ := (h.add_height n).other_end_mem hT.isCrossingCircle h'
    (a := a + n) (b := b + n) (by
      rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩
      exacts [.inl ⟨by rw [g, hn], by rw [g', hn]⟩, .inr ⟨by rw [g, hn], by rw [g', hn]⟩])
    hlo hhi hends'
  have hzN : z.im ≠ N := fun g => by
    have hz : z = ⟨(sideSpot k right).re, N⟩ := Complex.ext hre g
    rcases hends' with ⟨f, f'⟩ | ⟨f, f'⟩ <;> exact hT.notNull _ _ _ _ h' (by rw [f, f', hz])
  have hza : ⌊a⌋ + n ≤ ⌊z.im⌋ ∧ ⌊z.im⌋ ≤ ⌊b⌋ + n :=
    ⟨by rw [← Int.floor_add_intCast]; exact Int.floor_mono hlo',
      by rw [← Int.floor_add_intCast]; exact Int.floor_mono hhi'⟩
  have hgap : IsGap z.im := by
    refine lt_of_le_of_ne (Int.floor_le _) fun g => ?_
    rcases (show ⌊z.im⌋ = N ∨ ⌊z.im⌋ = ⌊a⌋ + n by omega) with e | e
    · exact hzN (by rw [← g, e])
    · rw [e] at g
      push_cast at g
      have := (show (⌊a⌋ : ℝ) < a from ha)
      linarith
  refine ⟨hre, ⟨hgap, u', w', c', h', ?_⟩, by omega⟩
  rw [show (⟨(sideSpot k right).re, z.im⟩ : ℂ) = z from Complex.ext hre.symm rfl]
  exact hends'.symm

/-- A passage from between a turn and its spot is a turn to the same spot. -/
theorem isTurn_of_mem {y y' : ℝ} {N : ℤ} (ht : F.IsTurn γ k right y N) (hy' : IsGap y')
    (hfl : ⌊y'⌋ = ⌊y⌋) (hadj : ⌊y⌋ = N ∨ ⌊y⌋ + 1 = N)
    (hbetween : (N : ℝ) < y' ∧ y' < y ∨ y < y' ∧ y' < N)
    (h' : F.IsPassage γ k u' w' c') {z : ℂ}
    (hends' : c' u' = ⟨(sideSpot k right).re, y'⟩ ∧ c' w' = z ∨
      c' u' = z ∧ c' w' = ⟨(sideSpot k right).re, y'⟩) :
    F.IsTurn γ k right y' N := by
  obtain ⟨hy, u, w, c, h, hends⟩ := ht
  obtain ⟨a, b, hab, hay, hyb⟩ : ∃ a b : ℝ,
      (a = N ∧ b = y ∨ a = y ∧ b = N) ∧ a < y' ∧ y' < b := by
    rcases hbetween with ⟨g, g'⟩ | ⟨g, g'⟩
    exacts [⟨N, y, .inl ⟨rfl, rfl⟩, g, g'⟩, ⟨y, N, .inr ⟨rfl, rfl⟩, g, g'⟩]
  obtain ⟨hre, hlo, hhi⟩ := h.other_end_mem hT.isCrossingCircle h' (a := a) (b := b) (by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hends.symm, hends]) hay hyb hends'
  have hz : z = ⟨(sideSpot k right).re, z.im⟩ := Complex.ext hre rfl
  have hzN : z.im = N := by
    by_contra hne
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    have hy0 : (⌊y⌋ : ℝ) < y := hy
    have hzf : ⌊z.im⌋ = ⌊y⌋ ∧ IsGap z.im := by
      have hI : (⌊y⌋ : ℝ) < z.im ∧ z.im < ⌊y⌋ + 1 := by
        have hN : (N : ℝ) = ⌊y⌋ ∨ (N : ℝ) = ⌊y⌋ + 1 :=
          hadj.imp (fun g => by exact_mod_cast g.symm) fun g => by exact_mod_cast g.symm
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hlt := lt_of_le_of_ne hlo (Ne.symm hne)
          rcases hN with g | g <;> constructor <;> linarith
        · have hlt := lt_of_le_of_ne hhi hne
          rcases hN with g | g <;> constructor <;> linarith
      have hf : ⌊z.im⌋ = ⌊y⌋ := Int.floor_eq_iff.2 ⟨hI.1.le, hI.2⟩
      exact ⟨hf, by rw [IsGap, hf]; exact hI.1⟩
    rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩
    · exact hT.floor_ne h' g (g'.trans hz) hy' hzf.2 (hfl.trans hzf.1.symm)
    · exact hT.floor_ne h' (g.trans hz) g' hzf.2 hy' (hzf.1.trans hfl.symm)
  refine ⟨hy', u', w', c', h', ?_⟩
  rw [← hzN, ← hz]
  exact hends'

/-- **A point between two free ones starts no turn.** -/
theorem not_isTurn_of_between {y y₀ y₁ : ℝ} {N : ℤ} (hy₀ : IsGap y₀) (hy₁ : IsGap y₁)
    (h₀ : ⌊y₀⌋ = ⌊y⌋) (h₁ : ⌊y₁⌋ = ⌊y⌋) (hlo : y₀ < y) (hhi : y < y₁)
    (hpass : ∀ x, x = y₀ ∨ x = y₁ → ∃ u' w' c' z, F.IsPassage γ k u' w' c' ∧
      (c' u' = ⟨(sideSpot k right).re, x⟩ ∧ c' w' = z ∨
        c' u' = z ∧ c' w' = ⟨(sideSpot k right).re, x⟩))
    (hfree : ∀ x, x = y₀ ∨ x = y₁ → ¬F.IsTurn γ k right x N)
    (hadj : ⌊y⌋ = N ∨ ⌊y⌋ + 1 = N) : ¬F.IsTurn γ k right y N := fun ht => by
  rcases hadj with g | g
  · obtain ⟨u', w', c', z, h', he⟩ := hpass y₀ (.inl rfl)
    refine hfree y₀ (.inl rfl) (hT.isTurn_of_mem ht hy₀ h₀ (.inl g) (.inl ⟨?_, hlo⟩) h' he)
    rw [← g, ← h₀]
    exact hy₀
  · obtain ⟨u', w', c', z, h', he⟩ := hpass y₁ (.inr rfl)
    refine hfree y₁ (.inr rfl) (hT.isTurn_of_mem ht hy₁ h₁ (.inr g) (.inr ⟨hhi, ?_⟩) h' he)
    rw [← g, ← h₁]
    push_cast
    exact Int.lt_floor_add_one y₁

end IsTautCircle

end Manifold3.SeifertIsotopy.LevelFrame

end
