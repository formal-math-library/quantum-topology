/-
Room to straighten a list of regular levels, for the locality of skein categories in Cooke,
Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Common
import Canon.Lemmas.RibbonGraph.Surface.Locality.RegularStable

/-!
# Straightening a list of regular levels

A list of regular levels of a diagram has room: a member over the crossings of each inner level
and a distance within which the levels stay regular and the bands over these members. Within the
room, moving the inner levels up by a small distance and straightening there by a horizontal
motion gives a list of cuts.

## Main definitions

* `RibbonGraphB.shiftLevel`, `RibbonGraphB.shiftList`
* `RibbonGraphB.SurfaceDiagram.IsRoom`, `RibbonGraphB.SurfaceDiagram.IsStraightened`

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isRoom`
* `RibbonGraphB.SurfaceDiagram.IsRoom.exists_isStraightened`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {P : Opens M → Prop}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The height `h` moved up by `δ`, unless it is not inside the unit interval. -/
def shiftLevel (δ h : ℝ) : ℝ := if h ∈ Ioo (0 : ℝ) 1 then h + δ else h

/-- A list with its inner heights moved up by `δ`. -/
def shiftList (δ : ℝ) (l : List (Opens M × ℝ)) : List (Opens M × ℝ) :=
  l.map (Prod.map id (shiftLevel δ))

theorem shiftLevel_zero (δ : ℝ) : shiftLevel δ 0 = 0 := by simp [shiftLevel]

theorem shiftLevel_one (δ : ℝ) : shiftLevel δ 1 = 1 := by simp [shiftLevel]

omit [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The lower end of a slab is the start or one of the heights. -/
theorem slabs_start_cases : ∀ (l : List (Opens M × ℝ)) {a : ℝ}, ∀ t ∈ slabs a l,
    t.1 = a ∨ ∃ p ∈ l, p.2 = t.1
  | (_, c) :: l, _, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Or.inl rfl
    · rcases slabs_start_cases l t ht with e | ⟨p, hp, e⟩
      · exact Or.inr ⟨_, List.mem_cons_self, e.symm⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, e⟩

omit [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The slabs of a moved list are the moved slabs. -/
theorem slabs_map (σ : ℝ → ℝ) : ∀ (l : List (Opens M × ℝ)) (a : ℝ),
    slabs (σ a) (l.map (Prod.map id σ)) = (slabs a l).map fun t => (σ t.1, t.2.1, σ t.2.2)
  | [], _ => rfl
  | (_, c) :: l, _ => congrArg (List.cons _) (slabs_map σ l c)

namespace SurfaceDiagram

variable {S : SurfaceDiagram U A B} {Q : ℝ → Prop} {a b g : ℝ} {l : List (Opens M × ℝ)}

/-- A list of slabs is moved by a map of heights that keeps the order of each slab. -/
theorem IsSlabList.map {S' : SurfaceDiagram U A B} {Q' : ℝ → Prop} (σ : ℝ → ℝ) :
    ∀ {l : List (Opens M × ℝ)} {a b : ℝ}, S.IsSlabList P Q a l b →
      (∀ t ∈ slabs a l, 0 ≤ σ t.1 ∧ σ t.1 < σ t.2.2 ∧ σ t.2.2 ≤ 1 ∧ Q' (σ t.1) ∧ Q' (σ t.2.2) ∧
        ∀ x ∈ S'.support, x.2 ∈ Icc (σ t.1) (σ t.2.2) → x.1 ∈ t.2.1) →
      S'.IsSlabList P Q' (σ a) (l.map (Prod.map id σ)) (σ b)
  | [], _, _, h, _ => congrArg σ h
  | (W, c) :: l, a, b, ⟨h1, _, _, _, _, _, _, h⟩, hσ => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hσ _ List.mem_cons_self
    exact ⟨h1, g1, g2, g3, g4, g5, g6,
      IsSlabList.map σ h fun t ht => hσ t (List.mem_cons_of_mem _ ht)⟩

/-- The lower ends of the slabs of a list with long slabs are the start or far above it. -/
theorem IsSlabList.start_or : ∀ {l : List (Opens M × ℝ)} {a : ℝ}, S.IsSlabList P Q a l b →
    (∀ t ∈ slabs a l, g ≤ t.2.2 - t.1) → ∀ t ∈ slabs a l, t.1 = a ∨ a + g ≤ t.1
  | (W, c) :: l, a, ⟨_, _, hac, _, _, _, _, h⟩, hg, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact Or.inl rfl
    · have h₀ : g ≤ c - a := hg _ List.mem_cons_self
      rcases IsSlabList.start_or h (fun t ht => hg t (List.mem_cons_of_mem _ ht)) t ht with e | e
      · exact Or.inr (by rw [e]; linarith)
      · exact Or.inr (by linarith)

/-- In a list with long slabs each height is an end of a given slab or far from it. -/
theorem IsSlabList.height_cases : ∀ {l : List (Opens M × ℝ)} {a : ℝ}, S.IsSlabList P Q a l b →
    (∀ t ∈ slabs a l, g ≤ t.2.2 - t.1) → ∀ t ∈ slabs a l, ∀ p ∈ l,
      p.2 + g ≤ t.1 ∨ p.2 = t.1 ∨ p.2 = t.2.2 ∨ t.2.2 + g ≤ p.2
  | (W, c) :: l, a, ⟨_, _, _, _, _, _, _, h⟩, hg, t, ht, p, hp => by
    have hg' : ∀ t ∈ slabs c l, g ≤ t.2.2 - t.1 := fun t ht => hg t (List.mem_cons_of_mem _ ht)
    rcases List.mem_cons.1 ht with rfl | ht
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inr (Or.inr (Or.inl rfl))
      · obtain ⟨t', ht', rfl⟩ := exists_mem_slabs _ c hp
        have h₁ := (h.of_mem_slabs ht').2.1
        have h₂ := hg' t' ht'
        exact Or.inr (Or.inr (Or.inr (show c + g ≤ t'.2.2 by linarith)))
    · rcases List.mem_cons.1 hp with rfl | hp
      · rcases IsSlabList.start_or h hg' t ht with e | e
        · exact Or.inr (Or.inl e.symm)
        · exact Or.inl e
      · exact IsSlabList.height_cases h hg' t ht p hp

/-- Room at a list of regular levels from `0` to `1`: members over the bands around the inner
levels inside the adjacent members, short compared with the slabs, where all levels are
regular. -/
structure IsRoom (S : SurfaceDiagram U A B) (P : Opens M → Prop) (l : List (Opens M × ℝ))
    (V : ℝ → Opens M) (ε : ℝ) : Prop where
  isSlabList : S.IsSlabList P S.IsRegularLevel 0 l 1
  pos : 0 < ε
  gap : ∀ t ∈ slabs 0 l, 8 * ε ≤ t.2.2 - t.1
  regular : ∀ p ∈ l, p.2 < 1 → ∀ h, |h - p.2| ≤ 4 * ε → S.IsRegularLevel h
  member : ∀ p ∈ l, p.2 < 1 → P (V p.2)
  le : ∀ p ∈ l, p.2 < 1 → ∀ t ∈ slabs 0 l, t.1 = p.2 ∨ t.2.2 = p.2 → V p.2 ≤ t.2.1
  band : ∀ p ∈ l, p.2 < 1 → ∀ x ∈ S.support, |x.2 - p.2| ≤ 4 * ε → x.1 ∈ V p.2

/-- The diagram `S'` is `S` straightened, inside the room, at the inner levels of the list moved
up by `δ`. -/
structure IsStraightened (S : SurfaceDiagram U A B) (P : Opens M → Prop)
    (l : List (Opens M × ℝ)) (V : ℝ → Opens M) (δ : ℝ) (S' : SurfaceDiagram U A B) : Prop where
  isCutList : S'.IsCutList P 0 (shiftList δ l) 1
  motion : ∃ F K, IsHorizontalMotion F K ∧ K ⊆ (U : Set M) ×ˢ Ioo (0 : ℝ) 1 ∧
    S'.figure = S.figure.mapSpace (F 1) ∧
      ∀ x ∈ K, ∃ p ∈ l, p.2 < 1 ∧ x.1 ∈ V p.2 ∧ |x.2 - (p.2 + δ)| < δ / 4

variable {V : ℝ → Opens M} {ε δ : ℝ}

/-- The inner heights of a list lie inside the unit interval, far from its ends. -/
theorem IsRoom.inner_mem (hR : S.IsRoom P l V ε) {p : Opens M × ℝ} (hp : p ∈ l) (hp1 : p.2 < 1) :
    8 * ε ≤ p.2 ∧ p.2 + 8 * ε ≤ 1 := by
  obtain ⟨t, ht, rfl⟩ := exists_mem_slabs l 0 hp
  obtain ⟨-, h1, h2, h3, -⟩ := hR.isSlabList.of_mem_slabs ht
  refine ⟨by linarith [hR.gap t ht], ?_⟩
  obtain ⟨p', hp', e⟩ : ∃ p' ∈ l, p'.2 = 1 := by
    have key : ∀ {l : List (Opens M × ℝ)} {a : ℝ}, S.IsSlabList P S.IsRegularLevel a l 1 →
        a ≠ 1 → ∃ p' ∈ l, p'.2 = 1 := by
      intro l
      induction l with
      | nil => exact fun h hne => absurd h hne
      | cons q l ih =>
        intro a h _
        obtain ⟨W, c⟩ := q
        by_cases hc : c = 1
        · exact ⟨_, List.mem_cons_self, hc⟩
        · obtain ⟨p', hp', e⟩ := ih h.2.2.2.2.2.2.2 hc
          exact ⟨p', List.mem_cons_of_mem _ hp', e⟩
    exact key hR.isSlabList zero_ne_one
  rcases hR.isSlabList.height_cases hR.gap t ht p' hp' with h | h | h | h
  · linarith [hR.pos]
  · linarith
  · linarith
  · linarith

/-- A level near an inner height which lies in a slightly larger slab belongs to an adjacent
slab. -/
theorem IsRoom.adjacent (hR : S.IsRoom P l V ε) {p : Opens M × ℝ} (hp : p ∈ l)
    {t : ℝ × Opens M × ℝ} (ht : t ∈ slabs 0 l) {h : ℝ} (h₁ : |h - p.2| ≤ 2 * ε)
    (h₂ : h ∈ Icc (t.1 - 2 * ε) (t.2.2 + 2 * ε)) : t.1 = p.2 ∨ t.2.2 = p.2 := by
  obtain ⟨ha, hb⟩ := abs_le.1 h₁
  rcases hR.isSlabList.height_cases hR.gap t ht p hp with e | e | e | e
  · linarith [h₂.1, hR.pos]
  · exact Or.inl e.symm
  · exact Or.inr e.symm
  · linarith [h₂.2, hR.pos]

/-- The slabs stay over their members when made slightly larger. -/
theorem IsRoom.mem_slab (hR : S.IsRoom P l V ε) {t : ℝ × Opens M × ℝ} (ht : t ∈ slabs 0 l)
    {x : M × ℝ} (hx : x ∈ S.support) (h : x.2 ∈ Icc (t.1 - 2 * ε) (t.2.2 + 2 * ε)) :
    x.1 ∈ t.2.1 := by
  obtain ⟨-, h0, -, h1, -, -, -, -, hover⟩ := hR.isSlabList.of_mem_slabs ht
  have hx01 := S.snd_mem_Icc_of_mem_support hx
  rcases lt_or_ge x.2 t.1 with hlt | hge
  · obtain ⟨p, hp, e⟩ : ∃ p ∈ l, p.2 = t.1 := by
      rcases slabs_start_cases l t ht with e | e
      · exact absurd (hx01.1) (not_le.2 (by linarith))
      · exact e
    have hp1 : p.2 < 1 := by linarith [(hR.isSlabList.of_mem_slabs ht).2.2.1]
    exact hR.le p hp hp1 t ht (Or.inl e.symm)
      (hR.band p hp hp1 x hx (abs_le.2 ⟨by linarith [h.1, hR.pos], by linarith [hR.pos]⟩))
  · rcases le_or_gt x.2 t.2.2 with hle | hgt
    · exact hover x hx ⟨hge, hle⟩
    · have hp := mem_of_mem_slabs l 0 ht
      have hp1 : t.2.2 < 1 := by linarith [hx01.2]
      exact hR.le _ hp hp1 t ht (Or.inr rfl)
        (hR.band _ hp hp1 x hx (abs_le.2 ⟨by linarith [hR.pos], by linarith [h.2, hR.pos]⟩))

/-- A moved height is close to the height. -/
theorem shiftLevel_mem_Icc (hδ : 0 ≤ δ) (h : ℝ) : shiftLevel δ h ∈ Icc h (h + δ) := by
  unfold shiftLevel
  split <;> constructor <;> linarith

variable [T2Space M]

/-- **Straightening in a room.** -/
theorem IsRoom.exists_isStraightened (hR : S.IsRoom P l V ε) (hδ : 0 < δ) (hδε : δ ≤ ε) :
    ∃ S' : SurfaceDiagram U A B, S.IsStraightened P l V δ S' := by
  classical
  set L : Finset ℝ := ((l.filter fun p => decide (p.2 < 1)).map fun p => p.2 + δ).toFinset with hL
  have hmemL : ∀ h, h ∈ L ↔ ∃ p ∈ l, p.2 < 1 ∧ p.2 + δ = h := fun h => by
    simp only [hL, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]
  have hclose : ∀ p ∈ l, |(p.2 + δ) - p.2| ≤ 4 * ε := fun p _ => by
    rw [add_sub_cancel_left, abs_of_pos hδ]
    linarith [hR.pos]
  obtain ⟨F, K, hF, hK, hKU, -, S', hS', hcut⟩ := S.exists_straightening_finset L
    (fun h hh => by
      obtain ⟨p, hp, hp1, rfl⟩ := (hmemL h).1 hh
      obtain ⟨g1, g2⟩ := hR.inner_mem hp hp1
      exact ⟨by linarith, by linarith [hR.pos]⟩)
    (fun h hh => by
      obtain ⟨p, hp, hp1, rfl⟩ := (hmemL h).1 hh
      exact hR.regular p hp hp1 _ (hclose p hp))
    (ε := δ / 4) (by linarith)
    (fun h hh h' hh' hne => by
      obtain ⟨p, hp, hp1, rfl⟩ := (hmemL h).1 hh
      obtain ⟨p', hp', hp1', rfl⟩ := (hmemL h').1 hh'
      obtain ⟨t, ht, rfl⟩ := exists_mem_slabs l 0 hp
      obtain ⟨-, -, g3, -⟩ := hR.isSlabList.of_mem_slabs ht
      rw [add_sub_add_right_eq_sub]
      rcases hR.isSlabList.height_cases hR.gap t ht p' hp' with e | e | e | e
      · exact le_trans (by linarith [hR.pos]) (le_abs_self _)
      · exact le_trans (by linarith [hR.gap t ht, hR.pos]) (le_abs_self _)
      · exact absurd (by rw [e]) hne
      · exact le_trans (by linarith [hR.pos]) (neg_le_abs _))
    (fun h => V (h - δ))
    (fun h hh x hx hxh => by
      obtain ⟨p, hp, hp1, rfl⟩ := (hmemL h).1 hh
      rw [add_sub_cancel_right]
      exact hR.band p hp hp1 x hx (hxh ▸ hclose p hp))
  have hKp : ∀ x ∈ K, ∃ p ∈ l, p.2 < 1 ∧ x.1 ∈ V p.2 ∧ |x.2 - (p.2 + δ)| < δ / 4 := by
    intro x hx
    obtain ⟨h, hh, ⟨hx1, -⟩, hx2⟩ := mem_iUnion₂.1 (hK hx)
    obtain ⟨p, hp, hp1, rfl⟩ := (hmemL h).1 hh
    exact ⟨p, hp, hp1, by rwa [add_sub_cancel_right] at hx1,
      abs_lt.2 ⟨by linarith [hx2.1], by linarith [hx2.2]⟩⟩
  refine ⟨S', ⟨?_, F, K, hF, hKU, hS', hKp⟩⟩
  have hQ : ∀ h, (h = 0 ∨ h = 1 ∨ ∃ p ∈ l, p.2 < 1 ∧ p.2 + δ = h) → S'.IsCut h := by
    rintro h (rfl | rfl | hh)
    · exact S'.isCut_level false
    · exact S'.isCut_level true
    · exact hcut h ((hmemL h).2 hh)
  have hsh : ∀ h, (h = 0 ∨ ∃ p ∈ l, p.2 = h) → h ≤ 1 → 0 ≤ h →
      S'.IsCut (shiftLevel δ h) := by
    intro h hh h1 h0
    by_cases hI : h ∈ Ioo (0 : ℝ) 1
    · rw [shiftLevel, if_pos hI]
      rcases hh with rfl | ⟨p, hp, rfl⟩
      · exact absurd hI.1 (lt_irrefl _)
      · exact hQ _ (Or.inr (Or.inr ⟨p, hp, hI.2, rfl⟩))
    · rw [shiftLevel, if_neg hI]
      rcases h0.eq_or_lt with e | e
      · exact hQ _ (Or.inl e.symm)
      · exact hQ _ (Or.inr (Or.inl (le_antisymm h1 (not_lt.1 fun h' => hI ⟨e, h'⟩))))
  have hmap := hR.isSlabList.map (S' := S') (Q' := S'.IsCut) (shiftLevel δ) fun t ht => ?_
  · rwa [shiftLevel_zero, shiftLevel_one] at hmap
  obtain ⟨-, g1, g2, g3, g4, g5, -⟩ := hR.isSlabList.of_mem_slabs ht
  obtain ⟨e1, e1'⟩ := shiftLevel_mem_Icc hδ.le t.1
  obtain ⟨e2, e2'⟩ := shiftLevel_mem_Icc hδ.le t.2.2
  refine ⟨by linarith, by linarith [hR.gap t ht, hR.pos], ?_,
    hsh _ (slabs_start_cases l t ht) (by linarith) g4,
    hsh _ (Or.inr ⟨t.2, mem_of_mem_slabs l 0 ht, rfl⟩) g5 (by linarith), ?_⟩
  · rcases g5.eq_or_lt with e | e
    · rw [e, shiftLevel_one]
    · linarith [(hR.inner_mem (mem_of_mem_slabs l 0 ht) e).2, hR.pos]
  · intro y hy hyI
    rw [S'.support_eq_figure, hS', SurfaceFigure.points_mapSpace, ← S.support_eq_figure] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hF.snd_eq] at hyI
    have hxI : x.2 ∈ Icc (t.1 - 2 * ε) (t.2.2 + 2 * ε) :=
      ⟨by linarith [hyI.1, hR.pos], by linarith [hyI.2]⟩
    by_cases hxK : x ∈ K
    · obtain ⟨p, hp, hp1, hpV, hph⟩ := hKp _ ((hF.apply_mem_iff 1).2 hxK)
      rw [hF.snd_eq] at hph
      obtain ⟨ha, hb⟩ := abs_lt.1 hph
      exact hR.le p hp hp1 t ht
        (hR.adjacent hp ht (abs_le.2 ⟨by linarith [hR.pos], by linarith⟩) hxI) hpV
    · rw [hF.eq_self 1 x hxK]
      exact hR.mem_slab ht hx hxI

omit [T2Space M] in
/-- A straightening in a room is one in every larger room. -/
theorem IsStraightened.mono {S' : SurfaceDiagram U A B} {V' : ℝ → Opens M}
    (h : S.IsStraightened P l V δ S') (hV : ∀ p ∈ l, p.2 < 1 → V p.2 ≤ V' p.2) :
    S.IsStraightened P l V' δ S' := by
  obtain ⟨F, K, hF, hK, he, hKp⟩ := h.motion
  refine ⟨h.isCutList, F, K, hF, hK, he, fun x hx => ?_⟩
  obtain ⟨p, hp, hp1, hpV, hph⟩ := hKp x hx
  exact ⟨p, hp, hp1, hV p hp hp1 hpV, hph⟩

omit [T2Space M] in
/-- **Every list of regular levels has room**, inside given members over the crossings. -/
theorem exists_isRoom (hP : IsFineBasisOn U P) (hl : S.IsSlabList P S.IsRegularLevel 0 l 1)
    (V₀ : ℝ → Opens M) (hV₀ : ∀ p ∈ l, p.2 < 1 → ∀ x ∈ S.support, x.2 = p.2 → x.1 ∈ V₀ p.2) :
    ∃ V ε, S.IsRoom P l V ε ∧ ∀ p ∈ l, p.2 < 1 → V p.2 ≤ V₀ p.2 := by
  classical
  set I : Finset ℝ := ((l.filter fun p => decide (p.2 < 1)).map fun p => p.2).toFinset with hI
  have hmemI : ∀ h, h ∈ I ↔ ∃ p ∈ l, p.2 < 1 ∧ p.2 = h := fun h => by
    simp only [hI, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, and_assoc]
  have hreg : ∀ c ∈ I, S.IsRegularLevel c := fun c hc => by
    obtain ⟨p, hp, -, rfl⟩ := (hmemI c).1 hc
    obtain ⟨t, ht, rfl⟩ := exists_mem_slabs l 0 hp
    exact (hl.of_mem_slabs ht).2.2.2.2.2.2.2.1
  set O : ℝ → Opens M := fun c => (U ⊓ V₀ c) ⊓
    (((slabs 0 l).filter fun t => decide (t.1 = c ∨ t.2.2 = c)).map fun t => t.2.1).toFinset.inf id
    with hO
  have hpt : ∀ c ∈ I, ∀ x ∈ S.support, x.2 = c → x.1 ∈ O c := by
    intro c hc x hx hxc
    obtain ⟨p, hp, hp1, rfl⟩ := (hmemI c).1 hc
    refine ⟨⟨S.fst_mem_of_mem_support hx, hV₀ p hp hp1 x hx hxc⟩, ?_⟩
    rw [SetLike.mem_coe, ← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter,
      mem_iInter₂]
    intro W hW
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hW
    obtain ⟨t, ⟨ht, htc⟩, rfl⟩ := hW
    obtain ⟨-, -, g3, -, -, -, -, -, hover⟩ := hl.of_mem_slabs ht
    exact hover x hx (by rcases htc with e | e <;> constructor <;> linarith)
  have hfin : ∀ c ∈ I, ((fun x : M × ℝ => x.1) '' {x ∈ S.support | x.2 = c}).Finite := by
    intro c hc
    refine (Set.finite_iUnion fun r => ((hreg c hc).finite_crossings r).image
      fun s => (S.strand r s).1).subset ?_
    rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
    rcases hx with hx | hx
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨r, s, ⟨hs, hxc⟩, rfl⟩
    · obtain ⟨d, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact absurd hxc ((hreg c hc).avoid d q hq)
  have hex : ∀ c ∈ I, ∃ W, P W ∧ W ≤ O c ∧
      (fun x : M × ℝ => x.1) '' {x ∈ S.support | x.2 = c} ⊆ W := fun c hc =>
    hP.exists_mem (O c) (inf_le_left.trans inf_le_left) _ (hfin c hc)
      (by rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩; exact hpt c hc x hx hxc)
  choose! V hVP hVO hVs using hex
  have hev : ∀ c ∈ I, ∀ᶠ h in 𝓝 c,
      S.IsRegularLevel h ∧ ∀ x ∈ S.support, x.2 = h → x.1 ∈ V c := by
    intro c hc
    refine Eventually.and ?_ ?_
    · have e := IsRegularLevel.eventually_of_family (S := S) (G := fun _ x => x) (a := 0)
        (hV := isOpen_univ) (hSV := subset_univ _) (hG := contMDiff_snd.contMDiffOn)
        (hGa := fun _ _ => rfl) (hr := hreg c hc)
      exact ((Continuous.prodMk_right (0 : ℝ)).tendsto c).eventually e |>.mono
        fun h hh => hh S (SurfaceFigure.mapSpace_id _).symm
    · have hk : IsClosed ((fun x : M × ℝ => x.2) '' {x ∈ S.support | x.1 ∉ V c}) :=
        ((S.isCompact_support.inter_right
          ((V c).isOpen.isClosed_compl.preimage continuous_fst)).image continuous_snd).isClosed
      have hcn : c ∉ (fun x : M × ℝ => x.2) '' {x ∈ S.support | x.1 ∉ V c} := by
        rintro ⟨x, ⟨hx, hxV⟩, hxc⟩
        exact hxV (hVs c hc ⟨x, ⟨hx, hxc⟩, rfl⟩)
      filter_upwards [hk.isOpen_compl.mem_nhds hcn] with h hh x hx hxh
      by_contra hxV
      exact hh ⟨x, ⟨hx, hxV⟩, hxh⟩
  have hgap : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ slabs 0 l, 8 * ε ≤ t.2.2 - t.1 := by
    refine (slabs 0 l).toFinset.eventually_all.2 (fun t ht => ?_) |>.mono
      fun ε h t ht => h t (List.mem_toFinset.2 ht)
    have := (hl.of_mem_slabs (List.mem_toFinset.1 ht)).2.2.1
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds
      (show (0 : ℝ) < (t.2.2 - t.1) / 8 by linarith))] with ε hε
    linarith
  have hball : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ I, ∀ h, |h - c| ≤ 4 * ε →
      S.IsRegularLevel h ∧ ∀ x ∈ S.support, x.2 = h → x.1 ∈ V c := by
    refine I.eventually_all.2 fun c hc => ?_
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev c hc)
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < r / 4 by linarith))]
      with ε hε h hh
    exact hball (show dist h c < r by rw [Real.dist_eq]; linarith)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε0⟩ := ((hgap.and hball).and self_mem_nhdsWithin).exists
  have hmem : ∀ p ∈ l, p.2 < 1 → p.2 ∈ I := fun p hp hp1 => (hmemI _).2 ⟨p, hp, hp1, rfl⟩
  exact ⟨V, ε, ⟨hl, hε0, hε1, fun p hp hp1 h hh => (hε2 _ (hmem p hp hp1) h hh).1,
    fun p hp hp1 => hVP _ (hmem p hp hp1), fun p hp hp1 t ht htc =>
      ((hVO _ (hmem p hp hp1)).trans inf_le_right).trans (Finset.inf_le (f := id) (by
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨t, ⟨ht, htc⟩, rfl⟩)),
    fun p hp hp1 x hx hh => (hε2 _ (hmem p hp hp1) x.2 hh).2 x hx rfl⟩,
    fun p hp hp1 => (hVO _ (hmem p hp hp1)).trans (inf_le_left.trans inf_le_right)⟩

omit [T2Space M] in
/-- A point of the room near an inner level moved up by `δ'` avoids the levels moved up by a
different `δ` and stays over the members of the moved slabs. -/
theorem IsRoom.stays (hR : S.IsRoom P l V ε) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) {δ' : ℝ} (hδ' : 0 < δ')
    (hδ'ε : δ' ≤ ε) (hsep : δ' / 4 ≤ |δ - δ'|) {x : M × ℝ} {p : Opens M × ℝ} (hp : p ∈ l)
    (hp1 : p.2 < 1) (hx : x.1 ∈ V p.2) (hx2 : |x.2 - (p.2 + δ')| < δ' / 4) :
    ∀ t ∈ slabs 0 (shiftList δ l), x.2 ≠ t.1 ∧ x.2 ≠ t.2.2 ∧
      (x.2 ∈ Icc t.1 t.2.2 → x.1 ∈ t.2.1) := by
  intro t ht
  rw [shiftList, ← shiftLevel_zero δ, slabs_map] at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  obtain ⟨hb1, hb2⟩ := hR.inner_mem hp hp1
  obtain ⟨ha, hb⟩ := abs_lt.1 hx2
  obtain ⟨-, -, g3, -, g4, g5, -⟩ := hR.isSlabList.of_mem_slabs hs
  have hne : ∀ h, (h = 0 ∨ ∃ q ∈ l, q.2 = h) → x.2 ≠ shiftLevel δ h := by
    rintro h hh e
    obtain ⟨e1, e1'⟩ := shiftLevel_mem_Icc hδ h
    rcases hh with rfl | ⟨q, hq, rfl⟩
    · rw [shiftLevel_zero] at e
      linarith
    · rcases lt_or_ge q.2 1 with hq1 | hq1
      · obtain ⟨g, hg, hgp⟩ := exists_mem_slabs l 0 hp
        have hg2 : g.2.2 = p.2 := congrArg Prod.snd hgp
        rw [shiftLevel, if_pos ⟨by linarith [(hR.inner_mem hq hq1).1, hR.pos], hq1⟩] at e
        have hgap := hR.gap g hg
        rcases hR.isSlabList.height_cases hR.gap g hg q hq with h' | h' | h' | h'
        · linarith
        · linarith
        · rw [h', hg2] at e
          rw [e, add_sub_add_left_eq_sub] at hx2
          linarith
        · linarith
      · have e2 : q.2 = 1 := le_antisymm (by
          obtain ⟨t', ht', rfl⟩ := exists_mem_slabs l 0 hq
          exact (hR.isSlabList.of_mem_slabs ht').2.2.2.1) hq1
        rw [e2, shiftLevel_one] at e
        linarith
  refine ⟨hne _ (slabs_start_cases l s hs),
    hne _ (Or.inr ⟨s.2, mem_of_mem_slabs l 0 hs, rfl⟩), fun hxI => ?_⟩
  obtain ⟨e1, e1'⟩ := shiftLevel_mem_Icc hδ s.1
  obtain ⟨e2, e2'⟩ := shiftLevel_mem_Icc hδ s.2.2
  replace hxI : x.2 ∈ Icc (shiftLevel δ s.1) (shiftLevel δ s.2.2) := hxI
  exact hR.le p hp hp1 s hs (hR.adjacent hp hs (h := x.2) (abs_le.2 ⟨by linarith, by linarith⟩)
    ⟨by linarith [hxI.1, hR.pos], by linarith [hxI.2]⟩) hx

omit [T2Space M] in
/-- Room remains room within a smaller distance. -/
theorem IsRoom.mono (hR : S.IsRoom P l V ε) {ε' : ℝ} (h0 : 0 < ε') (hε : ε' ≤ ε) :
    S.IsRoom P l V ε' :=
  ⟨hR.isSlabList, h0, fun t ht => le_trans (by linarith) (hR.gap t ht),
    fun p hp hp1 h hh => hR.regular p hp hp1 h (hh.trans (by linarith)), hR.member, hR.le,
    fun p hp hp1 x hx hh => hR.band p hp hp1 x hx (hh.trans (by linarith))⟩

end SurfaceDiagram

end RibbonGraphB

end
