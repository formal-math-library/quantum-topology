/-
Charts centred at the boundary points of a gluing of panels.
-/
import Canon.Lemmas.Surface.Panels.Star
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The chart at a boundary point

For a small radius the sectors around a boundary point make up a neighbourhood, and the branches
of the coordinate make a chart of it onto a disc.

* `Surface.Panels.IsRadius`, `Surface.Panels.exists_isRadius`: small radii.
* `Surface.Panels.exists_chart`: the chart.
-/

noncomputable section

open Set Filter Complex
open scoped Topology Real

namespace Surface

namespace Panels

variable {D : Type} [TopologicalSpace D] (P : Panels D) (u₀ : P.Spot)

/-- The sector of radius `η` at one spot around the point. -/
def piece (η : ℝ) (k : ℕ) : Set P.Point :=
  {p | p.1.1 = P.dart (P.seq u₀ k) ∧ dist p.1.2 (P.edge (P.seq u₀ k)) < η}

/-- The sectors and the turned sectors. -/
def nearSet (η : ℝ) : Set P.Point :=
  {p | ∃ k, p ∈ P.piece u₀ η k ∨ P.turn p ∈ P.piece u₀ η k}

/-- The points of the space in the sectors. -/
def star (η : ℝ) : Set P.Space :=
  P.pt '' P.nearSet u₀ η

/-- Below the radius the sectors are sectors, meet in their glued rays and nowhere else. -/
structure IsRadius (η : ℝ) : Prop where
  pos : 0 < η
  sector : ∀ k z, dist z (P.edge (P.seq u₀ k)) < η →
    (P.InPanel (P.dart (P.seq u₀ k), z) ↔ P.InSector (P.seq u₀ k) (P.coord (P.seq u₀ k) z)) ∧
      (P.IsInner (P.dart (P.seq u₀ k), z) ↔ 0 < (P.coord (P.seq u₀ k) z).im ∧
        (P.quarters (P.seq u₀ k) = 1 → 0 < (P.coord (P.seq u₀ k) z).re))
  rays : ∀ k t, 0 < t → t < η → ∃ p q : P.Point,
    p.1 = P.ray (P.seq u₀ k) (P.dir (P.seq u₀ k)) t ∧
      q.1 = P.ray (P.seq u₀ (k + 1)) (P.backDir (P.seq u₀ (k + 1))) t ∧ P.rel p q ∧
        ∀ p', P.rel p p' → p' = p ∨ p' = P.turn p ∨ p' = q ∨ p' = P.turn q
  apart : ∀ k l, P.seq u₀ k ≠ P.seq u₀ l → P.dart (P.seq u₀ k) = P.dart (P.seq u₀ l) →
    2 * η ≤ dist (P.edge (P.seq u₀ k)) (P.edge (P.seq u₀ l))
  apart_turn : ∀ k l, P.τ (P.dart (P.seq u₀ k)) = P.dart (P.seq u₀ l) →
    2 * η ≤ dist (P.corner (P.dart (P.seq u₀ k)) - P.edge (P.seq u₀ k)) (P.edge (P.seq u₀ l))

variable {P u₀}

theorem IsRadius.mono {η η' : ℝ} (h : P.IsRadius u₀ η) (h0 : 0 < η') (hle : η' ≤ η) :
    P.IsRadius u₀ η' where
  pos := h0
  sector k z hz := h.sector k z (hz.trans_le hle)
  rays k t ht0 ht := h.rays k t ht0 (ht.trans_le hle)
  apart k l h1 h2 := le_trans (by linarith) (h.apart k l h1 h2)
  apart_turn k l h1 := le_trans (by linarith) (h.apart_turn k l h1)

theorem piece_mono {η η' : ℝ} (hle : η' ≤ η) (k : ℕ) : P.piece u₀ η' k ⊆ P.piece u₀ η k :=
  fun _ hp => ⟨hp.1, hp.2.trans_le hle⟩

theorem IsRadius.seq_eq {η : ℝ} (h : P.IsRadius u₀ η) {p : P.Point} {k l : ℕ}
    (hk : p ∈ P.piece u₀ η k) (hl : p ∈ P.piece u₀ η l) : P.seq u₀ k = P.seq u₀ l := by
  by_contra hne
  have := dist_triangle_left (P.edge (P.seq u₀ k)) (P.edge (P.seq u₀ l)) p.1.2
  have := h.apart k l hne (hk.1.symm.trans hl.1)
  linarith [hk.2, hl.2]

theorem IsRadius.turn_notMem {η : ℝ} (h : P.IsRadius u₀ η) {p : P.Point} {k l : ℕ}
    (hk : p ∈ P.piece u₀ η k) : P.turn p ∉ P.piece u₀ η l := by
  rintro ⟨hd, hl⟩
  simp only [PanelShape.turn, PanelShape.turnFun, hk.1] at hd hl
  have h1 := h.apart_turn k l hd
  have h2 := dist_triangle_left (P.corner (P.dart (P.seq u₀ k)) - P.edge (P.seq u₀ k))
    (P.edge (P.seq u₀ l)) (P.corner (P.dart (P.seq u₀ k)) - p.1.2)
  rw [dist_sub_left] at h2
  linarith [hk.2]

/-- A point of a sector is its centre, inside its panel, or on one of the two rays. -/
theorem IsRadius.piece_cases {η : ℝ} (h : P.IsRadius u₀ η) {p : P.Point} {k : ℕ}
    (hk : p ∈ P.piece u₀ η k) : P.IsInner p.1 ∨ p.1.2 = P.edge (P.seq u₀ k) ∨
      ∃ t, 0 < t ∧ t < η ∧ (p.1 = P.ray (P.seq u₀ k) (P.dir (P.seq u₀ k)) t ∨
        p.1 = P.ray (P.seq u₀ k) (P.backDir (P.seq u₀ k)) t) := by
  set u := P.seq u₀ k
  obtain ⟨h1, h2⟩ := h.sector k p.1.2 hk.2
  have hp : p.1 = (P.dart u, p.1.2) := Prod.ext hk.1 rfl
  rw [← hp] at h1 h2
  obtain ⟨him, hre⟩ := h1.1 p.2
  set w := P.coord u p.1.2 with hw
  by_cases hi : P.IsInner p.1
  · exact Or.inl hi
  by_cases hc : p.1.2 = P.edge u
  · exact Or.inr (Or.inl hc)
  refine Or.inr (Or.inr ?_)
  have hz : p.1.2 = P.edge u + w * P.dir u := by
    rw [hw, PanelShape.coord, div_mul_cancel₀ _ (P.dir_ne_zero u), add_sub_cancel]
  have hw0 : w ≠ 0 := fun h0 => hc (by rw [hz, h0, zero_mul, add_zero])
  have hdist : ∀ {t : ℝ} {e : ℂ}, 0 ≤ t → ‖e‖ = 1 → p.1.2 = P.edge u + t * e → t < η := by
    intro t e ht he hpe
    have h3 := hk.2
    rwa [hpe, dist_eq, add_sub_cancel_left, norm_mul, he, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht] at h3
  rw [h2, not_and_or, not_lt, Classical.not_imp, not_lt] at hi
  rcases hi with hi | ⟨hq, hi⟩
  · have him0 : w.im = 0 := le_antisymm hi him
    rcases lt_trichotomy 0 w.re with hpos | hzero | hneg
    · have e : p.1.2 = P.edge u + (w.re : ℂ) * P.dir u := by
        rw [hz]
        congr 2
        exact Complex.ext rfl (by simp [him0])
      exact ⟨w.re, hpos, hdist hpos.le (P.norm_dir u) e, Or.inl (Prod.ext hk.1 e)⟩
    · exact absurd (Complex.ext hzero.symm him0) hw0
    · have hq : P.quarters u = 2 := by
        have := P.quarters_pos u
        have := P.quarters_le u
        by_contra h3
        have h1 : P.quarters u = 1 := by omega
        linarith [hre h1]
      have e : p.1.2 = P.edge u + ((-w.re : ℝ) : ℂ) * P.backDir u := by
        rw [hz, PanelShape.backDir, hq, I_sq]
        congr 1
        rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [him0])]
        simp
      exact ⟨-w.re, neg_pos.2 hneg, hdist (neg_pos.2 hneg).le (P.norm_backDir u) e,
        Or.inr (Prod.ext hk.1 e)⟩
  · have hre0 : w.re = 0 := le_antisymm hi (hre hq)
    have hpos : 0 < w.im := lt_of_le_of_ne him fun h0 => hw0 (Complex.ext hre0 h0.symm)
    have e : p.1.2 = P.edge u + (w.im : ℂ) * P.backDir u := by
      rw [hz, PanelShape.backDir, hq, pow_one, mul_comm (P.dir u) I, ← mul_assoc]
      congr 2
      exact Complex.ext (by simp [hre0]) (by simp)
    exact ⟨w.im, hpos, hdist hpos.le (P.norm_backDir u) e, Or.inr (Prod.ext hk.1 e)⟩

variable (P u₀) [Finite D] [DiscreteTopology D]

/-- Small radii exist. -/
theorem exists_isRadius : ∃ η, P.IsRadius u₀ η := by
  have hball : ∀ {c : ℂ} {q : ℂ → Prop}, (∀ᶠ z in 𝓝 c, q z) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z, dist z c < η → q z := by
    intro c q hq
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hq
    filter_upwards [Ioo_mem_nhdsGT hε] with η hη z hz using h (hz.trans hη.2)
  have hray : ∀ {q : ℝ → Prop}, (∀ᶠ t in 𝓝[>] (0 : ℝ), q t) →
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t, 0 < t → t < η → q t := by
    intro q hq
    obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hq
    filter_upwards [Ioo_mem_nhdsGT hε] with η hη t h0 ht using h ⟨h0, ht.trans hη.2⟩
  have hdist : ∀ {a b : ℂ}, a ≠ b → ∀ᶠ η in 𝓝[>] (0 : ℝ), 2 * η ≤ dist a b := by
    intro a b hab
    filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hab))] with η hη
    linarith [hη.2]
  have hfin := Finset.range (P.period u₀)
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (P.period u₀), ∀ z,
      dist z (P.edge (P.seq u₀ k)) < η →
      (P.InPanel (P.dart (P.seq u₀ k), z) ↔
          P.InSector (P.seq u₀ k) (P.coord (P.seq u₀ k) z)) ∧
        (P.IsInner (P.dart (P.seq u₀ k), z) ↔ 0 < (P.coord (P.seq u₀ k) z).im ∧
          (P.quarters (P.seq u₀ k) = 1 → 0 < (P.coord (P.seq u₀ k) z).re)) :=
    (Finset.range (P.period u₀)).eventually_all.2 fun k _ =>
      hball (P.eventually_inPanel_iff _)
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (P.period u₀), ∀ t, 0 < t → t < η →
      ∃ p q : P.Point, p.1 = P.ray (P.seq u₀ k) (P.dir (P.seq u₀ k)) t ∧
        q.1 = P.ray (P.seq u₀ (k + 1)) (P.backDir (P.seq u₀ (k + 1))) t ∧ P.rel p q ∧
          ∀ p', P.rel p p' → p' = p ∨ p' = P.turn p ∨ p' = q ∨ p' = P.turn q :=
    (Finset.range (P.period u₀)).eventually_all.2 fun k _ =>
      hray (P.seq_succ u₀ k ▸ P.glues_succ (P.seq u₀ k))
  have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (P.period u₀),
      ∀ l ∈ Finset.range (P.period u₀), P.seq u₀ k ≠ P.seq u₀ l →
      P.dart (P.seq u₀ k) = P.dart (P.seq u₀ l) →
        2 * η ≤ dist (P.edge (P.seq u₀ k)) (P.edge (P.seq u₀ l)) := by
    refine (Finset.range (P.period u₀)).eventually_all.2 fun k _ =>
      (Finset.range (P.period u₀)).eventually_all.2 fun l _ => ?_
    by_cases h : P.seq u₀ k ≠ P.seq u₀ l ∧ P.dart (P.seq u₀ k) = P.dart (P.seq u₀ l)
    · exact (hdist fun he => h.1 (P.spot_ext h.2 he)).mono fun η hη _ _ => hη
    · exact Eventually.of_forall fun η a b => absurd ⟨a, b⟩ h
  have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (P.period u₀),
      ∀ l ∈ Finset.range (P.period u₀), P.τ (P.dart (P.seq u₀ k)) = P.dart (P.seq u₀ l) →
        2 * η ≤ dist (P.corner (P.dart (P.seq u₀ k)) - P.edge (P.seq u₀ k))
          (P.edge (P.seq u₀ l)) := by
    refine (Finset.range (P.period u₀)).eventually_all.2 fun k _ =>
      (Finset.range (P.period u₀)).eventually_all.2 fun l _ => ?_
    by_cases h : P.τ (P.dart (P.seq u₀ k)) = P.dart (P.seq u₀ l)
    · exact (hdist fun he => P.turnFun_edge_ne _ _ (Prod.ext h he)).mono fun η hη _ => hη
    · exact Eventually.of_forall fun η a => absurd a h
  obtain ⟨η, ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, hη⟩ :=
    ((((h1.and h2).and h3).and h4).and self_mem_nhdsWithin).exists
  have hm : ∀ k, k % P.period u₀ ∈ Finset.range (P.period u₀) := fun k =>
    Finset.mem_range.2 (Nat.mod_lt _ (P.period_pos u₀))
  refine ⟨η, hη, fun k => ?_, fun k => ?_, fun k l => ?_, fun k l => ?_⟩
  · simpa only [P.seq_mod] using g1 _ (hm k)
  · have := g2 _ (hm k)
    simpa only [P.seq_succ, P.seq_mod] using this
  · simpa only [P.seq_mod] using g3 _ (hm k) _ (hm l)
  · simpa only [P.seq_mod] using g4 _ (hm k) _ (hm l)

/-- The function of the chart on the points of the panels. -/
def starVal (η : ℝ) (p : P.Point) : ℂ :=
  open Classical in
  if h : ∃ k, p ∈ P.piece u₀ η k then P.value u₀ h.choose p.1.2
  else if h : ∃ k, P.turn p ∈ P.piece u₀ η k then P.value u₀ h.choose (P.turn p).1.2
  else 0

/-- The function of the chart. -/
def starFun (η : ℝ) (y : P.Space) : ℂ :=
  P.starVal u₀ η (P.surjective_pt y).choose

variable {P u₀} {η : ℝ}

theorem IsRadius.starVal_of_piece (h : P.IsRadius u₀ η) {p : P.Point} {k : ℕ}
    (hk : p ∈ P.piece u₀ η k) : P.starVal u₀ η p = P.value u₀ k p.1.2 := by
  have he : ∃ l, p ∈ P.piece u₀ η l := ⟨k, hk⟩
  rw [starVal, dif_pos he]
  exact P.value_congr u₀ (h.seq_eq he.choose_spec hk) _

theorem IsRadius.starVal_turn (h : P.IsRadius u₀ η) {p : P.Point}
    (hp : p ∈ P.nearSet u₀ η) : P.starVal u₀ η (P.turn p) = P.starVal u₀ η p := by
  obtain ⟨k, hk | hk⟩ := hp
  · have he : ∃ l, P.turn (P.turn p) ∈ P.piece u₀ η l := ⟨k, by rwa [P.turn_turn]⟩
    rw [h.starVal_of_piece hk, starVal, dif_neg (fun ⟨l, hl⟩ => h.turn_notMem hk hl),
      dif_pos he]
    simp only [P.turn_turn]
    exact P.value_congr u₀ (h.seq_eq (by simpa [P.turn_turn] using he.choose_spec) hk) _
  · have hk' : ∃ l, P.turn p ∈ P.piece u₀ η l := ⟨k, hk⟩
    rw [h.starVal_of_piece hk]
    conv_rhs => rw [starVal, dif_neg (fun ⟨l, hl⟩ => h.turn_notMem hl hk), dif_pos hk']
    exact P.value_congr u₀ (h.seq_eq hk hk'.choose_spec) _

omit [Finite D] [DiscreteTopology D] in
theorem turn_mem_nearSet {p : P.Point} (hp : p ∈ P.nearSet u₀ η) :
    P.turn p ∈ P.nearSet u₀ η := by
  obtain ⟨k, hk⟩ := hp
  exact ⟨k, hk.symm.imp id fun h => by rwa [P.turn_turn]⟩

omit [Finite D] [DiscreteTopology D] in
theorem spotPoint_seq_mem_piece (h0 : 0 < η) (k : ℕ) :
    P.spotPoint (P.seq u₀ k) ∈ P.piece u₀ η k :=
  ⟨rfl, by simpa [PanelShape.spotPoint] using h0⟩

/-- The sectors are saturated and the function agrees on glued points. -/
theorem IsRadius.rel_piece (h : P.IsRadius u₀ η) {p q : P.Point} {k : ℕ}
    (hk : p ∈ P.piece u₀ η k) (hpq : P.rel p q) :
    q ∈ P.nearSet u₀ η ∧ P.starVal u₀ η q = P.starVal u₀ η p := by
  have hpn : p ∈ P.nearSet u₀ η := ⟨k, Or.inl hk⟩
  have hboth : ∀ {r r' : P.Point}, r ∈ P.nearSet u₀ η → P.starVal u₀ η r = P.starVal u₀ η p →
      r' = P.turn r → r' ∈ P.nearSet u₀ η ∧ P.starVal u₀ η r' = P.starVal u₀ η p := by
    rintro r r' hr he rfl
    exact ⟨turn_mem_nearSet hr, (h.starVal_turn hr).trans he⟩
  have hpair : ∀ {r : P.Point}, r ∈ P.nearSet u₀ η → P.starVal u₀ η r = P.starVal u₀ η p →
      ∀ r', (r' = r ∨ r' = P.turn r) →
        r' ∈ P.nearSet u₀ η ∧ P.starVal u₀ η r' = P.starVal u₀ η p := by
    rintro r hr he r' (rfl | e)
    · exact ⟨hr, he⟩
    · exact hboth hr he e
  rcases h.piece_cases hk with hi | hc | ⟨t, ht0, ht, hray⟩
  · exact hpair hpn rfl q (P.inner_rel p q hi hpq)
  · have hp : p = P.spotPoint (P.seq u₀ k) := Subtype.ext (Prod.ext hk.1 hc)
    have hq0 : P.pt q = P.pt (P.spotPoint u₀) := by
      rw [← P.pt_eq_pt.2 hpq, hp, P.pt_seq]
    have hval : ∀ l, P.starVal u₀ η (P.spotPoint (P.seq u₀ l)) = 0 := fun l => by
      rw [h.starVal_of_piece (spotPoint_seq_mem_piece h.pos l)]
      exact P.value_edge u₀ l
    rcases P.preimage_cases q with hi | ⟨u, hu⟩
    · rcases P.inner_rel q p hi (P.rel.symm hpq) with e | e
      · rw [e]
        exact ⟨e ▸ hpn, rfl⟩
      · exact hboth hpn rfl (by rw [e, P.turn_turn])
    · have hu0 : P.pt (P.spotPoint u) = P.pt (P.spotPoint u₀) := by
        rcases hu with rfl | rfl
        · exact hq0
        · rwa [P.pt_turn] at hq0
      obtain ⟨n, rfl⟩ := P.exists_succ_iterate_eq hu0.symm
      refine hpair ⟨n, Or.inl (spotPoint_seq_mem_piece h.pos n)⟩ ?_ q hu
      rw [hp]
      exact (hval n).trans (hval k).symm
  · -- the class of a point on a ray is the two rays and their turns
    obtain ⟨j, hj⟩ : ∃ j, ∃ a b : P.Point,
        a.1 = P.ray (P.seq u₀ j) (P.dir (P.seq u₀ j)) t ∧
        b.1 = P.ray (P.seq u₀ (j + 1)) (P.backDir (P.seq u₀ (j + 1))) t ∧
        P.rel a b ∧ (∀ p', P.rel a p' → p' = a ∨ p' = P.turn a ∨ p' = b ∨ p' = P.turn b) ∧
        (p = a ∨ p = b) := by
      rcases hray with e | e
      · obtain ⟨a, b, ha, hb, hab, hall⟩ := h.rays k t ht0 ht
        exact ⟨k, a, b, ha, hb, hab, hall, Or.inl (Subtype.ext (e.trans ha.symm))⟩
      · have hseq : P.seq u₀ (k + P.period u₀ - 1 + 1) = P.seq u₀ k := by
          rw [Nat.sub_add_cancel (le_add_left (P.period_pos u₀)), P.seq_add_period]
        obtain ⟨a, b, ha, hb, hab, hall⟩ := h.rays (k + P.period u₀ - 1) t ht0 ht
        refine ⟨_, a, b, ha, hb, hab, hall, Or.inr (Subtype.ext (e.trans ?_))⟩
        rw [hb, hseq]
    obtain ⟨a, b, ha, hb, hab, hall, hp⟩ := hj
    have hnorm : ∀ {c : ℂ}, ‖c‖ = 1 → ∀ e : ℂ, dist (e + t * c) e < η := fun hc e => by
      rwa [dist_eq, add_sub_cancel_left, norm_mul, hc, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos ht0]
    have ham : a ∈ P.piece u₀ η j :=
      ⟨congrArg Prod.fst ha, by rw [ha]; exact hnorm (P.norm_dir _) _⟩
    have hbm : b ∈ P.piece u₀ η (j + 1) :=
      ⟨congrArg Prod.fst hb, by rw [hb]; exact hnorm (P.norm_backDir _) _⟩
    have hva : P.starVal u₀ η a = P.starVal u₀ η b := by
      rw [h.starVal_of_piece ham, h.starVal_of_piece hbm, ha, hb]
      exact P.value_ray_succ u₀ j ht0
    have haq : P.rel a q := by
      rcases hp with rfl | rfl
      · exact hpq
      · exact P.rel.trans hab hpq
    have hval : P.starVal u₀ η a = P.starVal u₀ η p := by
      rcases hp with rfl | rfl
      · rfl
      · exact hva
    rcases hall q haq with e | e | e | e
    · exact hpair ⟨j, Or.inl ham⟩ hval q (Or.inl e)
    · exact hpair ⟨j, Or.inl ham⟩ hval q (Or.inr e)
    · exact hpair ⟨j + 1, Or.inl hbm⟩ (hva.symm.trans hval) q (Or.inl e)
    · exact hpair ⟨j + 1, Or.inl hbm⟩ (hva.symm.trans hval) q (Or.inr e)

theorem IsRadius.rel_nearSet (h : P.IsRadius u₀ η) {p q : P.Point}
    (hp : p ∈ P.nearSet u₀ η) (hpq : P.rel p q) :
    q ∈ P.nearSet u₀ η ∧ P.starVal u₀ η q = P.starVal u₀ η p := by
  obtain ⟨k, hk | hk⟩ := hp
  · exact h.rel_piece hk hpq
  · obtain ⟨h1, h2⟩ := h.rel_piece hk (P.rel.trans (P.turn_rel p) hpq)
    exact ⟨h1, h2.trans (h.starVal_turn ⟨k, Or.inr hk⟩)⟩

theorem IsRadius.preimage_star (h : P.IsRadius u₀ η) :
    P.pt ⁻¹' P.star u₀ η = P.nearSet u₀ η :=
  Subset.antisymm (fun _ ⟨_, hp, he⟩ => (h.rel_nearSet hp (P.pt_eq_pt.1 he)).1)
    fun p hp => ⟨p, hp, rfl⟩

theorem IsRadius.starFun_pt (h : P.IsRadius u₀ η) {p : P.Point} (hp : p ∈ P.nearSet u₀ η) :
    P.starFun u₀ η (P.pt p) = P.starVal u₀ η p :=
  (h.rel_nearSet hp (P.pt_eq_pt.1 (P.surjective_pt (P.pt p)).choose_spec.symm)).2

theorem IsRadius.starFun_eq (h : P.IsRadius u₀ η) {p : P.Point} {k : ℕ}
    (hk : p ∈ P.piece u₀ η k) : P.starFun u₀ η (P.pt p) = P.value u₀ k p.1.2 :=
  (h.starFun_pt ⟨k, Or.inl hk⟩).trans (h.starVal_of_piece hk)

omit [Finite D] in
theorem isOpen_piece (η : ℝ) (k : ℕ) : IsOpen (P.piece u₀ η k) := by
  refine IsOpen.inter ?_ (isOpen_lt
    ((continuous_snd.comp continuous_subtype_val).dist continuous_const) continuous_const)
  exact (isOpen_discrete {P.dart (P.seq u₀ k)}).preimage
    (continuous_fst.comp continuous_subtype_val)

theorem IsRadius.isOpen_star (h : P.IsRadius u₀ η) : IsOpen (P.star u₀ η) := by
  rw [← P.isQuotientMap_pt.isOpen_preimage, h.preimage_star]
  have : P.nearSet u₀ η = ⋃ k, (P.piece u₀ η k ∪ P.turn ⁻¹' P.piece u₀ η k) := by
    ext p
    simp [nearSet]
  rw [this]
  exact isOpen_iUnion fun k =>
    (isOpen_piece η k).union ((isOpen_piece η k).preimage P.continuous_turn)

omit [Finite D] [DiscreteTopology D] in
theorem IsRadius.mem_star (h : P.IsRadius u₀ η) : P.pt (P.spotPoint u₀) ∈ P.star u₀ η :=
  ⟨_, ⟨0, Or.inl (spotPoint_seq_mem_piece h.pos 0)⟩, rfl⟩

omit [Finite D] [DiscreteTopology D] in
/-- The points of the sectors in the panels. -/
theorem mem_star_iff {y : P.Space} :
    y ∈ P.star u₀ η ↔ ∃ k p, p ∈ P.piece u₀ η k ∧ P.pt p = y := by
  refine ⟨?_, fun ⟨k, p, hp, he⟩ => ⟨p, ⟨k, Or.inl hp⟩, he⟩⟩
  rintro ⟨p, ⟨k, hk | hk⟩, rfl⟩
  · exact ⟨k, p, hk, rfl⟩
  · exact ⟨k, P.turn p, hk, P.pt_turn p⟩

theorem IsRadius.continuousOn_starFun (h : P.IsRadius u₀ η) :
    ContinuousOn (P.starFun u₀ η) (P.star u₀ η) := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_def]
  intro V hV
  refine P.eventually_of_preimages fun p hp => ?_
  have hp' : p ∈ P.nearSet u₀ η := by
    rw [← h.preimage_star, mem_preimage, hp]
    exact hy
  subst hp
  have hmain : ∀ {r : P.Point} {k : ℕ}, r ∈ P.piece u₀ η k → P.pt r = P.pt p →
      ∀ᶠ r' in 𝓝 r, P.starFun u₀ η (P.pt r') ∈ V := by
    intro r k hr he
    have hc : ContinuousAt (fun r' : P.Point => P.value u₀ k r'.1.2) r := by
      refine ContinuousAt.comp (g := P.value u₀ k) ?_ (by fun_prop)
      refine P.continuousAt_value u₀ ?_
      have h1 := (h.sector k r.1.2 hr.2).1
      rw [show (P.dart (P.seq u₀ k), r.1.2) = r.1 from Prod.ext hr.1.symm rfl] at h1
      exact (h1.1 r.2).1
    rw [← he, h.starFun_eq hr] at hV
    filter_upwards [hc.preimage_mem_nhds hV, (isOpen_piece η k).mem_nhds hr] with r' h1 h2
    rwa [h.starFun_eq h2]
  obtain ⟨k, hk | hk⟩ := hp'
  · exact hmain hk rfl
  · have ht := P.continuous_turn.tendsto p
    filter_upwards [ht.eventually (hmain hk (P.pt_turn p))] with r' hr'
    rwa [P.pt_turn] at hr'

/-- A point of a sector other than the centre has one representative off the forward rays. -/
theorem IsRadius.exists_canonical (h : P.IsRadius u₀ η) {p : P.Point} {k : ℕ}
    (hk : p ∈ P.piece u₀ η k) (hne : p.1.2 ≠ P.edge (P.seq u₀ k)) :
    ∃ (l : ℕ) (ψ : ℝ) (q : P.Point), 0 < ψ ∧
      ψ ≤ P.quarters (P.seq u₀ (l + 1)) * (π / 2) ∧ l < P.period u₀ ∧
      q ∈ P.piece u₀ η (l + 1) ∧ P.rel p q ∧
      P.coord (P.seq u₀ (l + 1)) q.1.2 =
        (dist q.1.2 (P.edge (P.seq u₀ (l + 1))) : ℝ) * exp (ψ * I) ∧
      0 < dist q.1.2 (P.edge (P.seq u₀ (l + 1))) := by
  have key : ∀ {p : P.Point} {k : ℕ}, p ∈ P.piece u₀ η k →
      p.1.2 ≠ P.edge (P.seq u₀ k) → 0 < arg (P.coord (P.seq u₀ k) p.1.2) →
      ∃ (l : ℕ) (ψ : ℝ) (q : P.Point), 0 < ψ ∧
        ψ ≤ P.quarters (P.seq u₀ (l + 1)) * (π / 2) ∧ l < P.period u₀ ∧
        q ∈ P.piece u₀ η (l + 1) ∧ P.rel p q ∧
        P.coord (P.seq u₀ (l + 1)) q.1.2 =
          (dist q.1.2 (P.edge (P.seq u₀ (l + 1))) : ℝ) * exp (ψ * I) ∧
        0 < dist q.1.2 (P.edge (P.seq u₀ (l + 1))) := by
    intro p k hk hne hψ
    have hm := P.period_pos u₀
    set l := (k + P.period u₀ - 1) % P.period u₀
    have hl : P.seq u₀ (l + 1) = P.seq u₀ k := by
      rw [P.seq_succ, P.seq_mod, ← P.seq_succ, Nat.sub_add_cancel (le_add_left hm),
        P.seq_add_period]
    have hk' : p ∈ P.piece u₀ η (l + 1) := by
      simpa only [piece, hl, mem_ofPred_eq] using hk
    refine ⟨l, arg (P.coord (P.seq u₀ k) p.1.2), p, hψ, ?_, Nat.mod_lt _ hm, hk',
      P.rel.refl p, ?_, ?_⟩
    · rw [hl]
      have h1 := (h.sector k p.1.2 hk.2).1
      rw [show (P.dart (P.seq u₀ k), p.1.2) = p.1 from Prod.ext hk.1.symm rfl] at h1
      obtain ⟨him, hre⟩ := h1.1 p.2
      rcases (show P.quarters (P.seq u₀ k) = 1 ∨ P.quarters (P.seq u₀ k) = 2 by
        have := P.quarters_pos (P.seq u₀ k); have := P.quarters_le (P.seq u₀ k); omega)
        with hq | hq
      · rw [hq]
        simpa using arg_le_pi_div_two_iff.2 (Or.inl (hre hq))
      · rw [hq]
        push_cast
        linarith [arg_le_pi (P.coord (P.seq u₀ k) p.1.2)]
    · rw [hl, dist_eq]
      refine (norm_mul_exp_arg_mul_I _).symm.trans ?_
      simp [PanelShape.coord, P.norm_dir]
    · rw [hl]
      exact dist_pos.2 hne
  set w := P.coord (P.seq u₀ k) p.1.2
  by_cases hψ : 0 < arg w
  · exact key hk hne hψ
  have h1 := (h.sector k p.1.2 hk.2).1
  rw [show (P.dart (P.seq u₀ k), p.1.2) = p.1 from Prod.ext hk.1.symm rfl] at h1
  have harg : arg w = 0 := le_antisymm (not_lt.1 hψ) (arg_nonneg_iff.2 (h1.1 p.2).1)
  obtain ⟨hre, him⟩ := arg_eq_zero_iff.1 harg
  have hd := P.dir_ne_zero (P.seq u₀ k)
  have hz : p.1 = P.ray (P.seq u₀ k) (P.dir (P.seq u₀ k)) w.re := by
    refine Prod.ext hk.1 ?_
    simp only [PanelShape.ray]
    rw [show (w.re : ℂ) = w from Complex.ext rfl (by simp [him])]
    simp only [w, PanelShape.coord]
    rw [div_mul_cancel₀ _ hd, add_sub_cancel]
  have hwpos : 0 < w.re := by
    refine lt_of_le_of_ne hre fun h0 => hne ?_
    rw [hz]
    simp [PanelShape.ray, ← h0]
  have hwη : w.re < η := by
    have h3 := hk.2
    rw [hz] at h3
    simpa [PanelShape.ray, dist_eq, P.norm_dir, abs_of_pos hwpos] using h3
  obtain ⟨a, b, ha, hb, hab, -⟩ := h.rays k w.re hwpos hwη
  obtain rfl : a = p := Subtype.ext (ha.trans hz.symm)
  have hbk : b ∈ P.piece u₀ η (k + 1) := by
    refine ⟨congrArg Prod.fst hb, ?_⟩
    rw [hb]
    simpa [PanelShape.ray, dist_eq, P.norm_backDir, abs_of_pos hwpos] using hwη
  have hbne : b.1.2 ≠ P.edge (P.seq u₀ (k + 1)) := by
    rw [hb]
    have : P.backDir (P.seq u₀ (k + 1)) ≠ 0 := fun e => by
      simpa [e] using P.norm_backDir (P.seq u₀ (k + 1))
    simp [PanelShape.ray, hwpos.ne', this]
  have hbarg : 0 < arg (P.coord (P.seq u₀ (k + 1)) b.1.2) := by
    rw [hb]
    simp only [PanelShape.ray, P.coord_ray, PanelShape.backDir,
      mul_div_cancel_left₀ _ (P.dir_ne_zero _)]
    rw [arg_real_mul _ hwpos]
    rcases (show P.quarters (P.seq u₀ (k + 1)) = 1 ∨ P.quarters (P.seq u₀ (k + 1)) = 2 by
      have := P.quarters_pos (P.seq u₀ (k + 1))
      have := P.quarters_le (P.seq u₀ (k + 1)); omega) with hq | hq <;>
      simp [hq, Real.pi_pos]
  obtain ⟨l, ψ, q, h2, h3, h4, h5, h6, h7, h8⟩ := key hbk hbne hbarg
  exact ⟨l, ψ, q, h2, h3, h4, h5, P.rel.trans hab h6, h7, h8⟩

omit [Finite D] [DiscreteTopology D] in
theorem turns_mono {k l : ℕ} (h : k ≤ l) : P.turns u₀ k ≤ P.turns u₀ l :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem IsRadius.injOn_starFun (h : P.IsRadius u₀ η) :
    InjOn (P.starFun u₀ η) (P.star u₀ η) := by
  have hzero : ∀ {k : ℕ} {p : P.Point}, p ∈ P.piece u₀ η k →
      (P.starFun u₀ η (P.pt p) = 0 ↔ p.1.2 = P.edge (P.seq u₀ k)) := by
    intro k p hk
    rw [h.starFun_eq hk, ← norm_eq_zero, P.norm_value, Real.rpow_eq_zero (norm_nonneg _)
      (P.power_pos u₀).ne', norm_eq_zero, sub_eq_zero]
  intro y hy y' hy' he
  obtain ⟨k, p, hk, rfl⟩ := mem_star_iff.1 hy
  obtain ⟨k', p', hk', rfl⟩ := mem_star_iff.1 hy'
  by_cases hc : p.1.2 = P.edge (P.seq u₀ k)
  · have hc' : p'.1.2 = P.edge (P.seq u₀ k') := (hzero hk').1 (he ▸ (hzero hk).2 hc)
    rw [show p = P.spotPoint (P.seq u₀ k) from Subtype.ext (Prod.ext hk.1 hc),
      show p' = P.spotPoint (P.seq u₀ k') from Subtype.ext (Prod.ext hk'.1 hc'), P.pt_seq,
      P.pt_seq]
  have hc' : p'.1.2 ≠ P.edge (P.seq u₀ k') := fun e => hc ((hzero hk).1 (he ▸ (hzero hk').2 e))
  obtain ⟨l, ψ, q, hψ0, hψ1, hl, hq, hpq, hcq, hr⟩ := h.exists_canonical hk hc
  obtain ⟨l', ψ', q', hψ0', hψ1', hl', hq', hpq', hcq', hr'⟩ := h.exists_canonical hk' hc'
  rw [P.pt_eq_pt.2 hpq, P.pt_eq_pt.2 hpq'] at he ⊢
  have hle : ∀ i, (P.quarters (P.seq u₀ i) : ℝ) * (π / 2) ≤ π := fun i => by
    have : (P.quarters (P.seq u₀ i) : ℝ) ≤ 2 := by exact_mod_cast P.quarters_le _
    nlinarith [Real.pi_pos]
  rw [h.starFun_eq hq, h.starFun_eq hq', P.value_polar u₀ hr hψ0.le (hψ1.trans (hle _)) hcq,
    P.value_polar u₀ hr' hψ0'.le (hψ1'.trans (hle _)) hcq'] at he
  obtain ⟨j, hj⟩ := exp_eq_exp_iff_exists_int.1 he
  have hs := P.power_pos u₀
  set φ := arg (P.dir u₀) - P.turns u₀ (l + 1) * (π / 2) + ψ with hφ
  set φ' := arg (P.dir u₀) - P.turns u₀ (l' + 1) * (π / 2) + ψ' with hφ'
  have hre := congrArg re hj
  have him := congrArg im hj
  simp at hre him
  have hrr : dist q.1.2 (P.edge (P.seq u₀ (l + 1))) =
      dist q'.1.2 (P.edge (P.seq u₀ (l' + 1))) := by
    refine Real.log_injOn_pos hr hr' ?_
    rcases hre with e | e
    · exact e
    · exact absurd e hs.ne'
  have hper : P.power u₀ * (P.turns u₀ (P.period u₀) * (π / 2)) = 2 * π := by
    have e := P.power_mul_prongs u₀
    rw [← P.two_mul_prongs u₀]
    push_cast
    linear_combination π * e
  have hbnd : ∀ i, i < P.period u₀ → ∀ χ : ℝ, 0 < χ →
      χ ≤ P.quarters (P.seq u₀ (i + 1)) * (π / 2) →
      -(P.turns u₀ (i + 1) * (π / 2)) < -(P.turns u₀ (i + 1) * (π / 2)) + χ ∧
      -(P.turns u₀ (i + 1) * (π / 2)) + χ ≤ -(P.turns u₀ i * (π / 2)) := by
    intro i _ χ h0 h1
    refine ⟨by linarith, ?_⟩
    rw [P.turns_succ]
    push_cast
    linarith
  have hN : ∀ i, i ≤ P.period u₀ →
      (P.turns u₀ i : ℝ) * (π / 2) ≤ P.turns u₀ (P.period u₀) * (π / 2) := fun i hi => by
    have : (P.turns u₀ i : ℝ) ≤ P.turns u₀ (P.period u₀) := by exact_mod_cast turns_mono hi
    nlinarith [Real.pi_pos]
  have hj0 : j = 0 := by
    obtain ⟨a1, a2⟩ := hbnd l hl ψ hψ0 hψ1
    obtain ⟨b1, b2⟩ := hbnd l' hl' ψ' hψ0' hψ1'
    have c1 := hN (l + 1) hl
    have c2 := hN (l' + 1) hl'
    have c3 : (0 : ℝ) ≤ P.turns u₀ l * (π / 2) := by positivity
    have c4 : (0 : ℝ) ≤ P.turns u₀ l' * (π / 2) := by positivity
    have d1 : P.power u₀ * (φ - φ') < 2 * π := by
      rw [← hper]
      exact mul_lt_mul_of_pos_left (by rw [hφ, hφ']; linarith) hs
    have d2 : -(2 * π) < P.power u₀ * (φ - φ') := by
      rw [← hper, ← mul_neg]
      exact mul_lt_mul_of_pos_left (by rw [hφ, hφ']; linarith) hs
    have e : P.power u₀ * (φ - φ') = j * (2 * π) := by linear_combination him
    have f1 : (j : ℝ) < 1 := by
      by_contra hh
      nlinarith [Real.pi_pos, not_lt.1 hh]
    have f2 : (-1 : ℝ) < j := by
      by_contra hh
      nlinarith [Real.pi_pos, not_lt.1 hh]
    have : j < 1 := by exact_mod_cast f1
    have : -1 < j := by exact_mod_cast f2
    omega
  have hφe : φ = φ' := by
    have : P.power u₀ * φ = P.power u₀ * φ' := by
      rw [hj0] at him
      simpa using him
    exact mul_left_cancel₀ hs.ne' this
  have hll : l = l' := by
    have aux : ∀ {a b : ℕ} {χ χ' : ℝ}, a < b → b < P.period u₀ → 0 < χ →
        χ' ≤ P.quarters (P.seq u₀ (b + 1)) * (π / 2) → 0 < χ' →
        -((P.turns u₀ (b + 1) : ℝ) * (π / 2)) + χ' <
          -((P.turns u₀ (a + 1) : ℝ) * (π / 2)) + χ := by
      intro a b χ χ' hab hb hχ hχ' hχ0
      have := (hbnd b hb χ' hχ0 hχ').2
      have h6 : (P.turns u₀ (a + 1) : ℝ) ≤ P.turns u₀ b := by exact_mod_cast turns_mono hab
      nlinarith [Real.pi_pos]
    rcases lt_trichotomy l l' with hlt | heq | hlt
    · have := aux hlt hl' hψ0 hψ1' hψ0'
      rw [hφ, hφ'] at hφe
      linarith
    · exact heq
    · have := aux hlt hl hψ0' hψ1 hψ0
      rw [hφ, hφ'] at hφe
      linarith
  subst hll
  have hψe : ψ = ψ' := by
    rw [hφ, hφ'] at hφe
    linarith
  have hcc : P.coord (P.seq u₀ (l + 1)) q.1.2 = P.coord (P.seq u₀ (l + 1)) q'.1.2 := by
    rw [hcq, hcq', hrr, hψe]
  have : q = q' := by
    refine Subtype.ext (Prod.ext (hq.1.trans hq'.1.symm) ?_)
    rw [PanelShape.coord, PanelShape.coord, div_left_inj' (P.dir_ne_zero _)] at hcc
    exact sub_left_inj.1 hcc
  rw [this]

theorem IsRadius.surjOn_starFun (h : P.IsRadius u₀ η) :
    SurjOn (P.starFun u₀ η) (P.star u₀ η) (Metric.ball 0 (η ^ P.power u₀)) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  rcases eq_or_ne z 0 with rfl | hz0
  · refine ⟨_, h.mem_star, ?_⟩
    exact (h.starFun_eq (spotPoint_seq_mem_piece (u₀ := u₀) h.pos 0)).trans (P.value_edge u₀ 0)
  have hs := P.power_pos u₀
  set a₀ := arg (P.dir u₀)
  set L := 2 * π / P.power u₀
  have hL : 0 < L := by positivity
  set j : ℤ := ⌊(a₀ - arg z / P.power u₀) / L⌋
  set φ := arg z / P.power u₀ + j * L
  have hφ1 : φ ≤ a₀ := by
    have := (le_div_iff₀ hL).1 (Int.floor_le ((a₀ - arg z / P.power u₀) / L))
    simp only [φ, j]
    linarith
  have hN : (P.turns u₀ (P.period u₀) : ℝ) * (π / 2) = L := by
    have e := P.power_mul_prongs u₀
    simp only [L]
    rw [eq_div_iff hs.ne', ← P.two_mul_prongs u₀]
    push_cast
    linear_combination π * e
  have hφ2 : a₀ - P.turns u₀ (P.period u₀) * (π / 2) < φ := by
    have h5 := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one ((a₀ - arg z / P.power u₀) / L))
    simp only [φ, j, hN]
    linarith
  classical
  have hex : ∃ k, a₀ - P.turns u₀ (k + 1) * (π / 2) < φ :=
    ⟨P.period u₀ - 1, by rwa [Nat.sub_add_cancel (P.period_pos u₀)]⟩
  set l := Nat.find hex
  have hl1 : a₀ - P.turns u₀ (l + 1) * (π / 2) < φ := Nat.find_spec hex
  have hl2 : φ ≤ a₀ - P.turns u₀ l * (π / 2) := by
    rcases Nat.eq_zero_or_pos l with e | e
    · simpa [e, turns] using hφ1
    · have h6 := Nat.find_min hex (show l - 1 < l by omega)
      rw [Nat.sub_add_cancel e] at h6
      exact not_lt.1 h6
  set ψ := φ - a₀ + P.turns u₀ (l + 1) * (π / 2)
  have hψ0 : 0 < ψ := by simp only [ψ]; linarith
  have hψ1 : ψ ≤ P.quarters (P.seq u₀ (l + 1)) * (π / 2) := by
    simp only [ψ]
    rw [P.turns_succ] at hl1 ⊢
    push_cast at hl1 ⊢
    linarith
  set u := P.seq u₀ (l + 1)
  have hq2 : (P.quarters u : ℝ) ≤ 2 := by exact_mod_cast P.quarters_le _
  have hψπ : ψ ≤ π := hψ1.trans (by nlinarith [Real.pi_pos])
  set r := ‖z‖ ^ (1 / P.power u₀)
  have hr : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) _
  have hrη : r < η := by
    have := Real.rpow_lt_rpow (norm_nonneg z) hz (one_div_pos.2 hs)
    rwa [← Real.rpow_mul h.pos.le, mul_one_div_cancel hs.ne', Real.rpow_one] at this
  set w : ℂ := P.edge u + r * exp (ψ * I) * P.dir u
  have hd : dist w (P.edge u) = r := by
    simp [w, P.norm_dir, norm_exp, abs_of_pos hr]
  have hcoord : P.coord u w = r * exp (ψ * I) := by
    simp [w, PanelShape.coord, P.dir_ne_zero u]
  have hin : P.InPanel (P.dart u, w) := by
    rw [(h.sector (l + 1) w (hd.trans_lt hrη)).1, hcoord]
    refine ⟨?_, fun hq => ?_⟩
    · simp [exp_ofReal_mul_I_im]
      positivity [Real.sin_nonneg_of_nonneg_of_le_pi hψ0.le hψπ]
    · rw [hq] at hψ1
      simp at hψ1
      simp [exp_ofReal_mul_I_re]
      exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ1⟩)
  have hmem : (⟨_, hin⟩ : P.Point) ∈ P.piece u₀ η (l + 1) := ⟨rfl, hd.trans_lt hrη⟩
  refine ⟨P.pt ⟨_, hin⟩, ⟨_, ⟨_, Or.inl hmem⟩, rfl⟩, ?_⟩
  rw [h.starFun_eq hmem, P.value_polar u₀ hr hψ0.le hψπ hcoord]
  have hlog : P.power u₀ * Real.log r = Real.log ‖z‖ := by
    rw [Real.log_rpow (norm_pos_iff.2 hz0)]
    field_simp
  have hang : P.power u₀ * (a₀ - P.turns u₀ (l + 1) * (π / 2) + ψ) = arg z + j * (2 * π) := by
    simp only [ψ, φ, L]
    field_simp
    ring
  conv_rhs => rw [← exp_log hz0]
  refine exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
  apply Complex.ext
  · simp [log_re, hlog]
  · simp [log_im]
    linear_combination hang

/-- **The chart at a boundary point.** -/
theorem exists_chart (h : P.IsRadius u₀ η) {η' : ℝ} (h0 : 0 < η') (hlt : η' < η) :
    ∃ e : OpenPartialHomeomorph P.Space ℂ, ⇑e = P.starFun u₀ η ∧ e.source = P.star u₀ η' := by
  have hsub : P.star u₀ η' ⊆ P.star u₀ η := image_mono fun p ⟨k, hk⟩ =>
    ⟨k, hk.imp (piece_mono hlt.le k ·) (piece_mono hlt.le k ·)⟩
  have h' := h.mono h0 hlt.le
  set f := P.starFun u₀ η
  have hinj : InjOn f (P.star u₀ η) := h.injOn_starFun
  set K : Set P.Space := P.pt '' ⋃ k ∈ Finset.range (P.period u₀),
    {p : P.Point | p.1.1 = P.dart (P.seq u₀ k) ∧ dist p.1.2 (P.edge (P.seq u₀ k)) ≤ η'}
  have hKc : IsCompact K := by
    refine (IsClosed.isCompact ?_).image P.continuous_pt
    refine isClosed_biUnion_finset fun k _ => IsClosed.inter ?_
      (isClosed_le
      ((continuous_snd.comp continuous_subtype_val).dist continuous_const) continuous_const)
    exact (isClosed_discrete {P.dart (P.seq u₀ k)}).preimage
      (continuous_fst.comp continuous_subtype_val)
  have hKsub : K ⊆ P.star u₀ η := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [mem_iUnion, mem_ofPred_eq] at hp
    obtain ⟨k, -, h1, h2⟩ := hp
    exact ⟨p, ⟨k, Or.inl ⟨h1, h2.trans_lt hlt⟩⟩, rfl⟩
  have hUK : P.star u₀ η' ⊆ K := by
    intro y hy
    obtain ⟨k, p, hk, rfl⟩ := mem_star_iff.1 hy
    refine ⟨p, ?_, rfl⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨k % P.period u₀, Finset.mem_range.2 (Nat.mod_lt _ (P.period_pos u₀)), ?_⟩
    rw [P.seq_mod]
    exact ⟨hk.1, hk.2.le⟩
  have hball : ∀ y ∈ P.star u₀ η, (y ∈ P.star u₀ η' ↔ f y ∈ Metric.ball 0 (η' ^ P.power u₀)) := by
    intro y hy
    obtain ⟨k, p, hk, rfl⟩ := mem_star_iff.1 hy
    rw [mem_ball_zero_iff, show f (P.pt p) = _ from h.starFun_eq hk, P.norm_value, ← dist_eq,
      Real.rpow_lt_rpow_iff dist_nonneg h0.le (P.power_pos u₀)]
    refine ⟨fun hp => ?_, fun hp => ⟨p, ⟨k, Or.inl ⟨hk.1, hp⟩⟩, rfl⟩⟩
    obtain ⟨k', p', hk', he⟩ := mem_star_iff.1 hp
    have e : P.starFun u₀ η (P.pt p') = P.starFun u₀ η (P.pt p) := by rw [he]
    rw [h.starFun_eq (piece_mono hlt.le k' hk'), h.starFun_eq hk] at e
    have e' := congrArg norm e
    rw [P.norm_value, P.norm_value, Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
      (P.power_pos u₀).ne'] at e'
    rw [dist_eq, ← e', ← dist_eq]
    exact hk'.2
  have hopen : ∀ V : Set P.Space, IsOpen V → V ⊆ P.star u₀ η' → IsOpen (f '' V) := by
    intro V hV hVU
    have hcomp : IsClosed (f '' (K \ V)) :=
      ((hKc.diff hV).image_of_continuousOn
        (h.continuousOn_starFun.mono (sdiff_subset.trans hKsub))).isClosed
    have : f '' V = Metric.ball 0 (η' ^ P.power u₀) \ f '' (K \ V) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(hball y (hsub (hVU hy))).1 (hVU hy), ?_⟩
        rintro ⟨y', ⟨hy'K, hy'V⟩, he⟩
        exact hy'V (hinj (hKsub hy'K) (hsub (hVU hy)) he ▸ hy)
      · rintro ⟨hz, hzn⟩
        obtain ⟨y, hy, rfl⟩ := h.surjOn_starFun (Metric.ball_subset_ball
          (Real.rpow_le_rpow h0.le hlt.le (P.power_pos u₀).le) hz)
        have hyU := (hball y hy).2 hz
        exact ⟨y, by_contra fun hyV => hzn ⟨y, ⟨hUK hyU, hyV⟩, rfl⟩, rfl⟩
    rw [this]
    exact Metric.isOpen_ball.sdiff hcomp
  have : Nonempty P.Space := ⟨P.pt (P.spotPoint u₀)⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict ((hinj.mono hsub).toPartialEquiv f _)
    (h.continuousOn_starFun.mono hsub) ?_ h'.isOpen_star, rfl, rfl⟩
  intro W hW
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
  have := hopen (P.star u₀ η' ∩ V) (h'.isOpen_star.inter hV) inter_subset_left
  convert this using 1
  ext z
  simp [Set.domRestrict]
  grind

end Panels

end Surface

end
