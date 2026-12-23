import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.QuarterPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Run
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.StripArcs

/-!
# Arcs pushed into a band

An arc through a quarter between two fibres of a circle band at the vertices is pushed, inside
the quarter, into the half turn of the band between the two fibres: with the segments of the
fibres and the edge along the circle it bounds a half of the quarter.

## Main results

* `Canon.Necklace.IsCircleBand.sign_mul_height`: the signs of the two functions in a band.
* `Canon.Necklace.IsCircleBand.exists_push_strip`: the push.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

/-- Over an interval of turns the map moved by half a turn has the values of the given one over
the interval moved by half a turn. -/
theorem image_half_turn {α : Type*} (f : ℝ × ℝ → α) (a b : ℝ) :
    (fun q : ℝ × ℝ => f (q.1 + 1 / 2, q.2)) '' (Ioo a b ×ˢ univ) =
      f '' (Ioo (a + 1 / 2) (b + 1 / 2) ×ˢ univ) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1 + 1 / 2, q.2), ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1 - 1 / 2, q.2), ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩,
      by simp⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n} {e : ℝ × ℝ → F} {i : ZMod n}

/-- The functions have the same signs at all points of an open quarter. -/
theorem mul_height_pos_of_mem_quarter {q : Bool × Bool} {x y : F} (hx : x ∈ N.quarter q)
    (hy : y ∈ N.quarter q) (c : Bool) : 0 < N.height c x * N.height c y := by
  have key : ∀ s a b : ℝ, 0 < s * a → 0 < s * b → 0 < a * b := fun s a b ha hb => by
    nlinarith [mul_pos ha hb, sq_nonneg s]
  cases c
  exacts [key _ _ _ hx.1 hy.1, key _ _ _ hx.2 hy.2]

/-- A point at which neither function has the opposite sign to a point of a quarter is in the
closed quarter. -/
theorem mem_closedQuarter_of_mul_height_nonneg {q : Bool × Bool} {x y : F} (hy : y ∈ N.quarter q)
    (h : ∀ c, 0 ≤ N.height c x * N.height c y) : x ∈ N.closedQuarter q := by
  have key : ∀ s a b : ℝ, 0 < s * b → 0 ≤ a * b → 0 ≤ s * a := fun s a b hb hab => by
    nlinarith [mul_nonneg hb.le hab, sq_pos_of_ne_zero (right_ne_zero_of_mul hb.ne')]
  exact ⟨key _ _ _ hy.1 (h false), key _ _ _ hy.2 (h true)⟩

namespace IsCircleBand

variable (he : N.IsCircleBand e i)
include he

/-- In a circle band the function of the circle has, up to one sign, that of the height, the other
one that of the sine of the turn. -/
theorem sign_mul_height (p r : ℝ × ℝ) :
    SignType.sign (N.height (N.plane i) (e p) * N.height (N.plane i) (e r)) =
      SignType.sign (p.2 * r.2) ∧
    SignType.sign (N.height (!N.plane i) (e p) * N.height (!N.plane i) (e r)) =
      SignType.sign (Real.sin (2 * π * p.1) * Real.sin (2 * π * r.1)) := by
  obtain ⟨ε, η, m, hε, hη, he⟩ := he
  obtain ⟨σ, hσ, hsin⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ∀ x : ℝ,
      Real.sin (2 * π * (ε * x + m / 2)) = σ * Real.sin (2 * π * x) := by
    refine ⟨(-1) ^ m * ε, ?_, fun x => ?_⟩
    · rw [neg_one_zpow_eq_ite]; rcases hε with rfl | rfl <;> split_ifs <;> norm_num
    · rw [show 2 * π * (ε * x + m / 2) = ε * (2 * π * x) + m * π by ring,
        Real.sin_add_int_mul_pi]
      rcases hε with rfl | rfl <;> simp
  have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [sign_mul, he, he, N.sign_height, N.sign_height, ← sign_mul]
    congr 1
    linear_combination p.2 * r.2 * hη2
  · rw [sign_mul, he, he, N.sign_height_not, N.sign_height_not, ← sign_mul, hsin, hsin]
    congr 1
    linear_combination Real.sin (2 * π * p.1) * Real.sin (2 * π * r.1) * hσ

/-- Its middle line runs once along all of the circle. -/
theorem range_axis : (range fun x => e (x, 0)) = N.core i := by
  refine Subset.antisymm (range_subset_iff.2 he.apply_mem_core) ?_
  obtain ⟨ε, η, m, hε, -, he⟩ := he
  rintro _ ⟨s, rfl⟩
  refine ⟨ε * (s - m / 2), ?_⟩
  simp only [he, mul_zero]
  rcases hε with rfl | rfl <;> ring_nf

/-- The band moved by half a turn is a band of the same circle. -/
theorem half_turn : N.IsCircleBand (fun q => e (q.1 + 1 / 2, q.2)) i := by
  obtain ⟨ε, η, m, hε, hη, he⟩ := he
  rcases hε with rfl | rfl
  · exact ⟨1, η, m + 1, .inl rfl, hη, fun q => by
      show e (q.1 + 1 / 2, q.2) = _
      rw [he]; congr 2; push_cast; ring⟩
  · exact ⟨-1, η, m - 1, .inr rfl, hη, fun q => by
      show e (q.1 + 1 / 2, q.2) = _
      rw [he]; congr 2; push_cast; ring⟩

/-- A point of the band whose other function has the sign of the first half turn is over it. -/
theorem mem_image_strip {p r : ℝ × ℝ} (hr : r.1 ∈ Ioo (0 : ℝ) (1 / 2))
    (h : 0 < N.height (!N.plane i) (e p) * N.height (!N.plane i) (e r)) :
    e p ∈ e '' (Ioo 0 (1 / 2) ×ˢ univ) := by
  have hπ := Real.pi_pos
  have hs := sign_eq_one_iff.1 ((he.sign_mul_height p r).2.symm.trans (sign_pos h))
  have hr0 : 0 < Real.sin (2 * π * r.1) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hr.1]) (by nlinarith [hr.2])
  have hp : 0 < Real.sin (2 * π * p.1) := (pos_iff_pos_of_mul_pos hs).2 hr0
  have hf : Real.sin (2 * π * Int.fract p.1) = Real.sin (2 * π * p.1) := by
    rw [← Int.self_sub_floor, show 2 * π * (p.1 - ⌊p.1⌋) = 2 * π * p.1 - ⌊p.1⌋ * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]
  rw [← hf] at hp
  refine ⟨(Int.fract p.1, p.2), ⟨⟨(Int.fract_nonneg _).lt_of_ne fun h0 => ?_,
    not_le.1 fun h0 => ?_⟩, trivial⟩, ?_⟩
  · rw [← h0] at hp; simp at hp
  · have h1 : 0 ≤ Real.sin (2 * π * Int.fract p.1 - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
        (by nlinarith [Int.fract_lt_one p.1])
    rw [Real.sin_sub_pi] at h1
    linarith
  · conv_rhs => rw [show p = (Int.fract p.1 + ⌊p.1⌋, p.2) by rw [Int.fract_add_floor]]
    exact (he.isAnnularBand.apply_add_int _ _ _).symm

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- **Push into the band.** An arc off the graph from the fibre at turn zero to that at a half
turn, starting over this half turn, is carried over it by an isotopy inside its quarter, which
misses the band over the other half turn. -/
theorem exists_push_strip {u : ℝ → F} (hu : Continuous u) {a b y₀ y₁ : ℝ} (hab : a < b)
    (hinj : InjOn u (Icc a b)) (hoff : ∀ s ∈ Ioo a b, u s ∉ N.graph) (ha : u a = e (0, y₀))
    (hb : u b = e (1 / 2, y₁))
    (hside : ∀ᶠ s in 𝓝[>] a, u s ∈ e '' (Ioo 0 (1 / 2) ×ˢ univ)) :
    ∃ (q : Bool × Bool) (g : F → F), IsIsotopicToIdIn (𝓡 2) (N.quarter q) g ∧
      MapsTo u (Ioo a b) (N.quarter q) ∧
      (∀ s ∈ Ioo a b, g (u s) ∈ e '' (Ioo 0 (1 / 2) ×ˢ univ)) ∧
      Disjoint (N.quarter q) (e '' (Ioo (-1 / 2) 0 ×ˢ univ)) := by
  have hπ := Real.pi_pos
  have hbnd := he.isAnnularBand
  obtain ⟨sd, hsd⟩ := exists_mapsTo_quarter (N := N) hu hoff
  set q : Bool × Bool := (sd false, sd true)
  have hum : MapsTo u (Ioo a b) (N.quarter q) := fun s hs => by
    have := N.mem_quarter_side (hoff s hs)
    rwa [hsd s hs, hsd s hs] at this
  obtain ⟨s', ⟨p, hp, hpe⟩, hs'⟩ := (hside.and (Ioo_mem_nhdsGT hab)).exists
  have hpq : e p ∈ N.quarter q := hpe ▸ hum hs'
  have hsinp : 0 < Real.sin (2 * π * p.1) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hp.1.1]) (by nlinarith [hp.1.2])
  have hcl : ∀ s ∈ Icc a b, ∀ c, 0 ≤ N.height c (u s) * N.height c (e p) := fun s hs c => by
    have hclosed : IsClosed {s | 0 ≤ N.height c (u s) * N.height c (e p)} :=
      isClosed_le continuous_const (((N.height c).continuous.comp hu).mul continuous_const)
    refine hclosed.closure_subset_iff.2 (fun r hr => ?_) ((closure_Ioo hab.ne).symm ▸ hs)
    exact (mul_height_pos_of_mem_quarter (hum hr) hpq c).le
  have hy : ∀ {x y : ℝ}, e (x, y) = u a ∨ e (x, y) = u b → 0 ≤ y * p.2 := fun {x y} h => by
    rw [← sign_nonneg_iff, ← (he.sign_mul_height (x, y) p).1, sign_nonneg_iff]
    rcases h with h | h <;> rw [h]
    exacts [hcl a ⟨le_rfl, hab.le⟩ _, hcl b ⟨hab.le, le_rfl⟩ _]
  have hy₀ := hy (.inl ha.symm)
  have hy₁ := hy (.inr hb.symm)
  -- the part of the graph between the ends
  set a₀ : ℝ := if y₀ = 0 then 0 else -1 with ha₀
  set b₀ : ℝ := if y₁ = 0 then 1 else 2 with hb₀
  set P : ℝ → ℝ × ℝ := fun r => (min (max r 0) 1 / 2, y₀ * max (-r) 0 + y₁ * max (r - 1) 0)
    with hP
  have ha₀' : a₀ ≤ 0 := by rw [ha₀]; split_ifs <;> norm_num
  have hb₀' : 1 ≤ b₀ := by rw [hb₀]; split_ifs <;> norm_num
  have hab₀ : a₀ < b₀ := by linarith
  have hPa : P a₀ = (0, y₀) := by
    rw [ha₀, hP]; split_ifs with h <;> simp [h]
  have hPb : P b₀ = (1 / 2, y₁) := by
    rw [hb₀, hP]; split_ifs with h <;> norm_num [h]
  have hPc : Continuous P := by fun_prop
  have hlt : ∀ r, r < 0 → P r = (0, y₀ * -r) := fun r h => by
    simp [hP, h.le, show r - 1 ≤ 0 by linarith]
  have hmid : ∀ r, 0 ≤ r → r ≤ 1 → P r = (r / 2, 0) := fun r h h' => by simp [hP, h, h']
  have hgt : ∀ r, 1 < r → P r = (1 / 2, y₁ * (r - 1)) := fun r h => by
    simp [hP, h.le, show (0 : ℝ) ≤ r by linarith]
  have hPinj : InjOn P (Icc a₀ b₀) := by
    set G : ℝ × ℝ → ℝ := fun z =>
      2 * z.1 + (if z.1 = 0 then -z.2 / y₀ else if z.1 = 1 / 2 then z.2 / y₁ else 0)
    have hG : ∀ r ∈ Icc a₀ b₀, G (P r) = r := fun r hr => by
      rcases lt_or_ge r 0 with h | h
      · have hy : y₀ ≠ 0 := fun h0 => by
          have := hr.1; rw [ha₀, if_pos h0] at this; linarith
        rw [hlt r h]; simp [G, hy]
      rcases le_or_gt r 1 with h' | h'
      · rw [hmid r h h']; simp [G]; ring
      · have hy : y₁ ≠ 0 := fun h0 => by
          have := hr.2; rw [hb₀, if_pos h0] at this; linarith
        rw [hgt r h']; simp [G, hy]
    exact fun r hr r' hr' h => (hG r hr).symm.trans ((congrArg G h).trans (hG r' hr'))
  have hPS : ∀ r, P r ∈ Ioo (-1 / 4 : ℝ) (3 / 4) ×ˢ (univ : Set ℝ) := fun r => by
    have h1 : 0 ≤ min (max r 0) 1 := le_min (le_max_right _ _) zero_le_one
    have h2 : min (max r 0) 1 ≤ 1 := min_le_right _ _
    exact ⟨⟨by simp only [hP]; linarith, by simp only [hP]; linarith⟩, trivial⟩
  have heP : InjOn (e ∘ P) (Icc a₀ b₀) := fun r hr r' hr' h =>
    hPinj hr hr' (hbnd.injOn_strip (by norm_num) (hPS r) (hPS r') h)
  have hePc : Continuous (e ∘ P) := hbnd.contMDiff.continuous.comp hPc
  set A : Set F := (e ∘ P) '' Icc a₀ b₀
  have hA : A ⊆ N.closedQuarter q ∩ N.graph := by
    rintro _ ⟨r, -, rfl⟩
    refine ⟨mem_closedQuarter_of_mul_height_nonneg hpq fun c => ?_, ?_⟩
    · rcases eq_or_ne c (N.plane i) with rfl | hc
      · rw [← sign_nonneg_iff, comp_apply, (he.sign_mul_height (P r) p).1, sign_nonneg_iff]
        have h1 : 0 ≤ max (-r) 0 := le_max_right _ _
        have h2 : 0 ≤ max (r - 1) 0 := le_max_right _ _
        simp only [hP]
        nlinarith [mul_nonneg hy₀ h1, mul_nonneg hy₁ h2]
      · rw [Bool.eq_not.2 hc, ← sign_nonneg_iff, comp_apply, (he.sign_mul_height (P r) p).2,
          sign_nonneg_iff]
        refine mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) hsinp.le <;> simp only [hP]
        · have h1 : 0 ≤ min (max r 0) 1 := le_min (le_max_right _ _) zero_le_one
          positivity
        · nlinarith [min_le_right (max r 0) 1]
    · show e (P r) ∈ N.graph
      rcases lt_or_ge r 0 with h | h
      · rw [hlt r h, he.mem_graph_iff]; simp
      rcases le_or_gt r 1 with h' | h'
      · rw [hmid r h h', he.mem_graph_iff]; simp
      · rw [hgt r h', he.mem_graph_iff]
        exact .inr (by rw [show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi])
  set u' : ℝ → F := fun r => u (a + r * (b - a))
  have hmap : ∀ r ∈ Icc (0 : ℝ) 1, a + r * (b - a) ∈ Icc a b := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have h0' : u' 0 = (e ∘ P) a₀ := by simp [u', hPa, ha]
  have h1' : u' 1 = (e ∘ P) b₀ := by simp [u', hPb, hb]
  obtain ⟨g, hg, hgO⟩ := N.exists_push_chord (q := q) (u := u')
    (hu.comp (by fun_prop : Continuous fun r : ℝ => a + r * (b - a))).continuousOn
    (fun r hr r' hr' h => mul_right_cancel₀ (sub_ne_zero.2 hab.ne')
      (add_left_cancel (hinj (hmap r hr) (hmap r' hr') h)))
    (fun r hr => hum ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩) hA
    (isCompact_Icc.image hePc).isClosed ((isConnected_Icc hab₀.le).image _ hePc.continuousOn)
    (h0' ▸ mem_image_of_mem _ (left_mem_Icc.2 hab₀.le))
    (h1' ▸ mem_image_of_mem _ (right_mem_Icc.2 hab₀.le))
    (by
      rw [h0', h1', ← image_pair, ← heP.image_sdiff_subset
        (insert_subset (left_mem_Icc.2 hab₀.le) (singleton_subset_iff.2 (right_mem_Icc.2 hab₀.le))),
        Icc_sdiff_both]
      exact isPreconnected_Ioo.image _ hePc.continuousOn)
    (X := ∅) isClosed_empty (empty_subset _) (empty_disjoint _) (empty_disjoint _)
    (fun _ h => absurd h (notMem_empty _)) hbnd.isLocalDiffeomorph.isOpenMap.isOpen_range
    (by rintro _ ⟨r, -, rfl⟩; exact ⟨P r, rfl⟩)
  rw [sdiff_empty] at hg
  refine ⟨q, g, hg, hum, fun s hs => ?_, disjoint_left.2 ?_⟩
  · have hr : (s - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [hs.1]) (by linarith),
        by rw [div_lt_one (by linarith)]; linarith [hs.2]⟩
    have heq : u' ((s - a) / (b - a)) = u s := by
      simp only [u']; rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel]
    obtain ⟨z, hz⟩ := hgO (mem_image_of_mem g (mem_image_of_mem u' hr))
    rw [heq] at hz
    rw [← hz]
    exact he.mem_image_strip (r := p) hp.1
      (mul_height_pos_of_mem_quarter (hz ▸ hg.mapsTo (hum hs)) hpq _)
  · rintro _ hx ⟨r, hr, rfl⟩
    have h := sign_eq_one_iff.1 ((he.sign_mul_height r p).2.symm.trans
      (sign_pos (mul_height_pos_of_mem_quarter hx hpq (!N.plane i))))
    have hneg : Real.sin (2 * π * r.1) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [hr.1.2]) (by nlinarith [hr.1.1])
    exact absurd h (mul_neg_of_neg_of_pos hneg hsinp).not_gt

end IsCircleBand

end Canon.Necklace

end
