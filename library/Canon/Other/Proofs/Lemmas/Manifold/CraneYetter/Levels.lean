import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice

/-!
# The height and the drop of a point in barycentric coordinates

For coordinates listed as `a₁ ≥ a₂ ≥ a₃ ≥ a₄ ≥ ⋯` the height is `a₁ + a₂ - 2 a₃` and the drop is
`a₃ - a₄`. Both scale with positive factors and ignore a common shift, so on a segment from the
barycentre of a simplex they grow linearly. The height vanishes on the dual two-skeleton of a
triangulation; the drop is positive where three coordinates lead, beside one triangle.

## Main definitions

* `Canon.CraneYetter.ranked`: the `k + 1`-st largest coordinate;
* `Canon.CraneYetter.height`, `drop`;
* `Canon.CraneYetter.level`, `corner`: the height of the level set and the drop at which its part
  inside a simplex ends beside a triangle.

## Main results

* `Canon.CraneYetter.exists_ranking`: the coordinates can be listed in decreasing order;
* `Canon.CraneYetter.height_smul_add`, `drop_smul_add`;
* `Canon.CraneYetter.le_height_iff`, `height_le_iff`: the height by pairs of coordinates;
* `Canon.CraneYetter.le_drop_iff`: the drop by a leading triple.
-/

open Finset

noncomputable section

namespace Canon.CraneYetter

variable {ι : Type*} [Fintype ι]

/-- The `k + 1`-st largest coordinate, zero where there are not so many. -/
def ranked (k : ℕ) (x : ι → ℝ) : ℝ :=
  if h : k + 1 ≤ Fintype.card ι then
    ((univ : Finset ι).powersetCard (k + 1)).attach.sup'
      (attach_nonempty_iff.2 (powersetCard_nonempty.2 (by simpa using h)))
      fun s => s.1.inf' (card_pos.1 ((mem_powersetCard.1 s.2).2.symm ▸ k.succ_pos)) x
  else 0

/-- The height `a₁ + a₂ - 2 a₃`. -/
def height (x : ι → ℝ) : ℝ := ranked 0 x + ranked 1 x - 2 * ranked 2 x

/-- The drop `a₃ - a₄`. -/
def drop (x : ι → ℝ) : ℝ := ranked 2 x - ranked 3 x

/-- The height of the level set. -/
def level : ℝ := 1 / 2

/-- The drop on the boundary of the solid tori beside the triangles. -/
def corner : ℝ := 1 / 12

theorem level_pos : 0 < level := by norm_num [level]

theorem corner_pos : 0 < corner := by norm_num [corner]

theorem three_mul_corner_add_level_lt_one : 3 * corner + level < 1 := by
  norm_num [level, corner]

variable {k : ℕ} {x : ι → ℝ} {r : ℝ}

/-- The rank is at least `r` where as many coordinates are. -/
theorem le_ranked_iff (hk : k + 1 ≤ Fintype.card ι) :
    r ≤ ranked k x ↔ ∃ s : Finset ι, s.card = k + 1 ∧ ∀ i ∈ s, r ≤ x i := by
  rw [ranked, dif_pos hk, le_sup'_iff]
  exact ⟨fun ⟨s, _, h⟩ => ⟨s.1, (mem_powersetCard.1 s.2).2, (le_inf'_iff _ _).1 h⟩,
    fun ⟨s, hs, h⟩ => ⟨⟨s, mem_powersetCard.2 ⟨subset_univ _, hs⟩⟩, mem_attach _ _,
      (le_inf'_iff _ _).2 h⟩⟩

/-- The rank is at most `r` where as many coordinates never all exceed it. -/
theorem ranked_le_iff (hk : k + 1 ≤ Fintype.card ι) :
    ranked k x ≤ r ↔ ∀ s : Finset ι, s.card = k + 1 → ∃ i ∈ s, x i ≤ r := by
  rw [ranked, dif_pos hk, sup'_le_iff]
  exact ⟨fun h s hs => (inf'_le_iff _).1
      (h ⟨s, mem_powersetCard.2 ⟨subset_univ _, hs⟩⟩ (mem_attach _ _)),
    fun h s _ => (inf'_le_iff _).2 (h s.1 (mem_powersetCard.1 s.2).2)⟩

/-- A rank is continuous. -/
theorem continuous_ranked (k : ℕ) : Continuous (ranked k : (ι → ℝ) → ℝ) := by
  unfold ranked
  split_ifs with h
  · exact Continuous.finset_sup'_apply _ fun s _ =>
      Continuous.finset_inf'_apply _ fun i _ => continuous_apply i
  · exact continuous_const

/-- The height is continuous. -/
theorem continuous_height : Continuous (height : (ι → ℝ) → ℝ) :=
  ((continuous_ranked 0).add (continuous_ranked 1)).sub ((continuous_ranked 2).const_mul 2)

/-- The drop is continuous. -/
theorem continuous_drop : Continuous (drop : (ι → ℝ) → ℝ) :=
  (continuous_ranked 2).sub (continuous_ranked 3)

/-- A rank commutes with increasing affine maps. -/
theorem ranked_smul_add (hk : k + 1 ≤ Fintype.card ι) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    ranked k (fun i => t * x i + b) = t * ranked k x + b := by
  refine le_antisymm ((ranked_le_iff hk).2 fun s hs => ?_) ((le_ranked_iff hk).2 ?_)
  · obtain ⟨i, hi, h⟩ := (ranked_le_iff hk).1 (le_refl (ranked k x)) s hs
    exact ⟨i, hi, by linarith [mul_le_mul_of_nonneg_left h ht]⟩
  · obtain ⟨s, hs, h⟩ := (le_ranked_iff hk).1 (le_refl (ranked k x))
    exact ⟨s, hs, fun i hi => by linarith [mul_le_mul_of_nonneg_left (h i hi) ht]⟩

/-- The height scales and ignores shifts. -/
theorem height_smul_add (hι : 3 ≤ Fintype.card ι) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    height (fun i => t * x i + b) = t * height x := by
  simp only [height, ranked_smul_add (x := x) (k := 0) (by omega) ht,
    ranked_smul_add (x := x) (k := 1) (by omega) ht,
    ranked_smul_add (x := x) (k := 2) (by omega) ht]
  ring

/-- The drop scales and ignores shifts. -/
theorem drop_smul_add (hι : 4 ≤ Fintype.card ι) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) :
    drop (fun i => t * x i + b) = t * drop x := by
  simp only [drop, ranked_smul_add (x := x) (k := 2) (by omega) ht,
    ranked_smul_add (x := x) (k := 3) (by omega) ht]
  ring

/-- Coordinates listed decreasingly, none outside exceeding one inside, give the ranks. -/
theorem ranked_eq_of_ranking {n : ℕ} {p : Fin n → ι} (hp : Function.Injective p)
    (hanti : Antitone (x ∘ p)) (htop : ∀ u, u ∉ Set.range p → ∀ i, x u ≤ x (p i))
    (j : Fin n) : ranked j x = x (p j) := by
  classical
  have hn : (j : ℕ) + 1 ≤ Fintype.card ι := by
    have := Fintype.card_le_of_injective p hp
    rw [Fintype.card_fin] at this
    omega
  refine le_antisymm ((ranked_le_iff hn).2 fun s hs => ?_)
    ((le_ranked_iff hn).2 ⟨(Finset.Iic j).image p,
      by rw [card_image_of_injective _ hp, Fin.card_Iic], fun u hu => ?_⟩)
  · by_contra hc
    push Not at hc
    have hsub : s ⊆ (Finset.Iio j).image p := fun u hu => by
      by_cases hr : u ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hr
        refine mem_image_of_mem _ (mem_Iio.2 (lt_of_not_ge fun h => ?_))
        exact (hc _ hu).not_ge (hanti h)
      · exact absurd (htop u hr j) (hc u hu).not_ge
    have := card_le_card hsub
    rw [card_image_of_injective _ hp, Fin.card_Iio, hs] at this
    omega
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
    exact hanti (mem_Iic.1 ha)

/-- The largest `n` coordinates can be listed decreasingly. -/
theorem exists_ranking (x : ι → ℝ) {n : ℕ} (hn : n ≤ Fintype.card ι) :
    ∃ p : Fin n → ι, Function.Injective p ∧ Antitone (x ∘ p) ∧
      (∀ u, u ∉ Set.range p → ∀ i, x u ≤ x (p i)) ∧ ∀ j : Fin n, ranked j x = x (p j) := by
  let e := (Fintype.equivFin ι).symm
  let σ := Tuple.sort (fun i => -x (e i))
  let p : Fin n → ι := fun i => e (σ (i.castLE hn))
  have hmono : ∀ a b : Fin (Fintype.card ι), a ≤ b → x (e (σ b)) ≤ x (e (σ a)) := fun a b h => by
    have := Tuple.monotone_sort (fun i => -x (e i)) h
    simpa [σ] using this
  have hp : Function.Injective p := fun i j h =>
    Fin.castLE_injective hn (σ.injective (e.injective h))
  have hanti : Antitone (x ∘ p) := fun i j h => hmono _ _ (Fin.castLE_le_castLE_iff hn |>.2 h)
  have htop : ∀ u, u ∉ Set.range p → ∀ i, x u ≤ x (p i) := fun u hu i => by
    obtain ⟨a, rfl⟩ := e.surjective u
    obtain ⟨a, rfl⟩ := σ.surjective a
    refine hmono _ _ (le_of_lt ?_)
    have ha : n ≤ a := by
      by_contra hc
      exact hu ⟨⟨a, not_le.1 hc⟩, rfl⟩
    exact Fin.lt_def.2 (by simpa using i.2.trans_le ha)
  exact ⟨p, hp, hanti, htop, ranked_eq_of_ranking hp hanti htop⟩

/-- The ranks decrease. -/
theorem ranked_succ_le (hk : k + 2 ≤ Fintype.card ι) : ranked (k + 1) x ≤ ranked k x := by
  obtain ⟨p, -, hanti, -, hr⟩ := exists_ranking x hk
  rw [show ranked (k + 1) x = x (p (Fin.last (k + 1))) from hr (Fin.last (k + 1)),
    show ranked k x = x (p ⟨k, by omega⟩) from hr ⟨k, by omega⟩]
  exact hanti (Fin.le_last _)

/-- The drop is not negative. -/
theorem drop_nonneg (hι : 4 ≤ Fintype.card ι) (x : ι → ℝ) : 0 ≤ drop x :=
  sub_nonneg.2 (ranked_succ_le hι)

/-- The height is at least `c` where two coordinates outweigh all others by `c`. -/
theorem le_height_iff (hι : 3 ≤ Fintype.card ι) {c : ℝ} :
    c ≤ height x ↔ ∃ v w, v ≠ w ∧ ∀ u, u ≠ v → u ≠ w → c + 2 * x u ≤ x v + x w := by
  classical
  obtain ⟨p, hp, hanti, htop, hr⟩ := exists_ranking x (n := 3) hι
  have h0 : ranked 0 x = x (p 0) := hr 0
  have h1 : ranked 1 x = x (p 1) := hr 1
  have h2 : ranked 2 x = x (p 2) := hr 2
  have hle : ∀ u, u ≠ p 0 → u ≠ p 1 → x u ≤ x (p 2) := fun u hu₀ hu₁ => by
    by_cases hu : u ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hu
      fin_cases i
      exacts [absurd rfl hu₀, absurd rfl hu₁, le_rfl]
    · exact htop u hu 2
  have h10 : x (p 1) ≤ x (p 0) := hanti (by decide)
  have h21 : x (p 2) ≤ x (p 1) := hanti (by decide)
  have hle' : ∀ u, u ≠ p 0 → x u ≤ x (p 1) := fun u hu => by
    rcases eq_or_ne u (p 1) with rfl | hu₁
    · exact le_rfl
    · exact (hle u hu hu₁).trans h21
  rw [height, h0, h1, h2]
  constructor
  · intro h
    exact ⟨p 0, p 1, hp.ne (by decide), fun u hu₀ hu₁ => by linarith [hle u hu₀ hu₁]⟩
  · rintro ⟨v, w, hvw, h⟩
    have hsum : x v + x w ≤ x (p 0) + x (p 1) := by
      rcases eq_or_ne v (p 0) with rfl | hv
      · linarith [hle' w hvw.symm]
      rcases eq_or_ne w (p 0) with rfl | hw
      · linarith [hle' v hv]
      linarith [hle' v hv, hle' w hw]
    obtain ⟨i, hiv, hiw⟩ : ∃ i, p i ≠ v ∧ p i ≠ w := by
      by_contra! hc
      have : (univ : Finset (Fin 3)).image p ⊆ {v, w} := fun u hu => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hu
        by_cases hi : p i = v
        · exact mem_insert.2 (Or.inl hi)
        · exact mem_insert.2 (Or.inr (mem_singleton.2 (hc i hi)))
      have := card_le_card this
      rw [card_image_of_injective _ hp, card_pair hvw] at this
      simp at this
    have := h (p i) hiv hiw
    have : x (p 2) ≤ x (p i) := hanti (Fin.le_last i)
    linarith

/-- The height is at most `c` where for every two coordinates a third makes up for them. -/
theorem height_le_iff (hι : 3 ≤ Fintype.card ι) {c : ℝ} :
    height x ≤ c ↔ ∀ v w, v ≠ w → ∃ u, u ≠ v ∧ u ≠ w ∧ x v + x w ≤ c + 2 * x u := by
  classical
  have key : ∀ {d}, d ≤ height x ↔ ∃ v w, v ≠ w ∧ ∀ u, u ≠ v → u ≠ w → d + 2 * x u ≤ x v + x w :=
    le_height_iff hι
  constructor
  · intro h v w hvw
    by_contra! hc
    obtain ⟨u₀, hu₀⟩ : ((univ \ {v, w} : Finset ι)).Nonempty := card_pos.1 (by
      rw [card_univ_sdiff, card_pair hvw]; omega)
    obtain ⟨d, hd, hall⟩ : ∃ d, c < d ∧ ∀ u, u ≠ v → u ≠ w → d + 2 * x u ≤ x v + x w := by
      obtain ⟨u, hu, hmax⟩ := exists_max_image _ x ⟨u₀, hu₀⟩
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hu hmax
      exact ⟨x v + x w - 2 * x u, by linarith [hc u hu.1 hu.2],
        fun y hy₁ hy₂ => by linarith [hmax y ⟨hy₁, hy₂⟩]⟩
    exact (hd.trans_le (key.2 ⟨v, w, hvw, hall⟩)).not_ge h
  · intro h
    obtain ⟨v, w, hvw, hall⟩ := key.1 (le_refl (height x))
    obtain ⟨u, hu₁, hu₂, hu⟩ := h v w hvw
    linarith [hall u hu₁ hu₂]

/-- The height of coordinates with a leading triple. -/
theorem height_eq_of_top {s : Finset ι} (hs : s.card = 3)
    (hle : ∀ u, u ∉ s → ∀ i ∈ s, x u ≤ x i) :
    height x = ∑ i ∈ s, x i - 3 * ranked 2 x := by
  classical
  let e := s.equivFinOfCardEq hs
  let σ := Tuple.sort (fun i => -x (e.symm i).1)
  let p : Fin 3 → ι := fun i => (e.symm (σ i)).1
  have hp : Function.Injective p := fun i j h => σ.injective (e.symm.injective (Subtype.ext h))
  have hanti : Antitone (x ∘ p) := fun i j h => by
    simpa [p, σ] using Tuple.monotone_sort (fun i => -x (e.symm i).1) h
  have hrange : ∀ u, u ∈ s ↔ u ∈ Set.range p := fun u =>
    ⟨fun hu => ⟨σ.symm (e ⟨u, hu⟩), by simp [p]⟩, fun ⟨i, hi⟩ => hi ▸ (e.symm (σ i)).2⟩
  have hr := ranked_eq_of_ranking hp hanti fun u hu i =>
    hle u (fun h => hu ((hrange u).1 h)) _ ((hrange _).2 ⟨i, rfl⟩)
  have hsum : ∑ i ∈ s, x i = x (p 0) + x (p 1) + x (p 2) := by
    have hsp : s = univ.image p := Finset.ext fun u => (hrange u).trans (by simp)
    rw [hsp, sum_image fun _ _ _ _ h => hp h, Fin.sum_univ_three]
  rw [height, hsum, show ranked 0 x = x (p 0) from hr 0, show ranked 1 x = x (p 1) from hr 1,
    show ranked 2 x = x (p 2) from hr 2]
  ring

/-- The drop is at least `δ` where three coordinates lead all others by `δ`. -/
theorem le_drop_iff (hι : 4 ≤ Fintype.card ι) {δ : ℝ} :
    δ ≤ drop x ↔ ∃ s : Finset ι, s.card = 3 ∧ ∀ u, u ∉ s → ∀ i ∈ s, x u + δ ≤ x i := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp, hanti, htop, hr⟩ := exists_ranking x hι
    refine ⟨(univ.erase 3).image p, by rw [card_image_of_injective _ hp]; rfl, fun u hu i hi => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
    have h3 : x u ≤ x (p 3) := by
      by_cases hur : u ∈ Set.range p
      · obtain ⟨b, rfl⟩ := hur
        obtain rfl : b = 3 := by_contra fun hb =>
          hu (mem_image_of_mem _ (mem_erase.2 ⟨hb, mem_univ b⟩))
        exact le_rfl
      · exact htop u hur 3
    have h2 : x (p 2) ≤ x (p a) := hanti (by clear hi; revert ha; revert a; decide)
    rw [drop, show ranked 2 x = x (p 2) from hr 2, show ranked 3 x = x (p 3) from hr 3] at h
    linarith
  · rintro ⟨s, hs, h⟩
    obtain ⟨i, hi, hmin⟩ := exists_min_image s x (card_pos.1 (hs ▸ by norm_num))
    have h2 : x i ≤ ranked 2 x := (le_ranked_iff (by omega)).2 ⟨s, hs, hmin⟩
    have h3 : ranked 3 x ≤ x i - δ := (ranked_le_iff hι).2 fun t ht => by
      obtain ⟨u, hu, hus⟩ := not_subset.1 fun hsub : t ⊆ s => by
        have := card_le_card hsub
        omega
      exact ⟨u, hu, by linarith [h u hus i hi]⟩
    unfold drop
    linarith

end Canon.CraneYetter
