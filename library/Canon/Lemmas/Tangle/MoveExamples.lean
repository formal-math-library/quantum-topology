/-
Explicit pairs of tangles that differ by a Reidemeister move, for the tests of
`Canon.Tangle.DiagramMoves`.  The tangles are tangles of graphs whose strands are displaced
sideways by a smooth plateau function, so that all crossings of their diagrams sit at explicit
points.  The file also contains the facts on arcs in a topological space used to compare two
parametrisations of one strand.
-/
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.CollaredCurves

open Set
open scoped ContDiff

namespace TangleB

/-! ### A smooth plateau -/

namespace Curve

/-- A smooth plateau: `0` for `t ≤ 1/12` and for `t ≥ 11/12`, `1` for `1/6 ≤ t ≤ 5/6`, with values
in `[0, 1]`. -/
noncomputable def plateau (t : ℝ) : ℝ :=
  smoothStep (4 * t) + smoothStep (4 - 4 * t) - 1

/-- The plateau is smooth. -/
theorem plateau_contDiff : ContDiff ℝ ∞ plateau := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (4 * t) :=
    smoothStep_contDiff.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (4 - 4 * t) :=
    smoothStep_contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  exact (h1.add h2).sub contDiff_const

/-- The plateau vanishes near `0`. -/
theorem plateau_of_le {t : ℝ} (h : t ≤ 1 / 12) : plateau t = 0 := by
  unfold plateau
  rw [smoothStep_of_le (by linarith), smoothStep_of_ge (by linarith)]
  norm_num

/-- The plateau vanishes near `1`. -/
theorem plateau_of_ge {t : ℝ} (h : 11 / 12 ≤ t) : plateau t = 0 := by
  unfold plateau
  rw [smoothStep_of_ge (by linarith), smoothStep_of_le (by linarith)]
  norm_num

/-- The plateau equals `1` between `1/6` and `5/6`. -/
theorem plateau_of_mem {t : ℝ} (h1 : 1 / 6 ≤ t) (h2 : t ≤ 5 / 6) : plateau t = 1 := by
  unfold plateau
  rw [smoothStep_of_ge (by linarith), smoothStep_of_ge (by linarith)]
  norm_num

/-- The plateau is nonnegative. -/
theorem plateau_nonneg (t : ℝ) : 0 ≤ plateau t := by
  unfold plateau
  rcases le_total (1 / 6) t with h | h
  · rw [smoothStep_of_ge (by linarith : 2 / 3 ≤ 4 * t)]
    linarith [smoothStep_nonneg (4 - 4 * t)]
  · rw [smoothStep_of_ge (by linarith : 2 / 3 ≤ 4 - 4 * t)]
    linarith [smoothStep_nonneg (4 * t)]

/-- The plateau is at most `1`. -/
theorem plateau_le_one (t : ℝ) : plateau t ≤ 1 := by
  unfold plateau
  linarith [smoothStep_le_one (4 * t), smoothStep_le_one (4 - 4 * t)]

/-- The plateau is flat strictly between `1/6` and `5/6`. -/
theorem deriv_plateau_of_mem {t : ℝ} (h1 : 1 / 6 < t) (h2 : t < 5 / 6) : deriv plateau t = 0 := by
  have h : plateau =ᶠ[nhds t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    exact plateau_of_mem hs.1.le hs.2.le
  rw [h.deriv_eq]
  exact deriv_const t 1

end Curve

/-! ### Arcs in a topological space -/

section Arcs

variable {X : Type*} [TopologicalSpace X]

/-- A preconnected set that is covered by two disjoint closed sets and meets the first of them
lies in it. -/
theorem subset_of_isPreconnected_of_isClosed {S U V : Set X} (hS : IsPreconnected S)
    (hU : IsClosed U) (hV : IsClosed V) (hUV : Disjoint U V) (hsub : S ⊆ U ∪ V)
    (hne : (S ∩ U).Nonempty) : S ⊆ U := by
  by_contra hnot
  obtain ⟨x, hxS, hxU⟩ := not_subset.1 hnot
  have hxV : x ∈ V := (hsub hxS).resolve_left hxU
  obtain ⟨y, -, hyU, hyV⟩ := isPreconnected_closed_iff.1 hS U V hU hV hsub hne ⟨x, hxS, hxV⟩
  exact disjoint_left.1 hUV hyU hyV

/-- Two parametrisations of one arc that start at the same end meet the points of the arc in the
same order. -/
theorem lt_of_lt_of_image_eq [T2Space X] {α α' : ℝ → X} (hα : ContinuousOn α (Icc 0 1))
    (hα' : ContinuousOn α' (Icc 0 1)) (hinj : InjOn α (Icc 0 1)) (hinj' : InjOn α' (Icc 0 1))
    (h0 : α 0 = α' 0) (himg : α '' Icc 0 1 = α' '' Icc 0 1) {s u s' u' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (es : α s = α' s') (eu : α u = α' u') (h : u < s) : u' < s' := by
  have hsub : Ico 0 s ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.le.trans hs.2⟩
  have hS : IsPreconnected (α '' Ico 0 s) := isPreconnected_Ico.image α (hα.mono hsub)
  have hU : IsClosed (α' '' Icc 0 s') :=
    (isCompact_Icc.image_of_continuousOn
      (hα'.mono fun t ht => ⟨ht.1, ht.2.trans hs'.2⟩)).isClosed
  have hV : IsClosed (α' '' Icc s' 1) :=
    (isCompact_Icc.image_of_continuousOn
      (hα'.mono fun t ht => ⟨hs'.1.trans ht.1, ht.2⟩)).isClosed
  have hcov : α '' Ico 0 s ⊆ α' '' Icc 0 s' ∪ α' '' Icc s' 1 := by
    rintro x ⟨t, ht, rfl⟩
    have hx : α t ∈ α' '' Icc 0 1 := himg ▸ mem_image_of_mem α (hsub ht)
    obtain ⟨r, hr, e⟩ := hx
    rcases le_total r s' with h1 | h1
    · exact Or.inl ⟨r, ⟨hr.1, h1⟩, e⟩
    · exact Or.inr ⟨r, ⟨h1, hr.2⟩, e⟩
  have hne : (α '' Ico 0 s ∩ α' '' Icc 0 s').Nonempty :=
    ⟨α 0, ⟨0, ⟨le_rfl, hu.1.trans_lt h⟩, rfl⟩, ⟨0, ⟨le_rfl, hs'.1⟩, h0.symm⟩⟩
  have hV' : ¬ (α '' Ico 0 s ∩ α' '' Icc s' 1).Nonempty := by
    intro hne'
    obtain ⟨y, ⟨t, ht, rfl⟩, ⟨r, hr, e⟩, ⟨r', hr', e'⟩⟩ :=
      isPreconnected_closed_iff.1 hS _ _ hU hV hcov hne hne'
    have hrr : r = r' :=
      hinj' ⟨hr.1, hr.2.trans hs'.2⟩ ⟨hs'.1.trans hr'.1, hr'.2⟩ (e.trans e'.symm)
    have hrs : r = s' := le_antisymm hr.2 (hrr ▸ hr'.1)
    have hts : t = s := hinj (hsub ht) hs (by rw [← e, hrs, es])
    exact absurd hts ht.2.ne
  have huU : α u ∈ α' '' Icc 0 s' := by
    have hmem : α u ∈ α '' Ico 0 s := ⟨u, ⟨hu.1, h⟩, rfl⟩
    rcases hcov hmem with h1 | h1
    · exact h1
    · exact absurd ⟨α u, hmem, h1⟩ hV'
  obtain ⟨r, hr, e⟩ := huU
  have hru : r = u' := hinj' ⟨hr.1, hr.2.trans hs'.2⟩ hu' (by rw [e, eu])
  rcases eq_or_lt_of_le (hru ▸ hr.2) with h1 | h1
  · exact absurd (hinj hu hs (by rw [eu, h1, es])) h.ne
  · exact h1

end Arcs

/-! ### Strands of a tangle of graphs in a horizontal band -/

/-- The part of the graph `t ↦ (x t, y t, t)` between the heights `z₀` and `z₁`, as a curve
on `[0, 1]`. -/
def graphStrand (x y : ℝ → ℝ) (z₀ z₁ : ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (x (z₀ + (z₁ - z₀) * u), y (z₀ + (z₁ - z₀) * u), z₀ + (z₁ - z₀) * u)

section GraphStrand

variable {x y : ℝ → ℝ} {z₀ z₁ : ℝ}

/-- The image of the part of a graph between two heights. -/
theorem graphStrand_image (x y : ℝ → ℝ) (hz : z₀ < z₁) :
    graphStrand x y z₀ z₁ '' Icc 0 1 = (fun t => (x t, y t, t)) '' Icc z₀ z₁ := by
  have hpos : 0 < z₁ - z₀ := sub_pos.2 hz
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨z₀ + (z₁ - z₀) * u, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [hu.1]
    · nlinarith [hu.2]
  · rintro ⟨t, ht, rfl⟩
    have e : z₀ + (z₁ - z₀) * ((t - z₀) / (z₁ - z₀)) = t := by
      rw [mul_div_cancel₀ _ hpos.ne']
      ring
    refine ⟨(t - z₀) / (z₁ - z₀), ⟨div_nonneg (sub_nonneg.2 ht.1) hpos.le, ?_⟩, ?_⟩
    · rw [div_le_one hpos]
      linarith [ht.2]
    · simp only [graphStrand, e]

/-- The height of a point of the part of a graph between two heights determines its parameter. -/
theorem graphStrand_height_injective (hz : z₀ < z₁) {u v : ℝ}
    (h : (graphStrand x y z₀ z₁ u).2.2 = (graphStrand x y z₀ z₁ v).2.2) : u = v := by
  have hpos : 0 < z₁ - z₀ := sub_pos.2 hz
  have h' : z₀ + (z₁ - z₀) * u = z₀ + (z₁ - z₀) * v := h
  have h2 : (z₁ - z₀) * u = (z₁ - z₀) * v := by linarith
  exact mul_left_cancel₀ hpos.ne' h2

/-- The part of a graph between two heights is a continuous curve. -/
theorem graphStrand_continuous (hx : Continuous x) (hy : Continuous y) (z₀ z₁ : ℝ) :
    Continuous (graphStrand x y z₀ z₁) := by
  unfold graphStrand
  fun_prop

/-- The part of a graph between the heights of the lower and the upper side of a rectangle is a
strand across the rectangle, when the graph stays strictly between its left and right sides. -/
theorem graphStrand_isStrandIn (hx : Continuous x) (hy : Continuous y) {a b : ℝ × ℝ}
    (hz : a.2 < b.2) (hbox : ∀ t ∈ Icc a.2 b.2, a.1 < x t ∧ x t < b.1) :
    ContinuousOn (graphStrand x y a.2 b.2) (Icc 0 1) ∧ InjOn (graphStrand x y a.2 b.2) (Icc 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, proj (graphStrand x y a.2 b.2 t) ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) ∧
    proj (graphStrand x y a.2 b.2 0) ∈ Icc a.1 b.1 ×ˢ Icc a.2 b.2 \ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 ∧
    proj (graphStrand x y a.2 b.2 1) ∈ Icc a.1 b.1 ×ˢ Icc a.2 b.2 \ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 := by
  have hpos : 0 < b.2 - a.2 := sub_pos.2 hz
  have e0 : a.2 + (b.2 - a.2) * 0 = a.2 := by ring
  have e1 : a.2 + (b.2 - a.2) * 1 = b.2 := by ring
  refine ⟨(graphStrand_continuous hx hy _ _).continuousOn,
    fun u _ v _ h => graphStrand_height_injective hz (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h),
    ?_, ?_, ?_⟩
  · intro t ht
    have h1 : a.2 < a.2 + (b.2 - a.2) * t := by nlinarith [ht.1]
    have h2 : a.2 + (b.2 - a.2) * t < b.2 := by nlinarith [ht.2]
    obtain ⟨h3, h4⟩ := hbox _ ⟨h1.le, h2.le⟩
    exact ⟨⟨h3, h4⟩, ⟨h1, h2⟩⟩
  · obtain ⟨h3, h4⟩ := hbox a.2 ⟨le_rfl, hz.le⟩
    simp only [graphStrand, proj, e0]
    exact ⟨⟨⟨h3.le, h4.le⟩, ⟨le_rfl, hz.le⟩⟩, fun h => lt_irrefl _ h.2.1⟩
  · obtain ⟨h3, h4⟩ := hbox b.2 ⟨hz.le, le_rfl⟩
    simp only [graphStrand, proj, e1]
    exact ⟨⟨⟨h3.le, h4.le⟩, ⟨hz.le, le_rfl⟩⟩, fun h => lt_irrefl _ h.2.2⟩

/-- The projection of the part of a graph between two heights is injective. -/
theorem graphStrand_proj_injOn (x y : ℝ → ℝ) (hz : z₀ < z₁) (s : Set ℝ) :
    InjOn (proj ∘ graphStrand x y z₀ z₁) s := fun u _ v _ h =>
  graphStrand_height_injective (x := x) (y := y) hz
    (congrArg Prod.snd h : (proj (graphStrand x y z₀ z₁ u)).2 = (proj (graphStrand x y z₀ z₁ v)).2)

/-- Two graphs that pass over a common point of the plane at exactly one height of a band, the
first in front of the second, cross exactly once there, the first passing over the second. -/
theorem graphStrand_crossOnce {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₀ : ℝ} (hz : z₀ < z₁)
    (ht₀ : t₀ ∈ Icc z₀ z₁) (hx : x₁ t₀ = x₂ t₀) (hy : y₁ t₀ < y₂ t₀)
    (huniq : ∀ t ∈ Icc z₀ z₁, x₁ t = x₂ t → t = t₀) :
    ∃ s ∈ Icc (0 : ℝ) 1, z₀ + (z₁ - z₀) * s = t₀ ∧
      graphStrand x₁ y₁ z₀ z₁ s ∈ graphStrand x₁ y₁ z₀ z₁ '' Icc 0 1 ∧
      (x₂ t₀, y₂ t₀, t₀) ∈ graphStrand x₂ y₂ z₀ z₁ '' Icc 0 1 ∧
      InFront (graphStrand x₁ y₁ z₀ z₁ s) (x₂ t₀, y₂ t₀, t₀) ∧
      ∀ p' ∈ graphStrand x₁ y₁ z₀ z₁ '' Icc 0 1, ∀ q' ∈ graphStrand x₂ y₂ z₀ z₁ '' Icc 0 1,
        proj p' = proj q' → p' = graphStrand x₁ y₁ z₀ z₁ s ∧ q' = (x₂ t₀, y₂ t₀, t₀) := by
  have hpos : 0 < z₁ - z₀ := sub_pos.2 hz
  have e : z₀ + (z₁ - z₀) * ((t₀ - z₀) / (z₁ - z₀)) = t₀ := by
    rw [mul_div_cancel₀ _ hpos.ne']
    ring
  have hs : (t₀ - z₀) / (z₁ - z₀) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.2 ht₀.1) hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith [ht₀.2]
  have hp : graphStrand x₁ y₁ z₀ z₁ ((t₀ - z₀) / (z₁ - z₀)) = (x₁ t₀, y₁ t₀, t₀) := by
    simp only [graphStrand, e]
  refine ⟨_, hs, e, mem_image_of_mem _ hs, ?_, ?_, ?_⟩
  · rw [graphStrand_image x₂ y₂ hz]
    exact ⟨t₀, ht₀, rfl⟩
  · rw [hp]
    exact ⟨Prod.ext hx rfl, hy⟩
  · intro p' hp' q' hq' hpq
    rw [graphStrand_image x₁ y₁ hz] at hp'
    rw [graphStrand_image x₂ y₂ hz] at hq'
    obtain ⟨t, ht, rfl⟩ := hp'
    obtain ⟨t', ht', rfl⟩ := hq'
    have e1 : t = t' := congrArg Prod.snd hpq
    subst e1
    have e2 : x₁ t = x₂ t := congrArg Prod.fst hpq
    have e3 := huniq t ht e2
    subst e3
    exact ⟨hp.symm, rfl⟩

/-- Two graphs that pass over a common point of the plane at exactly one height of a band: the
points of the two graphs at that height are the only points of their parts in the band that lie
over a common point of the plane. -/
theorem graphStrand_meetOnce {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₀ : ℝ} (hz : z₀ < z₁)
    (ht₀ : t₀ ∈ Icc z₀ z₁) (hx : x₁ t₀ = x₂ t₀) (huniq : ∀ t ∈ Icc z₀ z₁, x₁ t = x₂ t → t = t₀) :
    ∃ s ∈ Icc (0 : ℝ) 1, z₀ + (z₁ - z₀) * s = t₀ ∧
      proj (graphStrand x₁ y₁ z₀ z₁ s) = proj (graphStrand x₂ y₂ z₀ z₁ s) ∧
      ∀ p' ∈ graphStrand x₁ y₁ z₀ z₁ '' Icc 0 1, ∀ q' ∈ graphStrand x₂ y₂ z₀ z₁ '' Icc 0 1,
        proj p' = proj q' → p' = graphStrand x₁ y₁ z₀ z₁ s ∧ q' = graphStrand x₂ y₂ z₀ z₁ s := by
  have hpos : 0 < z₁ - z₀ := sub_pos.2 hz
  have e : z₀ + (z₁ - z₀) * ((t₀ - z₀) / (z₁ - z₀)) = t₀ := by
    rw [mul_div_cancel₀ _ hpos.ne']
    ring
  have hs : (t₀ - z₀) / (z₁ - z₀) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.2 ht₀.1) hpos.le, ?_⟩
    rw [div_le_one hpos]
    linarith [ht₀.2]
  have hp : ∀ x y : ℝ → ℝ, graphStrand x y z₀ z₁ ((t₀ - z₀) / (z₁ - z₀)) = (x t₀, y t₀, t₀) :=
    fun x y => by simp only [graphStrand, e]
  refine ⟨_, hs, e, ?_, ?_⟩
  · rw [hp, hp]
    exact Prod.ext hx rfl
  · intro p' hp' q' hq' hpq
    rw [graphStrand_image x₁ y₁ hz] at hp'
    rw [graphStrand_image x₂ y₂ hz] at hq'
    obtain ⟨t, ht, rfl⟩ := hp'
    obtain ⟨t', ht', rfl⟩ := hq'
    have e1 : t = t' := congrArg Prod.snd hpq
    subst e1
    have e2 : x₁ t = x₂ t := congrArg Prod.fst hpq
    have e3 := huniq t ht e2
    subst e3
    exact ⟨(hp x₁ y₁).symm, (hp x₂ y₂).symm⟩

end GraphStrand

section Band

variable {n : ℕ} {T T' : TangleB n 0} {x y x' y' : Fin n → ℝ → ℝ}

/-- The points of a tangle of graphs over a rectangle that reaches from the left of all strands
to their right: the parts of the strands between the heights of its lower and upper sides. -/
theorem IsGraphOf.mem_carrier_band (h : T.IsGraphOf x y) {a b : ℝ × ℝ} (hz : a.2 < b.2)
    (h0 : 0 ≤ a.2) (h1 : b.2 ≤ 1) (hbox : ∀ i, ∀ t ∈ Icc a.2 b.2, a.1 < x i t ∧ x i t < b.1)
    {p : ℝ × ℝ × ℝ} :
    p ∈ T.carrier ∩ proj ⁻¹' (Icc a.1 b.1 ×ˢ Icc a.2 b.2) ↔
      ∃ i, p ∈ graphStrand (x i) (y i) a.2 b.2 '' Icc 0 1 := by
  constructor
  · rintro ⟨hp, hproj⟩
    obtain ⟨i, t, -, rfl⟩ := h.mem_carrier.1 hp
    refine ⟨i, ?_⟩
    rw [graphStrand_image _ _ hz]
    exact ⟨t, hproj.2, rfl⟩
  · rintro ⟨i, hp⟩
    rw [graphStrand_image _ _ hz] at hp
    obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨h3, h4⟩ := hbox i t ht
    exact ⟨h.mem_carrier.2 ⟨i, t, ⟨h0.trans ht.1, ht.2.trans h1⟩, rfl⟩, ⟨⟨h3.le, h4.le⟩, ht⟩⟩

/-- Two tangles of graphs whose strands agree outside an open band: every point of the first
that does not lie over the open rectangle is a point of the second. -/
theorem IsGraphOf.carrier_diff_band_subset (h : T.IsGraphOf x y) (h' : T'.IsGraphOf x' y')
    {a b : ℝ × ℝ} (hbox : ∀ i, ∀ t ∈ Ioo a.2 b.2, a.1 < x i t ∧ x i t < b.1)
    (hagree : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo a.2 b.2 → x i t = x' i t ∧ y i t = y' i t) :
    T.carrier \ proj ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) ⊆
      T'.carrier \ proj ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) := by
  rintro p ⟨hp, hout⟩
  obtain ⟨i, t, ht, rfl⟩ := h.mem_carrier.1 hp
  refine ⟨?_, hout⟩
  have htn : t ∉ Ioo a.2 b.2 := by
    intro hin
    obtain ⟨h3, h4⟩ := hbox i t hin
    exact hout ⟨⟨h3, h4⟩, hin⟩
  obtain ⟨e1, e2⟩ := hagree i t ht htn
  rw [e1, e2]
  exact h'.point_mem_carrier i ht

end Band

/-- Two different strands of a tangle of graphs are disjoint in a band. -/
theorem IsGraphOf.disjoint_graphStrand {n : ℕ} {T : TangleB n 0} {x y : Fin n → ℝ → ℝ}
    (h : T.IsGraphOf x y) {i j : Fin n} (hij : i ≠ j) {z₀ z₁ : ℝ} (hz : z₀ < z₁) (h0 : 0 ≤ z₀)
    (h1 : z₁ ≤ 1) :
    Disjoint (graphStrand (x i) (y i) z₀ z₁ '' Icc 0 1)
      (graphStrand (x j) (y j) z₀ z₁ '' Icc 0 1) := by
  rw [graphStrand_image _ _ hz, graphStrand_image _ _ hz]
  refine disjoint_left.2 ?_
  rintro p ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  have e' : T.arc j t' = T.arc i t := by rw [h j t', h i t]; exact e
  exact hij (T.arc_injective j i t' ⟨h0.trans ht'.1, ht'.2.trans h1⟩ t
    ⟨h0.trans ht.1, ht.2.trans h1⟩ e').1.symm

/-- A preconnected subset of a tangle without closed components that meets an arc lies in that
arc. -/
theorem subset_arc_of_isPreconnected {n : ℕ} {T : TangleB n 0} {S : Set (ℝ × ℝ × ℝ)}
    (hS : IsPreconnected S) (hsub : S ⊆ T.carrier) {i : Fin n}
    (hne : (S ∩ T.arc i '' Icc 0 1).Nonempty) : S ⊆ T.arc i '' Icc 0 1 := by
  have hcl : ∀ j, IsClosed (T.arc j '' Icc (0 : ℝ) 1) := fun j =>
    (isCompact_Icc.image_of_continuousOn (T.arc_contDiff j).continuous.continuousOn).isClosed
  refine subset_of_isPreconnected_of_isClosed hS (V := ⋃ j ∈ {j | j ≠ i}, T.arc j '' Icc 0 1)
    (hcl i) ((toFinite _).isClosed_biUnion fun j _ => hcl j) ?_ ?_ hne
  · refine disjoint_left.2 ?_
    rintro p ⟨t, ht, rfl⟩ hp
    obtain ⟨j, hj, t', ht', e⟩ := mem_iUnion₂.1 hp
    exact hj (T.arc_injective j i t' ht' t ht e).1
  · intro p hp
    rcases hsub hp with h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
    · obtain ⟨k, -⟩ := mem_iUnion.1 h
      exact k.elim0

/-! ### Three strands forming a triangle -/

/-- The first coordinates of three strands every two of which cross once: two diagonals, and a
vertical line to the left of their crossing which, when `pushed` is true, is displaced to the
right of the crossing between the heights `1/6` and `5/6`. -/
noncomputable def triangleX (pushed : Bool) : Fin 3 → ℝ → ℝ :=
  ![fun t => 1 + 2 * t, fun t => 3 - 2 * t,
    fun t => 3 / 2 + (if pushed then Curve.plateau t else 0)]

/-- The second coordinates of the three strands.  When `cyclic` is false the first strand is in
front and the third behind at all heights.  When `cyclic` is true the first strand is in front of
the second at the height `1/2`, the second in front of the third at the height `3/4` and the
third in front of the first at the height `1/4`: for the third strand not pushed these are the
heights of the three crossings, so no strand passes over both others. -/
noncomputable def triangleY (cyclic : Bool) : Fin 3 → ℝ → ℝ :=
  ![fun t => if cyclic then t * (1 - t) * (1 - 2 * t) else -(t * (1 - t)),
    fun t => if cyclic then t * (1 - t) * (5 - 8 * t) / 2 else 0,
    fun t => if cyclic then 0 else t * (1 - t)]

/-- The first diagonal. -/
@[simp] theorem triangleX_zero (p : Bool) (t : ℝ) : triangleX p 0 t = 1 + 2 * t := rfl

/-- The second diagonal. -/
@[simp] theorem triangleX_one (p : Bool) (t : ℝ) : triangleX p 1 t = 3 - 2 * t := rfl

/-- The third strand. -/
@[simp] theorem triangleX_two (p : Bool) (t : ℝ) :
    triangleX p 2 t = 3 / 2 + (if p then Curve.plateau t else 0) := rfl

/-- The depth of the first strand. -/
@[simp] theorem triangleY_zero (c : Bool) (t : ℝ) :
    triangleY c 0 t = if c then t * (1 - t) * (1 - 2 * t) else -(t * (1 - t)) := rfl

/-- The depth of the second strand. -/
@[simp] theorem triangleY_one (c : Bool) (t : ℝ) :
    triangleY c 1 t = if c then t * (1 - t) * (5 - 8 * t) / 2 else 0 := rfl

/-- The depth of the third strand. -/
@[simp] theorem triangleY_two (c : Bool) (t : ℝ) :
    triangleY c 2 t = if c then 0 else t * (1 - t) := rfl

/-- The third strand stays between its two positions. -/
theorem triangleX_two_mem (p : Bool) (t : ℝ) :
    3 / 2 ≤ triangleX p 2 t ∧ triangleX p 2 t ≤ 5 / 2 := by
  rw [triangleX_two]
  cases p
  · norm_num
  · have h1 := Curve.plateau_nonneg t
    have h2 := Curve.plateau_le_one t
    simp only [if_true]
    constructor <;> linarith

/-- The first coordinates of the three strands are smooth. -/
theorem triangleX_contDiff (p : Bool) (i : Fin 3) : ContDiff ℝ ∞ (triangleX p i) := by
  fin_cases i
  · show ContDiff ℝ ∞ fun t : ℝ => 1 + 2 * t
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => 3 - 2 * t
    fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => 3 / 2 + (if p then Curve.plateau t else 0)
    cases p
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      exact contDiff_const.add Curve.plateau_contDiff

/-- The second coordinates of the three strands are smooth. -/
theorem triangleY_contDiff (c : Bool) (i : Fin 3) : ContDiff ℝ ∞ (triangleY c i) := by
  fin_cases i
  · show ContDiff ℝ ∞ fun t : ℝ => if c then t * (1 - t) * (1 - 2 * t) else -(t * (1 - t))
    cases c
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => if c then t * (1 - t) * (5 - 8 * t) / 2 else 0
    cases c
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      fun_prop
  · show ContDiff ℝ ∞ fun t : ℝ => if c then 0 else t * (1 - t)
    cases c
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      fun_prop

/-- The two diagonals cross at height `1/2`. -/
theorem triangleX_zero_eq_one_iff (p : Bool) {t : ℝ} :
    triangleX p 0 t = triangleX p 1 t ↔ t = 1 / 2 := by
  simp only [triangleX_zero, triangleX_one]
  constructor <;> intro h <;> linarith

/-- The plateau meets the line `2 t - 1/2` only at `t = 3/4`. -/
theorem Curve.plateau_eq_rising_iff {t : ℝ} : Curve.plateau t = 2 * t - 1 / 2 ↔ t = 3 / 4 := by
  constructor
  · intro h
    rcases lt_or_ge t (1 / 4) with h1 | h1
    · linarith [Curve.plateau_nonneg t]
    rcases le_or_gt t (5 / 6) with h2 | h2
    · rw [Curve.plateau_of_mem (by linarith) h2] at h
      linarith
    · linarith [Curve.plateau_le_one t]
  · rintro rfl
    rw [Curve.plateau_of_mem (by norm_num) (by norm_num)]
    norm_num

/-- The plateau meets the line `3/2 - 2 t` only at `t = 1/4`. -/
theorem Curve.plateau_eq_falling_iff {t : ℝ} : Curve.plateau t = 3 / 2 - 2 * t ↔ t = 1 / 4 := by
  constructor
  · intro h
    rcases lt_or_ge (3 / 4) t with h1 | h1
    · linarith [Curve.plateau_nonneg t]
    rcases le_or_gt (1 / 6) t with h2 | h2
    · rw [Curve.plateau_of_mem h2 (by linarith)] at h
      linarith
    · linarith [Curve.plateau_le_one t]
  · rintro rfl
    rw [Curve.plateau_of_mem (by norm_num) (by norm_num)]
    norm_num

/-- The first diagonal crosses the third strand at height `1/4`, or at height `3/4` when the third
strand is pushed. -/
theorem triangleX_zero_eq_two_iff (p : Bool) {t : ℝ} :
    triangleX p 0 t = triangleX p 2 t ↔ t = if p then 3 / 4 else 1 / 4 := by
  simp only [triangleX_zero, triangleX_two]
  cases p
  · simp only [Bool.false_eq_true, if_false]
    constructor <;> intro h <;> linarith
  · simp only [if_true]
    rw [← Curve.plateau_eq_rising_iff]
    constructor <;> intro h <;> linarith

/-- The second diagonal crosses the third strand at height `3/4`, or at height `1/4` when the
third strand is pushed. -/
theorem triangleX_one_eq_two_iff (p : Bool) {t : ℝ} :
    triangleX p 1 t = triangleX p 2 t ↔ t = if p then 1 / 4 else 3 / 4 := by
  simp only [triangleX_one, triangleX_two]
  cases p
  · simp only [Bool.false_eq_true, if_false]
    constructor <;> intro h <;> linarith
  · simp only [if_true]
    rw [← Curve.plateau_eq_falling_iff]
    constructor <;> intro h <;> linarith

/-- The three strands stay strictly between `x = 1/2` and `x = 7/2`. -/
theorem triangleX_mem (p : Bool) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 < triangleX p i t ∧ triangleX p i t < 7 / 2 := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases i
  · show 1 / 2 < triangleX p 0 t ∧ triangleX p 0 t < 7 / 2
    rw [triangleX_zero]
    constructor <;> linarith
  · show 1 / 2 < triangleX p 1 t ∧ triangleX p 1 t < 7 / 2
    rw [triangleX_one]
    constructor <;> linarith
  · show 1 / 2 < triangleX p 2 t ∧ triangleX p 2 t < 7 / 2
    have h := triangleX_two_mem p t
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Two of the three strands that pass over a common point of the plane do so at different
depths. -/
theorem triangle_sep (p c : Bool) (i j : Fin 3) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1)
    (hx : triangleX p i t = triangleX p j t) (hy : triangleY c i t = triangleY c j t) : i = j := by
  have key : ∀ i j : Fin 3, i < j → triangleX p i t = triangleX p j t →
      triangleY c i t = triangleY c j t → False := by
    intro i j hij hx hy
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    · have e := (triangleX_zero_eq_one_iff p).1 hx
      have hy' : triangleY c 0 t = triangleY c 1 t := hy
      rw [triangleY_zero, triangleY_one, e] at hy'
      cases c <;> norm_num at hy'
    · have e := (triangleX_zero_eq_two_iff p).1 hx
      have hy' : triangleY c 0 t = triangleY c 2 t := hy
      rw [triangleY_zero, triangleY_two, e] at hy'
      cases p <;> cases c <;> norm_num at hy'
    · have e := (triangleX_one_eq_two_iff p).1 hx
      have hy' : triangleY c 1 t = triangleY c 2 t := hy
      rw [triangleY_one, triangleY_two, e] at hy'
      cases p <;> cases c <;> norm_num at hy'
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hx hy).elim
  · exact h
  · exact (key j i h hx.symm hy.symm).elim

/-- The three strands stay inside the box of width `4`. -/
theorem triangle_box (p c : Bool) (i : Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < triangleX p i t ∧ triangleX p i t < 4 ∧ -1 < triangleY c i t ∧ triangleY c i t < 1 := by
  have hx := triangleX_mem p i ht
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
  fin_cases i
  · show -1 < triangleY c 0 t ∧ triangleY c 0 t < 1
    rw [triangleY_zero]
    cases c
    · simp only [Bool.false_eq_true, if_false]
      constructor <;> linarith
    · simp only [if_true]
      have h2 : 0 ≤ t * (1 - t) * (1 - (1 - 2 * t)) := mul_nonneg h0 (by linarith [ht.1])
      have h3 : 0 ≤ t * (1 - t) * (1 + (1 - 2 * t)) := mul_nonneg h0 (by linarith [ht.2])
      constructor <;> nlinarith
  · show -1 < triangleY c 1 t ∧ triangleY c 1 t < 1
    rw [triangleY_one]
    cases c
    · simp only [Bool.false_eq_true, if_false]
      constructor <;> norm_num
    · simp only [if_true]
      have h2 : 0 ≤ t * (1 - t) * (5 - (5 - 8 * t)) := mul_nonneg h0 (by linarith [ht.1])
      have h3 : 0 ≤ t * (1 - t) * (5 + (5 - 8 * t)) := mul_nonneg h0 (by linarith [ht.2])
      constructor <;> nlinarith
  · show -1 < triangleY c 2 t ∧ triangleY c 2 t < 1
    rw [triangleY_two]
    cases c
    · simp only [Bool.false_eq_true, if_false]
      constructor <;> linarith
    · simp only [if_true]
      constructor <;> norm_num

/-- Three strands in the box of width `4` and height `1`, every two of which cross once.  The
third strand runs to the left of the crossing of the first two, or to its right when `pushed` is
true.  When `cyclic` is false the first strand passes over the other two and the second over the
third; when `cyclic` is true the depths are those of `triangleY true`, and for the third strand
not pushed the first strand passes over the second, the second over the third and the third over
the first. -/
noncomputable def triangleTangle (pushed cyclic : Bool) : TangleB 3 0 :=
  ofGraphs 4 (by norm_num) (triangleX pushed) (triangleY cyclic) (triangleX_contDiff pushed)
    (triangleY_contDiff cyclic) (triangle_sep pushed cyclic) (triangle_box pushed cyclic)
    (fun i => by fin_cases i <;> cases cyclic <;> simp [triangleY])

/-- The triangle is a tangle of graphs. -/
theorem triangleTangle_isGraphOf (p c : Bool) :
    (triangleTangle p c).IsGraphOf (triangleX p) (triangleY c) :=
  isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _

/-- The first diagonal moves to the right. -/
theorem deriv_triangleX_zero (p : Bool) (t : ℝ) : deriv (triangleX p 0) t = 2 := by
  show deriv (fun t : ℝ => 1 + 2 * t) t = 2
  simp

/-- The second diagonal moves to the left. -/
theorem deriv_triangleX_one (p : Bool) (t : ℝ) : deriv (triangleX p 1) t = -2 := by
  show deriv (fun t : ℝ => 3 - 2 * t) t = -2
  simp

/-- The third strand is vertical strictly between the heights `1/6` and `5/6`. -/
theorem deriv_triangleX_two (p : Bool) {t : ℝ} (h1 : 1 / 6 < t) (h2 : t < 5 / 6) :
    deriv (triangleX p 2) t = 0 := by
  show deriv (fun t : ℝ => 3 / 2 + (if p then Curve.plateau t else 0)) t = 0
  cases p
  · simp
  · simp only [if_true]
    rw [deriv_const_add]
    exact Curve.deriv_plateau_of_mem h1 h2

/-- The triangle is in generic position, whether the third strand is pushed or not. -/
theorem hasGenericProjection_triangleTangle (p c : Bool) :
    (triangleTangle p c).HasGenericProjection := by
  refine (triangleTangle_isGraphOf p c).hasGenericProjection ?_ ?_
  · intro i j hij t _ hx
    have key : ∀ i j : Fin 3, i < j → triangleX p i t = triangleX p j t →
        deriv (triangleX p i) t ≠ deriv (triangleX p j) t := by
      intro i j hlt hx
      fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | skip
      · show deriv (triangleX p 0) t ≠ deriv (triangleX p 1) t
        rw [deriv_triangleX_zero, deriv_triangleX_one]
        norm_num
      · have e := (triangleX_zero_eq_two_iff p).1 hx
        have h1 : 1 / 6 < t ∧ t < 5 / 6 := by
          rw [e]
          cases p <;> norm_num
        show deriv (triangleX p 0) t ≠ deriv (triangleX p 2) t
        rw [deriv_triangleX_zero, deriv_triangleX_two p h1.1 h1.2]
        norm_num
      · have e := (triangleX_one_eq_two_iff p).1 hx
        have h1 : 1 / 6 < t ∧ t < 5 / 6 := by
          rw [e]
          cases p <;> norm_num
        show deriv (triangleX p 1) t ≠ deriv (triangleX p 2) t
        rw [deriv_triangleX_one, deriv_triangleX_two p h1.1 h1.2]
        norm_num
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h hx
    · exact (key j i h hx.symm).symm
  · intro i j k t _ h1 h2
    by_contra hne
    push Not at hne
    obtain ⟨n1, n2, n3⟩ := hne
    have hcover : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → i ≠ k → l = i ∨ l = j ∨ l = k := by decide
    have hall : ∀ l : Fin 3, triangleX p l t = triangleX p i t := by
      intro l
      rcases hcover i j k l n1 n2 n3 with rfl | rfl | rfl
      · rfl
      · exact h1.symm
      · exact (h1.trans h2).symm
    have e1 := (triangleX_zero_eq_one_iff p).1 ((hall 0).trans (hall 1).symm)
    have e2 := (triangleX_zero_eq_two_iff p).1 ((hall 0).trans (hall 2).symm)
    rw [e1] at e2
    cases p <;> norm_num at e2

/-- The part of a strand of the triangle between the heights `1/24` and `23/24`. -/
noncomputable def triangleStrand (p c : Bool) (i : Fin 3) : ℝ → ℝ × ℝ × ℝ :=
  graphStrand (triangleX p i) (triangleY c i) (1 / 24) (23 / 24)

/-- Near the bottom and the top of the box the triangle does not depend on whether its third
strand is pushed. -/
theorem triangleX_agree (p p' : Bool) (i : Fin 3) {t : ℝ} (h : t ≤ 1 / 12 ∨ 11 / 12 ≤ t) :
    triangleX p i t = triangleX p' i t := by
  have h0 : Curve.plateau t = 0 := by
    rcases h with h | h
    · exact Curve.plateau_of_le h
    · exact Curve.plateau_of_ge h
  fin_cases i
  · rfl
  · rfl
  · show triangleX p 2 t = triangleX p' 2 t
    simp only [triangleX_two, h0, ite_self]

/-- The parts of the strands of the triangle in the band are strands across the rectangle
`[1/2, 7/2] × [1/24, 23/24]`. -/
theorem triangleStrand_isStrandIn (p c : Bool) (i : Fin 3) :
    ContinuousOn (triangleStrand p c i) (Icc 0 1) ∧ InjOn (triangleStrand p c i) (Icc 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      proj (triangleStrand p c i t) ∈ Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) ∧
    proj (triangleStrand p c i 0) ∈ Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc (1 / 24 : ℝ) (23 / 24) \
      Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24) ∧
    proj (triangleStrand p c i 1) ∈ Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc (1 / 24 : ℝ) (23 / 24) \
      Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24) :=
  graphStrand_isStrandIn (a := (1 / 2, 1 / 24)) (b := (7 / 2, 23 / 24))
    (triangleX_contDiff p i).continuous (triangleY_contDiff c i).continuous (by norm_num)
    (fun t ht => triangleX_mem p i
      ⟨le_trans (by norm_num) ht.1, le_trans ht.2 (by norm_num)⟩)

/-- The strands in the band start at the same points, whether the third strand is pushed or
not. -/
theorem triangleStrand_zero (p p' c : Bool) (i : Fin 3) :
    triangleStrand p c i 0 = triangleStrand p' c i 0 := by
  simp only [triangleStrand, graphStrand]
  rw [triangleX_agree p p' i (Or.inl (by norm_num))]

/-- The strands in the band end at the same points, whether the third strand is pushed or not. -/
theorem triangleStrand_one (p p' c : Bool) (i : Fin 3) :
    triangleStrand p c i 1 = triangleStrand p' c i 1 := by
  simp only [triangleStrand, graphStrand]
  rw [triangleX_agree p p' i (Or.inr (by norm_num))]

/-- The projections of the strands in the band are injective. -/
theorem triangleStrand_proj_injOn (p c : Bool) (i : Fin 3) :
    InjOn (proj ∘ triangleStrand p c i) (Icc 0 1) :=
  graphStrand_proj_injOn _ _ (by norm_num) _

/-- Over the rectangle `[1/2, 7/2] × [1/24, 23/24]` the triangle consists of its three strands
in the band. -/
theorem triangle_carrier_band (p c : Bool) :
    (triangleTangle p c).carrier ∩
        proj ⁻¹' (Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc (1 / 24 : ℝ) (23 / 24)) =
      triangleStrand p c 0 '' Icc 0 1 ∪ triangleStrand p c 1 '' Icc 0 1 ∪
        triangleStrand p c 2 '' Icc 0 1 := by
  ext q
  refine ((triangleTangle_isGraphOf p c).mem_carrier_band (a := (1 / 2, 1 / 24))
    (b := (7 / 2, 23 / 24)) (by norm_num) (by norm_num) (by norm_num)
    (fun i t ht => triangleX_mem p i
      ⟨le_trans (by norm_num) ht.1, le_trans ht.2 (by norm_num)⟩)).trans ?_
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- Away from the open rectangle `(1/2, 7/2) × (1/24, 23/24)` the triangle does not depend on
whether its third strand is pushed. -/
theorem triangle_carrier_diff (p p' c : Bool) :
    (triangleTangle p c).carrier \
        proj ⁻¹' (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) =
      (triangleTangle p' c).carrier \
        proj ⁻¹' (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) := by
  have key : ∀ p p' : Bool,
      (triangleTangle p c).carrier \
          proj ⁻¹' (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) ⊆
        (triangleTangle p' c).carrier \
          proj ⁻¹' (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) := by
    intro p p'
    refine (triangleTangle_isGraphOf p c).carrier_diff_band_subset
      (triangleTangle_isGraphOf p' c)
      (a := (1 / 2, 1 / 24)) (b := (7 / 2, 23 / 24)) ?_ ?_
    · intro i t ht
      exact triangleX_mem p i ⟨le_trans (by norm_num) ht.1.le, le_trans ht.2.le (by norm_num)⟩
    · intro i t ht hn
      refine ⟨triangleX_agree p p' i ?_, rfl⟩
      by_contra hcon
      push Not at hcon
      exact hn ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  exact Subset.antisymm (key p p') (key p' p)

/-- Two strands of the triangle that pass over a common point of the plane at exactly one
height, the first in front, cross exactly once in the band, the first passing over the second. -/
theorem triangle_cross (p c : Bool) {i j : Fin 3} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (1 / 24 : ℝ) (23 / 24))
    (hx : ∀ t, triangleX p i t = triangleX p j t ↔ t = t₀)
    (hy : triangleY c i t₀ < triangleY c j t₀) :
    ∃ s ∈ Icc (0 : ℝ) 1, 1 / 24 + (23 / 24 - 1 / 24) * s = t₀ ∧ ∃ q,
      triangleStrand p c i s ∈ triangleStrand p c i '' Icc 0 1 ∧
      q ∈ triangleStrand p c j '' Icc 0 1 ∧ InFront (triangleStrand p c i s) q ∧
      ∀ p' ∈ triangleStrand p c i '' Icc 0 1, ∀ q' ∈ triangleStrand p c j '' Icc 0 1,
        proj p' = proj q' → p' = triangleStrand p c i s ∧ q' = q := by
  obtain ⟨s, hs, es, h⟩ := graphStrand_crossOnce (x₁ := triangleX p i) (y₁ := triangleY c i)
    (x₂ := triangleX p j) (y₂ := triangleY c j) (z₀ := 1 / 24) (z₁ := 23 / 24) (by norm_num) ht₀
    ((hx t₀).2 rfl) hy (fun t _ h => (hx t).1 h)
  exact ⟨s, hs, es, _, h⟩

/-- Two strands of the triangle that pass over a common point of the plane at exactly one
height: their points at that height are the only points of the two strands in the band that lie
over a common point of the plane. -/
theorem triangle_meet (p c : Bool) {i j : Fin 3} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (1 / 24 : ℝ) (23 / 24))
    (hx : ∀ t, triangleX p i t = triangleX p j t ↔ t = t₀) :
    ∃ s ∈ Icc (0 : ℝ) 1, 1 / 24 + (23 / 24 - 1 / 24) * s = t₀ ∧
      proj (triangleStrand p c i s) = proj (triangleStrand p c j s) ∧
      ∀ p' ∈ triangleStrand p c i '' Icc 0 1, ∀ q' ∈ triangleStrand p c j '' Icc 0 1,
        proj p' = proj q' → p' = triangleStrand p c i s ∧ q' = triangleStrand p c j s :=
  graphStrand_meetOnce (x₁ := triangleX p i) (y₁ := triangleY c i) (x₂ := triangleX p j)
    (y₂ := triangleY c j) (z₀ := 1 / 24) (z₁ := 23 / 24) (by norm_num) ht₀ ((hx t₀).2 rfl)
    (fun t _ h => (hx t).1 h)

/-- The first strand of the triangle crosses the second once, at height `1/2`, passing over
it. -/
theorem triangle_cross_zero_one (p c : Bool) :
    ∃ s ∈ Icc (0 : ℝ) 1, 1 / 24 + (23 / 24 - 1 / 24) * s = 1 / 2 ∧ ∃ q,
      triangleStrand p c 0 s ∈ triangleStrand p c 0 '' Icc 0 1 ∧
      q ∈ triangleStrand p c 1 '' Icc 0 1 ∧ InFront (triangleStrand p c 0 s) q ∧
      ∀ p' ∈ triangleStrand p c 0 '' Icc 0 1, ∀ q' ∈ triangleStrand p c 1 '' Icc 0 1,
        proj p' = proj q' → p' = triangleStrand p c 0 s ∧ q' = q :=
  triangle_cross p c ⟨by norm_num, by norm_num⟩ (fun _ => triangleX_zero_eq_one_iff p)
    (by cases c <;> norm_num [triangleY_zero, triangleY_one])

/-- When the first strand is in front at all heights, it crosses the third once, at height
`1/4`, or `3/4` when the third strand is pushed, passing over it. -/
theorem triangle_cross_zero_two (p : Bool) :
    ∃ s ∈ Icc (0 : ℝ) 1, 1 / 24 + (23 / 24 - 1 / 24) * s = (if p then 3 / 4 else 1 / 4) ∧ ∃ q,
      triangleStrand p false 0 s ∈ triangleStrand p false 0 '' Icc 0 1 ∧
      q ∈ triangleStrand p false 2 '' Icc 0 1 ∧ InFront (triangleStrand p false 0 s) q ∧
      ∀ p' ∈ triangleStrand p false 0 '' Icc 0 1, ∀ q' ∈ triangleStrand p false 2 '' Icc 0 1,
        proj p' = proj q' → p' = triangleStrand p false 0 s ∧ q' = q :=
  triangle_cross p false (by cases p <;> exact ⟨by norm_num, by norm_num⟩)
    (fun _ => triangleX_zero_eq_two_iff p)
    (by cases p <;> norm_num [triangleY_zero, triangleY_two])

/-- When the third strand is behind at all heights, the second strand crosses it once, at height
`3/4`, or `1/4` when the third strand is pushed, passing over it. -/
theorem triangle_cross_one_two (p : Bool) :
    ∃ s ∈ Icc (0 : ℝ) 1, 1 / 24 + (23 / 24 - 1 / 24) * s = (if p then 1 / 4 else 3 / 4) ∧ ∃ q,
      triangleStrand p false 1 s ∈ triangleStrand p false 1 '' Icc 0 1 ∧
      q ∈ triangleStrand p false 2 '' Icc 0 1 ∧ InFront (triangleStrand p false 1 s) q ∧
      ∀ p' ∈ triangleStrand p false 1 '' Icc 0 1, ∀ q' ∈ triangleStrand p false 2 '' Icc 0 1,
        proj p' = proj q' → p' = triangleStrand p false 1 s ∧ q' = q :=
  triangle_cross p false (by cases p <;> exact ⟨by norm_num, by norm_num⟩)
    (fun _ => triangleX_one_eq_two_iff p)
    (by cases p <;> norm_num [triangleY_one, triangleY_two])

/-- The rectangle `[1/2, 7/2] × [1/24, 23/24]` lies in the open strip onto which the open box of
width `4` and height `1` projects. -/
theorem band_subset_strip :
    Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc (1 / 24 : ℝ) (23 / 24) ⊆ Ioo (0 : ℝ) 4 ×ˢ Ioo (0 : ℝ) 1 := by
  rintro q ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The open rectangle `(1/2, 7/2) × (1/24, 23/24)` is not empty. -/
theorem band_nonempty : (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)).Nonempty :=
  ⟨(2, 1 / 2), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### Two strands forming a bigon -/

/-- The first coordinates of two strands: a vertical line which, when `pushed` is true, is
displaced to the right between the heights `1/6` and `5/6`, and a parabola to its right which the
displaced line crosses at the heights `1/4` and `3/4`. -/
noncomputable def bigonX (pushed : Bool) : Fin 2 → ℝ → ℝ :=
  ![fun t => 1 + (if pushed then Curve.plateau t else 0), fun t => 7 / 4 + 4 * (t - 1 / 2) ^ 2]

/-- The second coordinates of the two strands: the second lies in the plane `y = 0`; the first is
in front of it, or, when `clasp` is true, behind it below the height `1/2` and in front of it
above. -/
def bigonY (clasp : Bool) : Fin 2 → ℝ → ℝ :=
  ![fun t => if clasp then t * (1 - t) * (1 - 2 * t) else -(t * (1 - t)), fun _ => 0]

/-- The first strand. -/
@[simp] theorem bigonX_zero (p : Bool) (t : ℝ) :
    bigonX p 0 t = 1 + (if p then Curve.plateau t else 0) := rfl

/-- The second strand. -/
@[simp] theorem bigonX_one (p : Bool) (t : ℝ) : bigonX p 1 t = 7 / 4 + 4 * (t - 1 / 2) ^ 2 := rfl

/-- The depth of the first strand. -/
@[simp] theorem bigonY_zero (c : Bool) (t : ℝ) :
    bigonY c 0 t = if c then t * (1 - t) * (1 - 2 * t) else -(t * (1 - t)) := rfl

/-- The depth of the second strand. -/
@[simp] theorem bigonY_one (c : Bool) (t : ℝ) : bigonY c 1 t = 0 := rfl

/-- The first strand stays between its two positions. -/
theorem bigonX_zero_mem (p : Bool) (t : ℝ) : 1 ≤ bigonX p 0 t ∧ bigonX p 0 t ≤ 2 := by
  rw [bigonX_zero]
  cases p
  · norm_num
  · have h1 := Curve.plateau_nonneg t
    have h2 := Curve.plateau_le_one t
    simp only [if_true]
    constructor <;> linarith

/-- The second strand stays between `x = 7/4` and `x = 11/4`. -/
theorem bigonX_one_mem (p : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    7 / 4 ≤ bigonX p 1 t ∧ bigonX p 1 t ≤ 11 / 4 := by
  rw [bigonX_one]
  constructor
  · nlinarith [sq_nonneg (t - 1 / 2)]
  · nlinarith [ht.1, ht.2]

/-- Both strands stay strictly between `x = 1/2` and `x = 7/2`. -/
theorem bigonX_mem (p : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / 2 < bigonX p i t ∧ bigonX p i t < 7 / 2 := by
  fin_cases i
  · show 1 / 2 < bigonX p 0 t ∧ bigonX p 0 t < 7 / 2
    have h := bigonX_zero_mem p t
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · show 1 / 2 < bigonX p 1 t ∧ bigonX p 1 t < 7 / 2
    have h := bigonX_one_mem p ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The two strands pass over a common point of the plane only when the first is pushed, at the
heights `1/4` and `3/4`. -/
theorem bigonX_eq_iff (p : Bool) {t : ℝ} :
    bigonX p 0 t = bigonX p 1 t ↔ p = true ∧ (t = 1 / 4 ∨ t = 3 / 4) := by
  rw [bigonX_zero, bigonX_one]
  constructor
  · intro h
    cases p
    · simp only [Bool.false_eq_true, if_false] at h
      nlinarith [sq_nonneg (t - 1 / 2)]
    · simp only [if_true] at h
      refine ⟨rfl, ?_⟩
      have h1 := Curve.plateau_nonneg t
      have h2 := Curve.plateau_le_one t
      rcases lt_or_ge t (1 / 6) with h3 | h3
      · nlinarith
      rcases le_or_gt t (5 / 6) with h4 | h4
      · rw [Curve.plateau_of_mem h3 h4] at h
        have h5 : (t - 1 / 4) * (t - 3 / 4) = 0 := by nlinarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · nlinarith
  · rintro ⟨rfl, rfl | rfl⟩
    · rw [if_pos rfl, Curve.plateau_of_mem (by norm_num) (by norm_num)]
      norm_num
    · rw [if_pos rfl, Curve.plateau_of_mem (by norm_num) (by norm_num)]
      norm_num

/-- Where the first strand is pushed across the second, it lies at `x = 2`. -/
theorem bigonX_zero_cross {t : ℝ} (ht : t = 1 / 4 ∨ t = 3 / 4) : bigonX true 0 t = 2 := by
  rw [bigonX_zero, if_pos rfl]
  rcases ht with rfl | rfl
  · rw [Curve.plateau_of_mem (by norm_num) (by norm_num)]
    norm_num
  · rw [Curve.plateau_of_mem (by norm_num) (by norm_num)]
    norm_num

/-- The depths of the first strand at the heights `1/4` and `3/4`. -/
theorem bigonY_zero_cross (c : Bool) :
    bigonY c 0 (1 / 4) = (if c then 3 / 32 else -(3 / 16)) ∧
      bigonY c 0 (3 / 4) = (if c then -(3 / 32) else -(3 / 16)) := by
  cases c <;> norm_num [bigonY_zero]

/-- The first coordinates of the two strands are smooth. -/
theorem bigonX_contDiff (p : Bool) (i : Fin 2) : ContDiff ℝ ∞ (bigonX p i) := by
  fin_cases i
  · show ContDiff ℝ ∞ fun t : ℝ => 1 + (if p then Curve.plateau t else 0)
    cases p
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      exact contDiff_const.add Curve.plateau_contDiff
  · show ContDiff ℝ ∞ fun t : ℝ => 7 / 4 + 4 * (t - 1 / 2) ^ 2
    fun_prop

/-- The second coordinates of the two strands are smooth. -/
theorem bigonY_contDiff (c : Bool) (i : Fin 2) : ContDiff ℝ ∞ (bigonY c i) := by
  fin_cases i
  · show ContDiff ℝ ∞ fun t : ℝ => if c then t * (1 - t) * (1 - 2 * t) else -(t * (1 - t))
    cases c
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ)
    fun_prop

/-- The two strands pass over a common point of the plane at different depths. -/
theorem bigon_sep (p c : Bool) (i j : Fin 2) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1)
    (hx : bigonX p i t = bigonX p j t) (hy : bigonY c i t = bigonY c j t) : i = j := by
  have key : bigonX p 0 t = bigonX p 1 t → bigonY c 0 t = bigonY c 1 t → False := by
    intro hx hy
    obtain ⟨-, ht⟩ := (bigonX_eq_iff p).1 hx
    rw [bigonY_one] at hy
    rcases ht with rfl | rfl
    · rw [(bigonY_zero_cross c).1] at hy
      cases c <;> norm_num at hy
    · rw [(bigonY_zero_cross c).2] at hy
      cases c <;> norm_num at hy
  fin_cases i <;> fin_cases j
  · rfl
  · exact (key hx hy).elim
  · exact (key hx.symm hy.symm).elim
  · rfl

/-- The two strands stay inside the box of width `4`. -/
theorem bigon_box (p c : Bool) (i : Fin 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < bigonX p i t ∧ bigonX p i t < 4 ∧ -1 < bigonY c i t ∧ bigonY c i t < 1 := by
  have hx := bigonX_mem p i ht
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
  fin_cases i
  · show -1 < bigonY c 0 t ∧ bigonY c 0 t < 1
    rw [bigonY_zero]
    cases c
    · simp only [Bool.false_eq_true, if_false]
      constructor <;> linarith
    · simp only [if_true]
      have h2 : 0 ≤ t * (1 - t) * (1 - (1 - 2 * t)) := mul_nonneg h0 (by linarith [ht.1])
      have h3 : 0 ≤ t * (1 - t) * (1 + (1 - 2 * t)) := mul_nonneg h0 (by linarith [ht.2])
      constructor <;> nlinarith
  · show -1 < bigonY c 1 t ∧ bigonY c 1 t < 1
    rw [bigonY_one]
    constructor <;> norm_num

/-- Two strands in the box of width `4` and height `1`: a vertical line and a parabola to its
right.  When `pushed` is true the line is displaced across the parabola, which it then crosses
twice; it passes in front of the parabola at both crossings, or, when `clasp` is true, behind it
at the lower crossing and in front of it at the upper one. -/
noncomputable def bigonTangle (pushed clasp : Bool) : TangleB 2 0 :=
  ofGraphs 4 (by norm_num) (bigonX pushed) (bigonY clasp) (bigonX_contDiff pushed)
    (bigonY_contDiff clasp) (bigon_sep pushed clasp) (bigon_box pushed clasp)
    (fun i => by fin_cases i <;> cases clasp <;> simp [bigonY])

/-- The pair of strands is a tangle of graphs. -/
theorem bigonTangle_isGraphOf (p c : Bool) :
    (bigonTangle p c).IsGraphOf (bigonX p) (bigonY c) :=
  isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _

/-- The first strand is vertical strictly between the heights `1/6` and `5/6`. -/
theorem deriv_bigonX_zero (p : Bool) {t : ℝ} (h1 : 1 / 6 < t) (h2 : t < 5 / 6) :
    deriv (bigonX p 0) t = 0 := by
  show deriv (fun t : ℝ => 1 + (if p then Curve.plateau t else 0)) t = 0
  cases p
  · simp
  · simp only [if_true]
    rw [deriv_const_add]
    exact Curve.deriv_plateau_of_mem h1 h2

/-- The rate at which the parabola moves sideways. -/
theorem deriv_bigonX_one (p : Bool) (t : ℝ) : deriv (bigonX p 1) t = 8 * (t - 1 / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 / 2)
  have h2 : HasDerivAt (fun t : ℝ => 7 / 4 + 4 * (t - 1 / 2) ^ 2) (8 * (t - 1 / 2)) t :=
    (((h1.fun_pow 2).const_mul 4).const_add (7 / 4)).congr_deriv (by ring)
  exact h2.deriv

/-- The pair of strands is in generic position. -/
theorem hasGenericProjection_bigonTangle (p c : Bool) :
    (bigonTangle p c).HasGenericProjection := by
  refine (bigonTangle_isGraphOf p c).hasGenericProjection ?_ ?_
  · intro i j hij t _ hx
    have key : bigonX p 0 t = bigonX p 1 t → deriv (bigonX p 0) t ≠ deriv (bigonX p 1) t := by
      intro hx
      obtain ⟨-, ht⟩ := (bigonX_eq_iff p).1 hx
      rw [deriv_bigonX_one]
      rcases ht with rfl | rfl
      · rw [deriv_bigonX_zero p (by norm_num) (by norm_num)]
        norm_num
      · rw [deriv_bigonX_zero p (by norm_num) (by norm_num)]
        norm_num
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key hx
    · exact (key hx.symm).symm
    · exact absurd rfl hij
  · intro i j k _ _ _ _
    have h3 : ∀ i j k : Fin 2, i = j ∨ j = k ∨ i = k := by decide
    exact h3 i j k

/-- The diagram of the two strands has no crossings when the first strand is not pushed. -/
theorem crossings_bigonTangle_false (c : Bool) : (bigonTangle false c).crossings = ∅ := by
  ext k
  rw [(bigonTangle_isGraphOf false c).mem_crossings]
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨i, j, hij, -, hi, hj⟩
  have key : ¬ bigonX false 0 k.2 = bigonX false 1 k.2 := fun h => by
    simpa using ((bigonX_eq_iff false).1 h).1
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact key (hi.trans hj.symm)
  · exact key (hj.trans hi.symm)
  · exact hij rfl

/-- The diagram of the two strands has the two crossings `(2, 1/4)` and `(2, 3/4)` when the first
strand is pushed. -/
theorem crossings_bigonTangle_true (c : Bool) :
    (bigonTangle true c).crossings = {(2, 1 / 4), (2, 3 / 4)} := by
  ext k
  rw [(bigonTangle_isGraphOf true c).mem_crossings, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, -, hi, hj⟩
    have key : bigonX true 0 k.2 = k.1 → bigonX true 1 k.2 = k.1 →
        k = (2, 1 / 4) ∨ k = (2, 3 / 4) := by
      intro h0 h1
      obtain ⟨-, ht⟩ := (bigonX_eq_iff true).1 (h0.trans h1.symm)
      have hk : k.1 = 2 := by rw [← h0, bigonX_zero_cross ht]
      rcases ht with ht | ht
      · exact Or.inl (Prod.ext hk ht)
      · exact Or.inr (Prod.ext hk ht)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key hi hj
    · exact key hj hi
    · exact absurd rfl hij
  · rintro (rfl | rfl)
    · exact ⟨0, 1, by decide, ⟨by norm_num, by norm_num⟩, bigonX_zero_cross (Or.inl rfl),
        ((bigonX_eq_iff true).2 ⟨rfl, Or.inl rfl⟩).symm.trans (bigonX_zero_cross (Or.inl rfl))⟩
    · exact ⟨0, 1, by decide, ⟨by norm_num, by norm_num⟩, bigonX_zero_cross (Or.inr rfl),
        ((bigonX_eq_iff true).2 ⟨rfl, Or.inr rfl⟩).symm.trans (bigonX_zero_cross (Or.inr rfl))⟩

/-- The part of a strand of the pair between the heights `1/24` and `23/24`. -/
noncomputable def bigonStrand (p c : Bool) (i : Fin 2) : ℝ → ℝ × ℝ × ℝ :=
  graphStrand (bigonX p i) (bigonY c i) (1 / 24) (23 / 24)

/-- Near the bottom and the top of the box the pair of strands does not depend on whether the
first strand is pushed. -/
theorem bigonX_agree (p p' : Bool) (i : Fin 2) {t : ℝ} (h : t ≤ 1 / 12 ∨ 11 / 12 ≤ t) :
    bigonX p i t = bigonX p' i t := by
  have h0 : Curve.plateau t = 0 := by
    rcases h with h | h
    · exact Curve.plateau_of_le h
    · exact Curve.plateau_of_ge h
  fin_cases i
  · show bigonX p 0 t = bigonX p' 0 t
    simp only [bigonX_zero, h0, ite_self]
  · rfl

/-- The parts of the two strands in the band are strands across the rectangle
`[1/2, 7/2] × [1/24, 23/24]`. -/
theorem bigonStrand_isStrandIn (p c : Bool) (i : Fin 2) :
    ContinuousOn (bigonStrand p c i) (Icc 0 1) ∧ InjOn (bigonStrand p c i) (Icc 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      proj (bigonStrand p c i t) ∈ Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) ∧
    proj (bigonStrand p c i 0) ∈ Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc (1 / 24 : ℝ) (23 / 24) \
      Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24) ∧
    proj (bigonStrand p c i 1) ∈ Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc (1 / 24 : ℝ) (23 / 24) \
      Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24) :=
  graphStrand_isStrandIn (a := (1 / 2, 1 / 24)) (b := (7 / 2, 23 / 24))
    (bigonX_contDiff p i).continuous (bigonY_contDiff c i).continuous (by norm_num)
    (fun t ht => bigonX_mem p i ⟨le_trans (by norm_num) ht.1, le_trans ht.2 (by norm_num)⟩)

/-- The strands in the band start at the same points, whether the first strand is pushed or
not. -/
theorem bigonStrand_zero (p p' c : Bool) (i : Fin 2) :
    bigonStrand p c i 0 = bigonStrand p' c i 0 := by
  simp only [bigonStrand, graphStrand]
  rw [bigonX_agree p p' i (Or.inl (by norm_num))]

/-- The strands in the band end at the same points, whether the first strand is pushed or not. -/
theorem bigonStrand_one (p p' c : Bool) (i : Fin 2) :
    bigonStrand p c i 1 = bigonStrand p' c i 1 := by
  simp only [bigonStrand, graphStrand]
  rw [bigonX_agree p p' i (Or.inr (by norm_num))]

/-- The two strands in the band are disjoint. -/
theorem bigonStrand_disjoint (p c : Bool) :
    Disjoint (bigonStrand p c 0 '' Icc 0 1) (bigonStrand p c 1 '' Icc 0 1) :=
  (bigonTangle_isGraphOf p c).disjoint_graphStrand (by decide) (by norm_num) (by norm_num)
    (by norm_num)

/-- Over the rectangle `[1/2, 7/2] × [1/24, 23/24]` the pair consists of its two strands in the
band. -/
theorem bigon_carrier_band (p c : Bool) :
    (bigonTangle p c).carrier ∩
        proj ⁻¹' (Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc (1 / 24 : ℝ) (23 / 24)) =
      bigonStrand p c 0 '' Icc 0 1 ∪ bigonStrand p c 1 '' Icc 0 1 := by
  ext q
  refine ((bigonTangle_isGraphOf p c).mem_carrier_band (a := (1 / 2, 1 / 24))
    (b := (7 / 2, 23 / 24)) (by norm_num) (by norm_num) (by norm_num)
    (fun i t ht => bigonX_mem p i
      ⟨le_trans (by norm_num) ht.1, le_trans ht.2 (by norm_num)⟩)).trans ?_
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- Away from the open rectangle `(1/2, 7/2) × (1/24, 23/24)` the pair does not depend on whether
its first strand is pushed. -/
theorem bigon_carrier_diff (p p' c : Bool) :
    (bigonTangle p c).carrier \
        proj ⁻¹' (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) =
      (bigonTangle p' c).carrier \
        proj ⁻¹' (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) := by
  have key : ∀ p p' : Bool,
      (bigonTangle p c).carrier \
          proj ⁻¹' (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) ⊆
        (bigonTangle p' c).carrier \
          proj ⁻¹' (Ioo (1 / 2 : ℝ) (7 / 2) ×ˢ Ioo (1 / 24 : ℝ) (23 / 24)) := by
    intro p p'
    refine (bigonTangle_isGraphOf p c).carrier_diff_band_subset (bigonTangle_isGraphOf p' c)
      (a := (1 / 2, 1 / 24)) (b := (7 / 2, 23 / 24)) ?_ ?_
    · intro i t ht
      exact bigonX_mem p i ⟨le_trans (by norm_num) ht.1.le, le_trans ht.2.le (by norm_num)⟩
    · intro i t ht hn
      refine ⟨bigonX_agree p p' i ?_, rfl⟩
      by_contra hcon
      push Not at hcon
      exact hn ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  exact Subset.antisymm (key p p') (key p' p)

/-- The two crossings of the pushed pair lie in the rectangle. -/
theorem bigon_crossings_subset :
    ({(2, 1 / 4), (2, 3 / 4)} : Set (ℝ × ℝ)) ⊆
      Icc (1 / 2 : ℝ) (7 / 2) ×ˢ Icc (1 / 24 : ℝ) (23 / 24) := by
  rintro k (rfl | rfl) <;> exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Over each of the two crossings of the pushed pair there is a point of each strand; without
clasp, the point of the first strand is in front of the point of the second. -/
theorem bigon_cross (c : Bool) {k : ℝ × ℝ}
    (hk : k ∈ ({(2, 1 / 4), (2, 3 / 4)} : Set (ℝ × ℝ))) :
    ∃ p ∈ bigonStrand true c 0 '' Icc 0 1, ∃ q ∈ bigonStrand true c 1 '' Icc 0 1,
      proj p = k ∧ proj q = k ∧ (c = false → InFront p q) := by
  have key : ∀ t : ℝ, (t = 1 / 4 ∨ t = 3 / 4) →
      ∃ p ∈ bigonStrand true c 0 '' Icc 0 1, ∃ q ∈ bigonStrand true c 1 '' Icc 0 1,
        proj p = (2, t) ∧ proj q = (2, t) ∧ (c = false → InFront p q) := by
    intro t ht
    have hmem : t ∈ Icc (1 / 24 : ℝ) (23 / 24) := by
      rcases ht with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    have hx := bigonX_zero_cross ht
    have hx1 : bigonX true 1 t = 2 := ((bigonX_eq_iff true).2 ⟨rfl, ht⟩).symm.trans hx
    refine ⟨(bigonX true 0 t, bigonY c 0 t, t), ?_, (bigonX true 1 t, bigonY c 1 t, t),
      ?_, Prod.ext hx rfl, Prod.ext hx1 rfl, ?_⟩
    · rw [bigonStrand, graphStrand_image _ _ (by norm_num)]
      exact ⟨t, hmem, rfl⟩
    · rw [bigonStrand, graphStrand_image _ _ (by norm_num)]
      exact ⟨t, hmem, rfl⟩
    · rintro rfl
      refine ⟨Prod.ext (hx.trans hx1.symm) rfl, ?_⟩
      show bigonY false 0 t < bigonY false 1 t
      rcases ht with rfl | rfl <;> norm_num [bigonY_zero, bigonY_one]
  rcases hk with rfl | rfl
  · exact key _ (Or.inl rfl)
  · exact key _ (Or.inr rfl)

/-- In the clasp, the point in front over the lower crossing lies on the second strand, and the
point in front over the upper crossing on the first. -/
theorem bigon_clasp_front {p q : ℝ × ℝ × ℝ} (hp : p ∈ (bigonTangle true true).carrier)
    (hq : q ∈ (bigonTangle true true).carrier) (hf : InFront p q) :
    (proj p = (2, 1 / 4) → p ∈ (bigonTangle true true).arc 1 '' Icc 0 1) ∧
      (proj p = (2, 3 / 4) → p ∈ (bigonTangle true true).arc 0 '' Icc 0 1) := by
  have hg := bigonTangle_isGraphOf true true
  obtain ⟨i, t, ht, rfl⟩ := hg.mem_carrier.1 hp
  obtain ⟨j, t', ht', rfl⟩ := hg.mem_carrier.1 hq
  obtain ⟨hproj, hlt⟩ := hf
  have e : t = t' := congrArg Prod.snd hproj
  subst e
  have hlt' : bigonY true i t < bigonY true j t := hlt
  constructor
  · intro h
    have e : t = 1 / 4 := congrArg Prod.snd h
    subst e
    fin_cases i
    · exfalso
      fin_cases j
      · exact lt_irrefl _ hlt'
      · have h1 : bigonY true 0 (1 / 4) < bigonY true 1 (1 / 4) := hlt'
        rw [(bigonY_zero_cross true).1, bigonY_one] at h1
        norm_num at h1
    · exact ⟨1 / 4, ht, hg 1 (1 / 4)⟩
  · intro h
    have e : t = 3 / 4 := congrArg Prod.snd h
    subst e
    fin_cases i
    · exact ⟨3 / 4, ht, hg 0 (3 / 4)⟩
    · exfalso
      fin_cases j
      · have h1 : bigonY true 1 (3 / 4) < bigonY true 0 (3 / 4) := hlt'
        rw [(bigonY_zero_cross true).2, bigonY_one] at h1
        norm_num at h1
      · exact lt_irrefl _ hlt'

/-! ### A strand with a curl -/

namespace Curve

/-- The height of a strand that rises from `0` to `1`, monotonically when `curl` is false.  When
`curl` is true the strand descends in the middle: between the parameters `1/2 - 1/√12` and
`1/2 + 1/√12` its height is `1/2 - (t - 1/2)/8 + 2 (t - 1/2)³`; outside the parameters
`1/2 - 1/√6` and `1/2 + 1/√6` the two heights agree. -/
noncomputable def curlZ (curl : Bool) (t : ℝ) : ℝ :=
  1 / 2 + (t - 1 / 2) / 2 + 2 * (t - 1 / 2) ^ 3 -
    (if curl then 5 / 8 * (t - 1 / 2) * (1 - smoothStep (4 * (t - 1 / 2) ^ 2)) else 0)

/-- The height is a smooth function. -/
theorem curlZ_contDiff (c : Bool) : ContDiff ℝ ∞ (curlZ c) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => smoothStep (4 * (t - 1 / 2) ^ 2) :=
    smoothStep_contDiff.comp (by fun_prop)
  unfold curlZ
  cases c
  · simp only [Bool.false_eq_true, if_false]
    fun_prop
  · simp only [if_true]
    fun_prop

/-- The height of the strand without curl. -/
theorem curlZ_false (t : ℝ) : curlZ false t = 1 / 2 + (t - 1 / 2) / 2 + 2 * (t - 1 / 2) ^ 3 := by
  simp [curlZ]

/-- The height of the strand with a curl in the middle of the box. -/
theorem curlZ_of_sq_le {t : ℝ} (h : (t - 1 / 2) ^ 2 ≤ 1 / 12) :
    curlZ true t = 1 / 2 - (t - 1 / 2) / 8 + 2 * (t - 1 / 2) ^ 3 := by
  unfold curlZ
  rw [if_pos rfl, smoothStep_of_le (by linarith)]
  ring

/-- Near the bottom and the top of the box the two heights agree. -/
theorem curlZ_of_sq_ge (c : Bool) {t : ℝ} (h : 1 / 6 ≤ (t - 1 / 2) ^ 2) :
    curlZ c t = curlZ false t := by
  cases c
  · rfl
  · unfold curlZ
    rw [if_pos rfl, smoothStep_of_ge (by linarith)]
    simp

/-- The two heights agree below the parameter `1/12` and above the parameter `11/12`. -/
theorem curlZ_of_le_or_ge (c : Bool) {t : ℝ} (h : t ≤ 1 / 12 ∨ 11 / 12 ≤ t) :
    curlZ c t = curlZ false t := by
  refine curlZ_of_sq_ge c ?_
  rcases h with h | h <;> nlinarith

/-- The height of the strand with a curl lies between the height of the strand without curl and
that height lowered by `5/8 (t - 1/2)`. -/
theorem curlZ_eq (c : Bool) (t : ℝ) :
    ∃ θ ∈ Icc (0 : ℝ) 1, curlZ c t = curlZ false t - θ * (5 / 8 * (t - 1 / 2)) := by
  cases c
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
  · refine ⟨1 - smoothStep (4 * (t - 1 / 2) ^ 2),
      ⟨by linarith [smoothStep_le_one (4 * (t - 1 / 2) ^ 2)],
        by linarith [smoothStep_nonneg (4 * (t - 1 / 2) ^ 2)]⟩, ?_⟩
    simp only [curlZ, if_true, Bool.false_eq_true, if_false]
    ring

/-- The strand is symmetric about the centre of the box. -/
theorem curlZ_symm (c : Bool) (t : ℝ) : curlZ c (1 - t) = 1 - curlZ c t := by
  have e : (1 - t - 1 / 2) ^ 2 = (t - 1 / 2) ^ 2 := by ring
  unfold curlZ
  rw [e]
  cases c
  · simp only [Bool.false_eq_true, if_false]
    ring
  · simp only [if_true]
    ring

/-- In the upper half of its parameter interval the strand stays between the heights
`1/2 - (t - 1/2)/8 + 2 (t - 1/2)³` and that of the strand without curl. -/
theorem curlZ_bounds (c : Bool) {t : ℝ} (h0 : 1 / 2 ≤ t) :
    1 / 2 - (t - 1 / 2) / 8 + 2 * (t - 1 / 2) ^ 3 ≤ curlZ c t ∧ curlZ c t ≤ curlZ false t := by
  obtain ⟨θ, hθ, e⟩ := curlZ_eq c t
  have hw : 0 ≤ t - 1 / 2 := by linarith
  have h1 : 0 ≤ θ * (t - 1 / 2) := mul_nonneg hθ.1 hw
  have h2 : 0 ≤ (1 - θ) * (t - 1 / 2) := mul_nonneg (by linarith [hθ.2]) hw
  have h3 : 0 ≤ (t - 1 / 2) ^ 3 := pow_nonneg hw 3
  rw [e, curlZ_false]
  constructor <;> nlinarith

/-- The height of the strand without curl is strictly increasing. -/
theorem curlZ_false_lt {s t : ℝ} (h : s < t) : curlZ false s < curlZ false t := by
  have h3 : (s - 1 / 2) ^ 3 < (t - 1 / 2) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)) (by linarith)
  rw [curlZ_false, curlZ_false]
  linarith

/-- The heights of the strand without curl at the parameters `1/12`, `11/12`, `0` and `1`. -/
theorem curlZ_false_values :
    curlZ false (1 / 12) = 127 / 864 ∧ curlZ false (11 / 12) = 737 / 864 ∧
      curlZ false 0 = 0 ∧ curlZ false 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [curlZ_false] <;> norm_num

/-- Strictly between the parameters `1/12` and `11/12` the strand stays strictly between the
heights `127/864` and `737/864`. -/
theorem curlZ_mem_of_mem (c : Bool) {t : ℝ} (h0 : 1 / 12 < t) (h1 : t < 11 / 12) :
    127 / 864 < curlZ c t ∧ curlZ c t < 737 / 864 := by
  have key : ∀ t : ℝ, 1 / 2 ≤ t → t < 11 / 12 →
      127 / 864 < curlZ c t ∧ curlZ c t < 737 / 864 := by
    intro t ht0 ht1
    obtain ⟨hl, hu⟩ := curlZ_bounds c ht0
    have h2 := curlZ_false_lt ht1
    have h3 : 0 ≤ (t - 1 / 2) ^ 3 := pow_nonneg (by linarith) 3
    rw [curlZ_false_values.2.1] at h2
    exact ⟨by linarith, by linarith⟩
  rcases le_total (1 / 2) t with h | h
  · exact key t h h1
  · have h2 := key (1 - t) (by linarith) (by linarith)
    rw [curlZ_symm] at h2
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

/-- Strictly between the parameters `0` and `1` the strand stays strictly between the heights
`0` and `1`. -/
theorem curlZ_mem_Ioo (c : Bool) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < curlZ c t ∧ curlZ c t < 1 := by
  have key : ∀ t : ℝ, 1 / 2 ≤ t → t < 1 → 0 < curlZ c t ∧ curlZ c t < 1 := by
    intro t ht0 ht1
    obtain ⟨hl, hu⟩ := curlZ_bounds c ht0
    have h2 := curlZ_false_lt ht1
    have h3 : 0 ≤ (t - 1 / 2) ^ 3 := pow_nonneg (by linarith) 3
    rw [curlZ_false_values.2.2.2] at h2
    exact ⟨by linarith, by linarith⟩
  rcases le_total (1 / 2) t with h | h
  · exact key t h h1
  · have h2 := key (1 - t) (by linarith) (by linarith)
    rw [curlZ_symm] at h2
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

/-- The strand without curl rises at the rate `1/2 + 6 (t - 1/2)²`. -/
theorem hasDerivAt_curlZ_false (t : ℝ) :
    HasDerivAt (curlZ false) (1 / 2 + 6 * (t - 1 / 2) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 / 2)
  have h2 : HasDerivAt (fun t : ℝ => 1 / 2 + (t - 1 / 2) / 2 + 2 * (t - 1 / 2) ^ 3)
      (1 / 2 + 6 * (t - 1 / 2) ^ 2) t :=
    (((h1.div_const 2).const_add (1 / 2)).add ((h1.fun_pow 3).const_mul 2)).congr_deriv (by ring)
  have e : curlZ false = fun t : ℝ => 1 / 2 + (t - 1 / 2) / 2 + 2 * (t - 1 / 2) ^ 3 :=
    funext curlZ_false
  rw [e]
  exact h2

/-- In the middle of the box the strand with a curl rises at the rate `-1/8 + 6 (t - 1/2)²`. -/
theorem hasDerivAt_curlZ_true {t : ℝ} (h : (t - 1 / 2) ^ 2 < 1 / 12) :
    HasDerivAt (curlZ true) (-(1 / 8) + 6 * (t - 1 / 2) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 / 2)
  have h2 : HasDerivAt (fun t : ℝ => 1 / 2 - (t - 1 / 2) / 8 + 2 * (t - 1 / 2) ^ 3)
      (-(1 / 8) + 6 * (t - 1 / 2) ^ 2) t :=
    (((h1.div_const 8).const_sub (1 / 2)).add ((h1.fun_pow 3).const_mul 2)).congr_deriv (by ring)
  have hev : curlZ true =ᶠ[nhds t] fun t : ℝ => 1 / 2 - (t - 1 / 2) / 8 + 2 * (t - 1 / 2) ^ 3 := by
    have hopen : IsOpen {s : ℝ | (s - 1 / 2) ^ 2 < 1 / 12} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds h] with s hs
    exact curlZ_of_sq_le (le_of_lt hs)
  exact h2.congr_of_eventuallyEq hev

/-- Between the parameters `1/12` and `11/12` the strand stays between the heights `127/864` and
`737/864`. -/
theorem curlZ_mem_Icc (c : Bool) {t : ℝ} (h0 : 1 / 12 ≤ t) (h1 : t ≤ 11 / 12) :
    127 / 864 ≤ curlZ c t ∧ curlZ c t ≤ 737 / 864 := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · rw [curlZ_of_le_or_ge c (Or.inl le_rfl), curlZ_false_values.1]
    constructor <;> norm_num
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · rw [curlZ_of_le_or_ge c (Or.inr le_rfl), curlZ_false_values.2.1]
    constructor <;> norm_num
  · have h := curlZ_mem_of_mem c h0' h1'
    exact ⟨h.1.le, h.2.le⟩

/-- The strand passes the height `1/2` at the parameter `1/2`, and the strand with a curl also
at the parameters `1/4` and `3/4`. -/
theorem curlZ_eq_half_iff (c : Bool) {t : ℝ} :
    curlZ c t = 1 / 2 ↔ t = 1 / 2 ∨ (c = true ∧ (t = 1 / 4 ∨ t = 3 / 4)) := by
  constructor
  · intro h
    have key : ∀ t : ℝ, 1 / 2 ≤ t → curlZ c t = 1 / 2 → t = 1 / 2 ∨ (c = true ∧ t = 3 / 4) := by
      intro t ht h
      have hw : 0 ≤ t - 1 / 2 := by linarith
      cases c
      · rw [curlZ_false] at h
        have h3 : 0 ≤ (t - 1 / 2) ^ 3 := pow_nonneg hw 3
        exact Or.inl (by linarith)
      · rcases le_or_gt ((t - 1 / 2) ^ 2) (1 / 12) with h1 | h1
        · rw [curlZ_of_sq_le h1] at h
          have h2 : (t - 1 / 2) * ((t - 1 / 2 - 1 / 4) * (t - 1 / 2 + 1 / 4)) = 0 := by
            nlinarith
          rcases mul_eq_zero.1 h2 with h3 | h3
          · exact Or.inl (by linarith)
          rcases mul_eq_zero.1 h3 with h4 | h4
          · exact Or.inr ⟨rfl, by linarith⟩
          · exact absurd h4 (by linarith)
        · exfalso
          have hl := (curlZ_bounds true ht).1
          have hpos : 0 < t - 1 / 2 := by
            rcases eq_or_lt_of_le hw with h0 | h0
            · rw [← h0] at h1
              norm_num at h1
            · exact h0
          nlinarith [mul_pos hpos (by linarith : (0 : ℝ) < (t - 1 / 2) ^ 2 - 1 / 16)]
    rcases le_total (1 / 2) t with ht | ht
    · rcases key t ht h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Or.inr h2⟩
    · have h' : curlZ c (1 - t) = 1 / 2 := by
        rw [curlZ_symm, h]
        norm_num
      rcases key (1 - t) (by linarith) h' with h1 | ⟨h1, h2⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨h1, Or.inl (by linarith)⟩
  · rintro (rfl | ⟨rfl, rfl | rfl⟩)
    · simp [curlZ]
    · rw [curlZ_of_sq_le (by norm_num)]
      norm_num
    · rw [curlZ_of_sq_le (by norm_num)]
      norm_num

end Curve

open Curve in
/-- A strand from `(2, 0, 0)` to `(2, 0, 1)` in the slab `1 ≤ x ≤ 2`: its projection to the
`(x, z)`-plane is a parabola-like curve that rises monotonically when `curl` is false and has a
single loop, with double point `(5/4, 1/2)`, when `curl` is true.  The sign of the second
coordinate, which decides which branch is in front at the double point, depends on `positive`. -/
noncomputable def curlArc (curl positive : Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 + 4 * (t - 1 / 2) ^ 2,
    (if positive then -1 else 1) * ((t - 1 / 2) * (1 - 4 * (t - 1 / 2) ^ 2)), curlZ curl t)

/-- The strand is smooth. -/
theorem curlArc_contDiff (c pos : Bool) : ContDiff ℝ ∞ (curlArc c pos) := by
  have h := Curve.curlZ_contDiff c
  unfold curlArc
  fun_prop

/-- The velocity of the strand. -/
theorem deriv_curlArc (c pos : Bool) (t : ℝ) :
    deriv (curlArc c pos) t = (8 * (t - 1 / 2),
      (if pos then -1 else 1) * (1 - 12 * (t - 1 / 2) ^ 2), deriv (Curve.curlZ c) t) := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 / 2)
  have hx : HasDerivAt (fun t : ℝ => 1 + 4 * (t - 1 / 2) ^ 2) (8 * (t - 1 / 2)) t :=
    (((h1.fun_pow 2).const_mul 4).const_add 1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => 1 - 4 * (t - 1 / 2) ^ 2) (-(8 * (t - 1 / 2))) t :=
    (((h1.fun_pow 2).const_mul 4).const_sub 1).congr_deriv (by ring)
  have hy : HasDerivAt
      (fun t : ℝ => (if pos then -1 else 1 : ℝ) * ((t - 1 / 2) * (1 - 4 * (t - 1 / 2) ^ 2)))
      ((if pos then -1 else 1) * (1 - 12 * (t - 1 / 2) ^ 2)) t :=
    ((h1.fun_mul h2).const_mul _).congr_deriv (by ring)
  have hz : HasDerivAt (Curve.curlZ c) (deriv (Curve.curlZ c) t) t :=
    ((Curve.curlZ_contDiff c).differentiable (by simp)).differentiableAt.hasDerivAt
  exact (hx.prodMk (hy.prodMk hz)).deriv

/-- The velocity of the strand never vanishes. -/
theorem curlArc_deriv_ne_zero (c pos : Bool) (t : ℝ) : deriv (curlArc c pos) t ≠ 0 := by
  rw [deriv_curlArc]
  intro h0
  have hx : 8 * (t - 1 / 2) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have hy : (if pos then -1 else 1 : ℝ) * (1 - 12 * (t - 1 / 2) ^ 2) = 0 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
  have ht : t = 1 / 2 := by linarith
  subst ht
  cases pos <;> norm_num at hy

/-- Two different parameters of the strand lie over one point of the plane only at the double
point of the curl. -/
theorem curlArc_proj_eq {c pos : Bool} {s t : ℝ}
    (h : proj (curlArc c pos s) = proj (curlArc c pos t)) (hne : s ≠ t) :
    c = true ∧ ((s = 1 / 4 ∧ t = 3 / 4) ∨ (s = 3 / 4 ∧ t = 1 / 4)) := by
  have hx : 1 + 4 * (s - 1 / 2) ^ 2 = 1 + 4 * (t - 1 / 2) ^ 2 := congrArg Prod.fst h
  have hz : Curve.curlZ c s = Curve.curlZ c t := congrArg Prod.snd h
  have h1 : (s - t) * (s + t - 1) = 0 := by nlinarith
  have h2 : t = 1 - s := by
    rcases mul_eq_zero.1 h1 with h3 | h3
    · exact absurd (by linarith) hne
    · linarith
  subst h2
  rw [Curve.curlZ_symm] at hz
  have hz' : Curve.curlZ c s = 1 / 2 := by linarith
  rcases (Curve.curlZ_eq_half_iff c).1 hz' with h3 | ⟨h3, h4 | h4⟩
  · exact absurd (by linarith) hne
  · exact ⟨h3, Or.inl ⟨h4, by linarith⟩⟩
  · exact ⟨h3, Or.inr ⟨h4, by linarith⟩⟩

/-- The strand is injective. -/
theorem curlArc_injective (c pos : Bool) {s t : ℝ} (h : curlArc c pos s = curlArc c pos t) :
    s = t := by
  by_contra hne
  have hy : (if pos then -1 else 1 : ℝ) * ((s - 1 / 2) * (1 - 4 * (s - 1 / 2) ^ 2)) =
      (if pos then -1 else 1) * ((t - 1 / 2) * (1 - 4 * (t - 1 / 2) ^ 2)) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := curlArc_proj_eq (congrArg proj h) hne <;>
    cases pos <;> norm_num at hy

/-- Strictly between its end points the strand stays in the open box of width `3` and
height `1`. -/
theorem curlArc_mem_openBox (c pos : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    curlArc c pos t ∈ openBox 3 1 := by
  obtain ⟨h0, h1⟩ := ht
  have hz := Curve.curlZ_mem_Ioo c h0 h1
  have hw : (t - 1 / 2) ^ 2 < 1 / 4 := by nlinarith
  have hw0 : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
  have hy : |(t - 1 / 2) * (1 - 4 * (t - 1 / 2) ^ 2)| < 1 := by
    rw [abs_mul]
    have ha : |t - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hb : |1 - 4 * (t - 1 / 2) ^ 2| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (t - 1 / 2), abs_nonneg (1 - 4 * (t - 1 / 2) ^ 2)]
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  refine ⟨by simp only [curlArc]; linarith, by simp only [curlArc]; linarith, ?_, ?_, hz.1, hz.2⟩
  · simp only [curlArc]
    cases pos
    · simp only [Bool.false_eq_true, if_false]
      linarith
    · simp only [if_true]
      linarith
  · simp only [curlArc]
    cases pos
    · simp only [Bool.false_eq_true, if_false]
      linarith
    · simp only [if_true]
      linarith

/-- The initial point of the strand. -/
theorem curlArc_zero (c pos : Bool) : curlArc c pos 0 = (2, 0, 0) := by
  simp only [curlArc, Curve.curlZ_of_le_or_ge c (Or.inl (by norm_num : (0 : ℝ) ≤ 1 / 12)),
    Curve.curlZ_false_values.2.2.1]
  norm_num

/-- The final point of the strand. -/
theorem curlArc_one (c pos : Bool) : curlArc c pos 1 = (2, 0, 1) := by
  simp only [curlArc, Curve.curlZ_of_le_or_ge c (Or.inr (by norm_num : (11 / 12 : ℝ) ≤ 1)),
    Curve.curlZ_false_values.2.2.2]
  norm_num

/-- One strand in the box of width `3` and height `1`, from `(2, 0, 0)` to `(2, 0, 1)`: its
diagram has no crossing when `curl` is false, and a curl with one crossing, the point
`(5/4, 1/2)`, when `curl` is true; that crossing is positive exactly when `positive` is true. -/
noncomputable def curlTangle (curl positive : Bool) : TangleB 1 0 :=
  ofStrands 3 1 (by norm_num) one_pos (fun _ => curlArc curl positive)
    (fun _ => curlArc_contDiff _ _) (fun _ t _ => curlArc_deriv_ne_zero _ _ t)
    (fun _ _ _ _ _ _ h => ⟨Subsingleton.elim _ _, curlArc_injective _ _ h⟩)
    (fun _ _ ht => curlArc_mem_openBox _ _ ht)
    (fun _ => by
      rw [curlArc_zero]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)
    (fun _ => by
      rw [curlArc_one]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)

/-- The points of the strand with a possible curl. -/
theorem mem_carrier_curlTangle {c pos : Bool} {p : ℝ × ℝ × ℝ} :
    p ∈ (curlTangle c pos).carrier ↔ ∃ t ∈ Icc (0 : ℝ) 1, p = curlArc c pos t := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨t, ht, rfl⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  · rintro ⟨t, ht, rfl⟩
    exact Or.inl (mem_iUnion.2 ⟨0, t, ht, rfl⟩)

/-- The points of the strand with a possible curl, with their velocities. -/
theorem mem_jets_curlTangle {c pos : Bool} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (curlTangle c pos).jets ↔
      ∃ t ∈ Icc (0 : ℝ) 1, j = (curlArc c pos t, deriv (curlArc c pos) t) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · exact ⟨t, ht, rfl⟩
    · exact k.elim0
  · rintro ⟨t, ht, rfl⟩
    exact Or.inl ⟨0, t, ht, rfl⟩

/-- The two points of the strand with a curl over its double point. -/
theorem curlArc_cross (pos : Bool) :
    curlArc true pos (1 / 4) = (5 / 4, (if pos then 3 / 16 else -(3 / 16)), 1 / 2) ∧
      curlArc true pos (3 / 4) = (5 / 4, (if pos then -(3 / 16) else 3 / 16), 1 / 2) := by
  have h1 : Curve.curlZ true (1 / 4) = 1 / 2 :=
    (Curve.curlZ_eq_half_iff true).2 (Or.inr ⟨rfl, Or.inl rfl⟩)
  have h2 : Curve.curlZ true (3 / 4) = 1 / 2 :=
    (Curve.curlZ_eq_half_iff true).2 (Or.inr ⟨rfl, Or.inr rfl⟩)
  constructor
  · simp only [curlArc, h1]
    cases pos <;> norm_num
  · simp only [curlArc, h2]
    cases pos <;> norm_num

/-- The velocities of the strand with a curl at the two points over its double point. -/
theorem deriv_curlArc_cross (pos : Bool) :
    proj (deriv (curlArc true pos) (1 / 4)) = (-2, 1 / 4) ∧
      proj (deriv (curlArc true pos) (3 / 4)) = (2, 1 / 4) := by
  rw [deriv_curlArc, deriv_curlArc, (Curve.hasDerivAt_curlZ_true (by norm_num)).deriv,
    (Curve.hasDerivAt_curlZ_true (by norm_num)).deriv]
  constructor <;> simp only [proj] <;> norm_num

/-- The strand, with or without curl, is in generic position. -/
theorem hasGenericProjection_curlTangle (c pos : Bool) :
    (curlTangle c pos).HasGenericProjection := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨t, -, rfl⟩ := mem_jets_curlTangle.1 hj
    rw [deriv_curlArc]
    intro h0
    have hx : 8 * (t - 1 / 2) = 0 := congrArg Prod.fst h0
    have hz : deriv (Curve.curlZ c) t = 0 := congrArg Prod.snd h0
    have ht : t = 1 / 2 := by linarith
    subst ht
    cases c
    · rw [(Curve.hasDerivAt_curlZ_false _).deriv] at hz
      norm_num at hz
    · rw [(Curve.hasDerivAt_curlZ_true (by norm_num)).deriv] at hz
      norm_num at hz
  · intro j hj j' hj' hne hproj
    obtain ⟨s, -, rfl⟩ := mem_jets_curlTangle.1 hj
    obtain ⟨t, -, rfl⟩ := mem_jets_curlTangle.1 hj'
    have hst : s ≠ t := fun e => hne (by rw [e])
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := curlArc_proj_eq hproj hst
    · show det2 (proj (deriv (curlArc true pos) (1 / 4))) (proj (deriv (curlArc true pos) (3 / 4)))
        ≠ 0
      rw [(deriv_curlArc_cross pos).1, (deriv_curlArc_cross pos).2]
      norm_num [det2]
    · show det2 (proj (deriv (curlArc true pos) (3 / 4))) (proj (deriv (curlArc true pos) (1 / 4)))
        ≠ 0
      rw [(deriv_curlArc_cross pos).1, (deriv_curlArc_cross pos).2]
      norm_num [det2]
  · intro p hp q hq r hr hpq hqr
    obtain ⟨s, -, rfl⟩ := mem_carrier_curlTangle.1 hp
    obtain ⟨t, -, rfl⟩ := mem_carrier_curlTangle.1 hq
    obtain ⟨u, -, rfl⟩ := mem_carrier_curlTangle.1 hr
    by_contra hcon
    push Not at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    have h1 := (curlArc_proj_eq hpq fun e => n1 (by rw [e])).2
    have h2 := (curlArc_proj_eq hqr fun e => n2 (by rw [e])).2
    have h3 := (curlArc_proj_eq (hpq.trans hqr) fun e => n3 (by rw [e])).2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨e1, rfl⟩ | ⟨e1, rfl⟩ <;>
      rcases h3 with ⟨e2, e3⟩ | ⟨e2, e3⟩ <;>
      first
      | (exfalso; norm_num at e1; done)
      | (exfalso; norm_num at e2; done)
      | (exfalso; norm_num at e3)

/-- The diagram of the strand without curl has no crossings. -/
theorem crossings_curlTangle_false (pos : Bool) : (curlTangle false pos).crossings = ∅ := by
  ext k
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨p, hp, q, hq, hne, rfl, hq'⟩
  obtain ⟨s, -, rfl⟩ := mem_carrier_curlTangle.1 hp
  obtain ⟨t, -, rfl⟩ := mem_carrier_curlTangle.1 hq
  have h := (curlArc_proj_eq hq'.symm fun e => hne (by rw [e])).1
  exact absurd h (by decide)

/-- The diagram of the strand with a curl has exactly one crossing, the point `(5/4, 1/2)`. -/
theorem crossings_curlTangle_true (pos : Bool) :
    (curlTangle true pos).crossings = {(5 / 4, 1 / 2)} := by
  have hm1 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm2 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  ext k
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl, hq'⟩
    obtain ⟨s, -, rfl⟩ := mem_carrier_curlTangle.1 hp
    obtain ⟨t, -, rfl⟩ := mem_carrier_curlTangle.1 hq
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := curlArc_proj_eq hq'.symm fun e => hne (by rw [e])
    · rw [(curlArc_cross pos).1]
      rfl
    · rw [(curlArc_cross pos).2]
      rfl
  · rintro rfl
    refine ⟨_, mem_carrier_curlTangle.2 ⟨1 / 4, hm1, rfl⟩, _,
      mem_carrier_curlTangle.2 ⟨3 / 4, hm2, rfl⟩, ?_, ?_, ?_⟩
    · intro e
      have := curlArc_injective true pos e
      norm_num at this
    · rw [(curlArc_cross pos).1]
      rfl
    · rw [(curlArc_cross pos).2]
      rfl

/-- The crossing of the curl is positive exactly when `positive` is true. -/
theorem isPositiveCrossing_curlTangle (pos : Bool) :
    (curlTangle true pos).IsPositiveCrossing (5 / 4, 1 / 2) ↔ pos = true := by
  have hm1 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm2 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨j, hj, j', hj', -, ⟨hp, hy⟩, hd⟩
    obtain ⟨s, -, rfl⟩ := mem_jets_curlTangle.1 hj
    obtain ⟨t, -, rfl⟩ := mem_jets_curlTangle.1 hj'
    have hst : s ≠ t := by
      rintro rfl
      exact lt_irrefl _ hy
    obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := curlArc_proj_eq hp hst
    · exfalso
      have hd' : 0 < det2 (proj (deriv (curlArc true pos) (1 / 4)))
          (proj (deriv (curlArc true pos) (3 / 4))) := hd
      rw [(deriv_curlArc_cross pos).1, (deriv_curlArc_cross pos).2] at hd'
      norm_num [det2] at hd'
    · have hy' : (curlArc true pos (3 / 4)).2.1 < (curlArc true pos (1 / 4)).2.1 := hy
      rw [(curlArc_cross pos).1, (curlArc_cross pos).2] at hy'
      cases pos
      · norm_num at hy'
      · rfl
  · rintro rfl
    refine ⟨_, mem_jets_curlTangle.2 ⟨3 / 4, hm2, rfl⟩, _, mem_jets_curlTangle.2 ⟨1 / 4, hm1, rfl⟩,
      ?_, ⟨?_, ?_⟩, ?_⟩
    · show proj (curlArc true true (3 / 4)) = (5 / 4, 1 / 2)
      rw [(curlArc_cross true).2]
      rfl
    · show proj (curlArc true true (3 / 4)) = proj (curlArc true true (1 / 4))
      rw [(curlArc_cross true).1, (curlArc_cross true).2]
      rfl
    · show (curlArc true true (3 / 4)).2.1 < (curlArc true true (1 / 4)).2.1
      rw [(curlArc_cross true).1, (curlArc_cross true).2]
      norm_num
    · show 0 < det2 (proj (deriv (curlArc true true) (3 / 4)))
        (proj (deriv (curlArc true true) (1 / 4)))
      rw [(deriv_curlArc_cross true).1, (deriv_curlArc_cross true).2]
      norm_num [det2]

/-- The part of the strand between the parameters `1/12` and `11/12`. -/
noncomputable def curlStrand (c pos : Bool) (u : ℝ) : ℝ × ℝ × ℝ :=
  curlArc c pos (1 / 12 + 5 / 6 * u)

/-- The part of the strand between the parameters `1/12` and `11/12` is a strand across the
rectangle `[1/2, 5/2] × [127/864, 737/864]`. -/
theorem curlStrand_isStrandIn (c pos : Bool) :
    ContinuousOn (curlStrand c pos) (Icc 0 1) ∧ InjOn (curlStrand c pos) (Icc 0 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1,
      proj (curlStrand c pos t) ∈ Ioo (1 / 2 : ℝ) (5 / 2) ×ˢ Ioo (127 / 864 : ℝ) (737 / 864)) ∧
    proj (curlStrand c pos 0) ∈ Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (127 / 864 : ℝ) (737 / 864) \
      Ioo (1 / 2 : ℝ) (5 / 2) ×ˢ Ioo (127 / 864 : ℝ) (737 / 864) ∧
    proj (curlStrand c pos 1) ∈ Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (127 / 864 : ℝ) (737 / 864) \
      Ioo (1 / 2 : ℝ) (5 / 2) ×ˢ Ioo (127 / 864 : ℝ) (737 / 864) := by
  have hcont : Continuous (curlStrand c pos) :=
    (curlArc_contDiff c pos).continuous.comp (by fun_prop)
  have e0 : Curve.curlZ c (1 / 12 + 5 / 6 * 0) = 127 / 864 := by
    rw [Curve.curlZ_of_le_or_ge c (Or.inl (by norm_num))]
    norm_num [Curve.curlZ_false]
  have e1 : Curve.curlZ c (1 / 12 + 5 / 6 * 1) = 737 / 864 := by
    rw [Curve.curlZ_of_le_or_ge c (Or.inr (by norm_num))]
    norm_num [Curve.curlZ_false]
  refine ⟨hcont.continuousOn, ?_, ?_, ?_, ?_⟩
  · intro u _ v _ h
    have := curlArc_injective c pos h
    linarith
  · intro u hu
    have h0 : 1 / 12 < 1 / 12 + 5 / 6 * u := by linarith [hu.1]
    have h1 : 1 / 12 + 5 / 6 * u < 11 / 12 := by linarith [hu.2]
    have hz := Curve.curlZ_mem_of_mem c h0 h1
    have hw : (1 / 12 + 5 / 6 * u - 1 / 2) ^ 2 < 1 / 4 := by nlinarith
    have hw0 : 0 ≤ (1 / 12 + 5 / 6 * u - 1 / 2) ^ 2 := sq_nonneg _
    exact ⟨⟨by simp only [curlStrand, curlArc, proj]; linarith,
      by simp only [curlStrand, curlArc, proj]; linarith⟩, hz⟩
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun h => ?_⟩
    · simp only [curlStrand, curlArc, proj]
      norm_num
    · simp only [curlStrand, curlArc, proj]
      norm_num
    · simp only [curlStrand, curlArc, proj, e0]
      norm_num
    · simp only [curlStrand, curlArc, proj, e0]
      norm_num
    · have h2 := h.2.1
      simp only [curlStrand, curlArc, proj, e0] at h2
      exact lt_irrefl _ h2
  · refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun h => ?_⟩
    · simp only [curlStrand, curlArc, proj]
      norm_num
    · simp only [curlStrand, curlArc, proj]
      norm_num
    · simp only [curlStrand, curlArc, proj, e1]
      norm_num
    · simp only [curlStrand, curlArc, proj, e1]
      norm_num
    · have h2 := h.2.2
      simp only [curlStrand, curlArc, proj, e1] at h2
      exact lt_irrefl _ h2

/-- Below the parameter `1/12` and above the parameter `11/12` the strand does not depend on
whether it has a curl. -/
theorem curlArc_agree (c c' pos : Bool) {t : ℝ} (h : t ≤ 1 / 12 ∨ 11 / 12 ≤ t) :
    curlArc c pos t = curlArc c' pos t := by
  simp only [curlArc, Curve.curlZ_of_le_or_ge c h, Curve.curlZ_of_le_or_ge c' h]

/-- The strands with and without curl start at the same point of the rectangle. -/
theorem curlStrand_zero (c c' pos : Bool) : curlStrand c pos 0 = curlStrand c' pos 0 :=
  curlArc_agree c c' pos (Or.inl (by norm_num))

/-- The strands with and without curl end at the same point of the rectangle. -/
theorem curlStrand_one (c c' pos : Bool) : curlStrand c pos 1 = curlStrand c' pos 1 :=
  curlArc_agree c c' pos (Or.inr (by norm_num))

/-- Over the rectangle `[1/2, 5/2] × [127/864, 737/864]` the tangle consists of the part of its
strand between the parameters `1/12` and `11/12`. -/
theorem curl_carrier_band (c pos : Bool) :
    (curlTangle c pos).carrier ∩
        proj ⁻¹' (Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (127 / 864 : ℝ) (737 / 864)) =
      curlStrand c pos '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨hp, hproj⟩
    obtain ⟨t, ht, rfl⟩ := mem_carrier_curlTangle.1 hp
    have hz : Curve.curlZ c t ∈ Icc (127 / 864 : ℝ) (737 / 864) := hproj.2
    have h0 : 1 / 12 ≤ t := by
      by_contra hlt
      push Not at hlt
      have h1 := Curve.curlZ_false_lt hlt
      rw [← Curve.curlZ_of_le_or_ge c (Or.inl hlt.le), Curve.curlZ_false_values.1] at h1
      linarith [hz.1]
    have h1 : t ≤ 11 / 12 := by
      by_contra hlt
      push Not at hlt
      have h1 := Curve.curlZ_false_lt hlt
      rw [← Curve.curlZ_of_le_or_ge c (Or.inr hlt.le), Curve.curlZ_false_values.2.1] at h1
      linarith [hz.2]
    refine ⟨(t - 1 / 12) * (6 / 5), ⟨by linarith, by linarith⟩, ?_⟩
    show curlArc c pos (1 / 12 + 5 / 6 * ((t - 1 / 12) * (6 / 5))) = curlArc c pos t
    congr 1
    ring
  · rintro ⟨u, hu, rfl⟩
    have h0 : 1 / 12 ≤ 1 / 12 + 5 / 6 * u := by linarith [hu.1]
    have h1 : 1 / 12 + 5 / 6 * u ≤ 11 / 12 := by linarith [hu.2]
    have hz := Curve.curlZ_mem_Icc c h0 h1
    have hw : (1 / 12 + 5 / 6 * u - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hw0 : 0 ≤ (1 / 12 + 5 / 6 * u - 1 / 2) ^ 2 := sq_nonneg _
    refine ⟨mem_carrier_curlTangle.2 ⟨_, ⟨by linarith, by linarith⟩, rfl⟩, ⟨?_, ?_⟩, hz⟩
    · simp only [curlStrand, curlArc, proj]
      linarith
    · simp only [curlStrand, curlArc, proj]
      linarith

/-- Away from the open rectangle `(1/2, 5/2) × (127/864, 737/864)` the tangle does not depend on
whether its strand has a curl. -/
theorem curl_carrier_diff (c c' pos : Bool) :
    (curlTangle c pos).carrier \
        proj ⁻¹' (Ioo (1 / 2 : ℝ) (5 / 2) ×ˢ Ioo (127 / 864 : ℝ) (737 / 864)) =
      (curlTangle c' pos).carrier \
        proj ⁻¹' (Ioo (1 / 2 : ℝ) (5 / 2) ×ˢ Ioo (127 / 864 : ℝ) (737 / 864)) := by
  have key : ∀ c c' : Bool,
      (curlTangle c pos).carrier \
          proj ⁻¹' (Ioo (1 / 2 : ℝ) (5 / 2) ×ˢ Ioo (127 / 864 : ℝ) (737 / 864)) ⊆
        (curlTangle c' pos).carrier \
          proj ⁻¹' (Ioo (1 / 2 : ℝ) (5 / 2) ×ˢ Ioo (127 / 864 : ℝ) (737 / 864)) := by
    rintro c c' p ⟨hp, hout⟩
    obtain ⟨t, ht, rfl⟩ := mem_carrier_curlTangle.1 hp
    have hn : t ≤ 1 / 12 ∨ 11 / 12 ≤ t := by
      by_contra hcon
      push Not at hcon
      apply hout
      have hw : (t - 1 / 2) ^ 2 < 1 / 4 := by nlinarith [hcon.1, hcon.2]
      have hw0 : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
      exact ⟨⟨by simp only [curlArc, proj]; linarith, by simp only [curlArc, proj]; linarith⟩,
        Curve.curlZ_mem_of_mem c hcon.1 hcon.2⟩
    refine ⟨?_, hout⟩
    rw [curlArc_agree c c' pos hn]
    exact mem_carrier_curlTangle.2 ⟨t, ht, rfl⟩
  exact Subset.antisymm (key c c') (key c' c)

/-- The rectangle `[1/2, 5/2] × [127/864, 737/864]` lies in the open strip onto which the open box
of width `3` and height `1` projects. -/
theorem curl_rect_subset_strip :
    Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (127 / 864 : ℝ) (737 / 864) ⊆
      Ioo (0 : ℝ) 3 ×ˢ Ioo (0 : ℝ) 1 := by
  rintro q ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The double point of the curl lies in the open rectangle
`(1/2, 5/2) × (127/864, 737/864)`. -/
theorem curl_cross_mem :
    ((5 / 4, 1 / 2) : ℝ × ℝ) ∈ Ioo (1 / 2 : ℝ) (5 / 2) ×ˢ Ioo (127 / 864 : ℝ) (737 / 864) :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The double point of the curl lies in the rectangle `[1/2, 5/2] × [127/864, 737/864]`. -/
theorem curl_cross_mem_rect :
    ((5 / 4, 1 / 2) : ℝ × ℝ) ∈ Icc (1 / 2 : ℝ) (5 / 2) ×ˢ Icc (127 / 864 : ℝ) (737 / 864) :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end TangleB
