import Canon.Lemmas.SharedLemmasB.SkeinArcs

/-!
# The strips of the pictures of the skein relation

In a chart of the cube where a framed link is one of the three pictures of the skein relation, and
where the four ends of the picture are cross-sections of its annuli, the two strips of the picture
are the parts of the annuli over two arcs.

## Main statements

* `SharedLemmasB.fibreClause_crossing`, `SharedLemmasB.fibreClause_aSmoothing`,
  `SharedLemmasB.fibreClause_bSmoothing`: the condition on fibres for the crossing and for its two
  smoothings.
-/

open Set Topology unitInterval

noncomputable section

namespace SharedLemmasB

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Parametrised strips.**  A strip of a picture in the cube, given by a continuous map `G` of a
square, whose two ends lie in the side faces of the cube, is the part of an annulus over an arc as
soon as its ends are cross-sections of annuli. -/
theorem exists_bandOnto_of_param (L : FramedLink M) {β : C(SkeinCube, M)}
    (hβ : Function.Injective β)
    (hβo : ∀ W : Set SkeinCube, IsOpen W →
      (∀ p ∈ W, |p.1.1| < 1 ∧ |p.1.2.1| < 1 ∧ |p.1.2.2| < 1) → IsOpen (β '' W))
    {S S' E E' : Set SkeinCube} (hL : β ⁻¹' L.ribbon = S ∪ S') (hS' : IsClosed S')
    (hd : Disjoint S S') (hEE' : Disjoint E E') {G : ℝ × ℝ → ℝ × ℝ × ℝ} (hG : Continuous G)
    (hGS : Subtype.val '' S = G '' (Icc (-1) 1 ×ˢ Icc (-1) 1))
    (hGE : Subtype.val '' E = G '' ({-1} ×ˢ Icc (-1) 1))
    (hGE' : Subtype.val '' E' = G '' ({1} ×ˢ Icc (-1) 1))
    (hGu : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |(G (t, s)).1| < 1)
    (hEu : ∀ p ∈ E ∪ E', |p.1.1| = 1) (hS : ∀ p ∈ S, |p.1.2.1| < 1 ∧ |p.1.2.2| < 1)
    (hE : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' E)
    (hE' : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' E') :
    ∃ b ∈ L.bands, Kauffman.BandOnto L.ribbonMap β b S E E' := by
  have hval := Subtype.val_injective (p := fun p => p ∈ Icc (-1 : ℝ × ℝ × ℝ) 1)
  have hIcc : (Icc (-1 : ℝ) 1) = {-1} ∪ ({1} ∪ Ioo (-1) 1) := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1.eq_or_lt with h | h1
      · exact Or.inl h.symm
      rcases h2.eq_or_lt with h | h2
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · rintro (rfl | rfl | h)
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨by norm_num, le_rfl⟩
      · exact ⟨h.1.le, h.2.le⟩
  have hsplit : Subtype.val '' S = Subtype.val '' (E ∪ E') ∪ G '' (Ioo (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [hGS, image_union, hGE, hGE', ← image_union, ← image_union, ← union_prod, ← union_prod,
      union_assoc, ← hIcc]
  have hES : E ∪ E' ⊆ S := by
    rw [← image_subset_image_iff hval, hsplit]
    exact subset_union_left
  have hint : Subtype.val '' (S \ (E ∪ E')) = G '' (Ioo (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [image_sdiff hval, hsplit, union_sdiff_left, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ ⟨p, hp, hpG⟩
    have h1 := hGu t ht s hs
    rw [← hpG, hEu p hp] at h1
    exact lt_irrefl _ h1
  have hclosed : IsClosed S := by
    rw [← preimage_image_eq S hval, hGS]
    exact ((isCompact_Icc.prod isCompact_Icc).image hG).isClosed.preimage continuous_subtype_val
  have hconn : IsPreconnected (S \ (E ∪ E')) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hint]
    exact (isPreconnected_Ioo.prod isPreconnected_Icc).image _ hG.continuousOn
  -- the ends lie in the closure of the open strip
  have hend : ∀ (E₀ : Set SkeinCube) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      Subtype.val '' E₀ = G '' ({t} ×ˢ Icc (-1) 1) →
      ∃ p ∈ E₀, p ∈ closure (S \ (E ∪ E')) := by
    intro E₀ t ht h
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨p, hp, hpG⟩ : G (t, 0) ∈ Subtype.val '' E₀ := h ▸ ⟨(t, 0), ⟨rfl, h0⟩, rfl⟩
    refine ⟨p, hp, closure_subtype.2 ?_⟩
    rw [hint, hpG]
    refine image_closure_subset_closure_image hG ⟨(t, 0), ?_, rfl⟩
    rw [closure_prod_eq, closure_Ioo (by norm_num), closure_Icc]
    exact ⟨ht, h0⟩
  -- an open set which meets the link in the open strip
  have hO : IsOpen (β '' ({p | |p.1.1| < 1 ∧ |p.1.2.1| < 1 ∧ |p.1.2.2| < 1} ∩ S'ᶜ)) := by
    refine hβo _ (IsOpen.inter ?_ hS'.isOpen_compl) fun p hp => hp.1
    have h1 : Continuous fun p : SkeinCube => |p.1.1| := by fun_prop
    have h2 : Continuous fun p : SkeinCube => |p.1.2.1| := by fun_prop
    have h3 : Continuous fun p : SkeinCube => |p.1.2.2| := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter
      ((isOpen_lt h2 continuous_const).inter (isOpen_lt h3 continuous_const))
  refine exists_bandOnto L hβ hclosed hES hEE' ?_ hconn hO ?_ hE hE'
    (hend E (-1) ⟨le_rfl, by norm_num⟩ hGE) (hend E' 1 ⟨by norm_num, le_rfl⟩ hGE')
  · rintro _ ⟨p, hp, rfl⟩
    have : p ∈ β ⁻¹' L.ribbon := hL ▸ Or.inl hp
    exact this
  · ext x
    constructor
    · rintro ⟨⟨p, ⟨hp, hpS'⟩, rfl⟩, hx⟩
      have hpS : p ∈ S ∪ S' := hL ▸ hx
      refine ⟨p, ⟨hpS.resolve_right hpS', fun h => ?_⟩, rfl⟩
      have := hp.1
      rw [hEu p h] at this
      exact lt_irrefl _ this
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, hpG⟩ : p.1 ∈ G '' (Ioo (-1) 1 ×ˢ Icc (-1) 1) := hint ▸ ⟨p, hp, rfl⟩
      have hpL : p ∈ β ⁻¹' L.ribbon := hL ▸ Or.inl hp.1
      exact ⟨⟨p, ⟨⟨hpG ▸ hGu t ht s hs, hS p hp.1⟩, fun h => hd.le_bot ⟨hp.1, h⟩⟩, rfl⟩, hpL⟩

/-- A part of the cube is parametrised by a map of a square. -/
theorem val_image_eq {S : Set SkeinCube} {G : ℝ × ℝ → ℝ × ℝ × ℝ} {R : Set (ℝ × ℝ)}
    (h₁ : ∀ q ∈ R, ∃ h : G q ∈ Icc (-1 : ℝ × ℝ × ℝ) 1, (⟨G q, h⟩ : SkeinCube) ∈ S)
    (h₂ : ∀ p ∈ S, ∃ q ∈ R, G q = p.1) : Subtype.val '' S = G '' R := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact h₂ p hp
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h, hS⟩ := h₁ q hq
    exact ⟨_, hS, rfl⟩

/-- A point lies in the cube when its coordinates have absolute value at most one. -/
theorem mem_cube_of_abs {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    ((x, y, z) : ℝ × ℝ × ℝ) ∈ Icc (-1 : ℝ × ℝ × ℝ) 1 :=
  ⟨⟨(abs_le.1 hx).1, (abs_le.1 hy).1, (abs_le.1 hz).1⟩, (abs_le.1 hx).2, (abs_le.1 hy).2,
    (abs_le.1 hz).2⟩

/-- The end of a strip, parametrised. -/
theorem val_image_endSeg {c y₀ e : ℝ} (hc : |c| ≤ 1) (hy : |y₀| ≤ 1 / 2) (he : |e| = 1)
    {G : ℝ × ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hG : ∀ s, G (t, s) = (c, y₀ + e * s / 8, 0)) :
    Subtype.val '' Kauffman.endSeg c y₀ = G '' ({t} ×ˢ Icc (-1) 1) := by
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  have hes : ∀ s : ℝ, |s| ≤ 1 → |e * s / 8| ≤ 1 / 8 := fun s hs => by
    rw [abs_div, abs_mul, he, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith
  refine val_image_eq ?_ ?_
  · rintro ⟨t', s⟩ ⟨rfl, hs⟩
    have h := hes s (abs_le.2 hs)
    rw [hG]
    refine ⟨mem_cube_of_abs hc ((abs_add_le _ _).trans (by linarith)) (by norm_num), rfl, ?_, rfl⟩
    show |y₀ + e * s / 8 - y₀| ≤ 1 / 8
    rwa [add_sub_cancel_left]
  · rintro ⟨⟨x, y, z⟩, hp⟩ ⟨h1, h2, h3⟩
    have h1' : x = c := h1
    have h2' : |y - y₀| ≤ 1 / 8 := h2
    have h3' : z = 0 := h3
    refine ⟨(t, e * (8 * (y - y₀))), ⟨rfl, abs_le.1 ?_⟩, ?_⟩
    · rw [abs_mul, he, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    · rw [hG]
      refine Prod.ext h1'.symm (Prod.ext ?_ h3'.symm)
      show y₀ + e * (e * (8 * (y - y₀))) / 8 = y
      rw [← mul_assoc, hee]
      ring

/-- A parametrised part of the cube is closed. -/
theorem isClosed_of_val_image_eq {S : Set SkeinCube} {G : ℝ × ℝ → ℝ × ℝ × ℝ} (hG : Continuous G)
    (h : Subtype.val '' S = G '' (Icc (-1) 1 ×ˢ Icc (-1) 1)) : IsClosed S := by
  rw [← preimage_image_eq S Subtype.val_injective, h]
  exact ((isCompact_Icc.prod isCompact_Icc).image hG).isClosed.preimage continuous_subtype_val

/-- The ends of the strips lie in the side faces of the cube. -/
theorem abs_eq_one_of_mem_endSeg {c y₀ : ℝ} (hc : |c| = 1) {p : SkeinCube}
    (hp : p ∈ Kauffman.endSeg c y₀) : |p.1.1| = 1 := by
  rw [hp.1, hc]

/-- Different ends are disjoint. -/
theorem disjoint_endSeg {c c' y₀ y₀' : ℝ} (h : c ≠ c' ∨ 1 / 4 < |y₀ - y₀'|) :
    Disjoint (Kauffman.endSeg c y₀) (Kauffman.endSeg c' y₀') := by
  rw [Set.disjoint_left]
  rintro p ⟨h1, h2, -⟩ ⟨h1', h2', -⟩
  rcases h with h | h
  · exact h (h1.symm.trans h1')
  · have := abs_sub_le y₀ p.1.2.1 y₀'
    rw [abs_sub_comm y₀ p.1.2.1] at this
    linarith

section Crossing

/-- The strands of a crossing are disjoint. -/
theorem disjoint_overStrip_underStrip : Disjoint Kauffman.overStrip Kauffman.underStrip := by
  rw [Set.disjoint_left]
  rintro ⟨⟨x, y, z⟩, hp⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
  have h1' : |y - x / 2| ≤ 1 / 8 := h1
  have h2' : z = (1 - |x|) / 2 := h2
  have h3' : |y + x / 2| ≤ 1 / 8 := h3
  have h4' : z = -((1 - |x|) / 2) := h4
  have hx : |x| = 1 := by linarith
  obtain ⟨a1, a2⟩ := abs_le.1 h1'
  obtain ⟨b1, b2⟩ := abs_le.1 h3'
  rcases abs_eq (zero_le_one) |>.1 hx with rfl | rfl <;> linarith

/-- The upper strand of a crossing, parametrised. -/
theorem val_image_overStrip : Subtype.val '' Kauffman.overStrip =
    (fun q : ℝ × ℝ => (q.1, q.1 / 2 + q.2 / 8, (1 - |q.1|) / 2)) ''
      (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  refine val_image_eq ?_ ?_
  · rintro ⟨t, s⟩ ⟨ht, hs⟩
    have ht' : |t| ≤ 1 := abs_le.2 ht
    have h1 := abs_le.1 ht'
    refine ⟨mem_cube_of_abs ht' (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩), ?_, rfl⟩
    · linarith [hs.1]
    · linarith [hs.2]
    · linarith
    · linarith [abs_nonneg t]
    · show |t / 2 + s / 8 - t / 2| ≤ 1 / 8
      rw [add_sub_cancel_left]
      exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨⟨x, y, z⟩, hp⟩ ⟨h1, h2⟩
    have h1' : |y - x / 2| ≤ 1 / 8 := h1
    obtain ⟨a1, a2⟩ := abs_le.1 h1'
    refine ⟨(x, 8 * (y - x / 2)), ⟨⟨hp.1.1, hp.2.1⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ h2.symm)
    show x / 2 + 8 * (y - x / 2) / 8 = y
    ring

/-- The lower strand of a crossing, parametrised. -/
theorem val_image_underStrip : Subtype.val '' Kauffman.underStrip =
    (fun q : ℝ × ℝ => (q.1, -(q.1 / 2) + q.2 / 8, -((1 - |q.1|) / 2))) ''
      (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  refine val_image_eq ?_ ?_
  · rintro ⟨t, s⟩ ⟨ht, hs⟩
    have ht' : |t| ≤ 1 := abs_le.2 ht
    have h1 := abs_le.1 ht'
    refine ⟨mem_cube_of_abs ht' (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩), ?_, rfl⟩
    · linarith [hs.1]
    · linarith [hs.2]
    · linarith [abs_nonneg t]
    · linarith
    · show |-(t / 2) + s / 8 + t / 2| ≤ 1 / 8
      rw [show -(t / 2) + s / 8 + t / 2 = s / 8 by ring]
      exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨⟨x, y, z⟩, hp⟩ ⟨h1, h2⟩
    have h1' : |y + x / 2| ≤ 1 / 8 := h1
    obtain ⟨a1, a2⟩ := abs_le.1 h1'
    refine ⟨(x, 8 * (y + x / 2)), ⟨⟨hp.1.1, hp.2.1⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ h2.symm)
    show -(x / 2) + 8 * (y + x / 2) / 8 = y
    ring

end Crossing

section Smoothings

/-- A straight strip of the second smoothing, parametrised. -/
theorem val_image_straightBand {c : ℝ} (hc : |c| ≤ 1 / 2) :
    Subtype.val '' {p : SkeinCube | p.1.2.2 = 0 ∧ |p.1.2.1 - c| ≤ 1 / 8} =
      (fun q : ℝ × ℝ => (q.1, c + q.2 / 8, 0)) '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  refine val_image_eq ?_ ?_
  · rintro ⟨t, s⟩ ⟨ht, hs⟩
    refine ⟨mem_cube_of_abs (abs_le.2 ht) (abs_le.2 ⟨?_, ?_⟩) (by norm_num), rfl, ?_⟩
    · linarith [hs.1]
    · linarith [hs.2]
    · show |c + s / 8 - c| ≤ 1 / 8
      rw [add_sub_cancel_left]
      exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨⟨x, y, z⟩, hp⟩ ⟨h1, h2⟩
    have h2' : |y - c| ≤ 1 / 8 := h2
    obtain ⟨a1, a2⟩ := abs_le.1 h2'
    refine ⟨(x, 8 * (y - c)), ⟨⟨hp.1.1, hp.2.1⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ h1.symm)
    show c + 8 * (y - c) / 8 = y
    ring

/-- The parametrisation of the two caps of the first smoothing: the strip runs along the three
sides of half a square. -/
def capMap (e : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (e * (1 - (1 / 2 + q.2 / 8) * min 1 (2 - 2 * |q.1|)),
    (1 / 2 + q.2 / 8) * max (-1) (min 1 (2 * q.1)), 0)

/-- The parametrisation of the caps is continuous. -/
theorem continuous_capMap (e : ℝ) : Continuous (capMap e) := by
  unfold capMap
  fun_prop

/-- A cap of the first smoothing, parametrised. -/
theorem val_image_cap {e : ℝ} (he : |e| = 1) :
    Subtype.val '' (Kauffman.aSmoothingRibbon ∩ {p | 0 ≤ e * p.1.1}) =
      capMap e '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  refine val_image_eq ?_ ?_
  · rintro ⟨t, s⟩ ⟨ht, hs⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / 2 + s / 8 := ⟨_, rfl⟩
    have hr1 : 3 / 8 ≤ r := by linarith [hs.1]
    have hr2 : r ≤ 5 / 8 := by linarith [hs.2]
    have ht' : |t| ≤ 1 := abs_le.2 ht
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (2 - 2 * |t|) := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = max (-1) (min 1 (2 * t)) := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := hc ▸ le_min zero_le_one (by linarith)
    have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
    have hd1 : |d| ≤ 1 := abs_le.2 ⟨hd ▸ le_max_left _ _,
      hd ▸ max_le (by norm_num) (min_le_left _ _)⟩
    have hcd : c < 1 → |d| = 1 := fun h => by
      have h1 : 1 / 2 < |t| := by
        by_contra hcon
        rw [hc, min_eq_left (by linarith)] at h
        exact lt_irrefl _ h
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at h1
        rw [hd, min_eq_left (by linarith), max_eq_right (by norm_num), abs_one]
      · rw [abs_of_nonpos h0] at h1
        rw [hd, min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_one]
    have hrc0 : 0 ≤ r * c := by positivity
    have hrc1 : r * c ≤ 5 / 8 := by nlinarith
    have hx : |e * (1 - r * c)| = 1 - r * c := by
      rw [abs_mul, he, one_mul, abs_of_nonneg (by linarith)]
    have hy : |r * d| = r * |d| := by rw [abs_mul, abs_of_pos (by linarith)]
    have hy1 : |r * d| ≤ 5 / 8 := by
      rw [hy]
      nlinarith [abs_nonneg d]
    have key : capMap e (t, s) = (e * (1 - r * c), r * d, 0) := by
      rw [capMap, hr, hc, hd]
    rw [key]
    refine ⟨mem_cube_of_abs (by rw [hx]; linarith) (by linarith) (by norm_num),
      ⟨rfl, ?_, hy1, ?_⟩, ?_⟩
    · show 3 / 8 ≤ |e * (1 - r * c)|
      rw [hx]
      linarith
    · show ¬ (5 / 8 < |e * (1 - r * c)| ∧ |r * d| < 3 / 8)
      rintro ⟨h1, h2⟩
      rw [hx] at h1
      have h3 : c < 1 := by
        by_contra hcon
        have : c = 1 := le_antisymm hc1 (not_lt.1 hcon)
        rw [this, mul_one] at h1
        linarith
      rw [hy, hcd h3, mul_one] at h2
      linarith
    · show 0 ≤ e * (e * (1 - r * c))
      rw [← mul_assoc, hee]
      linarith
  · rintro ⟨⟨x, y, z⟩, hp⟩ ⟨⟨h1, h2, h3, h4⟩, h5⟩
    have h2' : 3 / 8 ≤ |x| := h2
    have h3' : |y| ≤ 5 / 8 := h3
    have h4' : ¬ (5 / 8 < |x| ∧ |y| < 3 / 8) := h4
    have h5' : 0 ≤ e * x := h5
    have hx1 : |x| ≤ 1 := abs_le.2 ⟨hp.1.1, hp.2.1⟩
    have hxe : e * x = |x| := by rw [← abs_of_nonneg h5', abs_mul, he, one_mul]
    have hex : e * |x| = x := by rw [← hxe, ← mul_assoc, hee, one_mul]
    -- it suffices to find the parameters of the point on its half square
    suffices h : ∃ r t : ℝ, 3 / 8 ≤ r ∧ r ≤ 5 / 8 ∧ |t| ≤ 1 ∧ r * min 1 (2 - 2 * |t|) = 1 - |x| ∧
        r * max (-1) (min 1 (2 * t)) = y by
      obtain ⟨r, t, hr1, hr2, ht, hrx, hry⟩ := h
      refine ⟨(t, 8 * (r - 1 / 2)), ⟨abs_le.1 ht, ⟨by linarith, by linarith⟩⟩, ?_⟩
      have hr : 1 / 2 + 8 * (r - 1 / 2) / 8 = r := by ring
      rw [capMap]
      simp only [hr]
      refine Prod.ext ?_ (Prod.ext hry h1.symm)
      show e * (1 - r * min 1 (2 - 2 * |t|)) = x
      rw [hrx, sub_sub_cancel, hex]
    rcases le_total |y| (1 - |x|) with h | h
    · have hp0 : 3 / 8 ≤ 1 - |x| := by
        by_contra hcon
        exact h4' ⟨by linarith, by linarith⟩
      have hp0' : (0 : ℝ) < 1 - |x| := by linarith
      have hq : |y / (1 - |x|)| ≤ 1 := by
        rw [abs_div, abs_of_pos hp0', div_le_one hp0']
        exact h
      have hq2 : |y / (1 - |x|) / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      refine ⟨1 - |x|, y / (1 - |x|) / 2, hp0, by linarith, by linarith, ?_, ?_⟩
      · rw [min_eq_left (by linarith), mul_one]
      · rw [mul_div_cancel₀ _ (two_ne_zero), min_eq_right (abs_le.1 hq).2,
          max_eq_right (abs_le.1 hq).1, mul_div_cancel₀ _ hp0'.ne']
    · have hy0 : 3 / 8 ≤ |y| := by
        by_contra hcon
        exact h4' ⟨by linarith, by linarith⟩
      have hy0' : 0 < |y| := by linarith
      have hq1 : (1 - |x|) / |y| ≤ 1 := (div_le_one hy0').2 h
      have hq0 : 0 ≤ (1 - |x|) / |y| := div_nonneg (by linarith) hy0'.le
      obtain ⟨ε, hε, hεy⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ |y| * ε = y := by
        rcases le_total 0 y with h0 | h0
        · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h0, mul_one]⟩
        · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h0]; ring⟩
      have hεt : |ε * (1 - (1 - |x|) / |y| / 2)| = 1 - (1 - |x|) / |y| / 2 := by
        have : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
        rw [abs_mul, this, one_mul, abs_of_nonneg (by linarith)]
      refine ⟨|y|, ε * (1 - (1 - |x|) / |y| / 2), hy0, h3', by rw [hεt]; linarith, ?_, ?_⟩
      · rw [hεt, min_eq_right (by linarith)]
        field_simp
        ring
      · have hmax : max (-1) (min 1 (2 * (ε * (1 - (1 - |x|) / |y| / 2)))) = ε := by
          rcases hε with rfl | rfl
          · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
          · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hmax, hεy]

end Smoothings

/-- In a chart of the cube where a framed link is the crossing and the four ends are cross-sections
of its annuli, the condition on fibres of the skein relation holds. -/
theorem fibreClause_crossing (L : FramedLink M) {β : C(SkeinCube, M)}
    (hβ : Function.Injective β)
    (hβo : ∀ W : Set SkeinCube, IsOpen W →
      (∀ p ∈ W, |p.1.1| < 1 ∧ |p.1.2.1| < 1 ∧ |p.1.2.2| < 1) → IsOpen (β '' W))
    (hL : β ⁻¹' L.ribbon = Kauffman.crossingRibbon)
    (hSW : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endSW)
    (hNE : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endNE)
    (hNW : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endNW)
    (hSE : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endSE) :
    Kauffman.FibreClause L.ribbonMap L.bands β Kauffman.overStrip Kauffman.endSW Kauffman.endNE
      Kauffman.underStrip Kauffman.endNW Kauffman.endSE := by
  have hL' : β ⁻¹' L.ribbon = Kauffman.overStrip ∪ Kauffman.underStrip := hL
  have hd := disjoint_overStrip_underStrip
  have hG₁ : Continuous fun q : ℝ × ℝ => (q.1, q.1 / 2 + q.2 / 8, (1 - |q.1|) / 2) := by fun_prop
  have hG₂ : Continuous fun q : ℝ × ℝ => (q.1, -(q.1 / 2) + q.2 / 8, -((1 - |q.1|) / 2)) := by
    fun_prop
  have h1 : |(-1 : ℝ)| = 1 := by norm_num
  have hu : ∀ t ∈ Ioo (-1 : ℝ) 1, |t| < 1 := fun t ht => abs_lt.2 ht
  have hs : ∀ p : SkeinCube, ∀ e : ℝ, |e| = 1 → |p.1.2.1 - e * (p.1.1 / 2)| ≤ 1 / 8 →
      p.1.2.2 = e * ((1 - |p.1.1|) / 2) → |p.1.2.1| < 1 ∧ |p.1.2.2| < 1 := by
    rintro ⟨⟨x, y, z⟩, hp⟩ e he h2 h3
    have hx : |x| ≤ 1 := abs_le.2 ⟨hp.1.1, hp.2.1⟩
    have h2' : |y - e * (x / 2)| ≤ 1 / 8 := h2
    have h3' : z = e * ((1 - |x|) / 2) := h3
    constructor
    · show |y| < 1
      have := abs_add_le (y - e * (x / 2)) (e * (x / 2))
      rw [sub_add_cancel, abs_mul e, he, one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        at this
      linarith
    · show |z| < 1
      rw [h3', abs_mul, he, one_mul]
      exact abs_lt.2 ⟨by linarith, by linarith [abs_nonneg x]⟩
  refine fibreClause_of_bandOnto L hβ hL' hd ?_ ?_
  · refine exists_bandOnto_of_param L hβ hβo hL' (isClosed_of_val_image_eq hG₂ val_image_underStrip)
      hd (disjoint_endSeg (Or.inl (by norm_num))) hG₁ val_image_overStrip
      (val_image_endSeg (e := 1) h1.le (by norm_num) abs_one fun s => by norm_num)
      (val_image_endSeg (e := 1) abs_one.le (by norm_num) abs_one fun s => by norm_num)
      (fun t ht s _ => hu t ht) ?_ (fun p hp => hs p 1 abs_one ?_ ?_) hSW hNE
    · rintro p (hp | hp)
      · exact abs_eq_one_of_mem_endSeg h1 hp
      · exact abs_eq_one_of_mem_endSeg abs_one hp
    · rw [one_mul]
      exact hp.1
    · rw [one_mul]
      exact hp.2
  · refine exists_bandOnto_of_param L hβ hβo (hL'.trans (union_comm _ _))
      (isClosed_of_val_image_eq hG₁ val_image_overStrip)
      hd.symm (disjoint_endSeg (Or.inl (by norm_num))) hG₂ val_image_underStrip
      (val_image_endSeg (e := 1) h1.le (by norm_num) abs_one fun s => by norm_num)
      (val_image_endSeg (e := 1) abs_one.le (by norm_num) abs_one fun s => by norm_num)
      (fun t ht s _ => hu t ht) ?_ (fun p hp => hs p (-1) h1 ?_ ?_) hNW hSE
    · rintro p (hp | hp)
      · exact abs_eq_one_of_mem_endSeg h1 hp
      · exact abs_eq_one_of_mem_endSeg abs_one hp
    · rw [neg_one_mul, sub_neg_eq_add]
      exact hp.1
    · rw [neg_one_mul]
      exact hp.2

/-- In a chart of the cube where a framed link is the second smoothing and the four ends are
cross-sections of its annuli, the condition on fibres of the skein relation holds. -/
theorem fibreClause_bSmoothing (L : FramedLink M) {β : C(SkeinCube, M)}
    (hβ : Function.Injective β)
    (hβo : ∀ W : Set SkeinCube, IsOpen W →
      (∀ p ∈ W, |p.1.1| < 1 ∧ |p.1.2.1| < 1 ∧ |p.1.2.2| < 1) → IsOpen (β '' W))
    (hL : β ⁻¹' L.ribbon = Kauffman.bSmoothingRibbon)
    (hSW : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endSW)
    (hNE : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endNE)
    (hNW : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endNW)
    (hSE : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endSE) :
    Kauffman.FibreClause L.ribbonMap L.bands β Kauffman.bottomBand Kauffman.endSW Kauffman.endSE
      Kauffman.topBand Kauffman.endNW Kauffman.endNE := by
  have hb : Kauffman.bottomBand =
      {p : SkeinCube | p.1.2.2 = 0 ∧ |p.1.2.1 - (-(1 / 2))| ≤ 1 / 8} := by
    ext p
    show p.1.2.2 = 0 ∧ |p.1.2.1 + 1 / 2| ≤ 1 / 8 ↔
      p.1.2.2 = 0 ∧ |p.1.2.1 - (-(1 / 2))| ≤ 1 / 8
    rw [sub_neg_eq_add]
  have hL' : β ⁻¹' L.ribbon = Kauffman.bottomBand ∪ Kauffman.topBand := by
    rw [hL]
    ext p
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, Or.inr h2⟩
      · exact ⟨h1, Or.inl h2⟩
  have hd : Disjoint Kauffman.bottomBand Kauffman.topBand := by
    rw [Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨-, h2⟩
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]
  have hG : ∀ c : ℝ, Continuous fun q : ℝ × ℝ => (q.1, c + q.2 / 8, (0 : ℝ)) := fun c => by fun_prop
  have h1 : |(-1 : ℝ)| = 1 := by norm_num
  have hv₁ : Subtype.val '' Kauffman.bottomBand =
      (fun q : ℝ × ℝ => (q.1, -(1 / 2) + q.2 / 8, (0 : ℝ))) '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [hb]
    exact val_image_straightBand (by norm_num)
  have hv₂ : Subtype.val '' Kauffman.topBand =
      (fun q : ℝ × ℝ => (q.1, 1 / 2 + q.2 / 8, (0 : ℝ))) '' (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
    val_image_straightBand (by norm_num)
  refine fibreClause_of_bandOnto L hβ hL' hd ?_ ?_
  · refine exists_bandOnto_of_param L hβ hβo hL' (isClosed_of_val_image_eq (hG _) hv₂)
      hd (disjoint_endSeg (Or.inl (by norm_num))) (hG _) hv₁
      (val_image_endSeg (e := 1) h1.le (by norm_num) abs_one fun s => by norm_num)
      (val_image_endSeg (e := 1) abs_one.le (by norm_num) abs_one fun s => by norm_num)
      (fun t ht s _ => abs_lt.2 ht) ?_ ?_ hSW hSE
    · rintro p (hp | hp)
      · exact abs_eq_one_of_mem_endSeg h1 hp
      · exact abs_eq_one_of_mem_endSeg abs_one hp
    · rintro p ⟨h2, h3⟩
      exact ⟨abs_lt.2 ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩,
        by rw [h2]; norm_num⟩
  · refine exists_bandOnto_of_param L hβ hβo (hL'.trans (union_comm _ _))
      (isClosed_of_val_image_eq (hG _) hv₁)
      hd.symm (disjoint_endSeg (Or.inl (by norm_num))) (hG _) hv₂
      (val_image_endSeg (e := 1) h1.le (by norm_num) abs_one fun s => by norm_num)
      (val_image_endSeg (e := 1) abs_one.le (by norm_num) abs_one fun s => by norm_num)
      (fun t ht s _ => abs_lt.2 ht) ?_ ?_ hNW hNE
    · rintro p (hp | hp)
      · exact abs_eq_one_of_mem_endSeg h1 hp
      · exact abs_eq_one_of_mem_endSeg abs_one hp
    · rintro p ⟨h2, h3⟩
      exact ⟨abs_lt.2 ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩,
        by rw [h2]; norm_num⟩

/-- In a chart of the cube where a framed link is the first smoothing and the four ends are
cross-sections of its annuli, the condition on fibres of the skein relation holds. -/
theorem fibreClause_aSmoothing (L : FramedLink M) {β : C(SkeinCube, M)}
    (hβ : Function.Injective β)
    (hβo : ∀ W : Set SkeinCube, IsOpen W →
      (∀ p ∈ W, |p.1.1| < 1 ∧ |p.1.2.1| < 1 ∧ |p.1.2.2| < 1) → IsOpen (β '' W))
    (hL : β ⁻¹' L.ribbon = Kauffman.aSmoothingRibbon)
    (hSW : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endSW)
    (hNE : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endNE)
    (hNW : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endNW)
    (hSE : ∃ k α, L.ribbonMap '' L.arcFibre k α = β '' Kauffman.endSE) :
    Kauffman.FibreClause L.ribbonMap L.bands β Kauffman.leftCap Kauffman.endSW Kauffman.endNW
      Kauffman.rightCap Kauffman.endSE Kauffman.endNE := by
  have h1 : |(-1 : ℝ)| = 1 := by norm_num
  have hL' : β ⁻¹' L.ribbon = Kauffman.leftCap ∪ Kauffman.rightCap := by
    rw [hL, Kauffman.leftCap, Kauffman.rightCap, ← inter_union_distrib_left]
    refine (inter_eq_left.2 fun p _ => ?_).symm
    exact le_total p.1.1 0
  have hd : Disjoint Kauffman.leftCap Kauffman.rightCap := by
    rw [Set.disjoint_left]
    rintro p ⟨⟨-, h2, -⟩, h3⟩ ⟨-, h4⟩
    have h3' : p.1.1 ≤ 0 := h3
    have h4' : 0 ≤ p.1.1 := h4
    have h2' : 3 / 8 ≤ |p.1.1| := h2
    rw [le_antisymm h3' h4', abs_zero] at h2'
    norm_num at h2'
  have hv₁ : Subtype.val '' Kauffman.leftCap = capMap (-1) '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [← val_image_cap h1, Kauffman.leftCap]
    congr 2
    ext p
    show p.1.1 ≤ 0 ↔ 0 ≤ -1 * p.1.1
    constructor <;> intro h <;> linarith
  have hv₂ : Subtype.val '' Kauffman.rightCap = capMap 1 '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [← val_image_cap abs_one, Kauffman.rightCap]
    congr 2
    ext p
    show 0 ≤ p.1.1 ↔ 0 ≤ 1 * p.1.1
    rw [one_mul]
  have hu : ∀ e : ℝ, |e| = 1 → ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      |(capMap e (t, s)).1| < 1 := by
    intro e he t ht s hs
    have ht' : |t| < 1 := abs_lt.2 ht
    have hc0 : 0 < min 1 (2 - 2 * |t|) := lt_min one_pos (by linarith)
    have hc1 : min 1 (2 - 2 * |t|) ≤ 1 := min_le_left _ _
    show |e * (1 - (1 / 2 + s / 8) * min 1 (2 - 2 * |t|))| < 1
    rw [abs_mul, he, one_mul]
    exact abs_lt.2 ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hE : ∀ e s : ℝ, capMap e (-1, s) = (e, -(1 / 2) + -1 * s / 8, 0) := fun e s => by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show e * (1 - (1 / 2 + s / 8) * min 1 (2 - 2 * |(-1 : ℝ)|)) = e
      rw [h1]
      norm_num
    · show (1 / 2 + s / 8) * max (-1) (min 1 (2 * -1)) = -(1 / 2) + -1 * s / 8
      rw [min_eq_right (by norm_num), max_eq_left (by norm_num)]
      ring
  have hE' : ∀ e s : ℝ, capMap e (1, s) = (e, 1 / 2 + 1 * s / 8, 0) := fun e s => by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show e * (1 - (1 / 2 + s / 8) * min 1 (2 - 2 * |(1 : ℝ)|)) = e
      rw [abs_one]
      norm_num
    · show (1 / 2 + s / 8) * max (-1) (min 1 (2 * 1)) = 1 / 2 + 1 * s / 8
      rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]
      ring
  have hS : ∀ p ∈ Kauffman.aSmoothingRibbon, |p.1.2.1| < 1 ∧ |p.1.2.2| < 1 := by
    rintro p ⟨h2, -, h3, -⟩
    exact ⟨by linarith, by rw [h2]; norm_num⟩
  refine fibreClause_of_bandOnto L hβ hL' hd ?_ ?_
  · refine exists_bandOnto_of_param L hβ hβo hL'
      (isClosed_of_val_image_eq (continuous_capMap 1) hv₂)
      hd (disjoint_endSeg (Or.inr (by norm_num))) (continuous_capMap (-1)) hv₁
      (val_image_endSeg (e := -1) h1.le (by norm_num) h1 fun s => ?_)
      (val_image_endSeg (e := 1) h1.le (by norm_num) abs_one fun s => hE' _ s)
      (hu _ h1) ?_ (fun p hp => hS p hp.1) hSW hNW
    · rw [hE]
      norm_num
    · rintro p (hp | hp)
      · exact abs_eq_one_of_mem_endSeg h1 hp
      · exact abs_eq_one_of_mem_endSeg h1 hp
  · refine exists_bandOnto_of_param L hβ hβo (hL'.trans (union_comm _ _))
      (isClosed_of_val_image_eq (continuous_capMap (-1)) hv₁)
      hd.symm (disjoint_endSeg (Or.inr (by norm_num))) (continuous_capMap 1) hv₂
      (val_image_endSeg (e := -1) abs_one.le (by norm_num) h1 fun s => ?_)
      (val_image_endSeg (e := 1) abs_one.le (by norm_num) abs_one fun s => hE' _ s)
      (hu _ abs_one) ?_ (fun p hp => hS p hp.1) hSE hNE
    · rw [hE]
      norm_num
    · rintro p (hp | hp)
      · exact abs_eq_one_of_mem_endSeg abs_one hp
      · exact abs_eq_one_of_mem_endSeg abs_one hp

end SharedLemmasB
