/-
The part in a closed region of a family of bands crossing its frontier.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.BandGerm

/-!
# Families of bands cut by a closed region

Let a family of bands cross the frontier of a closed set `N` in finitely many intervals, each the
graph of a smooth time over the width, the cores changing sides at each of them.  Then the part of
the bands in `N` is a relative framed link of `N` ending at these intervals, and so is the part in
the closure of the complement, the intervals being run through the other way.

## Main definitions and results

* `Skein.IsFamilyCrossing`: the crossings of a family of bands with a frontier.
* `Skein.IsFamilyCrossing.compl`: the crossings seen from the other side.
* `Skein.IsFamilyCrossing.isRelLink_inter`: the part in the region is a relative framed link.
* `Skein.IsFamilyCrossing.exists_isRelLinkParam_inter`: its bands and rectangles.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {n k : ℕ} {b : Fin n → ℝ × ℝ → W} {N : Set W}

/-- The bands `b` meet the frontier of the closed set `N` in the intervals
`t ↦ b (i x) (κ x t, t)` alone, and at the `x`-th of them the core leaves `N` if `σ x = 1` and
enters it if `σ x = -1`. -/
structure IsFamilyCrossing (b : Fin n → ℝ × ℝ → W) (N : Set W) (i : Fin k → Fin n)
    (κ : Fin k → ℝ → ℝ) (σ : Fin k → ℝ) : Prop where
  isClosed : IsClosed N
  sign : ∀ x, σ x = 1 ∨ σ x = -1
  smooth : ∀ x, ContDiffOn ℝ ∞ (κ x) (Icc (-1) 1)
  frontier_iff : ∀ j s t, |t| ≤ 1 →
    (b j (s, t) ∈ frontier N ↔ ∃ x, i x = j ∧ ∃ m : ℤ, s = κ x t + m)
  separated : ∀ x y, i x = i y → ∀ t ∈ Icc (-1 : ℝ) 1, ∀ m : ℤ, κ x t = κ y t + m → x = y
  side : ∀ x, ∀ᶠ u in 𝓝[>] (0 : ℝ),
    b (i x) (κ x 0 + σ x * u, 0) ∉ N ∧ b (i x) (κ x 0 - σ x * u, 0) ∈ N

namespace IsFamilyCrossing

variable {i : Fin k → Fin n} {κ : Fin k → ℝ → ℝ} {σ : Fin k → ℝ}

/-- The crossing `y`, moved by `m` periods, is the first one after the crossing `x` on its band,
at the height zero. -/
def IsNext (i : Fin k → Fin n) (κ : Fin k → ℝ → ℝ) (x y : Fin k) (m : ℤ) : Prop :=
  i y = i x ∧ κ x 0 < κ y 0 + m ∧
    ∀ z (l : ℤ), i z = i x → κ x 0 < κ z 0 + l → κ y 0 + m ≤ κ z 0 + l

/-- The square mapped onto the gap between two crossings. -/
def gapMap (κ : Fin k → ℝ → ℝ) (x y : Fin k) (m : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (κ x p.2 + p.1 * (κ y p.2 + m - κ x p.2), p.2)

variable (h : IsFamilyCrossing b N i κ σ)
include h

omit [IsManifold I ∞ W] [T2Space W] in
/-- The order of two crossings is the same at every height. -/
theorem lt_of_lt_zero {x y : Fin k} (hxy : i x = i y) {m : ℤ} (h0 : κ x 0 < κ y 0 + m) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : κ x t < κ y t + m := by
  by_contra hn
  obtain ⟨u, hu, he⟩ := isPreconnected_Icc.intermediate_value₂
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) ht (h.smooth x).continuousOn
    ((h.smooth y).continuousOn.add continuousOn_const) h0.le (not_lt.1 hn)
  obtain rfl := h.separated x y hxy u hu m he
  linarith

omit [IsManifold I ∞ W] [T2Space W] in
/-- The order of two crossings at any height is that at height zero. -/
theorem lt_zero_of_lt {x y : Fin k} (hxy : i x = i y) {m : ℤ} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (h1 : κ x t < κ y t + m) : κ x 0 < κ y 0 + m := by
  rcases lt_trichotomy (κ x 0) (κ y 0 + m) with hlt | he | hgt
  · exact hlt
  · obtain rfl := h.separated x y hxy 0 (by norm_num) m he
    linarith
  · have := h.lt_of_lt_zero hxy.symm (m := -m)
      (by push_cast; linarith) ht
    push_cast at this
    linarith

omit h [IsManifold I ∞ W] [T2Space W] in
/-- Every crossing has a next one. -/
theorem exists_isNext (x : Fin k) : ∃ y m, IsNext i κ x y m := by
  classical
  set v : Fin k → ℝ := fun z => κ z 0 + (⌊κ x 0 - κ z 0⌋ + 1) with hv
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun z => i z = i x) v ⟨x, by simp⟩
  refine ⟨y, ⌊κ x 0 - κ y 0⌋ + 1, (Finset.mem_filter.1 hy).2, ?_, fun z l hz hl => ?_⟩
  · push_cast
    linarith [Int.lt_floor_add_one (κ x 0 - κ y 0)]
  · have h1 : ⌊κ x 0 - κ z 0⌋ + 1 ≤ l := Int.floor_lt.2 (by linarith)
    have h2 : ((⌊κ x 0 - κ z 0⌋ : ℤ) : ℝ) + 1 ≤ l := by exact_mod_cast h1
    have h3 : v y ≤ v z := hmin z (by simp [hz])
    simp only [hv] at h3
    push_cast
    linarith

variable {x y : Fin k} {m : ℤ}

omit [IsManifold I ∞ W] [T2Space W] in
/-- No band point strictly between consecutive crossings lies on the frontier. -/
theorem notMem_frontier_of_isNext (hn : IsNext i κ x y m) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Ioo (κ x t) (κ y t + m)) : b (i x) (s, t) ∉ frontier N := by
  intro hf
  obtain ⟨z, hz, l, rfl⟩ := (h.frontier_iff _ s t (abs_le.2 ht)).1 hf
  rcases (hn.2.2 z l hz (h.lt_zero_of_lt hz.symm ht hs.1)).eq_or_lt with he | hlt
  · obtain rfl := h.separated y z (hn.1.trans hz.symm) 0 (by norm_num) (l - m)
      (by push_cast; linarith)
    have hlm : (l : ℝ) = m := by linarith
    linarith [hs.2]
  · have := h.lt_of_lt_zero (hn.1.trans hz.symm) (m := l - m) (by push_cast; linarith) ht
    push_cast at this
    linarith [hs.2]

variable (hb : IsBandFamily I b)
include hb

omit [IsManifold I ∞ W] [T2Space W] in
/-- A connected part of a band away from the frontier is on one side of it. -/
theorem mapsTo_of_mapsTo_compl_frontier {j : Fin n} {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hf : MapsTo (b j) S (frontier N)ᶜ) :
    MapsTo (b j) S (interior N) ∨ MapsTo (b j) S Nᶜ := by
  have hsub : b j '' S ⊆ interior N ∪ Nᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hN : b j p ∈ N
    · exact Or.inl (by_contra fun hi => hf hp ⟨subset_closure hN, hi⟩)
    · exact Or.inr hN
  rcases ((hS.image _ (hb.1 j).continuous.continuousOn).subset_or_subset isOpen_interior
    h.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsub) with h1 | h1
  · exact Or.inl (mapsTo_iff_image_subset.2 h1)
  · exact Or.inr (mapsTo_iff_image_subset.2 h1)

omit [IsManifold I ∞ W] [T2Space W] in
/-- Consecutive crossings change sides in turn, and the gap after an entering crossing is
inside, that after a leaving one outside. -/
theorem sign_eq_neg_and_side_of_isNext (hn : IsNext i κ x y m) :
    σ y = -σ x ∧ ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Ioo (κ x t) (κ y t + m),
      (σ x = -1 → b (i x) (s, t) ∈ interior N) ∧ (σ x = 1 → b (i x) (s, t) ∉ N) := by
  set S := gapMap κ x y m '' (Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) with hSdef
  have hSmem : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Ioo (κ x t) (κ y t + m), (s, t) ∈ S := by
    intro t ht s hs
    have hlen : 0 < κ y t + m - κ x t := by linarith [hs.1, hs.2]
    refine ⟨((s - κ x t) / (κ y t + m - κ x t), t),
      ⟨⟨div_pos (by linarith [hs.1]) hlen, (div_lt_one hlen).2 (by linarith [hs.2])⟩, ht⟩, ?_⟩
    refine Prod.ext ?_ rfl
    show κ x t + (s - κ x t) / (κ y t + m - κ x t) * (κ y t + m - κ x t) = s
    rw [div_mul_cancel₀ _ hlen.ne']
    ring
  have hcx : ContinuousOn (fun p : ℝ × ℝ => κ x p.2) (Ioo 0 1 ×ˢ Icc (-1) 1) :=
    (h.smooth x).continuousOn.comp continuousOn_snd fun p hp => hp.2
  have hcy : ContinuousOn (fun p : ℝ × ℝ => κ y p.2) (Ioo 0 1 ×ˢ Icc (-1) 1) :=
    (h.smooth y).continuousOn.comp continuousOn_snd fun p hp => hp.2
  have hS : IsPreconnected S := (isPreconnected_Ioo.prod isPreconnected_Icc).image _
    ((hcx.add (continuousOn_fst.mul ((hcy.add continuousOn_const).sub hcx))).prodMk
      continuousOn_snd)
  have hf : MapsTo (b (i x)) S (frontier N)ᶜ := by
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    have hlen : 0 < κ y p.2 + m - κ x p.2 :=
      sub_pos.2 (h.lt_of_lt_zero hn.1.symm hn.2.1 hp2)
    refine h.notMem_frontier_of_isNext hn hp2 ⟨?_, ?_⟩
    · nlinarith [mul_pos hp1.1 hlen]
    · nlinarith [mul_pos (sub_pos.2 hp1.2) hlen]
  obtain ⟨u, ⟨hu, hux, huy⟩⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (sub_pos.2 hn.2.1)) ((h.side x).and (h.side y))).exists
  have hp : (κ x 0 + u, (0 : ℝ)) ∈ S :=
    hSmem 0 (by norm_num) _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hq : (κ y 0 + m - u, (0 : ℝ)) ∈ S :=
    hSmem 0 (by norm_num) _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hqy : b (i x) (κ y 0 + m - u, 0) = b (i y) (κ y 0 - u, 0) := by
    rw [show κ y 0 + m - u = κ y 0 - u + m by ring, apply_add_int_of_periodic (hb.2.1 _), hn.1]
  rcases h.mapsTo_of_mapsTo_compl_frontier hb hS hf with hin | hout
  · have hx : σ x = -1 := (h.sign x).resolve_left fun hx => by
      rw [hx, one_mul] at hux
      exact hux.1 (interior_subset (hin hp))
    have hy : σ y = 1 := (h.sign y).resolve_right fun hy => by
      rw [hy, neg_one_mul, ← sub_eq_add_neg] at huy
      exact huy.1 (interior_subset (hqy ▸ hin hq))
    exact ⟨by rw [hx, hy]; norm_num, fun t ht s hs => ⟨fun _ => hin (hSmem t ht s hs),
      fun h1 => absurd (hx.symm.trans h1) (by norm_num)⟩⟩
  · have hx : σ x = 1 := (h.sign x).resolve_right fun hx => by
      rw [hx, neg_one_mul, sub_neg_eq_add] at hux
      exact hout hp hux.2
    have hy : σ y = -1 := (h.sign y).resolve_left fun hy => by
      rw [hy, one_mul] at huy
      have := hout hq
      rw [hqy] at this
      exact this huy.2
    exact ⟨by rw [hx, hy], fun t ht s hs => ⟨fun h1 => absurd (hx.symm.trans h1) (by norm_num),
      fun _ => hout (hSmem t ht s hs)⟩⟩

omit hb [IsManifold I ∞ W] [T2Space W] in
/-- Taking the next crossing is a permutation: a crossing has just one predecessor. -/
theorem exists_next_bijective :
    ∃ (next : Fin k → Fin k) (l : Fin k → ℤ),
      (∀ x, IsNext i κ x (next x) (l x)) ∧ Bijective next := by
  choose next l hn using exists_isNext (i := i) (κ := κ)
  refine ⟨next, l, hn, Finite.injective_iff_bijective.1 fun a a' he => ?_⟩
  obtain ⟨hi, ha, hmin⟩ := hn a
  obtain ⟨hi', ha', hmin'⟩ := hn a'
  rw [← he] at hi' ha' hmin'
  have haa : i a = i a' := hi.symm.trans hi'
  rcases lt_trichotomy (κ a 0) (κ a' 0 + ((l a - l a' : ℤ) : ℝ)) with hlt | heq | hgt
  · have h1 := hmin a' _ haa.symm hlt
    push_cast at h1
    linarith
  · exact h.separated a a' haa 0 (by norm_num) _ heq
  · have h1 := hmin' a (l a' - l a) haa (by push_cast at hgt ⊢; linarith)
    push_cast at h1
    linarith

omit [IsManifold I ∞ W] [T2Space W] in
/-- Crossing points are limits of interior points of the region. -/
theorem mem_closure_interior (x : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    b (i x) (κ x t, t) ∈ closure (interior N) := by
  have key : ∀ {u v : Fin k} {l : ℤ}, IsNext i κ u v l → σ u = -1 →
      b (i u) (κ u t, t) ∈ closure (interior N) ∧ b (i v) (κ v t, t) ∈ closure (interior N) := by
    intro u v l hn hu
    have hlt := h.lt_of_lt_zero hn.1.symm hn.2.1 ht
    have hsub : (fun s => b (i u) (s, t)) '' Ioo (κ u t) (κ v t + l) ⊆ interior N := by
      rintro _ ⟨s, hs, rfl⟩
      exact ((h.sign_eq_neg_and_side_of_isNext hb hn).2 t ht s hs).1 hu
    have hc : (fun s => b (i u) (s, t)) '' Icc (κ u t) (κ v t + l) ⊆ closure (interior N) := by
      rw [← closure_Ioo hlt.ne]
      exact (image_closure_subset_closure_image
        ((hb.1 (i u)).continuous.comp (continuous_id.prodMk continuous_const))).trans
          (closure_mono hsub)
    refine ⟨hc ⟨_, left_mem_Icc.2 hlt.le, rfl⟩, ?_⟩
    have := hc ⟨_, right_mem_Icc.2 hlt.le, rfl⟩
    beta_reduce at this
    rwa [show b (i u) (κ v t + l, t) = b (i v) (κ v t, t) by
      rw [apply_add_int_of_periodic (hb.2.1 _), hn.1]] at this
  obtain ⟨next, l, hn, hbij⟩ := h.exists_next_bijective
  rcases h.sign x with hx | hx
  · obtain ⟨u, rfl⟩ := hbij.2 x
    refine (key (hn u) ?_).2
    linarith [(h.sign_eq_neg_and_side_of_isNext hb (hn u)).1]
  · exact (key (hn x) hx).1

omit [IsManifold I ∞ W] [T2Space W] in
/-- The crossings seen from the closure of the complement. -/
theorem compl : IsFamilyCrossing b (closure Nᶜ) i κ (fun x => -σ x) := by
  refine ⟨isClosed_closure, fun x => by rcases h.sign x with hx | hx <;> simp [hx], h.smooth,
    fun j s t ht => ?_, h.separated, fun x => ?_⟩
  · constructor
    · intro hf
      exact (h.frontier_iff j s t ht).1 (frontier_compl N ▸ frontier_closure_subset hf)
    · rintro ⟨x, rfl, l, rfl⟩
      rw [apply_add_int_of_periodic (hb.2.1 _)]
      have hf : b (i x) (κ x t, t) ∈ frontier Nᶜ := by
        rw [frontier_compl]
        exact (h.frontier_iff _ _ _ ht).2 ⟨x, rfl, 0, by simp⟩
      refine ⟨subset_closure hf.1, fun hi => ?_⟩
      obtain ⟨z, hz, hzN⟩ := mem_closure_iff.1 (h.mem_closure_interior hb x (abs_le.1 ht)) _
        isOpen_interior hi
      have hzc : z ∈ closure Nᶜ := interior_subset hz
      rw [closure_compl] at hzc
      exact hzc hzN
  · obtain ⟨next, l, hn, hbij⟩ := h.exists_next_bijective
    have hins : ∀ᶠ u in 𝓝[>] (0 : ℝ), b (i x) (κ x 0 - σ x * u, 0) ∈ interior N := by
      rcases h.sign x with hx | hx
      · obtain ⟨v, rfl⟩ := hbij.2 x
        have hv : σ v = -1 := by linarith [(h.sign_eq_neg_and_side_of_isNext hb (hn v)).1]
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hn v).2.1)] with u hu
        have := ((h.sign_eq_neg_and_side_of_isNext hb (hn v)).2 0 (by norm_num)
          (κ (next v) 0 - u + l v) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1 hv
        rwa [apply_add_int_of_periodic (hb.2.1 _), ← (hn v).1, ← one_mul u, ← hx] at this
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hn x).2.1)] with u hu
        have := ((h.sign_eq_neg_and_side_of_isNext hb (hn x)).2 0 (by norm_num)
          (κ x 0 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).1 hx
        rwa [hx, neg_one_mul, sub_neg_eq_add]
    filter_upwards [h.side x, hins] with u hu hu'
    constructor
    · rw [neg_mul, ← sub_eq_add_neg, closure_compl]
      exact fun hc => hc hu'
    · rw [neg_mul, sub_neg_eq_add]
      exact subset_closure hu.1

/-- **The part of a family of bands in a region, parametrised**: some of the bands, and the
rectangles over the gaps from the entering crossings to the next ones. -/
theorem exists_isRelLinkParam_inter {ξ : Fin k → ℝ → W}
    (hξ : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, ξ x t = b (i x) (κ x (σ x * t), σ x * t)) :
    ∃ (n' m : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I N ξ b' a ∧ bandSet b ∩ N = bandSet b' ∪ arcSet a ∧
      (∀ q, ∃ j, b' q = b j) ∧ ∀ q, ∃ x y l, σ x = -1 ∧ IsNext i κ x y l ∧
        a q = fun p => b (i x) (gapMap κ x y l p) := by
  classical
  obtain ⟨next, l, hn, hbij⟩ := h.exists_next_bijective
  have hsgn := fun x => h.sign_eq_neg_and_side_of_isNext hb (hn x)
  have hfr : ∀ j, ∀ s t, |t| ≤ 1 → (b j (s, t) ∈ regionBoundary I N ↔ b j (s, t) ∈ frontier N) :=
    fun j s t ht => ⟨fun hp => hp.elim id fun hq => absurd hq.2
      ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hb.2.2.2.2 j s t ht)), Or.inl⟩
  -- the annuli
  let J := {j : Fin n // (∀ x, i x ≠ j) ∧ b j (0, 0) ∈ N}
  let eJ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hann : ∀ j : Fin n, (∀ x, i x ≠ j) → ∀ s₀ t₀, |t₀| ≤ 1 → b j (s₀, t₀) ∈ N →
      ∀ s t, |t| ≤ 1 → b j (s, t) ∈ interior N := by
    intro j hj s₀ t₀ ht₀ hN s t ht
    have hf : MapsTo (b j) (univ ×ˢ Icc (-1 : ℝ) 1) (frontier N)ᶜ := fun p hp hfp => by
      obtain ⟨x, hx, -⟩ := (h.frontier_iff j p.1 p.2 (abs_le.2 hp.2)).1 hfp
      exact hj x hx
    rcases h.mapsTo_of_mapsTo_compl_frontier hb (isPreconnected_univ.prod isPreconnected_Icc) hf
      with hin | hout
    · exact hin ⟨mem_univ s, abs_le.1 ht⟩
    · exact absurd hN (hout ⟨mem_univ s₀, abs_le.1 ht₀⟩)
  -- the rectangles
  let X := {x : Fin k // σ x = -1}
  let eX : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let g : Fin k → ℝ × ℝ → ℝ × ℝ := fun x => gapMap κ x (next x) (l x)
  let a : Fin (Fintype.card X) → ℝ × ℝ → W := fun q p => b (i (eX q).1) (g (eX q).1 p)
  have hlen : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < κ (next x) t + l x - κ x t := fun x t ht =>
    sub_pos.2 (h.lt_of_lt_zero (hn x).1.symm (hn x).2.1 ht)
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  have hgs : ∀ x, ContDiffOn ℝ ∞ (g x) R := fun x => by
    have h1 : ∀ z, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => κ z p.2) R := fun z =>
      (h.smooth z).comp contDiff_snd.contDiffOn fun p hp => hp.2
    exact ((h1 x).add (contDiff_fst.contDiffOn.mul
      (((h1 (next x)).add contDiffOn_const).sub (h1 x)))).prodMk contDiff_snd.contDiffOn
  have hgin : ∀ x, ∀ p ∈ R, (g x p).1 ∈ Icc (κ x p.2) (κ (next x) p.2 + l x) := fun x p hp =>
    ⟨by show κ x p.2 ≤ κ x p.2 + _; nlinarith [mul_nonneg hp.1.1 (hlen x _ hp.2).le],
      by show κ x p.2 + _ ≤ _; nlinarith [mul_nonneg (sub_nonneg.2 hp.1.2) (hlen x _ hp.2).le]⟩
  have hg01 : ∀ x, ∀ p ∈ R, ((g x p).1 = κ x p.2 ↔ p.1 = 0) ∧
      ((g x p).1 = κ (next x) p.2 + l x ↔ p.1 = 1) := by
    intro x p hp
    have hl := (hlen x p.2 hp.2).ne'
    have hg : (g x p).1 = κ x p.2 + p.1 * (κ (next x) p.2 + l x - κ x p.2) := rfl
    rw [hg]
    refine ⟨⟨fun e => ?_, fun e => by simp [e]⟩, ⟨fun e => ?_, fun e => by rw [e]; ring⟩⟩
    · exact (mul_eq_zero.1 (show p.1 * (κ (next x) p.2 + l x - κ x p.2) = 0 by linarith))
        |>.resolve_right hl
    · exact sub_eq_zero.1 ((mul_eq_zero.1
        (show (p.1 - 1) * (κ (next x) p.2 + l x - κ x p.2) = 0 by linarith)).resolve_right hl)
  have hR : UniqueDiffOn ℝ R :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hR0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (s, t) ∈ R := fun s hs t ht => ⟨hs, ht⟩
  refine ⟨Fintype.card J, Fintype.card X, fun q => b (eJ q).1, a,
    ⟨hb.reindex fun q q' e => eJ.injective (Subtype.ext e), fun q s t ht =>
      hann _ (eJ q).2.1 0 0 (by simp) (eJ q).2.2 s t ht,
      fun q => ?_, fun q p hp => ?_, fun q q' p hp p' hp' he => ?_, fun q q' s t ht p hp => ?_,
      fun q p hp => ?_, fun q => ?_, fun x => ?_⟩, ?_, fun q => ⟨_, rfl⟩,
    fun q => ⟨_, _, _, (eX q).2, hn _, rfl⟩⟩
  · exact (hb.1 _).comp_contMDiffOn (hgs _).contMDiffOn
  · set x := (eX q).1
    have hd : ∀ z, HasFDerivWithinAt (fun p : ℝ × ℝ => κ z p.2)
        ((fderivWithin ℝ (κ z) (Icc (-1) 1) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) R p :=
      fun z => ((h.smooth z).differentiableOn (by simp) p.2 hp.2).hasFDerivWithinAt.comp p
        hasFDerivWithinAt_snd fun r hr => hr.2
    have hg := ((hd x).add ((hasFDerivWithinAt_fst (p := p) (s := R)).mul
      (((hd (next x)).add_const (l x : ℝ)).sub (hd x)))).prodMk
        (hasFDerivWithinAt_snd (p := p) (s := R))
    have hcomp : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) I (a q) R p _ :=
      ((hb.1 (i x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt p
        (show HasFDerivWithinAt (g x) _ R p from hg).hasMFDerivWithinAt
    rw [hcomp.mfderivWithin (hR.uniqueMDiffOn p hp)]
    let A : (ℝ × ℝ) →L[ℝ] ℝ :=
      (fderivWithin ℝ (κ x) (Icc (-1) 1) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    let B : (ℝ × ℝ) →L[ℝ] ℝ :=
      (fderivWithin ℝ (κ (next x)) (Icc (-1) 1) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
    let c : ℝ := κ (next x) p.2 + l x - κ x p.2
    let D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      (A + (p.1 • (B - A) + c • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hD : Injective D := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, w⟩ hvw
      obtain rfl : w = 0 := congrArg Prod.snd hvw
      have h1 : A (v, 0) + (p.1 • (B (v, 0) - A (v, 0)) + c • v) = 0 := congrArg Prod.fst hvw
      have hA : A (v, 0) = 0 := map_zero (fderivWithin ℝ (κ x) (Icc (-1) 1) p.2)
      have hB : B (v, 0) = 0 := map_zero (fderivWithin ℝ (κ (next x)) (Icc (-1) 1) p.2)
      rw [hA, hB, sub_zero, smul_zero, zero_add, zero_add, smul_eq_mul] at h1
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (hlen x p.2 hp.2).ne') rfl
    exact (hb.2.2.1 _ _ _ (abs_le.2 hp.2)).comp hD
  · set x := (eX q).1 with hxdef
    set x' := (eX q').1 with hxdef'
    obtain ⟨hi, htt, d, hd⟩ := hb.2.2.2.1 _ _ (g x p).1 p.2 (g x' p').1 p'.2
      (abs_le.2 hp.2) (abs_le.2 hp'.2) he
    have hs := hgin x p hp
    have hs' := hgin x' p' hp'
    rw [hd, ← htt] at hs'
    have hend : ∀ {u v : Fin k} {d : ℤ} {s : ℝ}, σ u = -1 → σ v = -1 → i u = i v →
        s ∈ Icc (κ u p.2) (κ (next u) p.2 + l u) →
        s + d ∈ Icc (κ v p.2) (κ (next v) p.2 + l v) → ¬κ u p.2 < κ v p.2 + ((-d : ℤ) : ℝ) := by
      intro u v d s hu hv huv hsu hsv hlt
      have hge := (hn u).2.2 v (-d) huv.symm (h.lt_zero_of_lt huv hp.2 hlt)
      rcases hge.eq_or_lt with heq | hlt'
      · obtain rfl := h.separated (next u) v ((hn u).1.trans huv) 0 (by norm_num) (-d - l u)
          (by push_cast at heq ⊢; linarith)
        linarith [(hsgn u).1]
      · have := h.lt_of_lt_zero ((hn u).1.trans huv) (m := -d - l u)
          (by push_cast at hlt' ⊢; linarith) hp.2
        push_cast at this
        linarith [hsu.2, hsv.1]
    obtain ⟨hxx, hd0⟩ : x = x' ∧ d = 0 := by
      rcases lt_trichotomy (κ x p.2) (κ x' p.2 + ((-d : ℤ) : ℝ)) with hlt | heq | hgt
      · exact absurd hlt (hend (eX q).2 (eX q').2 hi hs hs')
      · have hxx := h.separated x x' hi p.2 hp.2 _ heq
        rw [← hxx] at heq
        push_cast at heq
        exact ⟨hxx, by exact_mod_cast (by linarith : (d : ℝ) = 0)⟩
      · refine absurd ?_ (hend (d := -d) (eX q').2 (eX q).2 hi.symm hs' ?_)
        · push_cast at hgt ⊢
          linarith
        · simpa using hs
    have hq : q = q' := eX.injective (Subtype.ext hxx)
    refine ⟨hq, Prod.ext ?_ htt⟩
    rw [← hxx, hd0, Int.cast_zero, add_zero] at hd
    have hd' : κ x p'.2 + p'.1 * (κ (next x) p'.2 + l x - κ x p'.2) =
        κ x p.2 + p.1 * (κ (next x) p.2 + l x - κ x p.2) := hd
    rw [← htt] at hd'
    exact (mul_right_cancel₀ (hlen x p.2 hp.2).ne' (add_left_cancel hd')).symm
  · intro he
    exact (eJ q).2.1 _ (hb.2.2.2.1 _ _ _ _ (g (eX q').1 p).1 p.2 ht (abs_le.2 hp.2) he).1.symm
  · set x := (eX q).1
    have hs := hgin x p hp
    have hright : b (i x) (κ (next x) p.2 + l x, p.2) = b (i (next x)) (κ (next x) p.2, p.2) := by
      rw [apply_add_int_of_periodic (hb.2.1 _), (hn x).1]
    have hmid : p.1 ≠ 0 → p.1 ≠ 1 → (g x p).1 ∈ Ioo (κ x p.2) (κ (next x) p.2 + l x) :=
      fun h0 h1 => ⟨lt_of_le_of_ne hs.1 fun e => h0 ((hg01 x p hp).1.1 e.symm),
        lt_of_le_of_ne hs.2 fun e => h1 ((hg01 x p hp).2.1 e)⟩
    have hends : p.1 = 0 ∨ p.1 = 1 → b (i x) (g x p) ∈ frontier N := by
      rintro (h0 | h1)
      · rw [show g x p = (κ x p.2, p.2) from Prod.ext ((hg01 x p hp).1.2 h0) rfl]
        exact (h.frontier_iff _ _ _ (abs_le.2 hp.2)).2 ⟨x, rfl, 0, by simp⟩
      · rw [show g x p = (κ (next x) p.2 + l x, p.2) from Prod.ext ((hg01 x p hp).2.2 h1) rfl]
        exact (h.frontier_iff _ _ _ (abs_le.2 hp.2)).2 ⟨next x, (hn x).1, l x, rfl⟩
    refine ⟨?_, (hfr _ _ _ (abs_le.2 hp.2)).trans ⟨fun hf => ?_, hends⟩⟩
    · by_cases he : p.1 = 0 ∨ p.1 = 1
      · exact h.isClosed.closure_subset (frontier_subset_closure (hends he))
      · push Not at he
        exact interior_subset (((hsgn x).2 p.2 hp.2 _ (hmid he.1 he.2)).1 (eX q).2)
    · by_contra he
      push Not at he
      exact h.notMem_frontier_of_isNext (hn x) hp.2 (hmid he.1 he.2) hf
  · refine ⟨(eX q).1, next (eX q).1, fun t ht => ⟨?_, ?_⟩⟩
    · rw [hξ _ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, (eX q).2, neg_one_mul, neg_neg]
      simp [a, g, gapMap]
    · rw [hξ _ t ht, (hsgn _).1, (eX q).2, neg_neg, one_mul, (hn _).1]
      simp [a, g, gapMap, apply_add_int_of_periodic (hb.2.1 _)]
  · rcases h.sign x with hx | hx
    · obtain ⟨u, rfl⟩ := hbij.2 x
      refine ⟨eX.symm ⟨u, by linarith [(hsgn u).1]⟩, Or.inr ?_⟩
      rw [hξ _ 0 (by norm_num), (hn u).1]
      simp [a, g, gapMap, apply_add_int_of_periodic (hb.2.1 _)]
    · refine ⟨eX.symm ⟨x, hx⟩, Or.inl ?_⟩
      rw [hξ _ 0 (by norm_num)]
      simp [a, g, gapMap]
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨j, s, t, ht, rfl⟩, hN⟩
      by_cases hj : ∀ x, i x ≠ j
      · exact Or.inl ⟨eJ.symm ⟨j, hj, interior_subset (hann j hj s t ht hN 0 0 (by simp))⟩, s, t,
          ht, by simp⟩
      push Not at hj
      -- the crossing before the point
      have htI : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
      obtain ⟨x, hx⟩ := hj
      set v : Fin k → ℝ := fun z => κ z t + ⌊s - κ z t⌋ with hv
      obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun z => i z = j) v ⟨x, by simp [hx]⟩
      have hzj : i z = j := (Finset.mem_filter.1 hz).2
      set d := ⌊s - κ z t⌋
      have hlow : κ z t + d ≤ s := by linarith [Int.floor_le (s - κ z t)]
      have hup : s < κ (next z) t + l z + d := by
        by_contra hcon
        have h1 : l z + d ≤ ⌊s - κ (next z) t⌋ := Int.le_floor.2 (by push_cast; linarith)
        have h2 : ((l z + d : ℤ) : ℝ) ≤ ⌊s - κ (next z) t⌋ := by exact_mod_cast h1
        have h3 : v (next z) ≤ v z := hmax _ (by simp [(hn z).1, hzj])
        simp only [hv] at h3
        push_cast at h2
        linarith [hlen z t htI]
      have hs : b j (s, t) = b (i z) (s - d, t) := by
        rw [hzj, show s = s - d + (d : ℝ) by ring, apply_add_int_of_periodic (hb.2.1 _),
          sub_add_cancel]
      rw [hs] at hN ⊢
      rcases h.sign z with hσ | hσ
      · -- a leaving crossing: only the crossing itself is in the region
        have he : s - d = κ z t := by
          rcases hlow.eq_or_lt with e | e
          · linarith
          · exact absurd hN (((hsgn z).2 t htI (s - d) ⟨by linarith, by linarith⟩).2 hσ)
        obtain ⟨u, rfl⟩ := hbij.2 z
        refine Or.inr ⟨eX.symm ⟨u, by linarith [(hsgn u).1]⟩, 1, t, zero_le_one, le_rfl, ht, ?_⟩
        rw [he, (hn u).1]
        simp [a, g, gapMap, apply_add_int_of_periodic (hb.2.1 _)]
      · refine Or.inr ⟨eX.symm ⟨z, hσ⟩, (s - d - κ z t) / (κ (next z) t + l z - κ z t), t,
          div_nonneg (by linarith) (hlen z t htI).le,
          (div_le_one (hlen z t htI)).2 (by linarith), ht, ?_⟩
        have hm : (s - d - κ z t) / (κ (next z) t + l z - κ z t) *
            (κ (next z) t + l z - κ z t) = s - d - κ z t := div_mul_cancel₀ _ (hlen z t htI).ne'
        simp [a, g, gapMap, hm]
    · rintro _ (⟨q, s, t, ht, rfl⟩ | ⟨q, s, t, h0, h1, ht, rfl⟩)
      · exact ⟨⟨_, s, t, ht, rfl⟩,
          interior_subset (hann _ (eJ q).2.1 0 0 (by simp) (eJ q).2.2 s t ht)⟩
      · set x := (eX q).1
        have hp := hR0 s ⟨h0, h1⟩ t (abs_le.1 ht)
        have hs := hgin x _ hp
        refine ⟨⟨i x, _, t, ht, rfl⟩, ?_⟩
        rcases hs.1.eq_or_lt with e | hl
        · show b (i x) ((g x (s, t)).1, t) ∈ N
          rw [← e]
          exact h.isClosed.closure_subset (frontier_subset_closure
            ((h.frontier_iff _ _ _ ht).2 ⟨x, rfl, 0, by simp⟩))
        rcases hs.2.eq_or_lt with e | hr
        · show b (i x) ((g x (s, t)).1, t) ∈ N
          rw [e]
          exact h.isClosed.closure_subset (frontier_subset_closure
            ((h.frontier_iff _ _ _ ht).2 ⟨next x, (hn x).1, l x, rfl⟩))
        exact interior_subset (((hsgn x).2 t hp.2 _ ⟨hl, hr⟩).1 (eX q).2)

/-- **The part of a family of bands in a region**: annuli inside it and rectangles between
consecutive crossings. -/
theorem isRelLink_inter {ξ : Fin k → ℝ → W}
    (hξ : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, ξ x t = b (i x) (κ x (σ x * t), σ x * t)) :
    Directed.IsRelLink I N ξ (bandSet b ∩ N) := by
  obtain ⟨n', m, b', a, hparam, hset, -⟩ := h.exists_isRelLinkParam_inter hb hξ
  exact ⟨n', m, b', a, hparam, hset⟩

end IsFamilyCrossing

end Skein
