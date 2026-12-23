/-
Periodic families of arcs across a strip.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Crossings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.Strip
import Canon.Lemmas.Port.Topology.MovePoint
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Periodic families of arcs across a strip

A set of reals invariant by `2` and finite in each period is listed by an increasing map of the
integers, periodic up to `2`. Disjoint arcs across a strip from points in order to points in the
same order cut it into rectangles with disjoint insides, and squares carry over to them with
prescribed boundary values and with a chosen inner point at the image of the middle.

## Main results

* `Manifold3.SeifertIsotopy.exists_periodic_enum`
* `Manifold3.SeifertIsotopy.lineInterp`: the interpolation between the points.
* `Manifold3.SeifertIsotopy.IsSpanningArcs.exists_squareMap`: the rectangle as a square.
* `Manifold3.SeifertIsotopy.IsSpanningArcs.disjoint_inside`: the rectangles are apart.
-/

open Complex Set Filter Topology Jordan

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- **An increasing list of a periodic discrete set.** -/
theorem exists_periodic_enum {X : Set ℝ} (hfin : (X ∩ Ico 0 2).Finite)
    (hper : ∀ x (c : ℤ), x ∈ X → x + 2 * c ∈ X) (hne : X.Nonempty) :
    ∃ (M : ℕ) (x : ℤ → ℝ), 0 < M ∧ StrictMono x ∧ range x = X ∧ ∀ j, x (j + M) = x j + 2 := by
  classical
  set F := hfin.toFinset
  have hred : ∀ y ∈ X, y - 2 * (⌊y / 2⌋ : ℝ) ∈ F := fun y hy => by
    refine hfin.mem_toFinset.2 ⟨by simpa [sub_eq_add_neg] using hper y (-⌊y / 2⌋) hy, ?_, ?_⟩ <;>
      nlinarith [Int.floor_le (y / 2), Int.lt_floor_add_one (y / 2)]
  have hFne : F.Nonempty := hne.elim fun y hy => ⟨_, hred y hy⟩
  set M := F.card with hMdef
  have hM : 0 < M := hFne.card_pos
  have hMZ : (0 : ℤ) < M := by exact_mod_cast hM
  let e := F.orderEmbOfFin hMdef.symm
  have he : ∀ a, e a ∈ X ∧ 0 ≤ e a ∧ e a < 2 := fun a => by
    obtain ⟨h1, h2⟩ := hfin.mem_toFinset.1 (F.orderEmbOfFin_mem hMdef.symm a)
    exact ⟨h1, h2.1, h2.2⟩
  let res : ℤ → Fin M := fun j => ⟨(j % M).toNat, by
    have := Int.emod_lt_of_pos j hMZ; have := Int.emod_nonneg j hMZ.ne'; omega⟩
  let x : ℤ → ℝ := fun j => e (res j) + 2 * (j / M : ℤ)
  have hxval : ∀ (a : Fin M) (q : ℤ), x (a + q * M) = e a + 2 * q := fun a q => by
    have h1 : ((a : ℤ) + q * M) % M = a := by
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.2)]
    have h2 : ((a : ℤ) + q * M) / M = q := by
      rw [Int.add_mul_ediv_right _ _ hMZ.ne',
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast a.2), zero_add]
    have h3 : res (a + q * M) = a := Fin.ext (by simp [res, h1])
    simp [x, h2, h3]
  have hsplit : ∀ j : ℤ, ∃ (a : Fin M) (q : ℤ), j = a + q * M := fun j =>
    ⟨res j, j / M, by
      simp only [res]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg j hMZ.ne')]
      exact (Int.emod_add_mul_ediv j M).symm.trans (by ring)⟩
  refine ⟨M, x, hM, strictMono_int_of_lt_succ fun j => ?_, ?_, fun j => ?_⟩
  · obtain ⟨a, q, rfl⟩ := hsplit j
    rcases (Nat.succ_le_of_lt a.2).lt_or_eq with hlt | heq
    · rw [show (a : ℤ) + q * M + 1 = ((⟨a + 1, hlt⟩ : Fin M) : ℤ) + q * M by push_cast; ring,
        hxval, hxval]
      simpa using e.strictMono (show a < ⟨a + 1, hlt⟩ from Nat.lt_succ_self _)
    · have hsucc : (a : ℤ) + q * M + 1 = ((⟨0, hM⟩ : Fin M) : ℤ) + (q + 1) * M := by
        have : (a : ℤ) + 1 = M := by exact_mod_cast heq
        simp; linarith
      rw [hsucc, hxval, hxval]
      push_cast
      linarith [(he a).2.2, (he ⟨0, hM⟩).2.1]
  · ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact hper _ _ (he _).1
    · intro hy
      obtain ⟨a, ha⟩ : ∃ a, e a = y - 2 * (⌊y / 2⌋ : ℝ) := by
        have := hred y hy
        rwa [← Finset.mem_coe, ← F.range_orderEmbOfFin hMdef.symm, mem_range] at this
      exact ⟨(a : ℤ) + ⌊y / 2⌋ * M, by rw [hxval, ha]; ring⟩
  · obtain ⟨a, q, rfl⟩ := hsplit j
    rw [show (a : ℤ) + q * M + M = a + (q + 1) * M by ring, hxval, hxval]
    push_cast
    ring

/-- The interpolation between a sequence of points. -/
def lineInterp (x : ℤ → ℝ) (u : ℝ) : ℝ := x ⌊u⌋ + (u - ⌊u⌋) * (x (⌊u⌋ + 1) - x ⌊u⌋)

section Interp

variable {x : ℤ → ℝ} {M : ℤ}

theorem lineInterp_of_mem {j : ℤ} {u : ℝ} (hu : u ∈ Icc (j : ℝ) (j + 1)) :
    lineInterp x u = x j + (u - j) * (x (j + 1) - x j) := by
  rcases hu.2.lt_or_eq with h | rfl
  · rw [lineInterp, show ⌊u⌋ = j from Int.floor_eq_iff.2 ⟨hu.1, h⟩]
  · rw [lineInterp, show ⌊(j : ℝ) + 1⌋ = j + 1 by simp]
    push_cast
    ring

theorem lineInterp_intCast (j : ℤ) : lineInterp x j = x j := by simp [lineInterp]

theorem lineInterp_strictMono (hx : StrictMono x) : StrictMono (lineInterp x) := by
  intro u w huw
  have hd : ∀ j, 0 < x (j + 1) - x j := fun j => sub_pos.2 (hx (lt_add_one j))
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le w
  rcases eq_or_ne ⌊u⌋ ⌊w⌋ with e | hne
  · simp only [lineInterp, e]
    nlinarith [hd ⌊w⌋]
  · have hlt : ⌊u⌋ + 1 ≤ ⌊w⌋ := lt_of_le_of_ne (Int.floor_mono huw.le) hne
    have := hx.monotone hlt
    simp only [lineInterp]
    nlinarith [hd ⌊u⌋, hd ⌊w⌋]

theorem lineInterp_add (hper : ∀ j, x (j + M) = x j + 2) (u : ℝ) :
    lineInterp x (u + ((M : ℤ) : ℝ)) = lineInterp x u + 2 := by
  simp only [lineInterp, Int.floor_add_intCast, Int.cast_add, add_right_comm _ M, hper]
  ring

theorem lineInterp_add_mul (hper : ∀ j, x (j + M) = x j + 2) (u : ℝ) (c : ℤ) :
    lineInterp x (u + ((c * M : ℤ) : ℝ)) = lineInterp x u + 2 * c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [add_mul, one_mul, Int.cast_add, ← add_assoc, lineInterp_add hper, ih]
    push_cast; ring
  | pred c ih =>
    have := lineInterp_add (x := x) hper (u + ((((-c : ℤ) - 1) * M : ℤ) : ℝ))
    rw [add_assoc, ← Int.cast_add, show ((-c : ℤ) - 1) * M + M = (-c : ℤ) * M by ring, ih] at this
    push_cast at this ⊢
    linarith

end Interp

/-- Disjoint arcs across the strip `0 ≤ im ≤ 1`, the arc `j` from `x j` to `y j`, in order at
both edges. -/
structure IsSpanningArcs (x y : ℤ → ℝ) (α : ℤ → ℝ → ℂ) : Prop where
  /-- The arcs are continuous. -/
  continuousOn : ∀ j, ContinuousOn (α j) (Icc 0 1)
  /-- They are simple. -/
  injOn : ∀ j, InjOn (α j) (Icc 0 1)
  /-- Their starts. -/
  zero : ∀ j, α j 0 = ⟨x j, 0⟩
  /-- Their ends. -/
  one : ∀ j, α j 1 = ⟨y j, 1⟩
  /-- In between they are inside. -/
  inner : ∀ j, ∀ u ∈ Ioo (0 : ℝ) 1, α j u ∈ openStrip 0
  /-- They are disjoint. -/
  disjoint : ∀ j l, j ≠ l → Disjoint (α j '' Icc 0 1) (α l '' Icc 0 1)
  /-- The starts are in order. -/
  mono : StrictMono x

namespace IsSpanningArcs

variable {x y : ℤ → ℝ} {α : ℤ → ℝ → ℂ} (h : IsSpanningArcs x y α)
include h

/-- The ends are in order. -/
theorem end_strictMono (hinjy : Function.Injective y) : StrictMono y := by
  intro a b hab
  refine lt_of_le_of_ne (le_of_not_gt fun hgt => ?_) fun e => hab.ne (hinjy e)
  let w : ℤ → ℝ → ℝ × ℝ := fun j u => (2 * (α j ((u + 1) / 2)).im - 1, (α j ((u + 1) / 2)).re)
  have hmap : MapsTo (fun u : ℝ => (u + 1) / 2) (Icc (-1) 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hw : ∀ j, ContinuousOn (w j) (Icc (-1) 1) := fun j =>
    ((continuousOn_const.mul (continuous_im.comp_continuousOn
      ((h.continuousOn j).comp (by fun_prop) hmap))).sub continuousOn_const).prodMk
      (continuous_re.comp_continuousOn ((h.continuousOn j).comp (by fun_prop) hmap))
  have hin : ∀ j, ∀ u ∈ Icc (-1 : ℝ) 1, |(w j u).1| ≤ 1 := fun j u hu => by
    obtain ⟨a, b⟩ : (0 : ℝ) ≤ (α j ((u + 1) / 2)).im ∧ (α j ((u + 1) / 2)).im ≤ 1 := by
      rcases (hmap hu).1.eq_or_lt with e | h0
      · simp only at e; simp [← e, h.zero]
      rcases (hmap hu).2.eq_or_lt with e | h1
      · simp only at e; simp [e, h.one]
      obtain ⟨c, d⟩ := h.inner j _ ⟨h0, h1⟩
      push_cast at c d
      exact ⟨c.le, by linarith⟩
    rw [abs_le]
    simp only [w]
    constructor <;> linarith
  obtain ⟨u, hu, u', hu', e⟩ := exists_meet_of_crossed (hw a) (hw b) (hin a) (hin b)
    (by simp [w, h.zero]) (by simp [w, h.zero]) (by simp [w, h.one]; norm_num)
    (by simp [w, h.one]; norm_num) (by simp [w, h.zero]; exact h.mono hab) (by simpa [w, h.one] using hgt)
  simp only [w, Prod.mk.injEq] at e
  exact (h.disjoint a b hab.ne).le_bot ⟨mem_image_of_mem _ (hmap hu),
    ⟨(u' + 1) / 2, hmap hu', Complex.ext e.2.symm (by linarith [e.1])⟩⟩

/-- The boundary of the rectangle after the arc `j`. -/
def rim (_ : IsSpanningArcs x y α) (j : ℤ) : Set ℂ :=
  levelSegment 0 (x j) (x (j + 1)) ∪ α j '' Icc 0 1 ∪ α (j + 1) '' Icc 0 1 ∪
    levelSegment 1 (y j) (y (j + 1))

theorem arc_subset (j : ℤ) : α j '' Icc 0 1 ⊆ openStrip 0 ∪ {⟨x j, 0⟩, ⟨y j, 1⟩} := by
  rintro _ ⟨u, hu, rfl⟩
  rcases hu.1.eq_or_lt with rfl | h0
  · exact Or.inr (Or.inl (h.zero j))
  rcases hu.2.eq_or_lt with rfl | h1
  · exact Or.inr (Or.inr (h.one j))
  exact Or.inl (h.inner j u ⟨h0, h1⟩)

omit h in
theorem not_mem_openStrip_zero {z : ℂ} (hz : z.im = 0 ∨ z.im = 1) : z ∉ openStrip 0 := by
  rintro ⟨a, b⟩
  push_cast at a b
  rcases hz with e | e <;> linarith

theorem rim_subset (j : ℤ) : h.rim j ⊆ closedStrip 0 := by
  have harc : ∀ l, α l '' Icc 0 1 ⊆ closedStrip 0 := fun l z hz => by
    rcases h.arc_subset l hz with hs | rfl | rfl
    exacts [openStrip_subset_closedStrip 0 hs, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩]
  refine union_subset (union_subset (union_subset ?_ (harc j)) (harc _)) ?_ <;> intro z hz <;>
    refine ⟨?_, ?_⟩ <;> simp [(mem_levelSegment.1 hz).1]

/-- **The rectangle as a square**, with prescribed boundary values and a chosen inner point in the
middle. -/
theorem exists_squareMap (hy : StrictMono y) (j : ℤ) :
    IsJordanCurve (h.rim j) ∧ ∀ P ∈ inside (h.rim j), ∃ S : ℂ → ℂ,
      ContinuousOn S unitSquare ∧ InjOn S unitSquare ∧ S '' unitSquare = cell (h.rim j) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, S ⟨u, 0⟩ = ⟨x j + u * (x (j + 1) - x j), 0⟩) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, S ⟨0, u⟩ = α j u) ∧ (∀ u ∈ Icc (0 : ℝ) 1, S ⟨1, u⟩ = α (j + 1) u) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, S ⟨u, 1⟩ = ⟨y j + u * (y (j + 1) - y j), 1⟩) ∧
      S ⟨1 / 2, 1 / 2⟩ = P := by
  have hxlt := h.mono (lt_add_one j)
  have hylt := hy (lt_add_one j)
  have hseg : ∀ (k a b : ℝ), a < b → (ContinuousOn (fun u : ℝ => (⟨a + u * (b - a), k⟩ : ℂ)) (Icc 0 1)
      ∧ InjOn (fun u : ℝ => (⟨a + u * (b - a), k⟩ : ℂ)) (Icc 0 1) ∧
      (fun u : ℝ => (⟨a + u * (b - a), k⟩ : ℂ)) '' Icc 0 1 = levelSegment k a b) := by
    intro k a b hab
    refine ⟨(Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun u : ℝ => (a + u * (b - a), k)) (by fun_prop)).continuousOn, fun u _ w _ e => ?_, ?_⟩
    · have := congrArg Complex.re e
      exact mul_right_cancel₀ (sub_ne_zero.2 hab.ne') (by linarith : u * (b - a) = w * (b - a))
    · ext z
      rw [mem_levelSegment]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨rfl, by nlinarith [hu.1], by nlinarith [hu.2]⟩
      · rintro ⟨e1, e2, e3⟩
        refine ⟨(z.re - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩, Complex.ext ?_ e1.symm⟩
        simp [div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
  obtain ⟨hb, hbi, hbe⟩ := hseg 0 _ _ hxlt
  obtain ⟨ht, hti, hte⟩ := hseg 1 _ _ hylt
  set b := fun u : ℝ => (⟨x j + u * (x (j + 1) - x j), 0⟩ : ℂ) with hbdef
  set t := fun u : ℝ => (⟨y j + u * (y (j + 1) - y j), 1⟩ : ℂ) with htdef
  have e00 : b 0 = α j 0 := by simp [b, h.zero]
  have e10 : b 1 = α (j + 1) 0 := by simp [b, h.zero]
  have e01 : t 0 = α j 1 := by simp [t, h.one]
  have e11 : t 1 = α (j + 1) 1 := by simp [t, h.one]
  have hmeet : ∀ (k : ℝ) (a c : ℝ) (l : ℤ) (z : ℂ), (k = 0 ∨ k = 1) →
      z ∈ levelSegment k a c → z ∈ α l '' Icc 0 1 → z = (if k = 0 then α l 0 else α l 1) := by
    intro k a c l z hk hz hzA
    have him := (mem_levelSegment.1 hz).1
    rcases (h.arc_subset l hzA).resolve_left
      (not_mem_openStrip_zero (hk.imp (him.trans ·) (him.trans ·))) with e | e
    · subst e; simp only at him; rw [if_pos him.symm, h.zero]
    · simp only [mem_singleton_iff] at e
      subst e; simp only at him; rw [if_neg (by rw [← him]; norm_num), h.one]
  have hbt : Disjoint (b '' Icc 0 1) (t '' Icc 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨w, -, e⟩
    simpa [b, t] using congrArg Complex.im e
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hbl : b '' Icc 0 1 ∩ α j '' Icc 0 1 = {b 0} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
      ⟨mem_image_of_mem _ h0, e00 ▸ mem_image_of_mem _ h0⟩)
    rw [mem_singleton_iff, e00, hmeet 0 _ _ j z (Or.inl rfl) (hbe ▸ hz.1) hz.2, if_pos rfl]
  have hbr : b '' Icc 0 1 ∩ α (j + 1) '' Icc 0 1 = {b 1} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
      ⟨mem_image_of_mem _ h1, e10 ▸ mem_image_of_mem _ h0⟩)
    rw [mem_singleton_iff, e10, hmeet 0 _ _ _ z (Or.inl rfl) (hbe ▸ hz.1) hz.2, if_pos rfl]
  have htl : t '' Icc 0 1 ∩ α j '' Icc 0 1 = {t 0} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
      ⟨mem_image_of_mem _ h0, e01 ▸ mem_image_of_mem _ h1⟩)
    rw [mem_singleton_iff, e01, hmeet 1 _ _ j z (Or.inr rfl) (hte ▸ hz.1) hz.2,
      if_neg one_ne_zero]
  have htr : t '' Icc 0 1 ∩ α (j + 1) '' Icc 0 1 = {t 1} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2
      ⟨mem_image_of_mem _ h1, e11 ▸ mem_image_of_mem _ h1⟩)
    rw [mem_singleton_iff, e11, hmeet 1 _ _ _ z (Or.inr rfl) (hte ▸ hz.1) hz.2,
      if_neg one_ne_zero]
  have hΓ : h.rim j = b '' Icc 0 1 ∪ α j '' Icc 0 1 ∪ α (j + 1) '' Icc 0 1 ∪ t '' Icc 0 1 := by
    rw [hbe, hte]; rfl
  obtain ⟨H, hH, hHi, hHs, Hb, Hl, Hr, Ht⟩ := exists_map_unitSquare hb (h.continuousOn j)
    (h.continuousOn _) ht hbi (h.injOn j) (h.injOn _) hti e00 e10 e01 e11 hbt
    (h.disjoint _ _ (by omega)) hbl hbr htl htr hΓ
  have hJ : IsJordanCurve (h.rim j) := by
    have a1 : IsArc (α j '' Icc 0 1) (α j 1) (α j 0) := IsArc.symm
      ⟨α j, h.continuousOn j, h.injOn j, rfl, rfl, rfl⟩
    have a2 : IsArc (b '' Icc 0 1) (α j 0) (α (j + 1) 0) := ⟨b, hb, hbi, rfl, e00, e10⟩
    have a3 : IsArc (α (j + 1) '' Icc 0 1) (α (j + 1) 0) (α (j + 1) 1) :=
      ⟨α _, h.continuousOn _, h.injOn _, rfl, rfl, rfl⟩
    have a4 : IsArc (t '' Icc 0 1) (α (j + 1) 1) (α j 1) := IsArc.symm
      ⟨t, ht, hti, rfl, e01, e11⟩
    have a12 := a1.union a2 (by rw [inter_comm, hbl, e00])
    have a123 := a12.union a3 (by
      rw [union_inter_distrib_right, (h.disjoint j (j + 1) (by omega)).inter_eq, empty_union, hbr,
        e10])
    have := a123.isJordanCurve_union a4 (by
      rw [union_inter_distrib_right, union_inter_distrib_right, hbt.inter_eq, union_empty,
        inter_comm (α j '' Icc 0 1), htl, inter_comm (α (j + 1) '' Icc 0 1), htr, e01, e11,
        union_singleton, pair_comm])
    convert this using 1
    rw [hΓ, union_comm (b '' Icc 0 1)]
  refine ⟨hJ, fun P hP => ?_⟩
  change ContinuousOn H (cell (h.rim j)) at hH
  change InjOn H (cell (h.rim j)) at hHi
  change H '' cell (h.rim j) = unitSquare at hHs
  have hcell : ∀ z ∈ h.rim j, z ∈ cell (h.rim j) := fun z hz => subset_cell _ hz
  -- the chosen point moved to the middle
  have hPint : H P ∈ interior unitSquare := by
    rcases (hHs ▸ mem_image_of_mem H (inside_subset_cell _ hP) : H P ∈ unitSquare) with
      ⟨a1, a2, a3, a4⟩
    rw [interior_unitSquare]
    by_contra hne
    simp only [mem_ofPred_eq, not_and_or, not_lt] at hne
    have hbd : ∀ w ∈ h.rim j, H w ≠ H P := fun w hw e =>
      (disjoint_inside (h.rim j)).le_bot ⟨hP, hHi (hcell _ hw) (inside_subset_cell _ hP) e ▸ hw⟩
    rcases hne with e | e | e | e
    · exact hbd _ (Or.inl (Or.inl (Or.inr (mem_image_of_mem (α j) (x := (H P).im) ⟨a3, a4⟩))))
        (by rw [Hl _ ⟨a3, a4⟩]; exact Complex.ext (by simp; linarith) rfl)
    · exact hbd _ (Or.inl (Or.inr (mem_image_of_mem (α (j + 1)) (x := (H P).im) ⟨a3, a4⟩)))
        (by rw [Hr _ ⟨a3, a4⟩]; exact Complex.ext (by simp; linarith) rfl)
    · exact hbd (b (H P).re) (by rw [hΓ]; exact Or.inl (Or.inl (Or.inl (mem_image_of_mem b ⟨a1, a2⟩))))
        (by rw [Hb _ ⟨a1, a2⟩]; exact Complex.ext rfl (by simp; linarith))
    · exact hbd (t (H P).re) (by rw [hΓ]; exact Or.inr (mem_image_of_mem t ⟨a1, a2⟩))
        (by rw [Ht _ ⟨a1, a2⟩]; exact Complex.ext rfl (by simp; linarith))
  obtain ⟨g, hg, hgfix⟩ := Port.exists_homeomorph_move ℂ (Y := ℂ) isOpen_interior
    convex_unitSquare.interior.isPreconnected
    (x := (⟨1 / 2, 1 / 2⟩ : ℂ)) (by rw [interior_unitSquare]; norm_num) hPint
  have hgsq : g '' unitSquare = unitSquare := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_contra hn
      have := hgfix (g w) fun hi => hn (interior_subset hi)
      rw [g.injective this] at hn
      exact hn hw
    · intro hz
      refine ⟨g.symm z, ?_, g.apply_symm_apply z⟩
      by_contra hn
      have := hgfix (g.symm z) fun hi => hn (interior_subset hi)
      rw [g.apply_symm_apply] at this
      exact hn (this ▸ hz)
  have hgb : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 ∨ z.im = 0 ∨ z.im = 1 → g z = z := fun z hz =>
    hgfix z fun hi => by
      rw [interior_unitSquare] at hi
      obtain ⟨a, b, c, d⟩ := hi
      rcases hz with e | e | e | e <;> linarith
  have hinvc : ContinuousOn (Function.invFunOn H (cell (h.rim j))) unitSquare :=
    hHs ▸ continuousOn_invFunOn hJ.isCompact_cell hH hHi
  have hmem : ∀ z ∈ unitSquare, g z ∈ unitSquare := fun z hz => hgsq ▸ mem_image_of_mem g hz
  have hinv : ∀ z ∈ cell (h.rim j), Function.invFunOn H (cell (h.rim j)) (H z) = z :=
    hHi.leftInvOn_invFunOn
  have hval : ∀ (z w : ℂ), w ∈ cell (h.rim j) → g z = H w →
      Function.invFunOn H (cell (h.rim j)) (g z) = w := fun z w hw e => by rw [e, hinv w hw]
  refine ⟨fun z => Function.invFunOn H (cell (h.rim j)) (g z),
    hinvc.comp g.continuous.continuousOn hmem, ?_, ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_, ?_⟩
  · intro a ha b' hb' e
    have ha' : g a ∈ H '' cell (h.rim j) := hHs.symm ▸ hmem a ha
    have hb'' : g b' ∈ H '' cell (h.rim j) := hHs.symm ▸ hmem b' hb'
    exact g.injective ((Function.invFunOn_eq ha').symm.trans
      ((congrArg H e).trans (Function.invFunOn_eq hb'')))
  · rw [← image_image (Function.invFunOn H (cell (h.rim j))) g, hgsq, ← hHs, image_image]
    exact (image_congr hinv).trans (image_id' _)
  · exact hval _ _ (hcell _ (hΓ ▸ Or.inl (Or.inl (Or.inl (mem_image_of_mem b hu)))))
      (by rw [hgb _ (Or.inr (Or.inr (Or.inl rfl))), Hb u hu])
  · exact hval _ _ (hcell _ (Or.inl (Or.inl (Or.inr (mem_image_of_mem _ hu)))))
      (by rw [hgb _ (Or.inl rfl), Hl u hu])
  · exact hval _ _ (hcell _ (Or.inl (Or.inr (mem_image_of_mem _ hu))))
      (by rw [hgb _ (Or.inr (Or.inl rfl)), Hr u hu])
  · exact hval _ _ (hcell _ (hΓ ▸ Or.inr (mem_image_of_mem t hu)))
      (by rw [hgb _ (Or.inr (Or.inr (Or.inr rfl))), Ht u hu])
  · exact hval _ _ (inside_subset_cell _ hP) hg

/-- No arc enters a rectangle. -/
theorem disjoint_inside_arc (hy : StrictMono y) (j l : ℤ) :
    Disjoint (inside (h.rim j)) (α l '' Icc 0 1) := by
  have hJ := (h.exists_squareMap hy j).1
  rw [disjoint_left]
  rintro z hz hzA
  by_cases hl : l = j ∨ l = j + 1
  · refine (disjoint_inside (h.rim j)).le_bot ⟨hz, ?_⟩
    rcases hl with rfl | rfl
    exacts [Or.inl (Or.inl (Or.inr hzA)), Or.inl (Or.inr hzA)]
  push Not at hl
  have hA : IsArc (α l '' Icc 0 1) (α l 0) (α l 1) :=
    ⟨α l, h.continuousOn l, h.injOn l, rfl, rfl, rfl⟩
  rw [h.zero, h.one] at hA
  have hmid : ∀ w ∈ α l '' Icc 0 1 \ {(⟨x l, 0⟩ : ℂ), ⟨y l, 1⟩}, w ∈ openStrip 0 := fun w hw =>
    (h.arc_subset l hw.1).resolve_right hw.2
  have hd : Disjoint (α l '' Icc 0 1 \ {(⟨x l, 0⟩ : ℂ), ⟨y l, 1⟩}) (h.rim j) := by
    refine disjoint_left.2 fun w hw hwR => ?_
    rcases hwR with ((hs | hL) | hR) | hs
    · exact not_mem_openStrip_zero (Or.inl (mem_levelSegment.1 hs).1) (hmid w hw)
    · exact (h.disjoint l j hl.1).le_bot ⟨hw.1, hL⟩
    · exact (h.disjoint l (j + 1) hl.2).le_bot ⟨hw.1, hR⟩
    · exact not_mem_openStrip_zero (Or.inr (mem_levelSegment.1 hs).1) (hmid w hw)
  have hz' : z ∈ α l '' Icc 0 1 \ {(⟨x l, 0⟩ : ℂ), ⟨y l, 1⟩} := ⟨hzA, fun e => by
    have := inside_subset_openStrip hJ (h.rim_subset j) hz
    rcases e with rfl | rfl
    exacts [not_mem_openStrip_zero (Or.inl rfl) this, not_mem_openStrip_zero (Or.inr rfl) this]⟩
  have hx : (⟨x l, 0⟩ : ℂ) ∈ cell (h.rim j) := by
    rw [hJ.cell_eq_closure]
    exact closure_mono (subset_inside_of_isPreconnected hA.isPreconnected_diff hd hz' hz)
      hA.left_mem_closure_diff
  rcases hx with hi | ((hs | hL) | hR) | hs
  · exact not_mem_openStrip_zero (Or.inl rfl) (inside_subset_openStrip hJ (h.rim_subset j) hi)
  · obtain ⟨-, a, b⟩ := mem_levelSegment.1 hs
    have a' := h.mono.le_iff_le.1 a
    have b' := h.mono.le_iff_le.1 b
    omega
  · exact (h.disjoint l j hl.1).le_bot ⟨hA.left_mem, hL⟩
  · exact (h.disjoint l (j + 1) hl.2).le_bot ⟨hA.left_mem, hR⟩
  · have := (mem_levelSegment.1 hs).1
    norm_num at this

/-- The rectangles are apart. -/
theorem disjoint_inside (hy : StrictMono y) {j l : ℤ} (hjl : j ≠ l) :
    Disjoint (inside (h.rim j)) (inside (h.rim l)) := by
  have hJ := fun j => (h.exists_squareMap hy j).1
  have havoid : ∀ a b, Disjoint (inside (h.rim a)) (h.rim b) := fun a b => by
    refine disjoint_left.2 fun z hz hzR => ?_
    have hs := inside_subset_openStrip (hJ a) (h.rim_subset a) hz
    rcases hzR with ((e | e) | e) | e
    · exact not_mem_openStrip_zero (Or.inl (mem_levelSegment.1 e).1) hs
    · exact (h.disjoint_inside_arc hy a b).le_bot ⟨hz, e⟩
    · exact (h.disjoint_inside_arc hy a (b + 1)).le_bot ⟨hz, e⟩
    · exact not_mem_openStrip_zero (Or.inr (mem_levelSegment.1 e).1) hs
  rw [disjoint_left]
  intro z hz hz'
  have e : inside (h.rim j) = inside (h.rim l) := Subset.antisymm
    (subset_inside_of_isPreconnected (hJ j).isConnected_inside.isPreconnected (havoid j l) hz hz')
    (subset_inside_of_isPreconnected (hJ l).isConnected_inside.isPreconnected (havoid l j) hz' hz)
  have e' : h.rim j = h.rim l := by
    rw [← (hJ j).frontier_inside, e, (hJ l).frontier_inside]
  -- the middle of the lower side of one is on no other
  set m := (x j + x (j + 1)) / 2
  have hlt := h.mono (lt_add_one j)
  have hm : (⟨m, 0⟩ : ℂ) ∈ h.rim l := e' ▸ Or.inl (Or.inl (Or.inl (mem_levelSegment.2
    ⟨rfl, by simp [m]; linarith, by simp [m]; linarith⟩)))
  have hnarc : ∀ i, (⟨m, 0⟩ : ℂ) ∉ α i '' Icc 0 1 := fun i hi => by
    rcases (h.arc_subset i hi).resolve_left (not_mem_openStrip_zero (Or.inl rfl)) with e | e
    · have hxi : m = x i := congrArg Complex.re e
      have a : x j < x i := by rw [← hxi]; simp only [m]; linarith
      have b : x i < x (j + 1) := by rw [← hxi]; simp only [m]; linarith
      have a' := h.mono.lt_iff_lt.1 a
      have b' := h.mono.lt_iff_lt.1 b
      omega
    · simpa using congrArg Complex.im e
  rcases hm with ((hs | hL) | hR) | hs
  · obtain ⟨-, a, b⟩ := mem_levelSegment.1 hs
    simp only [m] at a b
    have a' : x l < x (j + 1) := by linarith
    have b' : x j < x (l + 1) := by linarith
    have a'' := h.mono.lt_iff_lt.1 a'
    have b'' := h.mono.lt_iff_lt.1 b'
    omega
  · exact hnarc l hL
  · exact hnarc _ hR
  · have := (mem_levelSegment.1 hs).1
    norm_num at this

end IsSpanningArcs

end Manifold3.SeifertIsotopy

end
