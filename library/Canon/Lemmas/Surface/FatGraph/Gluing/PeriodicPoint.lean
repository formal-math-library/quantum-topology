/-
A periodic point off the punctures of a glued surface.
-/
import Canon.Lemmas.Surface.FatGraph.ChainCount
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourLone
import Canon.Lemmas.Surface.FatGraph.Gluing.ContourTree
import Canon.Lemmas.Surface.FatGraph.Gluing.Stretch

/-!
# Periodic points

When every boundary cycle is folded at one cusp and there is no link, every boundary cycle has
one puncture.  If a map fixes no other point, every crossing of an edge with its image is at a
puncture and every fixed vertex has exactly one fixed corner at a puncture, so the Hopf count is
minus the number of fixed boundary cycles.  For some iterate this is not so.

* `Surface.FatGraph.FatMap.Rectangles.hopfCount_add_eq_zero`: the count without other fixed
  points.
* `Surface.FatGraph.FatMap.Folding.exists_periodic`: a periodic point off the punctures.
-/

noncomputable section

open Classical Finset

namespace Surface

namespace Contour

variable {D : Type} {π : Equiv.Perm D} {ℓ : D → ℝ} [Finite D] {c : Contour π ℓ}
  (hℓ : ∀ d, 0 < ℓ d)

include hℓ in
/-- Without peaks inside the arcs and with one peak on a circle, there is one zero on it. -/
theorem eq_of_height_eq_zero (hno : ∀ d, ∀ t ∈ Set.Ioo 0 (ℓ d), ¬ IsLocalMax (c.height d) t)
    (hone : ∀ d d', π.SameCycle d d' → c.IsPeak d → c.IsPeak d' → d = d') {p q : D × ℝ}
    (hpq : π.SameCycle p.1 q.1) (hp : p.2 ∈ Set.Ico 0 (ℓ p.1)) (hq : q.2 ∈ Set.Ico 0 (ℓ q.1))
    (hp0 : c.height p.1 p.2 = 0) (hq0 : c.height q.1 q.2 = 0) : p = q := by
  set d₀ := p.1
  set L := c.circle d₀
  have hL : 0 < L := c.circle_pos hℓ d₀
  have hpd : π.SameCycle d₀ p.1 := Equiv.Perm.SameCycle.refl _ _
  refine c.eq_of_red_eq hℓ d₀ 0 hpd hpq hp hq ?_
  set X := c.red hℓ d₀ 0 (c.pos d₀ p)
  set Y := c.red hℓ d₀ 0 (c.pos d₀ q)
  have hX : c.height d₀ X = 0 := by rw [c.height_red, c.height_pos d₀ hpd]; exact hp0
  have hY : c.height d₀ Y = 0 := by rw [c.height_red, c.height_pos d₀ hpq]; exact hq0
  have hXr : X ∈ Set.Ico 0 L := toIcoMod_mem_Ico' hL _
  have hYr : Y ∈ Set.Ico 0 L := toIcoMod_mem_Ico' hL _
  by_contra hne
  suffices two : ∀ X Y, X < Y → X ∈ Set.Ico 0 L → Y ∈ Set.Ico 0 L → c.height d₀ X = 0 →
      c.height d₀ Y = 0 → False by
    rcases lt_or_gt_of_ne hne with h | h
    exacts [two X Y h hXr hYr hX hY, two Y X h hYr hXr hY hX]
  clear hXr hYr hX hY hne X Y
  intro X Y hlt hXr hYr hX hY
  have hper : Function.Periodic (c.height d₀) L := c.height_periodic d₀
  -- each of the two gaps between the zeros has a peak
  have key : ∀ A B, A < B → c.height d₀ A = 0 → c.height d₀ B = 0 →
      ∃ m ∈ Set.Ioo A B, ∃ e, π.SameCycle d₀ e ∧ c.IsPeak e ∧
        c.red hℓ d₀ 0 (c.pos d₀ (e, 0)) = c.red hℓ d₀ 0 m := by
    intro A B hAB hA hB
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hAB.le)
      (c.lipschitzWith_height hℓ d₀).continuous.continuousOn (s := Set.Icc A B)
    have hmax : ∀ x ∈ Set.Icc A B, c.height d₀ x ≤ c.height d₀ m := isMaxOn_iff.1 hmax
    have hpos : 0 < c.height d₀ m := by
      by_contra! h0
      have h1 : ∀ x ∈ Set.Icc A B, c.height d₀ x = 0 := fun x hx =>
        le_antisymm ((hmax x hx).trans h0) (c.height_nonneg _ _)
      refine not_isLocalMax_of_height_eq_zero hℓ (h1 ((A + B) / 2) ⟨by linarith, by linarith⟩)
        (Filter.mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) fun x hx =>
          ((h1 x hx).trans (h1 ((A + B) / 2) ⟨by linarith, by linarith⟩).symm).le)
    have hmem : m ∈ Set.Ioo A B :=
      ⟨lt_of_le_of_ne hm.1 fun e => by rw [← e, hA] at hpos; exact lt_irrefl _ hpos,
        lt_of_le_of_ne hm.2 fun e => by rw [e, hB] at hpos; exact lt_irrefl _ hpos⟩
    have hloc : IsLocalMax (c.height d₀) m :=
      Filter.mem_of_superset (Icc_mem_nhds hmem.1 hmem.2) hmax
    obtain ⟨⟨e, t⟩, he, ht, hred⟩ := c.exists_loc hℓ d₀ m
    obtain ⟨K, hK⟩ := c.exists_index hℓ d₀ 0 he
    obtain ⟨i, hi, hi'⟩ := hK K le_rfl
    rw [hred 0, red, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at hi'
    change (π ^ i) d₀ = e at hi
    have hh : ∀ u, c.height e u = c.height d₀ (m + (u - t)) := fun u => by
      rw [← hi, c.height_pow, show arcSum π ℓ d₀ i + u =
        m + (u - t) + ((K : ℤ) - toIcoDiv (c.circle_pos hℓ d₀) 0 m : ℤ) * L by
          push_cast
          simp only [L]
          linarith]
      exact hper.int_mul _ _
    have hlm : IsLocalMax (c.height e) t := by
      have hc : ContinuousAt (fun u => m + (u - t)) t := by fun_prop
      have h2 : Filter.Tendsto (fun u => m + (u - t)) (nhds t) (nhds m) := by
        simpa using hc.tendsto
      simp only [IsLocalMax, IsMaxFilter, hh, sub_self, add_zero]
      exact h2.eventually hloc
    rcases ht.1.eq_or_lt with h0 | h0
    · obtain rfl : t = 0 := h0.symm
      exact ⟨m, hmem, e, he, hlm, hred 0⟩
    · exact absurd hlm (hno e t ⟨h0, ht.2⟩)
  obtain ⟨m, hm, e, he, hpe, hem⟩ := key X Y hlt hX hY
  obtain ⟨n, hn, e', he', hpe', hen⟩ := key Y (X + L) (by linarith [hXr.1, hYr.2]) hY
    ((hper X).trans hX)
  obtain rfl : e = e' := hone e e' (he.symm.trans he') hpe hpe'
  obtain ⟨z, hz⟩ := (toIcoMod_eq_toIcoMod (c.circle_pos hℓ d₀)).1 (hem.symm.trans hen)
  rw [zsmul_eq_mul] at hz
  have h1 : (0 : ℝ) < z * c.circle d₀ := by linarith [hm.2, hn.1]
  have h2 : (z : ℝ) * c.circle d₀ < 1 * c.circle d₀ := by linarith [hm.1, hn.2]
  have h3 : (0 : ℝ) < z := pos_of_mul_pos_left h1 (c.circle_pos hℓ d₀).le
  have h4 : (z : ℝ) < 1 := lt_of_mul_lt_mul_right h2 (c.circle_pos hℓ d₀).le
  have h5 : (0 : ℤ) < z := by exact_mod_cast h3
  have h6 : z < (1 : ℤ) := by exact_mod_cast h4
  omega

end Contour

namespace FatGraph

namespace FatMap

variable {G : FatGraph} {g : FatMap G G}

/-- Two darts with one boundary cycle are on one cycle of the next dart. -/
theorem sameCycle_of_face_eq {d e : G.Dart} (h : G.face d = G.face e) :
    G.nextPerm.SameCycle d e :=
  Quotient.exact h

theorem face_nextPerm (d : G.Dart) : G.face (G.nextPerm d) = G.face d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ d))

namespace Rectangles

variable (R : g.Rectangles)

/-- The rectangle point is at a zero of the long sides. -/
def IsLongZero (p : RectPoint G) : Prop :=
  (p.2.2 = 0 ∧ R.along.height p.1 p.2.1 = 0) ∨
    (p.2.2 = R.wid p.1 ∧ R.along.height (G.τ p.1) (R.len p.1 - p.2.1) = 0)

theorem height_nextPerm_zero (d : G.Dart) :
    R.along.height (G.nextPerm d) 0 = R.along.height d (R.len d) := by
  rw [R.along.height_shift, zero_add]

/-- A zero of the long sides is glued only to zeros, when the short sides are folded there. -/
theorem isLongZero_iff_of_related
    (hleaf : ∀ d, R.along.height d 0 = 0 → R.cross.IsPeak d) {p q : RectPoint G}
    (h : R.Related p q) : R.IsLongZero p ↔ R.IsLongZero q := by
  have hτ : ∀ d, R.along.height (G.τ d) (R.len d) = R.along.height (G.σ d) 0 := fun d => by
    rw [show G.σ d = G.nextPerm (G.τ d) from congrArg G.σ (G.τ_τ d).symm,
      R.height_nextPerm_zero, R.isLength_len.2]
  have short : ∀ d d' t t', t ∈ Set.Icc 0 (R.wid d) → t' ∈ Set.Icc 0 (R.wid d') →
      R.cross.Rel (d, t) (d', t') → R.IsLongZero (d, 0, t) → R.IsLongZero (d', 0, t') := by
    intro d d' t t' ht ht' hr hz
    have lone : ∀ e, R.cross.IsPeak e → R.cross.IsLone (e, 0) := fun e he =>
      Contour.isLone_of_isLocalMax R.wid_pos ⟨le_rfl, (R.wid_pos _).le⟩ he
    rcases hz with ⟨hy, h0⟩ | ⟨hy, h0⟩ <;> simp only [sub_zero] at hy h0
    · subst hy
      rcases lone d (hleaf d h0) (d', t') ht' hr with e | ⟨e, -⟩ | ⟨e, e'⟩
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact Or.inl ⟨rfl, h0⟩
      · exact absurd e.symm (R.wid_pos d).ne'
      · simp only [Prod.mk.injEq] at e e'
        refine Or.inr ⟨e, ?_⟩
        simp only [sub_zero, hτ, ← e'.1]
        exact h0
    · subst hy
      rw [hτ] at h0
      have hd : R.cross.Rel (G.σ d, 0) (d, R.wid d) :=
        Contour.Rel.symm _ (R.cross_rel_end d)
      rcases lone _ (hleaf _ h0) (d', t') ht'
        (R.cross.rel_trans R.wid_pos ⟨le_rfl, (R.wid_pos _).le⟩ ⟨(R.wid_pos _).le, le_rfl⟩ ht'
          hd hr) with e | ⟨e, -⟩ | ⟨e, e'⟩
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact Or.inl ⟨rfl, h0⟩
      · exact absurd e.symm (R.wid_pos _).ne'
      · simp only [Prod.mk.injEq] at e e'
        refine Or.inr ⟨e, ?_⟩
        simp only [sub_zero, hτ, ← e'.1]
        exact h0
  have long : ∀ d d' t t', R.along.Rel (d, t) (d', t') → R.IsLongZero (d, t, 0) →
      R.IsLongZero (d', t', 0) := by
    intro d d' t t' hr hz
    rcases hz with ⟨-, h0⟩ | ⟨hy, -⟩
    · exact Or.inl ⟨rfl, (Contour.height_eq_of_rel hr).trans h0⟩
    · exact absurd hy.symm (R.wid_pos d).ne'
  induction h with
  | rel a b hab =>
    cases hab with
    | turn d x y _ =>
      simp only [IsLongZero, G.τ_τ, R.isLength_len.2, R.isLength_wid.2, sub_eq_zero, sub_eq_self,
        sub_sub_cancel]
      rw [or_comm, eq_comm (a := y) (b := R.wid d)]
    | short d d' t t' ht ht' hr =>
      exact ⟨short d d' t t' ht ht' hr, short d' d t' t ht' ht hr.symm⟩
    | long d d' t t' _ _ hr => exact ⟨long d d' t t' hr, long d' d t' t hr.symm⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- The sum over the darts of the crossings of a word is a count of strands. -/
theorem sum_flow_eq (g : FatMap G G) :
    ∑ d, flow (g.word d) d = (#{s : g.Strands | s.over = s.1} : ℚ) -
      #{s : g.Strands | s.over = G.τ s.1} := by
  have h : ∀ φ : G.Dart → G.Dart, ∑ d, ((g.word d).count (φ d) : ℚ) =
      (#{s : g.Strands | s.over = φ s.1} : ℚ) := by
    intro φ
    have hc : ∀ (l : List G.Dart) (a : G.Dart),
        l.count a = #(univ.filter fun i : Fin l.length => l[(i : ℕ)] = a) := fun l a => by
      induction l with
      | nil => simp
      | cons b l ih =>
        change (b :: l).count a =
          #(univ.filter fun i : Fin (l.length + 1) => (b :: l)[(i : ℕ)] = a)
        rw [Fin.card_filter_univ_succ, List.count_cons, ih]
        simp only [beq_iff_eq, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        split_ifs <;> simp
    simp only [hc, card_filter, Nat.cast_sum, Fintype.sum_sigma]
    rfl
  simp only [flow, sum_sub_distrib]
  rw [h (fun d => d), h G.τ]

/-- The place fixed by the strands with one image point is unique. -/
theorem eq_of_fixed {s t : g.Strands} (he : s.over = s.1) (hd : t.1 = s.1) {X : ℝ}
    (hX : X ∈ Set.Icc 0 (R.len s.1)) (hs : R.r * X - g.before R.len s = X)
    (ht : R.r * X - g.before R.len t ∈ Set.Icc 0 (R.len t.over)) : t = s := by
  rcases lt_trichotomy (t.2 : ℕ) s.2 with h | h | h
  · have h1 := R.before_add_len_le hd h
    have h2 := R.len_pos t.over
    have : X = 0 := by linarith [ht.2, hX.1]
    subst this
    linarith [R.before_nonneg t, ht.2]
  · exact strand_ext hd h
  · have h1 := R.before_add_len_le hd.symm h
    have h2 := R.before_add_len_le_mul t
    have h3 := R.len_pos t.over
    rw [he] at h1
    have h4 : X = R.len s.1 := by linarith [ht.1, hX.2]
    subst h4
    rw [hd] at h2
    linarith [ht.1]

/-- No strand is both lowest and highest in its rectangle. -/
theorem not_lowest_and_highest {s t : g.Strands} (h : s.IsRev t) (he : s.over = s.1) :
    ¬ (g.widthBefore R.wid R.r s = 0 ∧ g.widthBefore R.wid R.r t = 0) := by
  rintro ⟨hs, ht⟩
  have := R.widthBefore_rev h
  rw [hs, ht, he, zero_add, zero_add, div_eq_iff R.r_pos.ne'] at this
  nlinarith [R.wid_pos s.1, R.one_lt]

/-- A dart has one lowest strand over it. -/
theorem eq_of_lowest {s t : g.Strands} (h : s.over = t.over)
    (hs : g.widthBefore R.wid R.r s = 0) (ht : g.widthBefore R.wid R.r t = 0) : s = t := by
  have key : ∀ {a b : g.Strands}, g.lt a b → 0 < g.widthBefore R.wid R.r b := fun {a b} hab =>
    div_pos (sum_pos (fun u _ => R.wid_pos u.1) ⟨a, mem_filter.2 ⟨mem_univ _, hab⟩⟩) R.r_pos
  by_contra hne
  rcases g.lt_total s t h hne with e | e
  exacts [(key e).ne' ht, (key e).ne' hs]

section Count

variable (hleaf : ∀ d, R.along.height d 0 = 0 → R.cross.IsPeak d)
  (huniq : ∀ p q : G.Dart × ℝ, G.face p.1 = G.face q.1 → p.2 ∈ Set.Ico 0 (R.len p.1) →
    q.2 ∈ Set.Ico 0 (R.len q.1) → R.along.height p.1 p.2 = 0 → R.along.height q.1 q.2 = 0 → p = q)
  (hcorner : ∀ d d', R.cross.Rel (d, 0) (d', 0) → d = d')
  (hcross : ∀ d d', ∀ t ∈ Set.Icc 0 (R.wid d), ∀ t' ∈ Set.Icc 0 (R.wid d'),
    R.cross.Rel (d, t) (d', t') → R.cross.Rel (R.tailImage (d, t)) (R.tailImage (d', t')))
  (π : Equiv.Perm G.Face)
  (hzero : ∀ d, ∀ t ∈ Set.Icc 0 (R.len d), R.along.height d t = 0 → ∃ d' t',
    R.IsImage (d, t, 0) (d', t', 0) ∧ R.along.height d' t' = 0 ∧ G.face d' = π (G.face d))
  (hfix : ∀ p q, R.InRect p → R.IsImage p q → R.Related p q → R.IsLongZero p)

/-- The strands which run lowest over their own darts. -/
def lowCrossings : Finset g.Strands :=
  univ.filter fun s => s.over = s.1 ∧ g.widthBefore R.wid R.r s = 0

/-- The place fixed by a crossing. -/
def fixedPlace (s : g.Strands) : ℝ :=
  g.before R.len s / (R.r - 1)

theorem fixedPlace_spec (s : g.Strands) :
    R.r * R.fixedPlace s - g.before R.len s = R.fixedPlace s := by
  have : R.r - 1 ≠ 0 := (sub_pos.2 R.one_lt).ne'
  rw [fixedPlace]
  field_simp
  ring

theorem fixedPlace_mem {s : g.Strands} (he : s.over = s.1) :
    R.fixedPlace s ∈ Set.Icc 0 (R.len s.1) := by
  have h0 : 0 < R.r - 1 := sub_pos.2 R.one_lt
  refine ⟨div_nonneg (R.before_nonneg s) h0.le, ?_⟩
  rw [fixedPlace, div_le_iff₀ h0]
  have := R.before_add_len_le_mul s
  rw [he] at this
  linarith

include hfix in
/-- A crossing has one of its two strands lowest, at a zero. -/
theorem crossing_cases {s t : g.Strands} (h : s.IsRev t) (he : s.over = s.1) :
    (g.widthBefore R.wid R.r s = 0 ∧ R.along.height s.1 (R.fixedPlace s) = 0) ∨
      g.widthBefore R.wid R.r t = 0 := by
  set o := g.widthBefore R.wid R.r s
  have hr := R.r_pos
  have h1 : 0 < R.r - 1 := sub_pos.2 R.one_lt
  set Y := o * R.r / (R.r - 1)
  have hX := R.fixedPlace_mem he
  have hY : Y ∈ Set.Icc 0 (R.wid s.1) := by
    refine ⟨div_nonneg (mul_nonneg (R.widthBefore_nonneg s) hr.le) h1.le, ?_⟩
    rw [div_le_iff₀ h1]
    have h3 := R.widthBefore_add_le s
    rw [he, ← le_sub_iff_add_le] at h3
    calc o * R.r ≤ (R.wid s.1 - R.wid s.1 / R.r) * R.r := mul_le_mul_of_nonneg_right h3 hr.le
      _ = R.wid s.1 * (R.r - 1) := by field_simp
  have hi : R.IsImage (s.1, R.fixedPlace s, Y) (s.1, R.fixedPlace s, Y) := by
    refine ⟨s, rfl, ?_, ?_⟩
    · change R.r * R.fixedPlace s - _ ∈ _
      rw [R.fixedPlace_spec, he]
      exact hX
    · simp only [R.fixedPlace_spec, he, Prod.mk.injEq, true_and]
      simp only [Y, o]
      field_simp
      ring
  rcases hfix _ _ ⟨hX, hY⟩ hi (.refl _) with ⟨hy, h0⟩ | ⟨hy, -⟩
  · refine Or.inl ⟨?_, h0⟩
    rcases div_eq_zero_iff.1 (show Y = 0 from hy) with e | e
    · exact (mul_eq_zero.1 e).resolve_right hr.ne'
    · exact absurd e h1.ne'
  · have hw := R.widthBefore_rev h
    rw [he] at hw
    have hy' : o * R.r = R.wid s.1 * (R.r - 1) := by
      rw [← show Y = R.wid s.1 from hy]
      simp only [Y]
      field_simp
    have ho : o = R.wid s.1 - R.wid s.1 / R.r := by field_simp; linarith
    exact Or.inr (by linarith)

include hfix in
theorem height_fixedPlace {s : g.Strands} (hs : s ∈ R.lowCrossings) :
    R.along.height s.1 (R.fixedPlace s) = 0 := by
  obtain ⟨he, h0⟩ := (mem_filter.1 hs).2
  obtain ⟨t, ht⟩ := g.toWalkMap.exists_isRev s
  exact (R.crossing_cases hfix ht he).elim And.right fun h =>
    absurd ⟨h0, h⟩ (R.not_lowest_and_highest ht he)

include hfix in
/-- No edge crosses its image backwards. -/
theorem not_backwards (s : g.Strands) : s.over ≠ G.τ s.1 := by
  intro he
  have hr := R.r_pos
  have hr1 : 0 < R.r + 1 := by linarith
  set b := g.before R.len s
  set o := g.widthBefore R.wid R.r s
  set X := (R.len s.1 + b) / (R.r + 1)
  set Y := (R.wid s.1 - o) * R.r / (R.r + 1)
  have hb : b + R.len s.1 ≤ R.r * R.len s.1 := by
    have := R.before_add_len_le_mul s
    rwa [he, R.isLength_len.2] at this
  have ho : o + R.wid s.1 / R.r ≤ R.wid s.1 := by
    have := R.widthBefore_add_le s
    rwa [he, R.isLength_wid.2] at this
  have ho0 : 0 ≤ o := R.widthBefore_nonneg s
  have hb0 : 0 ≤ b := R.before_nonneg s
  have hw := R.wid_pos s.1
  have hw' : 0 < R.wid s.1 / R.r := div_pos hw hr
  have hY0 : 0 < Y := div_pos (mul_pos (by linarith) hr) hr1
  have hY1 : Y < R.wid s.1 := by
    rw [div_lt_iff₀ hr1]
    nlinarith [ho0, hr, hw]
  have hX : X ∈ Set.Icc 0 (R.len s.1) := by
    refine ⟨div_nonneg (by linarith [R.len_pos s.1]) hr1.le, ?_⟩
    rw [div_le_iff₀ hr1]
    linarith [R.len_pos s.1]
  have hin : R.InRect (s.1, X, Y) := ⟨hX, hY0.le, hY1.le⟩
  have hi : R.IsImage (s.1, X, Y) (G.τ s.1, R.len s.1 - X, R.wid s.1 - Y) := by
    have e1 : R.r * X - b = R.len s.1 - X := by
      simp only [X]
      field_simp
      ring
    refine ⟨s, rfl, ?_, ?_⟩
    · change R.r * X - b ∈ _
      rw [e1, he, R.isLength_len.2]
      exact ⟨by linarith [hX.2], by linarith [hX.1]⟩
    · simp only [he, Prod.mk.injEq, true_and]
      refine ⟨e1.symm, ?_⟩
      change _ = o + Y / R.r
      simp only [Y]
      field_simp
      ring
  rcases hfix _ _ hin hi (.rel _ _ (Glued.turn _ _ _ hin)) with ⟨h, -⟩ | ⟨h, -⟩
  · exact hY0.ne' h
  · exact hY1.ne h

include hfix in
/-- The signed crossings are twice the lowest ones. -/
theorem sum_flow_eq_low : ∑ d, flow (g.word d) d = 2 * (R.lowCrossings.card : ℚ) := by
  rw [sum_flow_eq g]
  have h0 : (univ.filter fun s : g.Strands => s.over = G.τ s.1) = ∅ :=
    filter_eq_empty_iff.2 fun s _ => R.not_backwards hfix s
  let rev : g.Strands → g.Strands := fun s => (g.toWalkMap.exists_isRev s).choose
  have hrev : ∀ s : g.Strands, s.IsRev (rev s) := fun s => (g.toWalkMap.exists_isRev s).choose_spec
  have hinj : Function.Injective rev := fun s u h => g.toWalkMap.isRev_unique
    (g.toWalkMap.isRev_symm (h ▸ hrev s)) (g.toWalkMap.isRev_symm (hrev u))
  have hself : ∀ s : g.Strands, s.over = s.1 → (rev s).over = (rev s).1 := fun s hs => by
    rw [g.toWalkMap.over_of_isRev (hrev s), hs, (hrev s).1]
  have hrr : ∀ s, rev (rev s) = s := fun s =>
    g.toWalkMap.isRev_unique (hrev _) (g.toWalkMap.isRev_symm (hrev s))
  have hsplit : (univ.filter fun s : g.Strands => s.over = s.1) =
      R.lowCrossings ∪ R.lowCrossings.image rev := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Finset.mem_union, Finset.mem_image, lowCrossings]
    constructor
    · intro hs
      rcases R.crossing_cases hfix (hrev s) hs with ⟨h, -⟩ | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨rev s, ⟨hself s hs, h⟩, hrr s⟩
    · rintro (⟨hs, -⟩ | ⟨u, ⟨hu, -⟩, rfl⟩)
      exacts [hs, hself u hu]
  have hdis : Disjoint R.lowCrossings (R.lowCrossings.image rev) := by
    simp only [Finset.disjoint_right, Finset.mem_image, lowCrossings, mem_filter, mem_univ,
      true_and]
    rintro _ ⟨u, ⟨hu, hu0⟩, rfl⟩ ⟨-, h⟩
    exact R.not_lowest_and_highest (hrev u) hu ⟨hu0, h⟩
  rw [h0, hsplit, card_union_of_disjoint hdis, card_image_of_injective _ hinj]
  push_cast
  simp
  ring

include hzero hfix in
/-- A lowest crossing is at the zero of a fixed boundary cycle. -/
theorem face_fixed {s : g.Strands} (hs : s ∈ R.lowCrossings) : π (G.face s.1) = G.face s.1 := by
  obtain ⟨he, -⟩ := (mem_filter.1 hs).2
  obtain ⟨d', t', ⟨u, hu, hmem, heq⟩, -, hf⟩ := hzero _ _ (R.fixedPlace_mem he)
    (R.height_fixedPlace hfix hs)
  obtain rfl : u = s := R.eq_of_fixed he hu (R.fixedPlace_mem he) (R.fixedPlace_spec s) hmem
  simp only [Prod.mk.injEq] at heq
  rw [← hf, heq.1, he]

include huniq in
/-- A point of a long side at a zero is the zero or the end before it. -/
theorem zero_cases {p q : G.Dart × ℝ} (hp : p.2 ∈ Set.Ico 0 (R.len p.1))
    (hp0 : R.along.height p.1 p.2 = 0) (hq : q.2 ∈ Set.Icc 0 (R.len q.1))
    (hq0 : R.along.height q.1 q.2 = 0) (h : G.face q.1 = G.face p.1) :
    q = p ∨ (q.2 = R.len q.1 ∧ p = (G.nextPerm q.1, 0)) := by
  rcases hq.2.eq_or_lt with e | e
  · refine Or.inr ⟨e, huniq p _ (h.symm.trans (face_nextPerm q.1).symm) hp
      ⟨le_rfl, R.len_pos _⟩ hp0 ?_⟩
    rw [R.height_nextPerm_zero, ← e]
    exact hq0
  · exact Or.inl (huniq q p h ⟨hq.1, e⟩ hp hq0 hp0)

include hzero huniq in
/-- The zero of a fixed boundary cycle is at a lowest crossing. -/
theorem exists_low {d : G.Dart} {t : ℝ} (ht : t ∈ Set.Ico 0 (R.len d))
    (h0 : R.along.height d t = 0) (hπ : π (G.face d) = G.face d) :
    ∃ s ∈ R.lowCrossings, s.1 = d ∧ R.fixedPlace s = t := by
  obtain ⟨d', t', ⟨s, hs, hmem, heq⟩, hz, hf⟩ := hzero d t (Set.Ico_subset_Icc_self ht) h0
  change R.r * t - _ ∈ _ at hmem
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, hy⟩ := heq
  have h1 : 0 < R.r - 1 := sub_pos.2 R.one_lt
  rcases R.zero_cases huniq (p := (d, t))
      (q := (Strand.over s, R.r * t - g.before R.len s)) ht h0 hmem hz
      (hf.trans hπ) with e | ⟨e, e'⟩
  · simp only [Prod.mk.injEq] at e
    refine ⟨s, mem_filter.2 ⟨mem_univ _, e.1.trans hs.symm, ?_⟩, hs, ?_⟩
    · simpa using hy.symm
    · rw [fixedPlace, div_eq_iff h1.ne']
      linarith [e.2]
  · simp only [Prod.mk.injEq] at e e'
    obtain ⟨-, rfl⟩ := e'
    linarith [R.before_nonneg s, R.len_pos s.over]

include hzero huniq in
/-- The corner at the zero of a fixed boundary cycle is at two lowest crossings. -/
theorem exists_low_end {d : G.Dart} (h0 : R.along.height d (R.len d) = 0)
    (hπ : π (G.face d) = G.face d) :
    ∃ s ∈ R.lowCrossings, s.1 = d ∧ R.fixedPlace s = R.len d := by
  have hl : R.len d ∈ Set.Icc 0 (R.len d) := ⟨(R.len_pos d).le, le_rfl⟩
  obtain ⟨d', t', ⟨s, hs, hmem, heq⟩, hz, hf⟩ := hzero d (R.len d) hl h0
  change R.r * R.len d - _ ∈ _ at hmem
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, hy⟩ := heq
  have h1 : 0 < R.r - 1 := sub_pos.2 R.one_lt
  have hle := R.before_add_len_le_mul s
  rw [hs] at hle
  rcases R.zero_cases huniq (p := (G.nextPerm d, 0))
      (q := (Strand.over s, R.r * R.len d - g.before R.len s)) ⟨le_rfl, R.len_pos _⟩
      ((R.height_nextPerm_zero d).trans h0) hmem hz
      ((hf.trans hπ).trans (face_nextPerm d).symm) with e | ⟨e, e'⟩
  · simp only [Prod.mk.injEq] at e
    linarith [R.len_pos s.over, e.2]
  · simp only [Prod.mk.injEq, and_true] at e e'
    have he : s.over = d := (G.nextPerm.injective e').symm
    refine ⟨s, mem_filter.2 ⟨mem_univ _, he.trans hs.symm, ?_⟩, hs, ?_⟩
    · simpa using hy.symm
    · rw [fixedPlace, div_eq_iff h1.ne']
      rw [he] at e
      linarith

/-- The corners of fixed boundary cycles at their zeros. -/
def zeroCorners (π : Equiv.Perm G.Face) : Finset G.Dart :=
  univ.filter fun d => R.along.height d 0 = 0 ∧ π (G.face d) = G.face d

include hzero hfix huniq in
/-- The lowest crossings are one for a fixed boundary cycle and one for a corner at its zero. -/
theorem card_lowCrossings :
    R.lowCrossings.card = #(univ.filter fun O => π O = O) + (R.zeroCorners π).card := by
  rw [← card_filter_add_card_filter_not (s := R.lowCrossings)
    (fun s => R.fixedPlace s < R.len s.1)]
  have hmem : ∀ s ∈ R.lowCrossings, R.fixedPlace s ∈ Set.Icc 0 (R.len s.1) := fun s hs =>
    R.fixedPlace_mem (mem_filter.1 hs).2.1
  have huniq' : ∀ s ∈ R.lowCrossings, ∀ u ∈ R.lowCrossings, s.1 = u.1 →
      R.fixedPlace s = R.fixedPlace u → u = s := by
    intro s hs u hu hd he
    refine R.eq_of_fixed (mem_filter.1 hs).2.1 hd.symm (hmem s hs) (R.fixedPlace_spec s) ?_
    rw [he, R.fixedPlace_spec, (mem_filter.1 hu).2.1]
    exact hmem u hu
  congr 1
  · refine card_bij (fun s _ => G.face s.1) (fun s hs => ?_) (fun s hs u hu h => ?_) fun O hO => ?_
    · exact mem_filter.2 ⟨mem_univ _, R.face_fixed π hzero hfix (mem_filter.1 hs).1⟩
    · obtain ⟨hs, hs'⟩ := mem_filter.1 hs
      obtain ⟨hu, hu'⟩ := mem_filter.1 hu
      have h' := huniq (s.1, R.fixedPlace s) (u.1, R.fixedPlace u) h ⟨(hmem s hs).1, hs'⟩
        ⟨(hmem u hu).1, hu'⟩ (R.height_fixedPlace hfix hs)
        (R.height_fixedPlace hfix hu)
      simp only [Prod.mk.injEq] at h'
      exact huniq' u hu s hs h'.1.symm h'.2.symm
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep O
      obtain ⟨z, hz⟩ := R.along.exists_height_eq_zero d
      obtain ⟨⟨e, t⟩, he, ht, hred⟩ := R.along.exists_loc R.len_pos d z
      have h0 : R.along.height e t = 0 := by
        rw [← R.along.height_pos d (p := (e, t)) he, ← R.along.height_red R.len_pos d 0, hred 0,
          R.along.height_red, hz]
      have hface : G.face e = G.face d := Quotient.sound he.symm
      obtain ⟨s, hs, hse, hsX⟩ := R.exists_low huniq π hzero ht h0
        (by rw [hface]; exact (mem_filter.1 hO).2)
      refine ⟨s, mem_filter.2 ⟨hs, ?_⟩, by rw [hse]; exact hface⟩
      rw [hsX, hse]
      exact ht.2
  · have hlast : ∀ s ∈ R.lowCrossings.filter (fun s => ¬ R.fixedPlace s < R.len s.1),
        R.fixedPlace s = R.len s.1 := fun s hs =>
      le_antisymm (hmem s (mem_filter.1 hs).1).2 (not_lt.1 (mem_filter.1 hs).2)
    refine card_bij (fun s _ => G.nextPerm s.1) (fun s hs => ?_) (fun s hs u hu h => ?_)
      fun e he => ?_
    · refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · rw [R.height_nextPerm_zero, ← hlast s hs]
        exact R.height_fixedPlace hfix (mem_filter.1 hs).1
      · rw [face_nextPerm]
        exact R.face_fixed π hzero hfix (mem_filter.1 hs).1
    · have hd : s.1 = u.1 := G.nextPerm.injective h
      refine huniq' u (mem_filter.1 hu).1 s (mem_filter.1 hs).1 hd.symm ?_
      rw [hlast s hs, hlast u hu, hd]
    · obtain ⟨d, rfl⟩ := G.nextPerm.surjective e
      obtain ⟨-, h0, hπ⟩ := mem_filter.1 he
      rw [R.height_nextPerm_zero] at h0
      rw [face_nextPerm] at hπ
      obtain ⟨s, hs, hsd, hsX⟩ := R.exists_low_end huniq π hzero h0 hπ
      exact ⟨s, mem_filter.2 ⟨hs, by rw [hsX, hsd]; exact _root_.lt_irrefl _⟩, by rw [hsd]⟩

theorem isImage_first (p : G.Dart × ℝ) :
    R.IsImage (p.1, 0, p.2) ((R.tailImage p).1, 0, (R.tailImage p).2) :=
  ⟨g.first p.1, rfl, by simp [R.before_first, (R.len_pos _).le],
    by simp [R.before_first, tailImage]⟩

include hzero huniq in
/-- A corner at the zero of a fixed boundary cycle is fixed. -/
theorem tailImage_eq_self {e : G.Dart} (he : e ∈ R.zeroCorners π) :
    R.tailImage (e, 0) = (e, 0) := by
  obtain ⟨-, h0, hπ⟩ := mem_filter.1 he
  obtain ⟨s, hs, hse, hsX⟩ := R.exists_low huniq π hzero ⟨le_rfl, R.len_pos e⟩ h0 hπ
  obtain ⟨hso, hs0⟩ := (mem_filter.1 hs).2
  obtain rfl : g.first e = s := R.eq_of_fixed hso hse.symm
    ⟨le_rfl, (R.len_pos _).le⟩ (by
      have := R.fixedPlace_spec s
      rwa [hsX] at this) (by simp [R.before_first, (R.len_pos _).le])
  refine Prod.ext hso ?_
  simp [tailImage, hs0]

include hzero huniq hleaf hfix hcorner hcross in
/-- The fixed vertices are those with such a corner. -/
theorem card_fixedVertices :
    #(univ.filter fun v => g.vertexImage v = v) = (R.zeroCorners π).card := by
  have hfirst : ∀ d, (g.first d).over = g.base d := fun d => by
    rw [g.base_eq, List.head_eq_getElem]
    rfl
  have htail : ∀ d, g.vertexImage (G.tail d) = G.tail (R.tailImage (d, 0)).1 := fun d => by
    rw [g.vertexImage_tail]
    simp [tailImage, hfirst]
  have hshrink : ∀ d₀, g.vertexImage (G.tail d₀) = G.tail d₀ →
      R.cross.IsShrinkingMap d₀ R.tailImage R.r := by
    intro d₀ hv
    refine ⟨fun p hp _ => ?_, fun p _ hp => ⟨?_, ?_⟩, fun d _ s _ t _ => ⟨rfl, ?_⟩,
      fun p q _ _ hp hq hr => hcross p.1 q.1 p.2 hp q.2 hq hr⟩
    · refine tail_eq_iff.1 ?_
      rw [← hv, tail_eq_iff.2 hp, g.vertexImage_tail]
      simp [tailImage, hfirst]
    · exact (R.tailImage_mem (Set.Ico_subset_Icc_self hp)).1
    · exact lt_of_lt_of_le (add_lt_add_right (div_lt_div_of_pos_right hp.2 R.r_pos) _)
        (R.widthBefore_add_le (g.first p.1))
    · simp only [tailImage, add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos R.r_pos,
        le_refl]
  symm
  refine card_bij (fun e _ => G.tail e) (fun e he => ?_) (fun e he e' he' h => ?_) fun v hv => ?_
  · exact mem_filter.2 ⟨mem_univ _, by rw [htail, R.tailImage_eq_self huniq π hzero he]⟩
  · have hfe := R.tailImage_eq_self huniq π hzero he
    refine hcorner e e' ((hshrink e (by rw [htail, hfe])).rel_of_eq R.wid_pos R.one_lt
      (Equiv.Perm.SameCycle.refl _ _) (tail_eq_iff.1 h) ⟨le_rfl, R.wid_pos _⟩
      ⟨le_rfl, R.wid_pos _⟩ hfe (R.tailImage_eq_self huniq π hzero he'))
  · obtain ⟨d₀, rfl⟩ := Quotient.exists_rep v
    have hv' : g.vertexImage (G.tail d₀) = G.tail d₀ := (mem_filter.1 hv).2
    obtain ⟨⟨d, y⟩, hd, hy, hrel⟩ := (hshrink d₀ hv').exists_rel R.wid_pos R.one_lt
    have hd : G.σ.SameCycle d₀ d := hd
    have hy : y ∈ Set.Ico 0 (R.wid d) := hy
    have hy' := Set.Ico_subset_Icc_self hy
    rcases hfix _ _ ⟨⟨le_rfl, (R.len_pos d).le⟩, hy'⟩ (R.isImage_first (d, y))
      (.rel _ _ (Glued.short _ _ _ _ hy' (R.tailImage_mem (p := (d, y)) hy') hrel))
      with ⟨e0, h0⟩ | ⟨e0, -⟩
    swap
    · exact absurd e0 hy.2.ne
    obtain rfl : y = 0 := e0
    have h0 : R.along.height d 0 = 0 := h0
    have hT : R.tailImage (d, 0) = (d, 0) := by
      rcases Contour.isLone_of_isLocalMax R.wid_pos (a := (d, 0))
        ⟨le_rfl, (R.wid_pos d).le⟩ (hleaf d h0) _ (R.tailImage_mem (p := (d, 0)) hy') hrel with
        e | ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      · exact absurd e.symm (R.wid_pos d).ne'
      · have := R.widthBefore_add_le (g.first d)
        simp only [tailImage, zero_div, add_zero] at e
        linarith [div_pos (R.wid_pos (g.first d).1) R.r_pos]
    obtain ⟨hT1, hT2⟩ := Prod.ext_iff.1 hT
    simp only [tailImage, zero_div, add_zero] at hT1 hT2
    have hlow : g.first d ∈ R.lowCrossings := mem_filter.2 ⟨mem_univ _, hT1, hT2⟩
    refine ⟨d, mem_filter.2 ⟨mem_univ _, h0, R.face_fixed π hzero hfix hlow⟩, ?_⟩
    exact tail_eq_iff.2 hd.symm

include hzero huniq hleaf hfix hcorner hcross in
/-- **Without other fixed points the count is minus the fixed boundary cycles.** -/
theorem hopfCount_add_eq_zero : g.hopfCount + #{O | π O = O} = 0 := by
  rw [WalkMap.hopfCount, ← mul_sum, R.sum_flow_eq_low hfix,
    R.card_lowCrossings huniq π hzero hfix,
    R.card_fixedVertices hleaf huniq hcorner hcross π hzero hfix]
  push_cast
  ring

end Count

end Rectangles

namespace Folding

open Rectangles

variable (R : g.Folding)

/-- The rectangles of an iterate identify the same points. -/
theorem related_of_iterate {k : ℕ} (hk : k ≠ 0) {p q : RectPoint G}
    (h : (R.iterate hk).Related p q) : R.Related p q := by
  induction h with
  | rel a b hab =>
    refine .rel _ _ ?_
    cases hab with
    | turn d x y h => exact Glued.turn d x y h
    | short d d' t t' ht ht' h => exact Glued.short d d' t t' ht ht' h
    | long d d' t t' ht ht' h => exact Glued.long d d' t t' ht ht' h
  | refl a => exact .refl a
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The images of the short sides under the iterates respect the identifications. -/
theorem cross_invariant_iterate (k : ℕ) {p q : G.Dart × ℝ} (hp : p.2 ∈ Set.Icc 0 (R.wid p.1))
    (hq : q.2 ∈ Set.Icc 0 (R.wid q.1)) (h : R.cross.Rel p q) :
    R.cross.Rel (R.tailImage^[k] p) (R.tailImage^[k] q) := by
  induction k generalizing p q with
  | zero => exact h
  | succ k ih =>
    exact ih (R.tailImage_mem hp) (R.tailImage_mem hq)
      (R.cross_invariant p.1 q.1 p.2 hp q.2 hq h)

variable (hlink : ∀ d, ¬ R.IsLink d)
  (hone : ∀ d d', R.along.IsPeak d → R.along.IsPeak d' → G.face d = G.face d' → d = d')
  (π : Equiv.Perm G.Face)
  (hzero : ∀ d, ∀ t ∈ Set.Icc 0 (R.len d), R.along.height d t = 0 → ∃ d' t',
    R.IsImage (d, t, 0) (d', t', 0) ∧ R.along.height d' t' = 0 ∧ G.face d' = π (G.face d))

include hzero in
/-- A zero goes to a zero under the iterates too. -/
theorem exists_zero_iterate {k : ℕ} (hk : k ≠ 0) {d : G.Dart} {t : ℝ}
    (ht : t ∈ Set.Icc 0 (R.len d)) (h0 : R.along.height d t = 0) : ∃ d' t',
      (R.iterate hk).IsImage (d, t, 0) (d', t', 0) ∧ R.along.height d' t' = 0 ∧
        G.face d' = (π ^ k) (G.face d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction k with
  | zero =>
    obtain ⟨d', t', h, h', hf⟩ := hzero d t ht h0
    exact ⟨d', t', R.isImage_iterate_one_iff.2 h, h', by simpa using hf⟩
  | succ k ih =>
    obtain ⟨d', t', h, h', hf⟩ := ih k.succ_ne_zero
    have ht' : t' ∈ Set.Icc 0 (R.len d') := by
      obtain ⟨s, -, hm, e⟩ := h
      simp only [Prod.mk.injEq] at e
      rw [e.1, e.2.1]
      exact hm
    obtain ⟨d'', t'', h₂, h₂', hf₂⟩ := hzero d' t' ht' h'
    refine ⟨d'', t'', (R.isImage_iterate_succ_iff k.succ_ne_zero).2 ⟨_, h, h₂⟩, h₂', ?_⟩
    rw [hf₂, hf, pow_succ' _ (k + 1)]
    rfl

include hlink hone hzero in
/-- **A periodic point off the punctures.**  It is of period at most the rank of the homology of
the closed surface. -/
theorem exists_periodic (hG : G.IsConnected) (hmarked : G.marked = ∅)
    (hπ : g.PermutesFaces π) (hinj : Function.Injective hπ.closedMap)
    (hrank : 3 ≤ Module.finrank ℚ G.ClosedCycles) :
    ∃ k ∈ Finset.Icc 1 (Module.finrank ℚ G.ClosedCycles),
      ∃ x : R.panels.Space, x ∉ R.punctures ∧ R.stretch^[k] x = x := by
  obtain ⟨k, hk, hne⟩ := exists_hopfCount_ne hG hπ hinj hrank
  refine ⟨k, hk, ?_⟩
  have hk0 : k ≠ 0 := (Nat.lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.1 hk).1).ne'
  by_contra! hall
  have hleaf : ∀ d, R.along.height d 0 = 0 → R.cross.IsPeak d := fun d h0 => by
    by_contra hc
    exact hlink d ⟨hc, Contour.not_isLocalMax_of_height_eq_zero R.len_pos h0⟩
  -- the iterates of the stretched map are the maps of the iterates
  have hiter : ∀ (j : ℕ) (hj : j ≠ 0) (p q : RectPoint G) (hp : R.InRect p),
      (R.iterate hj).IsImage p q → ∃ hq : R.InRect q,
        R.stretch^[j] (R.panels.pt (R.point p hp)) = R.panels.pt (R.point q hq) := by
    intro j
    induction j with
    | zero => exact fun h => absurd rfl h
    | succ j ih =>
      intro hj p q hp h
      by_cases hj0 : j = 0
      · subst hj0
        have h := R.isImage_iterate_one_iff.1 h
        exact ⟨R.inRect_of_isImage hp h, R.stretch_point hp _ h⟩
      · obtain ⟨m, hm, hmq⟩ := (R.isImage_iterate_succ_iff hj0).1 h
        obtain ⟨hm', e⟩ := ih hj0 p m hp hm
        refine ⟨R.inRect_of_isImage hm' hmq, ?_⟩
        rw [Function.iterate_succ_apply', e]
        exact R.stretch_point hm' _ hmq
  have hfix : ∀ p q, (R.iterate hk0).InRect p → (R.iterate hk0).IsImage p q →
      (R.iterate hk0).Related p q → (R.iterate hk0).IsLongZero p := by
    intro p q hp h hrel
    obtain ⟨hq, e⟩ := hiter k hk0 p q hp h
    have hx : R.stretch^[k] (R.panels.pt (R.point p hp)) = R.panels.pt (R.point p hp) :=
      e.trans ((R.pt_eq_pt_iff hq hp).2 (R.related_of_iterate hk0 hrel).symm)
    have hmem : R.panels.pt (R.point p hp) ∈ R.punctures := by
      by_contra hc
      exact hall _ hc hx
    obtain ⟨a, ha, hpa⟩ := hmem
    have hrel' : R.Related (unzee a.1) p := by
      exact R.unzee_point p hp ▸ R.gluedSetoid_iff.1 (R.panels.pt_eq_pt.1 ha)
    rcases hpa with ⟨⟨d, t⟩, -, h0, e'⟩ | ⟨⟨d, t⟩, hd, -⟩
    · refine (R.isLongZero_iff_of_related hleaf hrel').1 ?_
      rw [e']
      exact Or.inl ⟨rfl, h0⟩
    · simp [hmarked] at hd
  refine hne ((R.iterate hk0).hopfCount_add_eq_zero hleaf (fun p q h hp hq hp0 hq0 => ?_)
    R.corner_unique (fun d d' t ht t' ht' h => ?_) (π ^ k)
    (fun d t ht h0 => R.exists_zero_iterate π hzero hk0 ht h0) hfix)
  · exact Contour.eq_of_height_eq_zero R.len_pos R.along_noPeak
      (fun d d' h hd hd' => hone d d' hd hd' (Quotient.sound h)) (sameCycle_of_face_eq h) hp hq
      hp0 hq0
  · rw [R.tailImage_iterate hk0, R.tailImage_iterate hk0]
    exact R.cross_invariant_iterate k (p := (d, t)) (q := (d', t')) ht ht' h

end Folding

end FatMap

end FatGraph

end Surface

end
