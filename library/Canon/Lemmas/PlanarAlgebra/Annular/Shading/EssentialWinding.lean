/-
A closed curve formed by gluing two annular diagrams goes around the hole at most once.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Gluing
import Mathlib.Data.Int.Interval

/-!
# The winding of a closed glued curve

A closed curve of two glued annuli that first returns to the middle point at which it begins after
moving by `a` periods has `a ∈ {-1, 0, 1}`.  The proof counts, modulo two, the points of one period
of the curve that lie before a point of the middle line: the count is constant along the translate
of the curve by one period and it would differ at two of its points.

## Main results

* `AnnularTL.Point.abs_pos_sub_lt`, `AnnularTL.Diagram.odd_pos_sub`: curves returning to one
  circle span less than a period and join points of opposite parity.
* `AnnularTL.Gluing.winding_eq_one_or_neg_one`: the winding of an essential glued curve is `±1`.
-/

namespace AnnularTL

namespace Diagram

variable {n p : ℕ}

/-- A curve that returns to the inner circle spans less than one period. -/
theorem abs_pos_sub_lt (D : Diagram n p) {a b : Point n}
    (h : D.arc (Sum.inl a) = Sum.inl b) : |b.pos - a.pos| < n := by
  suffices key : ∀ a b : Point n, D.arc (Sum.inl a) = Sum.inl b → b.pos - a.pos < n by
    have h' : D.arc (Sum.inl b) = Sum.inl a := by rw [← h, D.arc_arc]
    have h₁ := key a b h
    have h₂ := key b a h'
    exact abs_lt.2 ⟨by omega, h₁⟩
  intro a b h
  by_contra hlt
  have ht : D.arc (Sum.inl (a.translate 1)) = Sum.inl (b.translate 1) := by
    have := D.arc_translate 1 (Sum.inl a)
    rwa [h] at this
  have hn : (0 : ℤ) < n := by exact_mod_cast Fin.pos a.2
  have ha : (a.translate 1).pos = a.pos + n := by simp [Point.pos_translate]
  have hb : (b.translate 1).pos = b.pos + n := by simp [Point.pos_translate]
  rcases eq_or_lt_of_le (show a.pos + n ≤ b.pos by omega) with heq | hlt'
  · have hab : a.translate 1 = b := Point.pos_injective (ha.trans heq)
    have := congrArg D.arc h
    rw [D.arc_arc, ← hab, ht, ← hab] at this
    have := congrArg Point.pos (Sum.inl.inj this)
    simp [Point.pos_translate] at this
    omega
  · refine D.noncrossing (Sum.inl a) (Sum.inl (a.translate 1)) ?_ ?_ ?_
    · show a.pos < _
      omega
    · rw [h]
      show _ < b.pos
      omega
    · rw [h, ht]
      show b.pos < _
      omega

/-- A curve that returns to the inner circle joins two points of opposite parity. -/
theorem odd_pos_sub (D : Diagram n p) {a b : Point n}
    (h : D.arc (Sum.inl a) = Sum.inl b) : Odd (b.pos - a.pos) := by
  suffices key : ∀ a b : Point n, D.arc (Sum.inl a) = Sum.inl b → a.pos < b.pos →
      Odd (b.pos - a.pos) by
    have h' : D.arc (Sum.inl b) = Sum.inl a := by rw [← h, D.arc_arc]
    rcases lt_trichotomy a.pos b.pos with hlt | heq | hlt
    · exact key a b h hlt
    · exact absurd (h.trans (congrArg Sum.inl (Point.pos_injective heq).symm)) (D.arc_ne _)
    · simpa using (key b a h' hlt).neg
  intro a b h hlt
  classical
  let M : Finset (Boundary n p) :=
    (Finset.Ioo a.pos b.pos).image fun j => Sum.inl (a.shift (j - a.pos))
  have hM : M.card = (Finset.Ioo a.pos b.pos).card := by
    refine Finset.card_image_of_injective _ fun i j e => ?_
    have := congrArg Point.pos (Sum.inl.inj e)
    simp only [Point.pos_shift] at this
    omega
  have heven : Even M.card := by
    refine even_card_of_free_involution M D.arc D.arc_arc D.arc_ne fun u hu => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_Ioo] at hj
    have hb := D.between_arc (v := Sum.inl a) (u := Sum.inl (a.shift (j - a.pos)))
      (by show a.pos < _; rw [Point.pos_shift]; omega)
      (by rw [h]; show _ < b.pos; rw [Point.pos_shift]; omega)
    rcases hu' : D.arc (Sum.inl (a.shift (j - a.pos))) with c | c <;> rw [hu', h] at hb
    · refine Finset.mem_image.2 ⟨c.pos, Finset.mem_Ioo.2 hb, ?_⟩
      exact congrArg Sum.inl (Point.pos_injective (by rw [Point.pos_shift]; ring))
    · exact absurd hb.2 id
  rw [hM, Int.card_Ioo] at heven
  obtain ⟨c, hc⟩ := heven
  exact ⟨c, by omega⟩

end Diagram

namespace Gluing

variable {n p s : ℕ} {E : Diagram p s} {D : Diagram n p}

/-- Each step between middle points changes the side. -/
theorem snd_of_step_inr {u u' : State p} (h : step E D u = Sum.inr u') : u'.2 = !u.2 := by
  obtain ⟨v, _ | _⟩ := u <;> simp only [step] at h <;> split at h <;> cases h <;> rfl

/-- A curve that returns to its first state up to translation never reaches the boundary. -/
theorem exists_walk_of_period {K : ℕ} (hK : 0 < K) {a : ℤ} {S : State p}
    (h : walk E D K (Sum.inr S) = Sum.inr (translateState a S)) (k : ℕ) :
    ∃ u, walk E D k (Sum.inr S) = Sum.inr u := by
  refine exists_walk_eq_inr (Nat.le_mul_of_pos_right k hK) (u := translateState (k * a) S) ?_
  generalize k = m
  induction m with
  | zero => simp [walk_zero, translateState, Point.translate]
  | succ m ih =>
    rw [Nat.succ_mul, walk_add, h, ← Sum.map_inr (Boundary.translate a) (translateState a) S,
      walk_translate, ih, Sum.map_inr]
    simp only [translateState, Point.translate, Sum.inr.injEq, Prod.mk.injEq, and_true]
    push_cast
    ring

/-- On a curve that first returns to its first middle point after `K` steps, the `K` middle
points passed are different up to translation. -/
theorem eq_of_index_eq {r : Fin p} {K : ℕ}
    (hfirst : ∀ t, 0 < t → t < K → ∀ u, walk E D t (Sum.inr ((0, r), true)) = Sum.inr u →
      u.1.2 ≠ r)
    {t t' : ℕ} (ht : t < K) (ht' : t' < K) {u u' : State p}
    (hu : walk E D t (Sum.inr ((0, r), true)) = Sum.inr u)
    (hu' : walk E D t' (Sum.inr ((0, r), true)) = Sum.inr u') (he : u.1.2 = u'.1.2) : t = t' := by
  wlog hlt : t < t' generalizing t t' u u'
  · rcases Nat.lt_or_eq_of_le (not_lt.1 hlt) with h | h
    · exact (this ht' ht hu' hu he.symm h).symm
    · exact h.symm
  exfalso
  obtain ⟨b, hb⟩ : ∃ b : ℤ, u'.1 = u.1.translate b :=
    ⟨u'.1.1 - u.1.1, Prod.ext (by simp [Point.translate]) (by simpa [Point.translate] using he.symm)⟩
  by_cases hbool : u'.2 = u.2
  · have hu'' : u' = translateState b u := Prod.ext hb hbool
    obtain ⟨m, hm⟩ := exists_walk_eq_inr (Nat.sub_le t' t) hu'
    have h1 : walk E D t (Sum.inr m) = Sum.inr u' := by
      rw [← hm, ← walk_add, Nat.add_sub_cancel' hlt.le, hu']
    have h2 := walk_flip h1
    have h3 := walk_translate E D b t (Sum.inr (flip u))
    rw [Sum.map_inr, walk_flip hu, Sum.map_inr] at h3
    rw [hu'', show flip (translateState b u) = translateState b (flip u) from rfl, h3] at h2
    have h4 := congrArg (fun v => v.1.2) (Sum.inr.inj h2)
    exact hfirst (t' - t) (by omega) (by omega) m hm h4.symm
  · have halt : ∀ d v, walk E D d (Sum.inr ((0, r), true)) = Sum.inr v →
        v.2 = decide (d % 2 = 0) := by
      intro d
      induction d with
      | zero => intro v hv; cases hv; rfl
      | succ d ih =>
        intro v hv
        obtain ⟨w, hw⟩ := exists_walk_eq_inr (Nat.le_succ d) hv
        rw [walk_succ, hw] at hv
        rw [snd_of_step_inr hv, ih w hw, ← decide_not, decide_eq_decide]
        omega
    have hu2 : u' = translateState b (flip u) := by
      refine Prod.ext hb ?_
      show u'.2 = !u.2
      cases h1 : u'.2 <;> cases h2 : u.2 <;> simp_all
    have h1 := halt t u hu
    have h2 := halt t' u' hu'
    rw [h1, h2, decide_eq_decide] at hbool
    obtain ⟨m, hm⟩ : ∃ m, t' = t + (2 * m + 1) := ⟨(t' - t - 1) / 2, by omega⟩
    obtain ⟨w, hw⟩ := exists_walk_eq_inr (show t + m ≤ t' by omega) hu'
    obtain ⟨w', hw'⟩ := exists_walk_eq_inr (show t + (m + 1) ≤ t' by omega) hu'
    have h3 : walk E D m (Sum.inr w') = Sum.inr u' := by
      rw [← hw', ← walk_add, show m + (t + (m + 1)) = t' by omega, hu']
    have h4 := walk_flip h3
    rw [hu2, show flip (translateState b (flip u)) = translateState b u by
      simp [flip, translateState], ← Sum.map_inr (Boundary.translate b) (translateState b) u,
      walk_translate] at h4
    have h5 : walk E D m (Sum.inr u) = Sum.inr w := by
      rw [← hu, ← walk_add, show m + t = t + m by omega, hw]
    rw [h5, Sum.map_inr] at h4
    have hstep : step E D w = Sum.inr w' := by
      rw [show t + (m + 1) = (t + m) + 1 by omega, walk_succ, hw] at hw'
      exact hw'
    have hw2 : w' = translateState b (flip w) := by
      have := congrArg flip (Sum.inr.inj h4)
      rw [flip_flip] at this
      rw [← this]
      simp [flip, translateState]
    rw [hw2] at hstep
    obtain ⟨v, _ | _⟩ := w <;> simp only [step, flip, translateState] at hstep <;>
      split at hstep <;> cases hstep
    · rename_i e
      have hb0 : b = 0 := by
        have h6 := D.arc_translate b (Sum.inr v)
        rw [e] at h6
        change D.arc (Sum.inr (v.translate b)) = _ at h6
        have h7 := congrArg D.arc e
        rw [D.arc_arc, h6] at h7
        have := congrArg Prod.fst (Sum.inr.inj h7)
        simp [Point.translate] at this
        omega
      subst hb0
      exact D.arc_ne _ (e.trans (by simp [Point.translate]))
    · rename_i e
      have hb0 : b = 0 := by
        have h6 := E.arc_translate b (Sum.inl v)
        rw [e] at h6
        change E.arc (Sum.inl (v.translate b)) = _ at h6
        have h7 := congrArg E.arc e
        rw [E.arc_arc, h6] at h7
        have := congrArg Prod.fst (Sum.inl.inj h7)
        simp [Point.translate] at this
        omega
      subst hb0
      exact E.arc_ne _ (e.trans (by simp [Point.translate]))

/-- The number, modulo two, of points of a set on the middle line before a position. -/
def countBefore (P : Finset (Point p)) (z : Point p) : ZMod 2 :=
  (P.filter fun q => q.pos < z.pos).card

/-- **A closed glued curve goes around the hole at most once.** -/
theorem winding_eq_one_or_neg_one {r : Fin p} {K : ℕ} {a : ℤ} (hK : 0 < K) (ha : a ≠ 0)
    (hper : walk E D K (Sum.inr ((0, r), true)) = Sum.inr (translateState a ((0, r), true)))
    (hfirst : ∀ t, 0 < t → t < K → ∀ u, walk E D t (Sum.inr ((0, r), true)) = Sum.inr u →
      u.1.2 ≠ r) : a = 1 ∨ a = -1 := by
  classical
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨ha1, ha2⟩ := hcon
  choose u hu using exists_walk_of_period hK hper
  have huK : ∀ t, u (t + K) = translateState a (u t) := by
    intro t
    have h := hu (t + K)
    rw [walk_add, hper, ← Sum.map_inr (Boundary.translate a) (translateState a),
      walk_translate, hu t, Sum.map_inr] at h
    exact (Sum.inr.inj h).symm
  have hstep : ∀ t, step E D (u t) = Sum.inr (u (t + 1)) := by
    intro t
    have h := hu (t + 1)
    rw [walk_succ, hu t] at h
    exact h
  have hu0 : u 0 = ((0, r), true) := (Sum.inr.inj (hu 0)).symm
  have hside : ∀ t, (u t).2 = decide (t % 2 = 0) := by
    intro t
    induction t with
    | zero => simp [hu0]
    | succ t ih =>
      rw [snd_of_step_inr (hstep t), ih, ← decide_not, decide_eq_decide]
      omega
  have hKeven : K % 2 = 0 := by
    have := hside K
    rw [show K = 0 + K by omega, huK 0, Nat.zero_add, hu0] at this
    simpa [translateState] using this.symm
  have hmul : ∀ t q, (u (t + q * K)).1.2 = (u t).1.2 := by
    intro t q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, huK]; exact ih
  have hper_index : ∀ t, (u t).1.2 = (u (t % K)).1.2 := fun t => by
    conv_lhs => rw [← Nat.mod_add_div' t K]
    exact hmul _ _
  have hinj : ∀ t t', (u t).1.2 = (u t').1.2 → t % K = t' % K := fun t t' h =>
    eq_of_index_eq hfirst (Nat.mod_lt _ hK) (Nat.mod_lt _ hK) (hu _) (hu _)
      (by rw [← hper_index, ← hper_index, h])
  -- the class of a lifted point
  let InClass : Point p → Prop := fun z => ∃ t, (u t).1.2 = z.2
  -- D joins the points of a step from the inner side
  have hD : ∀ t, (u t).2 = false → D.arc (Sum.inr (u t).1) = Sum.inr (u (t + 1)).1 := by
    intro t ht
    have := hstep t
    rw [← Prod.mk.eta (p := u t), ht] at this
    simp only [step] at this
    split at this <;> simp only [Sum.inr.injEq, reduceCtorEq] at this
    rw [← this]
    assumption
  have hE : ∀ t, (u t).2 = true → E.arc (Sum.inl (u t).1) = Sum.inl (u (t + 1)).1 := by
    intro t ht
    have := hstep t
    rw [← Prod.mk.eta (p := u t), ht] at this
    simp only [step] at this
    split at this <;> simp only [Sum.inr.injEq, reduceCtorEq] at this
    rw [← this]
    assumption
  -- a widest curve of the class on the inner side
  let odds : Finset ℕ := (Finset.range K).filter fun t => t % 2 = 1
  have hodds : odds.Nonempty := ⟨1, by simp [odds]; omega⟩
  obtain ⟨t₀, ht₀mem, hmax⟩ :=
    odds.exists_max_image (fun t => |(u (t + 1)).1.pos - (u t).1.pos|) hodds
  simp only [odds, Finset.mem_filter, Finset.mem_range] at ht₀mem
  set v := (u t₀).1 with hv
  set w := (u (t₀ + 1)).1 with hw
  have hvside : (u t₀).2 = false := by
    rw [hside]; simp; omega
  have hvw : D.arc (Sum.inr v) = Sum.inr w := hD t₀ hvside
  have hspan : ∀ z z', InClass z → D.arc (Sum.inr z) = Sum.inr z' →
      |z'.pos - z.pos| ≤ |w.pos - v.pos| := by
    rintro z z' ⟨t, ht⟩ hz
    obtain ⟨c, rfl⟩ : ∃ c, z = (u (t % K)).1.translate c :=
      ⟨z.1 - (u (t % K)).1.1, Prod.ext (by simp [Point.translate])
        (by simp [Point.translate, ← ht, hper_index t])⟩
    have hlt := Nat.mod_lt t hK
    generalize t % K = t₁ at hlt hz ⊢
    have htr := D.arc_translate c (Sum.inr (u t₁).1)
    change D.arc (Sum.inr ((u t₁).1.translate c)) = _ at htr
    rw [hz] at htr
    rcases Nat.mod_two_eq_zero_or_one t₁ with h0 | h1
    · -- the curve arrives from the previous point
      rcases Nat.eq_zero_or_pos t₁ with rfl | hpos
      · have hs : (u (K - 1)).2 = false := by rw [hside]; simp; omega
        have h1 := hD _ hs
        rw [show K - 1 + 1 = 0 + K by omega, huK] at h1
        have h2 := congrArg D.arc h1
        rw [D.arc_arc] at h2
        have h3 := D.arc_translate (c - a) (Sum.inr (translateState a (u 0)).1)
        rw [← h2] at h3
        have h4 : (Boundary.translate (c - a) (Sum.inr (translateState a (u 0)).1) : Boundary n p) =
            Sum.inr ((u 0).1.translate c) := by
          simp [Boundary.translate, translateState, Point.translate, add_assoc]
        rw [h4, hz] at h3
        rw [Sum.inr.inj h3]
        have := hmax (K - 1) (by simp [odds]; omega)
        rw [show K - 1 + 1 = 0 + K by omega, huK] at this
        simp only [translateState, Point.pos_translate] at this ⊢
        rw [abs_sub_comm]
        refine le_trans (le_of_eq ?_) this
        congr 1
        ring
      · have hs : (u (t₁ - 1)).2 = false := by rw [hside]; simp; omega
        have h1 := hD _ hs
        rw [show t₁ - 1 + 1 = t₁ by omega] at h1
        have h2 := congrArg D.arc h1
        rw [D.arc_arc] at h2
        rw [← h2] at htr
        rw [Sum.inr.inj htr]
        have := hmax (t₁ - 1) (by simp [odds]; omega)
        rw [show t₁ - 1 + 1 = t₁ by omega] at this
        simp only [Point.pos_translate] at this ⊢
        rw [abs_sub_comm]
        simpa using this
    · have hs : (u t₁).2 = false := by rw [hside]; simp; omega
      rw [hD t₁ hs] at htr
      rw [Sum.inr.inj htr]
      have := hmax t₁ (by simp [odds]; omega)
      simpa [Point.pos_translate] using this
  -- no curve of the class passes over the ends of the widest one
  have hnostraddle : ∀ m z z', InClass z → D.arc (Sum.inr z) = Sum.inr z' →
      ∀ x, (x = v.translate m ∨ x = w.translate m) → z.pos < x.pos → x.pos < z'.pos → False := by
    intro m z z' hz hzz x hx h1 h2
    have harc : ∀ y, (y = v.translate m ∨ y = w.translate m) → ∃ y', D.arc (Sum.inr y) = Sum.inr y' ∧
        |y'.pos - y.pos| = |w.pos - v.pos| := by
      have hm := D.arc_translate m (Sum.inr v)
      change D.arc (Sum.inr (v.translate m)) = _ at hm
      rw [hvw] at hm
      rintro y (rfl | rfl)
      · exact ⟨w.translate m, hm, by simp [Point.pos_translate]⟩
      · have hm' := congrArg D.arc hm
        rw [D.arc_arc] at hm'
        exact ⟨v.translate m, hm'.symm, by
          simp [Point.pos_translate, abs_sub_comm]⟩
    obtain ⟨y, hy, hwid⟩ := harc x hx
    have hz' : D.arc (Sum.inr z') = Sum.inr z := by rw [← hzz, D.arc_arc]
    have hb := D.between_arc (v := Sum.inr z') (u := Sum.inr x) h2 (by rw [hz']; exact h1)
    rw [hy, hz'] at hb
    have hle := hspan z z' hz hzz
    simp only [Boundary.Before] at hb
    rw [← hwid] at hle
    have h3 : |y.pos - x.pos| < |z'.pos - z.pos| := by
      rw [abs_of_pos (show 0 < z'.pos - z.pos by omega)]
      exact abs_lt.2 ⟨by omega, by omega⟩
    omega
  -- one period of the curve from `w`
  let P : Finset (Point p) := (Finset.range K).image fun i => (u (t₀ + 1 + i)).1
  have hPclass : ∀ q ∈ P, InClass q := by
    simp only [P, Finset.mem_image]
    rintro q ⟨i, -, rfl⟩
    exact ⟨_, rfl⟩
  have hPoff : ∀ i i', i < K → i' < K → ∀ c : ℤ,
      (u (t₀ + 1 + i)).1 = (u (t₀ + 1 + i')).1.translate c → i = i' ∧ c = 0 := by
    intro i i' hi hi' c h
    have hmod : (t₀ + 1 + i) % K = (t₀ + 1 + i') % K :=
      hinj _ _ (by rw [h]; rfl)
    have hii : i = i' := by
      have h' := Nat.ModEq.add_left_cancel' (t₀ + 1) (show t₀ + 1 + i ≡ t₀ + 1 + i' [MOD K] from hmod)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h'
      exact h'
    subst hii
    have := congrArg Prod.fst h
    simp [Point.translate] at this
    exact ⟨rfl, this⟩
  have hmemP : ∀ i c, i < K → (u (t₀ + 1 + i)).1.translate c ∈ P → c = 0 := by
    intro i c hi h
    simp only [P, Finset.mem_image, Finset.mem_range] at h
    obtain ⟨i', hi', h⟩ := h
    exact (hPoff i' i hi' hi c h).2
  have hwP : w = (u (t₀ + 1 + 0)).1 := rfl
  have hvP : v.translate a = (u (t₀ + 1 + (K - 1))).1 := by
    rw [show t₀ + 1 + (K - 1) = t₀ + K by omega, huK]
    rfl
  have hvnot : ∀ c, c ≠ a → v.translate c ∉ P := by
    intro c hc h
    have e : v.translate c = (u (t₀ + 1 + (K - 1))).1.translate (c - a) := by
      rw [← hvP]; simp [Point.translate]
    rw [e] at h
    exact hc (by have := hmemP (K - 1) (c - a) (by omega) h; omega)
  have hwnot : ∀ c, c ≠ 0 → w.translate c ∉ P := fun c hc h => hc (hmemP 0 c hK h)
  -- the set closed under the inner diagram
  let Pd : Finset (Point p) := P ∪ {v, w.translate a}
  have hPd_class : ∀ q ∈ Pd, InClass q := by
    simp only [Pd, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rintro q (h | rfl | rfl)
    · exact hPclass q h
    · exact ⟨t₀, rfl⟩
    · exact ⟨t₀ + 1, rfl⟩
  have hside1 : ∀ i, (u (t₀ + 1 + i)).2 = decide (i % 2 = 0) := fun i => by
    rw [hside, decide_eq_decide]; omega
  have hwv : D.arc (Sum.inr w) = Sum.inr v := by rw [← hvw, D.arc_arc]
  have hwva : D.arc (Sum.inr (w.translate a)) = Sum.inr (v.translate a) := by
    have := D.arc_translate a (Sum.inr w)
    rwa [hwv] at this
  have hPd_closed : ∀ q ∈ Pd.map ⟨(Sum.inr : Point p → Boundary n p), Sum.inr_injective⟩,
      D.arc q ∈ Pd.map ⟨(Sum.inr : Point p → Boundary n p), Sum.inr_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro _ ⟨q, hq, rfl⟩
    simp only [Pd, P, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton] at hq
    suffices ∃ q' ∈ Pd, D.arc (Sum.inr q) = Sum.inr q' by
      obtain ⟨q', hq', h⟩ := this
      exact ⟨q', hq', h.symm⟩
    rcases hq with ⟨i, hi, rfl⟩ | rfl | rfl
    · rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact ⟨v, by simp [Pd], hwv⟩
        · have h1 := hD (t₀ + 1 + (i - 1)) (by rw [hside1]; simp; omega)
          rw [show t₀ + 1 + (i - 1) + 1 = t₀ + 1 + i by omega] at h1
          refine ⟨(u (t₀ + 1 + (i - 1))).1, Finset.mem_union_left _ ?_, by rw [← h1, D.arc_arc]⟩
          exact Finset.mem_image.2 ⟨i - 1, Finset.mem_range.2 (by omega), rfl⟩
      · rcases Nat.lt_or_ge (i + 1) K with h | h
        · refine ⟨_, Finset.mem_union_left _ (Finset.mem_image.2 ⟨i + 1, Finset.mem_range.2 h, rfl⟩),
            ?_⟩
          rw [show t₀ + 1 + (i + 1) = t₀ + 1 + i + 1 by omega]
          exact hD _ (by rw [hside1]; simp; omega)
        · refine ⟨w.translate a, by simp [Pd], ?_⟩
          rw [show i = K - 1 by omega, ← hvP, ← hwva, D.arc_arc]
    · exact ⟨w, Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_range.2 hK, rfl⟩), hvw⟩
    · exact ⟨v.translate a,
        Finset.mem_union_left _ (Finset.mem_image.2 ⟨K - 1, Finset.mem_range.2 (by omega), hvP.symm⟩),
        hwva⟩
  have hextra : ∀ z : Point p, (({v, w.translate a} : Finset (Point p)).filter fun q =>
      q.pos < z.pos).card = ((if v.pos < z.pos then 1 else 0) +
        if (w.translate a).pos < z.pos then 1 else 0 : ℕ) := by
    intro z
    have hne : v ≠ w.translate a := fun h => by
      have := congrArg Prod.snd h
      have h' := hinj t₀ (t₀ + 1) this
      rcases Nat.lt_or_ge (t₀ + 1) K with hl | hl
      · rw [Nat.mod_eq_of_lt ht₀mem.1, Nat.mod_eq_of_lt hl] at h'; omega
      · rw [show t₀ + 1 = K by omega, Nat.mod_self, Nat.mod_eq_of_lt ht₀mem.1] at h'; omega
    rw [Finset.filter_insert, Finset.filter_singleton]
    by_cases h1 : v.pos < z.pos <;> by_cases h2 : (w.translate a).pos < z.pos <;>
      simp [h1, h2, hne]
  have hsplit : ∀ z : Point p, ((Pd.filter fun q => q.pos < z.pos).card : ZMod 2) =
      countBefore P z + ((if v.pos < z.pos then 1 else 0) +
        if (w.translate a).pos < z.pos then 1 else 0) := by
    intro z
    have hdisj : Disjoint P ({v, w.translate a} : Finset (Point p)) := by
      simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      refine ⟨fun h => ?_, hwnot a ha⟩
      exact hvnot 0 (Ne.symm ha) (by simpa [Point.translate] using h)
    simp only [Pd]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj), hextra, Nat.cast_add, countBefore]
    congr 1
    push_cast
    rfl
  have hPd_even : (Pd.card : ZMod 2) = 0 := by
    rw [← Finset.card_map ⟨(Sum.inr : Point p → Boundary n p), Sum.inr_injective⟩]
    exact ZMod.natCast_eq_zero_iff_even.2
      (even_card_of_free_involution _ D.arc D.arc_arc D.arc_ne hPd_closed)
  have hbelow : ∀ z, z ∉ Pd → ((Pd.filter fun q => q.pos < z.pos).card : ZMod 2) =
      Diagram.parityBefore (Pd.map ⟨(Sum.inr : Point p → Boundary n p), Sum.inr_injective⟩)
        (Sum.inr z) := by
    intro z hz
    have h1 : ((Pd.map ⟨(Sum.inr : Point p → Boundary n p), Sum.inr_injective⟩).filter
        fun q => Boundary.Before q (Sum.inr z)).card = (Pd.filter fun q => ¬ q.pos < z.pos).card := by
      rw [Finset.filter_map, Finset.card_map]
      refine congrArg Finset.card (Finset.filter_congr fun q hq => ?_)
      show z.pos < q.pos ↔ _
      exact ⟨fun h => not_lt.2 h.le, fun h => lt_of_le_of_ne (not_lt.1 h)
        fun e => hz (Point.pos_injective e ▸ hq)⟩
    have h2 := Finset.card_filter_add_card_filter_not (s := Pd) (fun q => q.pos < z.pos)
    rw [← h2, Nat.cast_add] at hPd_even
    simp only [Diagram.parityBefore, h1]
    generalize ((Pd.filter fun q => q.pos < z.pos).card : ZMod 2) = x at hPd_even ⊢
    generalize ((Pd.filter fun q => ¬ q.pos < z.pos).card : ZMod 2) = y at hPd_even ⊢
    revert x y
    decide
  -- the count at an end of the widest curve, moved by a period
  have hatend : ∀ m x, (x = v.translate m ∨ x = w.translate m) → x ∉ Pd →
      countBefore P x =
        (if v.pos < x.pos then 1 else 0) + if (w.translate a).pos < x.pos then 1 else 0 := by
    intro m x hx hxPd
    have heven : Even (Pd.filter fun q => q.pos < x.pos).card := by
      rw [← Finset.card_map ⟨(Sum.inr : Point p → Boundary n p), Sum.inr_injective⟩]
      refine even_card_of_free_involution _ D.arc D.arc_arc D.arc_ne fun q hq => ?_
      obtain ⟨q, hqmem, rfl⟩ := Finset.mem_map.1 hq
      obtain hq := Finset.mem_filter.1 hqmem
      obtain ⟨q', hq', he⟩ := Finset.mem_map.1 (hPd_closed _ (Finset.mem_map.2 ⟨q, hq.1, rfl⟩))
      refine Finset.mem_map.2 ⟨q', Finset.mem_filter.2 ⟨hq', ?_⟩, he⟩
      by_contra hlt
      exact hnostraddle m q q' (hPd_class q hq.1) he.symm x hx hq.2
        (lt_of_le_of_ne (not_lt.1 hlt) fun e => hxPd (Point.pos_injective e ▸ hq'))
    have h := hsplit x
    rw [ZMod.natCast_eq_zero_iff_even.2 heven] at h
    generalize countBefore P x = c at h ⊢
    generalize ((if v.pos < x.pos then (1 : ZMod 2) else 0) +
      if (w.translate a).pos < x.pos then 1 else 0) = d at h ⊢
    revert c d
    decide
  -- the count is constant along the moved period
  let Q : ℕ → Point p := fun i => (u (t₀ + 1 + i)).1.translate 1
  have hQ : ∀ i, i < K → Q i ∉ Pd ∧ Q i ∉ P := by
    intro i hi
    have hnP : Q i ∉ P := fun h => one_ne_zero (hmemP i 1 hi h)
    refine ⟨?_, hnP⟩
    simp only [Pd, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hnP, fun h => ?_, fun h => ?_⟩
    · have h' : (u (t₀ + 1 + (K - 1))).1 = (u (t₀ + 1 + i)).1.translate (1 + a) := by
        rw [← hvP, ← h]; simp [Q, Point.translate]; ring
      exact absurd (hPoff (K - 1) i (by omega) hi _ h').2 (by omega)
    · have h' : (u (t₀ + 1 + 0)).1 = (u (t₀ + 1 + i)).1.translate (1 - a) := by
        rw [← hwP]
        calc w = (w.translate a).translate (-a) := by simp [Point.translate]
          _ = (Q i).translate (-a) := by rw [← h]
          _ = _ := by simp [Q, Point.translate]; ring
      exact absurd (hPoff 0 i hK hi _ h').2 (by omega)
  have hconst : ∀ i, i < K → countBefore P (Q i) = countBefore P (Q 0) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      obtain ⟨hQ1, hQ2⟩ := hQ i (by omega)
      obtain ⟨hQ1', hQ2'⟩ := hQ (i + 1) hi
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
      · -- a curve of the outer diagram
        let Pe := P.map ⟨(Sum.inl : Point p → Boundary p s), Sum.inl_injective⟩
        have hclosed : ∀ q ∈ Pe, E.arc q ∈ Pe := by
          simp only [Pe, P, Finset.mem_map, Finset.mem_image, Finset.mem_range,
            Function.Embedding.coeFn_mk]
          rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
          · refine ⟨_, ⟨j + 1, by omega, rfl⟩, ?_⟩
            rw [show t₀ + 1 + (j + 1) = t₀ + 1 + j + 1 by omega]
            exact (hE _ (by rw [hside1]; simp; omega)).symm
          · have h2 := hE (t₀ + 1 + (j - 1)) (by rw [hside1]; simp; omega)
            rw [show t₀ + 1 + (j - 1) + 1 = t₀ + 1 + j by omega] at h2
            exact ⟨_, ⟨j - 1, by omega, rfl⟩, by rw [← h2, E.arc_arc]⟩
        have hpb : ∀ z, Diagram.parityBefore Pe (Sum.inl z) = countBefore P z := fun z => by
          simp only [Diagram.parityBefore, Pe, Finset.filter_map, Finset.card_map, countBefore]
          rfl
        have harc : E.arc (Sum.inl (Q i)) = Sum.inl (Q (i + 1)) := by
          have := E.arc_translate 1 (Sum.inl (u (t₀ + 1 + i)).1)
          rw [hE _ (by rw [hside1]; simp; omega)] at this
          exact this
        have := E.parityBefore_arc Pe hclosed (v := Sum.inl (Q i)) (by simpa [Pe] using hQ2)
        rw [harc, hpb, hpb] at this
        exact this
      · -- a curve of the inner diagram
        have harc : D.arc (Sum.inr (Q i)) = Sum.inr (Q (i + 1)) := by
          have := D.arc_translate 1 (Sum.inr (u (t₀ + 1 + i)).1)
          rw [hD _ (by rw [hside1]; simp; omega)] at this
          exact this
        have := D.parityBefore_arc _ hPd_closed (v := Sum.inr (Q i)) (by simpa using hQ1)
        rw [harc, ← hbelow _ hQ1, ← hbelow _ hQ1', hsplit, hsplit] at this
        have hc1 : InClass (Q i) := ⟨t₀ + 1 + i, rfl⟩
        have hc2 : InClass (Q (i + 1)) := ⟨t₀ + 1 + (i + 1), rfl⟩
        have harc' : D.arc (Sum.inr (Q (i + 1))) = Sum.inr (Q i) := by rw [← harc, D.arc_arc]
        have hsame : ∀ m x, (x = v.translate m ∨ x = w.translate m) → x ∈ Pd →
            ((x.pos < (Q i).pos) ↔ (x.pos < (Q (i + 1)).pos)) := by
          intro m x hx hxm
          constructor <;> intro h
          · by_contra h'
            exact hnostraddle m _ _ hc2 harc' x hx (lt_of_le_of_ne (not_lt.1 h')
              fun e => hQ1' (Point.pos_injective e ▸ hxm)) h
          · by_contra h'
            exact hnostraddle m _ _ hc1 harc x hx (lt_of_le_of_ne (not_lt.1 h')
              fun e => hQ1 (Point.pos_injective e ▸ hxm)) h
        have hv0 : (v.pos < (Q i).pos) ↔ (v.pos < (Q (i + 1)).pos) :=
          hsame 0 v (Or.inl (by simp [Point.translate])) (by simp [Pd])
        have hwa : ((w.translate a).pos < (Q i).pos) ↔ ((w.translate a).pos < (Q (i + 1)).pos) :=
          hsame a _ (Or.inr rfl) (by simp [Pd])
        simp only [hv0, hwa] at this
        exact add_right_cancel this
  -- the two ends of the moved period see different counts
  have hQ0 : Q 0 = w.translate 1 := rfl
  have hQlast : Q (K - 1) = v.translate (1 + a) := by
    show (u (t₀ + 1 + (K - 1))).1.translate 1 = _
    rw [← hvP]
    simp [Point.translate]
    ring
  have h := hconst (K - 1) (by omega)
  rw [hatend (1 + a) _ (Or.inl hQlast) (hQ _ (by omega)).1,
    hatend 1 _ (Or.inr hQ0) (hQ 0 hK).1, hQ0, hQlast] at h
  have hwidth : |w.pos - v.pos| < p := by
    refine D.adjoint.abs_pos_sub_lt (a := v) (b := w) ?_
    simp [Diagram.adjoint, hvw]
  rw [abs_lt] at hwidth
  simp only [Point.pos_translate] at h
  rcases lt_trichotomy a 0 with hneg | h0 | hpos
  · have ha' : a * (p : ℤ) ≤ -2 * p := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [if_neg (by linarith), if_pos (by linarith), if_pos (by linarith), if_pos (by linarith)] at h
    exact absurd h (by decide)
  · exact ha h0
  · have ha' : 2 * (p : ℤ) ≤ a * p := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith), if_neg (by linarith)] at h
    exact absurd h (by decide)

end Gluing

end AnnularTL
