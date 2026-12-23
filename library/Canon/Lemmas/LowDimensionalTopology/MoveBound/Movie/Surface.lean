/-
The cells of the surface of a movie.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Flags
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Quads

/-!
# The cells of the surface of a movie

When every point of a movie is a corner of a saddle, the points of its surface are those of the
movie, its polygons are the saddles, and its Euler characteristic is that of the movie.  In a disc
with more than two vertices of the link this is so, and the surface is connected.

## Main results

* `LowDimensionalTopology.Movie.circleSetoid_point_iff`, `LowDimensionalTopology.Movie.circleSetoid_saddle_iff`.
* `LowDimensionalTopology.Movie.eulerChar_surface`.
* `LowDimensionalTopology.Movie.IsDisc.degree_pos`, `LowDimensionalTopology.Movie.IsDisc.isConnected_surface`.
-/

open Finset Function Equiv StateCircles NormalSurfaces.Knottedness

namespace LowDimensionalTopology.Movie

variable {M T : ℕ} [NeZero T] {m : Movie M T}

/-- The changes of an interior point are saddles. -/
theorem isSaddleAt_of_mem_interior {p : Fin M} (hp : p ∈ m.interior) {t : ZMod T}
    (ht : p ∈ m.changedAt t) : m.IsSaddleAt t :=
  isSaddleAt_of_active ht (mem_interior.1 hp t) (mem_interior.1 hp _)

/-- The birth of a vertex of the link. -/
theorem exists_birth {p : Fin M} (hp : p ∈ m.linkPts) :
    ∃ b, p ∈ m.changedAt b ∧ m.IsBirthAt b ∧ ∀ t, p ∈ m.changedAt t → m.IsBirthAt t → t = b := by
  obtain ⟨b, ⟨h₀, h₁⟩, huniq⟩ := existsUnique_start hp
  have hc : p ∈ m.changedAt b := by simp [changedAt, h₀, Ne.symm h₁]
  rcases event_of_mem_changedAt hc with ⟨hb, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
  · refine ⟨b, hc, hb, fun t ht htb => huniq t ?_⟩
    rcases event_of_mem_changedAt ht with ⟨-, g⟩ | ⟨-, g, -⟩ | ⟨-, g, -⟩
    · exact g
    · exact absurd (htb.2 p ht) g
    · exact absurd (htb.2 p ht) g
  · exact absurd h₀ e
  · exact absurd h₀ e

/-- After a death a birth comes. -/
theorem isBirthAt_nextChange {p : Fin M} (t : {t // p ∈ m.changedAt t})
    (h : ¬ m.IsSaddleAt t) (hb : ¬ m.IsBirthAt t) : m.IsBirthAt (m.nextChange p t) := by
  have hdead : m.mate (t + 1) p = p := by
    rcases event_of_mem_changedAt t.2 with ⟨g, -⟩ | ⟨-, -, g⟩ | ⟨g, -⟩
    exacts [absurd g hb, g, absurd g h]
  have hn := mate_nextChange t
  rw [hdead] at hn
  rcases event_of_mem_changedAt (m.nextChange p t).2 with ⟨g, -⟩ | ⟨-, g, -⟩ | ⟨-, g, -⟩
  exacts [g, absurd hn g, absurd hn g]

/-- Every change of a point is reached from any other by going on. -/
theorem exists_iterate_nextChange {p : Fin M} (t u : {t // p ∈ m.changedAt t}) :
    ∃ i, (m.nextChange p)^[i] t = u :=
  Matching.exists_iterate_returnPerm (Equiv.addRight (1 : ZMod T)) (fun t => p ∈ m.changedAt t)
    (j := ((u : ZMod T) - t).val) (by rw [iterate_addRight]; simp)

/-- Two saddles next to one another in the life of a point share a point of the surface. -/
theorem circleSetoid_nextChange {p : Fin M} (t : {t // p ∈ m.changedAt t})
    (h : m.IsSaddleAt t) (h' : m.IsSaddleAt (m.nextChange p t)) :
    circleSetoid m.changeSide m.changePolygon ⟨((t : ZMod T), p, false), h, t.2⟩
      ⟨((m.nextChange p t : ZMod T), p, false), h', (m.nextChange p t).2⟩ := by
  have e : m.changePolygon ⟨((t : ZMod T), p, true), h, t.2⟩ =
      ⟨((m.nextChange p t : ZMod T), p, false), h', (m.nextChange p t).2⟩ :=
    Subtype.ext (by rw [changePolygon_true, if_pos h'])
  rw [← e]
  exact Setoid.trans' _ (circleSetoid_left m.changeSide m.changePolygon _)
    (circleSetoid_right m.changeSide m.changePolygon _)

/-- The saddles at a point are joined at it. -/
theorem exists_circleSetoid_point (p : Fin M) :
    ∀ x y : {t // m.IsSaddleAt t ∧ p ∈ m.changedAt t},
      circleSetoid m.changeSide m.changePolygon ⟨((x : ZMod T), p, false), x.2⟩
        ⟨((y : ZMod T), p, false), y.2⟩ := by
  rintro ⟨t, ht⟩ ⟨u, hu⟩
  by_cases hp : p ∈ m.interior
  · obtain ⟨i, hi⟩ := exists_iterate_nextChange (⟨t, ht.2⟩ : {t // p ∈ m.changedAt t}) ⟨u, hu.2⟩
    suffices ∀ i (s : {t // p ∈ m.changedAt t}) (hs : m.IsSaddleAt s),
        circleSetoid m.changeSide m.changePolygon ⟨((s : ZMod T), p, false), hs, s.2⟩
          ⟨(((m.nextChange p)^[i] s : ZMod T), p, false),
            isSaddleAt_of_mem_interior hp ((m.nextChange p)^[i] s).2,
            ((m.nextChange p)^[i] s).2⟩ by
      have := this i ⟨t, ht.2⟩ ht.1
      simpa only [hi] using this
    intro i
    induction i with
    | zero => exact fun s hs => Setoid.refl' _ _
    | succ i ih =>
      intro s hs
      have h' := isSaddleAt_of_mem_interior hp (m.nextChange p s).2
      simp only [iterate_succ_apply]
      exact Setoid.trans' _ (circleSetoid_nextChange s hs h') (ih _ h')
  · obtain ⟨b, hb, hbb, hbu⟩ := exists_birth (notMem_interior_iff.1 hp)
    set c : {t // p ∈ m.changedAt t} := m.nextChange p ⟨b, hb⟩ with hcdef
    have key : ∀ i (hs : m.IsSaddleAt ((m.nextChange p)^[i] ⟨b, hb⟩)),
        ∃ hc : m.IsSaddleAt c, circleSetoid m.changeSide m.changePolygon
          ⟨((c : ZMod T), p, false), hc, c.2⟩
          ⟨(((m.nextChange p)^[i] ⟨b, hb⟩ : ZMod T), p, false), hs,
            ((m.nextChange p)^[i] ⟨b, hb⟩).2⟩ := by
      intro i
      induction i with
      | zero => exact fun hs => absurd hs (not_isSaddleAt_of_isBirthAt hbb)
      | succ i ih =>
        intro hs
        set s := (m.nextChange p)^[i] ⟨b, hb⟩ with hsdef
        simp only [iterate_succ_apply', ← hsdef] at hs ⊢
        by_cases g : m.IsSaddleAt s
        · obtain ⟨hc, hcs⟩ := ih g
          exact ⟨hc, Setoid.trans' _ hcs (circleSetoid_nextChange s g hs)⟩
        · have gb : m.IsBirthAt s := by
            by_contra gb
            exact not_isSaddleAt_of_isBirthAt (isBirthAt_nextChange s g gb) hs
          have hsb : s = ⟨b, hb⟩ := Subtype.ext (hbu _ s.2 gb)
          simp only [hsb] at hs ⊢
          exact ⟨hs, Setoid.refl' _ _⟩
    obtain ⟨i, hi⟩ := exists_iterate_nextChange (⟨b, hb⟩ : {t // p ∈ m.changedAt t}) ⟨t, ht.2⟩
    obtain ⟨j, hj⟩ := exists_iterate_nextChange (⟨b, hb⟩ : {t // p ∈ m.changedAt t}) ⟨u, hu.2⟩
    obtain ⟨_, h₁⟩ := key i (by rw [hi]; exact ht.1)
    obtain ⟨_, h₂⟩ := key j (by rw [hj]; exact hu.1)
    simp only [hi] at h₁
    simp only [hj] at h₂
    exact Setoid.trans' _ (Setoid.symm' _ h₁) h₂

/-- **The points of the surface are the points of the movie.** -/
theorem circleSetoid_point_iff {x y : m.Flag} :
    circleSetoid m.changeSide m.changePolygon x y ↔ x.1.2.1 = y.1.2.1 := by
  refine ⟨fun e => circleSetoid_le (α := m.changeSide) (τ := m.changePolygon)
    (r := Setoid.ker fun z : m.Flag => z.1.2.1) (fun _ => rfl)
    (fun z => (changePolygon_point z).symm) e, fun e => ?_⟩
  have hdown : ∀ (t : ZMod T) (p : Fin M) (b : Bool) (h : m.IsSaddleAt t ∧ p ∈ m.changedAt t),
      circleSetoid m.changeSide m.changePolygon ⟨(t, p, false), h⟩ ⟨(t, p, b), h⟩ := by
    intro t p b h
    cases b
    · exact Setoid.refl' _ _
    · exact circleSetoid_left m.changeSide m.changePolygon _
  obtain ⟨⟨t, p, b⟩, h⟩ := x
  obtain ⟨⟨u, q, c⟩, h'⟩ := y
  obtain rfl : p = q := e
  exact Setoid.trans' _ (Setoid.symm' _ (hdown t p b h))
    (Setoid.trans' _ (exists_circleSetoid_point p ⟨t, h⟩ ⟨u, h'⟩) (hdown u p c h'))

omit [NeZero T] in
/-- **The polygons of the surface are the saddles.** -/
theorem circleSetoid_saddle_iff {x y : m.Flag} :
    circleSetoid m.changeEnd m.changeSide x y ↔ x.1.1 = y.1.1 := by
  refine ⟨fun e => circleSetoid_le (α := m.changeEnd) (τ := m.changeSide)
    (r := Setoid.ker fun z : m.Flag => z.1.1) (fun _ => rfl)
    (fun _ => rfl) e, fun e => ?_⟩
  set R := circleSetoid m.changeEnd m.changeSide
  have hdown : ∀ (t : ZMod T) (p : Fin M) (b c : Bool) (h : m.IsSaddleAt t ∧ p ∈ m.changedAt t),
      R ⟨(t, p, b), h⟩ ⟨(t, p, c), h⟩ := by
    intro t p b c h
    cases b <;> cases c
    exacts [Setoid.refl' _ _, circleSetoid_right m.changeEnd m.changeSide _,
      circleSetoid_right m.changeEnd m.changeSide _, Setoid.refl' _ _]
  have hstep : ∀ (t : ZMod T) (p : Fin M) (b c : Bool) (h : m.IsSaddleAt t ∧ p ∈ m.changedAt t),
      R ⟨(t, p, b), h⟩ (m.changeEnd ⟨(t, p, c), h⟩) := fun t p b c h =>
    Setoid.trans' _ (hdown t p b c h) (circleSetoid_left m.changeEnd m.changeSide _)
  obtain ⟨⟨t, p, b⟩, h⟩ := x
  obtain ⟨⟨u, q, c⟩, h'⟩ := y
  obtain rfl : t = u := e
  obtain ⟨hset, -, -⟩ := IsSaddle.changed_eq h.1 (m.involutive _) (m.involutive _) h.2
  have hq : q ∈ changed (m.mate t) (m.mate (t + 1)) := h'.2
  rw [hset] at hq
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hdown t q b c h
  · exact Setoid.trans' _ (hstep t p b false h) (hdown _ _ false c h')
  · exact Setoid.trans' _ (hstep t p b true h) (hdown _ _ true c h')
  · have h₂ : m.IsSaddleAt t ∧ m.mate (t + 1) p ∈ m.changedAt t :=
      ⟨h.1, (apply_mem_changedAt h.2).2⟩
    exact Setoid.trans' _ (hstep t p b true h)
      (Setoid.trans' _ (hstep t _ true false h₂) (hdown _ _ false c h'))

omit [NeZero T] in
/-- A saddle has eight flags. -/
theorem card_saddle_flags (x : m.Flag) :
    Nat.card {y // circleSetoid m.changeEnd m.changeSide x y} = 8 := by
  have e : Nat.card {y // circleSetoid m.changeEnd m.changeSide x y} =
      Nat.card ({p // p ∈ m.changedAt x.1.1} × Bool) :=
    Nat.card_congr
      { toFun := fun y => (⟨y.1.1.2.1, (circleSetoid_saddle_iff.1 y.2) ▸ y.1.2.2⟩, y.1.1.2.2)
        invFun := fun z => ⟨⟨(x.1.1, z.1.1, z.2), x.2.1, z.1.2⟩, circleSetoid_saddle_iff.2 rfl⟩
        left_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext
          (show x.1.1 = y.1.1.1 from circleSetoid_saddle_iff.1 y.2) rfl))
        right_inv := fun _ => rfl }
  rw [e, Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [show (m.changedAt x.1.1).card = 4 from x.2.1.1]

/-- A point has two flags for each of its saddles. -/
theorem card_point_flags (p : Fin M) :
    Nat.card {y : m.Flag // y.1.2.1 = p} = 2 * m.degree p := by
  have e : Nat.card {y : m.Flag // y.1.2.1 = p} = Nat.card ({t // t ∈ m.saddleSteps p} × Bool) :=
    Nat.card_congr
      { toFun := fun y => (⟨y.1.1.1, mem_saddleSteps.2 ⟨y.1.2.1, by
          have h := y.1.2.2
          rwa [y.2] at h⟩⟩, y.1.1.2.2)
        invFun := fun z => ⟨⟨(z.1.1, p, z.2), mem_saddleSteps.1 z.1.2⟩, rfl⟩
        left_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext y.2.symm rfl)))
        right_inv := fun _ => rfl }
  rw [e, Nat.card_prod, Nat.card_eq_finsetCard, Nat.card_eq_fintype_card, Fintype.card_bool,
    mul_comm, degree]

/-- An interior point is off the boundary. -/
theorem changePolygon_ne_self {x : m.Flag} (hp : x.1.2.1 ∈ m.interior) :
    m.changePolygon x ≠ x := fun e => by
  obtain ⟨⟨t, p, _ | _⟩, h⟩ := x
  · have h' := congrArg Subtype.val e
    rw [changePolygon_false, if_pos (isSaddleAt_of_mem_interior hp
      ((m.nextChange p).symm ⟨t, h.2⟩).2)] at h'
    simp at h'
  · have h' := congrArg Subtype.val e
    rw [changePolygon_true, if_pos (isSaddleAt_of_mem_interior hp (m.nextChange p ⟨t, h.2⟩).2)]
      at h'
    simp at h'

/-- A vertex of the link with a saddle has a flag in the boundary. -/
theorem exists_fixed_flag {p : Fin M} (hp : p ∈ m.linkPts) (hd : 0 < m.degree p) :
    ∃ x : m.Flag, x.1.2.1 = p ∧ m.changePolygon x = x := by
  obtain ⟨b, hb, hbb, hbu⟩ := exists_birth hp
  obtain ⟨u, hu⟩ := card_pos.1 hd
  rw [mem_saddleSteps] at hu
  set c := m.nextChange p ⟨b, hb⟩ with hc
  by_cases hs : m.IsSaddleAt c
  · refine ⟨⟨((c : ZMod T), p, false), hs, c.2⟩, rfl, Subtype.ext ?_⟩
    have e : (m.nextChange p).symm c = ⟨b, hb⟩ := symm_apply_apply _ _
    rw [changePolygon_false, if_neg]
    rw [show (⟨(c : ZMod T), c.2⟩ : {t // p ∈ m.changedAt t}) = c from rfl, e]
    exact not_isSaddleAt_of_isBirthAt hbb
  · -- otherwise the point has no saddle
    exfalso
    have key : ∀ i, (m.nextChange p)^[i] ⟨b, hb⟩ = ⟨b, hb⟩ ∨
        (m.nextChange p)^[i] ⟨b, hb⟩ = c := by
      intro i
      induction i with
      | zero => exact .inl rfl
      | succ i ih =>
        rw [iterate_succ_apply']
        rcases ih with e | e <;> rw [e]
        · exact .inr rfl
        · by_cases gb : m.IsBirthAt c
          · obtain e' : c = ⟨b, hb⟩ := Subtype.ext (hbu _ c.2 gb)
            right
            conv_lhs => rw [e']
          · exact .inl (Subtype.ext (hbu _ (m.nextChange p c).2 (isBirthAt_nextChange c hs gb)))
    obtain ⟨i, hi⟩ := exists_iterate_nextChange (⟨b, hb⟩ : {t // p ∈ m.changedAt t}) ⟨u, hu.2⟩
    rcases key i with e | e <;> rw [hi] at e
    · exact not_isSaddleAt_of_isBirthAt hbb
        (by rw [← show u = b from congrArg Subtype.val e]; exact hu.1)
    · exact hs (by rw [← show u = (c : ZMod T) from congrArg Subtype.val e]; exact hu.1)

/-- The points of the surface, counted. -/
theorem numCircles_points (hd : ∀ p, 0 < m.degree p) :
    numCircles m.changeSide m.changePolygon = M := by
  have hflag : ∀ p, ∃ x : m.Flag, x.1.2.1 = p := fun p => by
    obtain ⟨t, ht⟩ := card_pos.1 (hd p)
    exact ⟨⟨(t, p, false), mem_saddleSteps.1 ht⟩, rfl⟩
  rw [numCircles, Nat.card_eq_of_bijective (Quotient.lift (fun x : m.Flag => x.1.2.1)
    fun x y e => circleSetoid_point_iff.1 e) ⟨fun u v => ?_, fun p => ?_⟩, Nat.card_fin]
  · induction u using Quotient.inductionOn with
    | _ x =>
      induction v using Quotient.inductionOn with
      | _ y => exact fun e => Quotient.sound (circleSetoid_point_iff.2 e)
  · obtain ⟨x, hx⟩ := hflag p
    exact ⟨Quotient.mk _ x, hx⟩

/-- The boundary has two flags at each vertex of the link. -/
theorem card_fixed (hd : ∀ p, 0 < m.degree p) :
    Nat.card {x // m.changePolygon x = x} = 2 * m.linkPts.card := by
  rw [← two_mul_card_fixed_classes (a := m.changeSide) m.isBorderedSurface.invol₁
    m.isBorderedSurface.ne₁ m.isBorderedSurface.invol₂]
  congr 1
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun q => ⟨Quotient.lift (fun x : m.Flag => x.1.2.1)
    (fun x y e => circleSetoid_point_iff.1 e) q.1, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨_, x, hx, rfl⟩ := q
    exact notMem_interior_iff.1 fun hp => changePolygon_ne_self hp hx
  · rintro ⟨_, x, _, rfl⟩ ⟨_, y, _, rfl⟩ e
    exact Subtype.ext (Quotient.sound (circleSetoid_point_iff.2 (congrArg Subtype.val e)))
  · rintro ⟨p, hp⟩
    obtain ⟨x, hx, hfix⟩ := exists_fixed_flag hp (hd p)
    exact ⟨⟨Quotient.mk _ x, x, hfix, rfl⟩, Subtype.ext hx⟩

/-- **The surface has the Euler characteristic of the movie.** -/
theorem eulerChar_surface (hd : ∀ p, 0 < m.degree p) :
    FlagSurface.eulerChar m.changeEnd m.changeSide m.changePolygon = m.eulerChar := by
  classical
  have h := eight_mul_eulerChar_add m.isBorderedSurface card_saddle_flags
  have hΦ : Nat.card m.Flag = ∑ p, Nat.card {y : m.Flag // y.1.2.1 = p} := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _)]
  simp only [card_point_flags, ← mul_sum, sum_degree] at hΦ
  rw [numCircles_points hd, card_fixed hd, hΦ, card_linkPts] at h
  have hM := card_interior_add_card_linkPts (m := m)
  rw [card_linkPts] at hM
  unfold Movie.eulerChar
  omega

omit [NeZero T] in
/-- The relation of being joined stays in a set closed under all the pages. -/
theorem mem_of_eqvGen {S : Finset (Fin M)} (hS : ∀ t, ∀ p ∈ S, m.mate t p ∈ S) {p q : Fin M}
    (h : Relation.EqvGen (fun a b => ∃ t, m.mate t a = b) p q) : p ∈ S ↔ q ∈ S := by
  induction h with
  | rel a b hab =>
    obtain ⟨t, rfl⟩ := hab
    exact ⟨hS t a, fun g => m.involutive t a ▸ hS t _ g⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **In a disc every point is a corner of a saddle.** -/
theorem IsDisc.degree_pos (h : m.IsDisc) (hL : 2 < m.linkPts.card) (p : Fin M) :
    0 < m.degree p := by
  by_contra hd
  have hno : ∀ t, p ∈ m.changedAt t → ¬ m.IsSaddleAt t := fun t ht hs =>
    hd (card_pos.2 ⟨t, mem_saddleSteps.2 ⟨hs, ht⟩⟩)
  -- the partner of the first chord
  obtain ⟨t₀, h₀, hb₀⟩ : ∃ t₀, m.mate t₀ p ≠ p ∧ ∀ b, p ∈ m.changedAt b → m.IsBirthAt b →
      t₀ = b + 1 := by
    by_cases hp : p ∈ m.linkPts
    · obtain ⟨b, hb, hbb, hbu⟩ := exists_birth hp
      refine ⟨b + 1, (hbb.changed_eq (m.involutive b) (m.involutive (b + 1)) hb).2,
        fun b' hb' hbb' => by rw [hbu b' hb' hbb']⟩
    · obtain ⟨t, ht⟩ := m.exists_active p
      exact ⟨t, ht, fun b hb hbb => absurd (mem_linkPts.2 ⟨b, hbb.2 p hb⟩) hp⟩
  set q := m.mate t₀ p with hq
  set P := fun t => m.mate t p = p ∧ m.mate t q = q ∨ m.mate t p = q with hP
  have hstep : ∀ t, P t → P (t + 1) := fun t ht => by
    by_cases hc : p ∈ m.changedAt t
    · rcases event_of_mem_changedAt hc with ⟨hb, -, -⟩ | ⟨hdth, -, he⟩ | ⟨hs, -⟩
      · exact .inr (by rw [hq, hb₀ t hc hb])
      · refine .inl ⟨he, ?_⟩
        rcases ht with ⟨e, -⟩ | e
        · exact absurd (e.trans he.symm) (mem_changed.1 hc)
        · exact hdth.2 q (e ▸ (apply_mem_changedAt hc).1)
      · exact absurd hs (hno t hc)
    · rw [changedAt, mem_changed, not_not] at hc
      rcases ht with ⟨e, e'⟩ | e
      · refine .inl ⟨hc ▸ e, ?_⟩
        by_contra g
        have hqc : q ∈ m.changedAt t := by
          rw [changedAt, mem_changed, e']
          exact Ne.symm g
        rcases event_of_mem_changedAt hqc with ⟨hb, -⟩ | ⟨-, g', -⟩ | ⟨-, g', -⟩
        · -- a birth of the partner without this point
          by_cases hp : p ∈ m.linkPts
          · obtain ⟨b, hb', hbb, -⟩ := exists_birth hp
            have hq' : q = m.mate (b + 1) p := by rw [hq, hb₀ b hb' hbb]
            have hqb : q ∈ m.changedAt b := hq' ▸ (apply_mem_changedAt hb').2
            have hqL : q ∈ m.linkPts := mem_linkPts.2 ⟨t, e'⟩
            obtain ⟨b', -, -, hu⟩ := exists_birth hqL
            obtain rfl : t = b := (hu t hqc hb).trans (hu b hqb hbb).symm
            exact mem_changed.1 hb' hc
          · exact hp (mem_linkPts.2 ⟨t, e⟩)
        · exact g' e'
        · exact g' e'
      · exact .inr (hc ▸ e)
  have hall := forall_of_succ hstep (t := t₀) (.inr rfl)
  have hclosed : ∀ t, ∀ a ∈ ({p, q} : Finset (Fin M)), m.mate t a ∈ ({p, q} : Finset (Fin M)) := by
    intro t a ha
    simp only [mem_insert, mem_singleton] at ha ⊢
    rcases hall t with ⟨e, e'⟩ | e <;> rcases ha with rfl | rfl
    · exact .inl e
    · exact .inr e'
    · exact .inr e
    · exact .inl (by rw [← e, m.involutive])
  have hsub : m.linkPts ⊆ {p, q} := fun a _ =>
    (mem_of_eqvGen hclosed (h.connected p a)).1 (by simp)
  have := (card_le_card hsub).trans card_le_two
  omega

/-- A page is followed by a change of each point. -/
theorem exists_change_after {p : Fin M} (hd : 0 < m.degree p) (t : ZMod T) :
    ∃ s, p ∈ m.changedAt s ∧ m.mate s p = m.mate t p := by
  by_contra hno
  push Not at hno
  obtain ⟨u, hu⟩ := card_pos.1 hd
  have hall := forall_of_succ (P := fun v => m.mate v p = m.mate t p) (fun v hv => by
    have := mt (hno v) (fun g => g hv)
    rw [changedAt, mem_changed, not_not] at this
    rwa [← this]) rfl u
  exact hno u (mem_saddleSteps.1 hu).2 hall

/-- Two partners share a flag. -/
theorem exists_flag_partner {p : Fin M} (hd : 0 < m.degree p) {t : ZMod T} (ht : m.mate t p ≠ p) :
    ∃ x : m.Flag, x.1.2.1 = p ∧ (m.changeEnd x).1.2.1 = m.mate t p := by
  obtain ⟨s, hs, e⟩ := exists_change_after hd t
  by_cases hsad : m.IsSaddleAt s
  · exact ⟨⟨(s, p, false), hsad, hs⟩, rfl, by rw [changeEnd_val]; exact e⟩
  · set s' : {t // p ∈ m.changedAt t} := (m.nextChange p).symm ⟨s, hs⟩ with hs'
    have hn : m.nextChange p s' = ⟨s, hs⟩ := apply_symm_apply _ _
    have he := mate_nextChange s'
    rw [hn] at he
    by_cases g : m.IsSaddleAt s'
    · exact ⟨⟨((s' : ZMod T), p, true), g, s'.2⟩, rfl, by
        rw [changeEnd_val]
        exact he.symm.trans e⟩
    · -- the chord lasts from birth to death
      exfalso
      obtain ⟨x, hxp, hx⟩ : ∃ x : m.Flag, x.1.2.1 = p ∧ m.changePolygon x = x := by
        refine exists_fixed_flag (mem_linkPts.2 ?_) hd
        rcases event_of_mem_changedAt hs with ⟨-, g', -⟩ | ⟨-, -, g'⟩ | ⟨g', -⟩
        exacts [⟨_, g'⟩, ⟨_, g'⟩, absurd g' hsad]
      obtain ⟨⟨u, p', b⟩, hu⟩ := x
      obtain rfl : p' = p := hxp
      have hbs : m.IsBirthAt s' := by
        rcases event_of_mem_changedAt s'.2 with ⟨g', -⟩ | ⟨-, -, g'⟩ | ⟨g', -⟩
        · exact g'
        · exact absurd (e.symm.trans (he.trans g')) ht
        · exact absurd g' g
      have hsb : ¬ m.IsBirthAt s := fun g' => ht (e.symm.trans (g'.2 _ hs))
      -- the changes alternate between the two
      have key : ∀ i, (m.nextChange p')^[i] s' = s' ∨ (m.nextChange p')^[i] s' = ⟨s, hs⟩ := by
        intro i
        induction i with
        | zero => exact .inl rfl
        | succ i ih =>
          rw [iterate_succ_apply']
          rcases ih with e' | e' <;> rw [e']
          · exact .inr hn
          · left
            obtain ⟨b₀, -, -, huniq⟩ := exists_birth
              (mem_linkPts.2 ⟨_, hbs.2 _ s'.2⟩ : p' ∈ m.linkPts)
            exact Subtype.ext ((huniq _ (m.nextChange p' ⟨s, hs⟩).2
              (isBirthAt_nextChange ⟨s, hs⟩ hsad hsb)).trans (huniq _ s'.2 hbs).symm)
      obtain ⟨i, hi⟩ := exists_iterate_nextChange s' ⟨u, hu.2⟩
      rcases key i with e' | e' <;> rw [hi] at e'
      · exact g (by rw [← show u = (s' : ZMod T) from congrArg Subtype.val e']; exact hu.1)
      · exact hsad (by rw [← show u = s from congrArg Subtype.val e']; exact hu.1)

/-- **The surface of a disc is connected.** -/
theorem IsDisc.isConnected_surface (h : m.IsDisc) (hL : 2 < m.linkPts.card) :
    FlagSurface.IsConnected m.changeEnd m.changeSide m.changePolygon := by
  have hd := h.degree_pos hL
  set S := FlagSurface.flagSetoid m.changeEnd m.changeSide m.changePolygon
  have hpt : ∀ x y : m.Flag, x.1.2.1 = y.1.2.1 → S x y := fun x y e =>
    (le_sup_right : circleSetoid m.changeSide m.changePolygon ≤ S) (circleSetoid_point_iff.2 e)
  have key : ∀ p q, Relation.EqvGen (fun a b => ∃ t, m.mate t a = b) p q →
      ∀ x y : m.Flag, x.1.2.1 = p → y.1.2.1 = q → S x y := by
    intro p q e
    induction e with
    | rel a b hab =>
      intro x y hx hy
      obtain ⟨t, rfl⟩ := hab
      by_cases g : m.mate t a = a
      · exact hpt x y (by rw [hx, hy, g])
      · obtain ⟨z, hz, hz'⟩ := exists_flag_partner (hd a) g
        exact Setoid.trans' _ (hpt x z (by rw [hx, hz])) (Setoid.trans' _
          (FlagSurface.flagSetoid_apply₀ _ _ _ z) (hpt _ y (by rw [hz', hy])))
    | refl a => exact fun x y hx hy => hpt x y (hx.trans hy.symm)
    | symm a b _ ih => exact fun x y hx hy => Setoid.symm' _ (ih y x hy hx)
    | trans a b c _ _ ih ih' =>
      intro x y hx hy
      obtain ⟨t, ht⟩ := card_pos.1 (hd b)
      let z : m.Flag := ⟨(t, b, false), mem_saddleSteps.1 ht⟩
      exact Setoid.trans' _ (ih x z hx rfl) (ih' z y rfl hy)
  exact fun x y => key _ _ (h.connected _ _) x y rfl rfl

end LowDimensionalTopology.Movie
