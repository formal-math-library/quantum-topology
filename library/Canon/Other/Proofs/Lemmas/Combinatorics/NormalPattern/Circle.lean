import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Colour
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The closed curves of a pattern on a tetrahedron, and reduction

The arcs of a pattern on one tetrahedron orient into closed curves. Two neighbours on an edge that
lie on one curve form a removable pair, so removing pairs leaves a reduced pattern: one in which
every curve meets every edge at most once.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {s : Finset V}

/-- The points of a pattern on the edges of a tetrahedron. -/
def ptsIn (P : K.Pattern) (s : Finset V) : Finset (Finset V × ℤ) := {x ∈ P.pts | x.1 ⊆ s}

/-- The points of a tetrahedron are closed under its arcs. -/
theorem isClosedIn_ptsIn : P.IsClosedIn s (P.ptsIn s) where
  mem_pts _ hx := (Finset.mem_filter.1 hx).1
  subset _ hx := (Finset.mem_filter.1 hx).2
  partner_mem _ hx _ hF hFs :=
    have hi := (isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hx).1 hF).partner
    Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩

/-- The side of the curve at a point as seen from a triangle of the tetrahedron. -/
def side (P : K.Pattern) (s F : Finset V) (x : Finset V × ℤ) : ZMod 2 :=
  faceSign s F + descent F x.1 + pointColour s (P.ptsIn s) x

/-- The two triangles of a tetrahedron at a point see different sides. -/
theorem side_add_side (hs : s ∈ K.tets) {x : Finset V × ℤ} (hx : x ∈ P.ptsIn s) {F G : Finset V}
    (hF : F ∈ K.trianglesAt x.1) (hFs : F ⊆ s) (hG : G ∈ K.trianglesAt x.1) (hGs : G ⊆ s)
    (hne : F ≠ G) : P.side s F x + P.side s G x = 1 := by
  have h := faceSign_add_descent (K.card_of_mem s hs) (P.card_fst (Finset.mem_filter.1 hx).1)
    ⟨(Finset.mem_filter.1 hF).2, hFs, card_of_mem_triangles (Finset.mem_filter.1 hF).1⟩
    ⟨(Finset.mem_filter.1 hG).2, hGs, card_of_mem_triangles (Finset.mem_filter.1 hG).1⟩ hne
  have solve : ∀ p q c : ZMod 2, p + q = 1 → p + c + (q + c) = 1 := by decide
  exact solve _ _ _ h

/-- An arc exchanges the sides. -/
theorem side_partner (hs : s ∈ K.tets) {F : Finset V} {x : Finset V × ℤ} (hi : P.IsIncidence F x)
    (hFs : F ⊆ s) : P.side s F (P.partner F x) = P.side s F x + 1 := by
  have h := isClosedIn_ptsIn.side_partner hs hi hFs
    (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans hFs⟩)
  have solve : ∀ f d c d' c' : ZMod 2, c' + d' = c + d + 1 → f + d' + c' = f + d + c + 1 := by
    decide
  exact solve _ _ _ _ _ h

/-- Exactly one triangle of the tetrahedron at a point sees a given side. -/
theorem existsUnique_side (hs : s ∈ K.tets) {x : Finset V × ℤ} (hx : x ∈ P.ptsIn s) (t : ZMod 2) :
    ∃! F, F ∈ K.trianglesAt x.1 ∧ F ⊆ s ∧ P.side s F x = t := by
  obtain ⟨F, G, hne, hF, hFs, hG, hGs⟩ := exists_two_trianglesAt hs (Finset.mem_filter.1 hx).2
    (P.card_fst (Finset.mem_filter.1 hx).1)
  have h := side_add_side hs hx hF hFs hG hGs hne
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have : P.side s F x = t ∨ P.side s G x = t := by
      generalize P.side s F x = p, P.side s G x = q at h
      revert p q t
      decide
    rcases this with e | e
    exacts [⟨F, hF, hFs, e⟩, ⟨G, hG, hGs, e⟩]
  · rintro A B ⟨hA, hAs, eA⟩ ⟨hB, hBs, eB⟩
    by_contra hAB
    have := side_add_side hs hx hA hAs hB hBs hAB
    rw [eA, eB, CharTwo.add_self_eq_zero] at this
    exact zero_ne_one this

/-- The triangle by which a curve leaves a point (`t = 1`) or enters it (`t = 0`). -/
noncomputable def exitFace (P : K.Pattern) (hs : s ∈ K.tets) (t : ZMod 2) (x : P.ptsIn s) :
    Finset V :=
  (existsUnique_side (P := P) hs x.2 t).choose

/-- The defining properties of the triangle of a given side. -/
theorem exitFace_spec (hs : s ∈ K.tets) (t : ZMod 2) (x : P.ptsIn s) :
    P.exitFace hs t x ∈ K.trianglesAt x.1.1 ∧ P.exitFace hs t x ⊆ s ∧
      P.side s (P.exitFace hs t x) x = t :=
  (existsUnique_side (P := P) hs x.2 t).choose_spec.1

/-- A triangle seeing a given side is the one of that side. -/
theorem eq_exitFace (hs : s ∈ K.tets) {x : P.ptsIn s} {F : Finset V}
    (hF : F ∈ K.trianglesAt x.1.1) (hFs : F ⊆ s) {t : ZMod 2} (h : P.side s F x = t) :
    F = P.exitFace hs t x :=
  (existsUnique_side (P := P) hs x.2 t).choose_spec.2 F ⟨hF, hFs, h⟩

/-- The other end of the arc at a point in the triangle of a given side. -/
noncomputable def stepPoint (P : K.Pattern) (hs : s ∈ K.tets) (t : ZMod 2) (x : P.ptsIn s) :
    P.ptsIn s :=
  ⟨P.partner (P.exitFace hs t x) x, isClosedIn_ptsIn.partner_mem _ x.2 _ (exitFace_spec hs t x).1
    (exitFace_spec hs t x).2.1⟩

/-- Stepping back along the same arc returns to the point. -/
theorem stepPoint_stepPoint (hs : s ∈ K.tets) (t : ZMod 2) (x : P.ptsIn s) :
    P.stepPoint hs (t + 1) (P.stepPoint hs t x) = x := by
  obtain ⟨hF, hFs, hside⟩ := exitFace_spec hs t x
  have hi := isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 x.2).1 hF
  have : P.exitFace hs t x = P.exitFace hs (t + 1) (P.stepPoint hs t x) :=
    eq_exitFace hs (Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩) hFs
      (by show P.side s _ (P.partner _ _) = _; rw [side_partner hs hi hFs, hside])
  apply Subtype.ext
  show P.partner (P.exitFace hs (t + 1) _) (P.partner (P.exitFace hs t x) x) = _
  rw [← this, hi.partner_partner]

/-- The successor along the curves of a tetrahedron. -/
noncomputable def nextPoint (P : K.Pattern) (hs : s ∈ K.tets) : Equiv.Perm (P.ptsIn s) where
  toFun := P.stepPoint hs 1
  invFun := P.stepPoint hs 0
  left_inv x := by
    have h := stepPoint_stepPoint hs 1 x
    rwa [show (1 : ZMod 2) + 1 = 0 from rfl] at h
  right_inv x := by
    have h := stepPoint_stepPoint hs 0 x
    rwa [zero_add] at h

/-- Whether two points of a tetrahedron lie on one of its curves. -/
def OnSameCurve (P : K.Pattern) (hs : s ∈ K.tets) (x y : P.ptsIn s) : Prop :=
  (P.nextPoint hs).SameCycle x y

/-- The two ends of an arc lie on one curve. -/
theorem onSameCurve_partner (hs : s ∈ K.tets) (x : P.ptsIn s) {F : Finset V}
    (hF : F ∈ K.trianglesAt x.1.1) (hFs : F ⊆ s) :
    ∃ y : P.ptsIn s, (y : Finset V × ℤ) = P.partner F x ∧ P.OnSameCurve hs x y := by
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (P.side s F x) with e | e
  · refine ⟨P.stepPoint hs 0 x, ?_, ?_⟩
    · show P.partner _ _ = _
      rw [← eq_exitFace hs hF hFs e]
    · exact ⟨-1, by simp [nextPoint]⟩
  · refine ⟨P.stepPoint hs 1 x, ?_, ?_⟩
    · show P.partner _ _ = _
      rw [← eq_exitFace hs hF hFs e]
    · exact ⟨1, by simp [nextPoint]⟩

open Classical in
/-- The curve through a point, as a set of points. -/
noncomputable def curve (P : K.Pattern) (hs : s ∈ K.tets) (x : P.ptsIn s) :
    Finset (Finset V × ℤ) :=
  ((P.ptsIn s).attach.filter fun y => P.OnSameCurve hs x y).map (Function.Embedding.subtype _)

/-- Membership in a curve. -/
theorem mem_curve {hs : s ∈ K.tets} {x : P.ptsIn s} {y : Finset V × ℤ} :
    y ∈ P.curve hs x ↔ ∃ h : y ∈ P.ptsIn s, P.OnSameCurve hs x ⟨y, h⟩ := by
  simp [curve]

/-- A curve is closed under the arcs of its tetrahedron. -/
theorem isClosedIn_curve (hs : s ∈ K.tets) (x : P.ptsIn s) :
    P.IsClosedIn s (P.curve hs x) where
  mem_pts y hy := let ⟨h, _⟩ := mem_curve.1 hy; (Finset.mem_filter.1 h).1
  subset y hy := let ⟨h, _⟩ := mem_curve.1 hy; (Finset.mem_filter.1 h).2
  partner_mem y hy F hF hFs := by
    obtain ⟨h, hxy⟩ := mem_curve.1 hy
    obtain ⟨z, hz, hyz⟩ := onSameCurve_partner hs ⟨y, h⟩ hF hFs
    have hxz : P.OnSameCurve hs x z := Equiv.Perm.SameCycle.trans hxy hyz
    obtain ⟨z, hzm⟩ := z
    obtain rfl : z = P.partner F y := hz
    exact mem_curve.2 ⟨hzm, hxz⟩

open Classical in
/-- One arc as a chain. -/
noncomputable def arcChain (P : K.Pattern) (F : Finset V) (x : Finset V × ℤ) :
    Finset V → Finset V × ℤ → ZMod 2 :=
  fun G z => if G = F ∧ (z = x ∨ z = P.partner F x) then 1 else 0

/-- One arc is a chain whose boundary is its two ends. -/
theorem arcChain_spec {F : Finset V} {x : Finset V × ℤ} (hi : P.IsIncidence F x) :
    P.arcChain F x ∈ P.chains ∧
      boundary (K := K) (P.arcChain F x) = Pi.single x 1 + Pi.single (P.partner F x) 1 := by
  classical
  refine ⟨⟨fun G z h => ?_, fun G z h => ?_⟩, funext fun z => ?_⟩
  · refine if_neg ?_
    rintro ⟨rfl, rfl | rfl⟩
    exacts [h hi, h hi.partner]
  · unfold arcChain
    refine if_congr (and_congr_right ?_) rfl rfl
    rintro rfl
    refine ⟨?_, ?_⟩ <;> rintro (e | e)
    · exact Or.inr (by rw [← e, h.partner_partner])
    · exact Or.inl (h.partner_inj hi e)
    · exact Or.inr (by rw [e])
    · exact Or.inl (by rw [e, hi.partner_partner])
  · show ∑ G ∈ K.trianglesAt z.1, (if G = F ∧ _ then (1 : ZMod 2) else 0) = _
    by_cases hz : z = x ∨ z = P.partner F x
    · rw [Finset.sum_eq_single F (fun G _ hG => by simp [hG])]
      · rcases hz with rfl | rfl
        · simp [hi.partner_ne.symm]
        · simp [hi.partner_ne]
      · intro hF
        exfalso
        rcases hz with rfl | rfl
        exacts [hF (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩),
          hF (Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩)]
    · rw [not_or] at hz
      simp [hz.1, hz.2]

/-- Neighbours see opposite sides from every triangle. -/
theorem IsAdjacent.side_eq {a b : Finset V × ℤ} (h : P.IsAdjacent a b) (has : a.1 ⊆ s)
    (F : Finset V) : P.side s F b = P.side s F a + 1 := by
  have key : ∀ {c d : Finset V × ℤ}, P.IsAdjacent c d → c.1 ⊆ s → c.2 < d.2 →
      P.side s F d = P.side s F c + 1 := by
    intro c d hcd hcs hlt
    have hset : {z ∈ P.ptsIn s | z.1 = c.1 ∧ z.2 < d.2} =
        insert c {z ∈ P.ptsIn s | z.1 = c.1 ∧ z.2 < c.2} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, ptsIn]
      constructor
      · rintro ⟨⟨hz, hzs⟩, he, hl⟩
        by_cases hzc : z = c
        · exact Or.inl hzc
        · exact Or.inr ⟨⟨hz, hzs⟩, he,
            (hcd.outside z hz he hzc fun e => by rw [e] at hl; omega).2 hl⟩
      · rintro (rfl | ⟨⟨hz, hzs⟩, he, hl⟩)
        · exact ⟨⟨hcd.mem_left, hcs⟩, rfl, hlt⟩
        · exact ⟨⟨hz, hzs⟩, he, hl.trans hlt⟩
    simp only [side, pointColour, ← hcd.fst_eq]
    rw [hset, Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
    ring
  rcases lt_trichotomy a.2 b.2 with hl | hl | hl
  · exact key h has hl
  · exact absurd (Prod.ext h.fst_eq hl) h.ne
  · have := key h.symm (h.fst_eq ▸ has) hl
    have solve : ∀ p q : ZMod 2, p = q + 1 → q = p + 1 := by decide
    exact solve _ _ this

/-- Neighbours on one curve form a removable pair. -/
theorem IsAdjacent.isRemovable (hs : s ∈ K.tets) {a b : P.ptsIn s}
    (h : P.IsAdjacent (a : Finset V × ℤ) b) (hab : P.OnSameCurve hs a b) :
    P.IsRemovable (a : Finset V × ℤ) b := by
  classical
  have hex : ∃ n : ℕ, (P.nextPoint hs ^ n) a = b := hab.exists_nat_pow_eq
  let n := Nat.find hex
  let p : ℕ → P.ptsIn s := fun i => (P.nextPoint hs ^ i) a
  let F : ℕ → Finset V := fun i => P.exitFace hs 1 (p i)
  have hpn : p n = b := Nat.find_spec hex
  have hp0 : p 0 = a := rfl
  have hsucc : ∀ i, (p (i + 1) : Finset V × ℤ) = P.partner (F i) (p i) := fun i => by
    simp only [p, pow_succ', Equiv.Perm.mul_apply]
    rfl
  have hb : ∀ i < n, p i ≠ b := fun i hi => Nat.find_min hex hi
  have hne' : a ≠ b := fun e => h.ne (congrArg Subtype.val e)
  have ha : ∀ i, 0 < i → i ≤ n → p i ≠ a := by
    intro i h0 hle e
    refine hb (n - i) (by omega) ?_
    have : p n = (P.nextPoint hs ^ (n - i)) (p i) := by
      show (P.nextPoint hs ^ n) a = (P.nextPoint hs ^ (n - i)) ((P.nextPoint hs ^ i) a)
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
    rw [e] at this
    exact this.symm.trans hpn
  have hinc : ∀ i, P.IsIncidence (F i) (p i) := fun i =>
    isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 (p i).2).1 (exitFace_spec hs 1 (p i)).1
  refine ⟨s, Finset.mem_filter.2 ⟨hs, (Finset.mem_filter.1 a.2).2⟩,
    ∑ i ∈ Finset.range n, P.arcChain (F i) (p i),
    Submodule.sum_mem _ fun i _ => (arcChain_spec (hinc i)).1, fun G z hG => ?_, ?_, fun G => ?_⟩
  · simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨rfl, -⟩
    exact hG (exitFace_spec hs 1 (p i)).2.1
  · have tele : ∀ k, boundary (K := K) (∑ i ∈ Finset.range k, P.arcChain (F i) (p i)) =
        Pi.single (a : Finset V × ℤ) 1 + Pi.single (p k : Finset V × ℤ) 1 := by
      intro k
      induction k with
      | zero =>
        rw [Finset.sum_range_zero, map_zero, hp0]
        exact (funext fun z => CharTwo.add_self_eq_zero (R := ZMod 2) _).symm
      | succ k ih =>
        rw [Finset.sum_range_succ, map_add, ih, (arcChain_spec (hinc k)).2, ← hsucc]
        ext z
        simp only [Pi.add_apply]
        generalize (Pi.single (a : Finset V × ℤ) (1 : ZMod 2) : Finset V × ℤ → ZMod 2) z = u,
          (Pi.single (p k : Finset V × ℤ) (1 : ZMod 2) : Finset V × ℤ → ZMod 2) z = v,
          (Pi.single (p (k + 1) : Finset V × ℤ) (1 : ZMod 2) : Finset V × ℤ → ZMod 2) z = w
        revert u v w
        decide
    rw [tele, hpn]
  · have hn : 0 < n := Nat.pos_of_ne_zero fun e => hne' (by rw [← hpn, e, hp0])
    simp only [Finset.sum_apply, arcChain]
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single (n - 1)]
    · have hlast : (p n : Finset V × ℤ) = P.partner (F (n - 1)) (p (n - 1)) := by
        rw [← hsucc, Nat.sub_add_cancel hn]
      rw [← hlast, hp0, hpn]
      obtain ⟨hF, hFs, hside⟩ := exitFace_spec hs 1 a
      have h0 : P.side s (F 0) b = 0 := by
        rw [h.side_eq (Finset.mem_filter.1 a.2).2, show F 0 = P.exitFace hs 1 a from rfl, hside]
        rfl
      have h1 : P.side s (F (n - 1)) b = 0 := by
        have := side_partner hs (hinc (n - 1)) (exitFace_spec hs 1 (p (n - 1))).2.1
        rw [← hlast, hpn, (exitFace_spec hs 1 (p (n - 1))).2.2] at this
        rw [this]
        rfl
      have : F 0 = F (n - 1) := by
        rw [eq_exitFace hs (x := b) (F := F 0) (by rw [← h.fst_eq]; exact hF) hFs h0,
          eq_exitFace hs (x := b) (F := F (n - 1))
            (Finset.mem_filter.2 ⟨(hinc (n - 1)).1,
              by rw [← hpn, hlast]; exact (hinc (n - 1)).partner.2.2⟩)
            (exitFace_spec hs 1 (p (n - 1))).2.1 h1]
      simp [this]
    · intro i hi hne
      refine if_neg fun hh => ?_
      rw [← hsucc] at hh
      rcases hh.2 with e | e
      · exact hb i (Finset.mem_range.1 hi) (Subtype.ext e.symm)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.mem_range.1 hi)) with e' | e'
        · omega
        · exact hb (i + 1) e' (Subtype.ext e.symm)
    · intro hh
      exact absurd (Finset.mem_range.2 (by omega)) hh
    · intro i hi hne
      refine if_neg fun hh => ?_
      rw [← hsucc] at hh
      rcases hh.2 with e | e
      · exact ha i (Nat.pos_of_ne_zero hne) (Finset.mem_range.1 hi).le (Subtype.ext e.symm)
      · exact ha (i + 1) (by omega) (Finset.mem_range.1 hi) (Subtype.ext e.symm)
    · intro hh
      exact absurd (Finset.mem_range.2 hn) hh

/-- A pattern is reduced when every curve meets every edge at most once. -/
def IsReduced (P : K.Pattern) : Prop :=
  ∀ (s : Finset V) (hs : s ∈ K.tets) (x y : P.ptsIn s),
    P.OnSameCurve hs x y → x.1.1 = y.1.1 → x = y

/-- A pattern that is not reduced has a removable pair of neighbours. -/
theorem exists_isRemovable (h : ¬ P.IsReduced) :
    ∃ a b, P.IsAdjacent a b ∧ P.IsRemovable a b := by
  classical
  simp only [IsReduced, not_forall] at h
  obtain ⟨s, hs, x, y, hxy, he, hne⟩ := h
  let gap : P.ptsIn s × P.ptsIn s → ℕ := fun q => (q.1.1.2 - q.2.1.2).natAbs
  let S : Finset (P.ptsIn s × P.ptsIn s) :=
    Finset.univ.filter fun q => P.OnSameCurve hs q.1 q.2 ∧ q.1.1.1 = q.2.1.1 ∧ q.1 ≠ q.2
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := S.exists_min_image gap
    ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy, he, hne⟩⟩
  obtain ⟨-, hab, hfst, habne⟩ := Finset.mem_filter.1 hab
  have hsmall : ∀ u w : P.ptsIn s, P.OnSameCurve hs u w → u.1.1 = a.1.1 → w.1.1 = a.1.1 → u ≠ w →
      gap (a, b) ≤ gap (u, w) := fun u w h₁ h₂ h₃ h₄ =>
    hmin (u, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂.trans h₃.symm, h₄⟩)
  have hbetween : ∀ lo hi : P.ptsIn s, P.OnSameCurve hs lo hi → lo.1.1 = a.1.1 → hi.1.1 = a.1.1 →
      (hi.1.2 - lo.1.2).natAbs = gap (a, b) → ∀ z ∈ P.pts, z.1 = a.1.1 →
      ¬ (lo.1.2 < z.2 ∧ z.2 < hi.1.2) := by
    intro lo hi hcur hlo hhi hgap z hz hze ⟨h₁, h₂⟩
    have hzs : z ∈ P.ptsIn s :=
      Finset.mem_filter.2 ⟨hz, hze ▸ (Finset.mem_filter.1 a.2).2⟩
    let z' : P.ptsIn s := ⟨z, hzs⟩
    by_cases hcz : P.OnSameCurve hs lo z'
    · have := hsmall lo z' hcz hlo hze fun e => by
        have := congrArg (fun q : P.ptsIn s => q.1.2) e
        simp only [z'] at this
        omega
      simp only [gap, z'] at this hgap ⊢
      omega
    · have hloC : (lo : Finset V × ℤ) ∉ P.curve hs z' := fun hm => hcz <| by
        obtain ⟨_, hm⟩ := mem_curve.1 hm
        exact Equiv.Perm.SameCycle.symm hm
      obtain ⟨i, hi'⟩ := (hcur : (P.nextPoint hs).SameCycle lo hi).exists_nat_pow_eq
      have hconst : ∀ k, pointColour s (P.curve hs z') ((P.nextPoint hs ^ k) lo : P.ptsIn s) =
          pointColour s (P.curve hs z') lo := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [← ih, pow_succ', Equiv.Perm.mul_apply]
          have hk := exitFace_spec hs 1 ((P.nextPoint hs ^ k) lo)
          refine (isClosedIn_curve hs z').pointColour_partner hs
            (isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 (Subtype.prop _)).1 hk.1) hk.2.1
            fun hm => ?_
          obtain ⟨_, hm⟩ := mem_curve.1 hm
          exact hcz (Equiv.Perm.SameCycle.symm
            ((hm : (P.nextPoint hs).SameCycle z' _).trans
              (Equiv.Perm.SameCycle.symm ⟨k, by simp⟩)))
      have hcol := hconst i
      rw [hi'] at hcol
      simp only [pointColour, hlo, hhi, add_right_inj] at hcol
      let mid := {c ∈ P.curve hs z' | c.1 = a.1.1 ∧ lo.1.2 < c.2 ∧ c.2 < hi.1.2}
      have hsplit : {c ∈ P.curve hs z' | c.1 = a.1.1 ∧ c.2 < hi.1.2}.card =
          {c ∈ P.curve hs z' | c.1 = a.1.1 ∧ c.2 < lo.1.2}.card + mid.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun c hc hc' => by
          simp only [mid, Finset.mem_filter] at hc hc'; omega)]
        refine congrArg Finset.card ?_
        ext c
        simp only [mid, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hc, he', hl⟩
          rcases lt_trichotomy c.2 lo.1.2 with h | h | h
          · exact Or.inl ⟨hc, he', h⟩
          · exact absurd (Prod.ext (he'.trans hlo.symm) h ▸ hc) hloC
          · exact Or.inr ⟨hc, he', h, hl⟩
        · rintro (⟨hc, he', hl⟩ | ⟨hc, he', -, hl⟩) <;> exact ⟨hc, he', by omega⟩
      rw [hsplit, Nat.cast_add, add_eq_left] at hcol
      have hzmid : z ∈ mid :=
        Finset.mem_filter.2 ⟨mem_curve.2 ⟨hzs, Equiv.Perm.SameCycle.refl _ _⟩, hze, h₁, h₂⟩
      obtain ⟨w, hw, hwz⟩ : ∃ w ∈ mid, w ≠ z := by
        by_contra hno
        simp only [not_exists, not_and, not_not] at hno
        rw [show mid = {z} from Finset.eq_singleton_iff_unique_mem.2 ⟨hzmid, hno⟩] at hcol
        simp at hcol
      obtain ⟨hwC, hwe, hw₁, hw₂⟩ := Finset.mem_filter.1 hw
      obtain ⟨hwin, hzw⟩ := mem_curve.1 hwC
      have := hsmall z' ⟨w, hwin⟩ hzw hze hwe fun e => hwz (congrArg Subtype.val e).symm
      simp only [gap, z'] at this hgap ⊢
      omega
  have hadj : P.IsAdjacent (a : Finset V × ℤ) b := by
    refine ⟨(Finset.mem_filter.1 a.2).1, (Finset.mem_filter.1 b.2).1, hfst,
      fun e => habne (Subtype.ext e), fun z hz hze hza hzb => ?_⟩
    have h₁ := hbetween a b hab rfl hfst.symm (by simp only [gap]; omega) z hz hze
    have h₂ := hbetween b a hab.symm hfst.symm rfl rfl z hz hze
    have hne₁ : z.2 ≠ a.1.2 := fun e => hza (Prod.ext hze e)
    have hne₂ : z.2 ≠ b.1.2 := fun e => hzb (Prod.ext (hze.trans hfst) e)
    omega
  exact ⟨a, b, hadj, hadj.isRemovable hs hab⟩

/-- Every acyclic pattern reduces: some reduced acyclic pattern has at most its weight, less
unless the pattern was reduced, and on every set of edges as many points less an even number. -/
theorem exists_isReduced (hK : K.IsPseudoManifold) (hP : P.IsAcyclic) :
    ∃ Q : K.Pattern, Q.IsReduced ∧ Q.IsAcyclic ∧ Q.weight ≤ P.weight ∧
      (¬ P.IsReduced → Q.weight < P.weight) ∧
      ∀ m, ∃ k, Q.countOn m + 2 * k = P.countOn m := by
  induction hn : P.weight using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hred : P.IsReduced
    · exact ⟨P, hred, hP, hn.le, fun h => absurd hred h, fun m => ⟨0, rfl⟩⟩
    · obtain ⟨a, b, hab, hrem⟩ := exists_isRemovable hred
      have hw := weight_deletePair hab
      obtain ⟨Q, hQ, hQa, hle, -, hcount⟩ :=
        ih (deletePair hab).weight (by omega) (isAcyclic_deletePair hK hP hab hrem) rfl
      refine ⟨Q, hQ, hQa, by omega, fun _ => by omega, fun m => ?_⟩
      obtain ⟨k, hk⟩ := hcount m
      have := countOn_deletePair hab m
      refine ⟨if a.1 ∈ m then k + 1 else k, ?_⟩
      split_ifs at this ⊢ <;> omega

end Canon.TetraComplex.Pattern
