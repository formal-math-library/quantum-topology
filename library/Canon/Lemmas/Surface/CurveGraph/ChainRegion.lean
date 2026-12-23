/-
The region bounded by a boundary chain whose monodromy fixes a cusp.
-/
import Canon.Lemmas.Surface.CurveGraph.Chain

/-!
# The region of a boundary chain

The sides of a boundary chain cut off gaps, and no vertex of the chain lies in a gap. When the
monodromy of the chain is trivial or fixes a cusp, the gaps, the vertices and one centre cover
all cusps, so the region meets the boundary circle in these points only: its third vertices and
the triangles inside are determined.

* `FareySet.IsBoundaryChain.not_gap`, `eq_of_gap`.
* `FareySet.IsCentre`, `IsBoundaryChain.isCentre_of_periodic`, `isCentre_of_smul_eq`.
* `FareySet.IsMiddle`, `IsMiddle.unique`, `exists_isMiddle`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] {A : Set (ArcOrbit C G)}
  {z : ℤ → C}

/-- The lifts of pairwise compatible arcs do not cross. -/
theorem IsFamilyLift.not_crosses [IsFareyAction G C] (hA : A.Pairwise ArcOrbit.Compatible)
    {s t : C × C} (hs : IsFamilyLift A s) (ht : IsFamilyLift A t) :
    ¬ Crosses s(s.1, s.2) s(t.1, t.2) := by
  obtain ⟨q, hq, hs⟩ := hs
  obtain ⟨r, hr, ht⟩ := ht
  by_cases e : q = r
  · subst e
    exact ArcOrbit.compatible_self q _ _ hs ht
  · exact hA hq hr e _ _ hs ht

namespace IsBoundaryChain

variable (hz : IsBoundaryChain A z)
include hz

/-- Successive cusps of a chain differ. -/
theorem ne_succ (i : ℤ) : z i ≠ z (i + 1) := fun e => by
  have := hz.sbtw i
  rw [← e] at this
  exact sbtw_irrefl_left this

variable [IsFareyAction G C] (hA : A.Pairwise ArcOrbit.Compatible)
include hA

/-- A chain which runs into a closed side of a lift stays there. -/
theorem stay {p q : C} (hpq : IsFamilyLift A (p, q)) {l i : ℤ} (hli : l ≤ i)
    (h1 : z l = p ∨ z l = q ∨ SBtw.sbtw p (z l) q)
    (h2 : z (l + 1) = p ∨ z (l + 1) = q ∨ SBtw.sbtw p (z (l + 1)) q)
    (h3 : ¬ (z l = q ∧ z (l + 1) = p)) :
    (z i = p ∨ z i = q ∨ SBtw.sbtw p (z i) q) ∧
      (z (i + 1) = p ∨ z (i + 1) = q ∨ SBtw.sbtw p (z (i + 1)) q) ∧
      ¬ (z i = q ∧ z (i + 1) = p) := by
  induction i, hli using Int.leInduction with
  | base => exact ⟨h1, h2, h3⟩
  | succ i _ ih =>
    obtain ⟨k1, k2, k3⟩ := ih
    rw [show i + 1 + 1 = i + 2 by ring]
    have hx := (hz.isLift (i + 1)).not_crosses hA hpq
    rw [show i + 1 + 1 = i + 2 by ring, crosses_iff] at hx
    have hp : z (i + 1) = q → ¬ SBtw.sbtw (z i) p (z (i + 2)) :=
      fun e => hz.consecutive i p (e ▸ hpq.swap)
    have hq : z (i + 1) = p → ¬ SBtw.sbtw (z i) q (z (i + 2)) :=
      fun e => hz.consecutive i q (e ▸ hpq)
    have ht := hz.sbtw i
    have hne : p ≠ q := fun e => by
      obtain ⟨r, -, hr⟩ := hpq
      exact hr.isSimplePair.1 (by simp [e])
    obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw p
    have b1 := hbot q
    have b2 := hbot (z i)
    have b3 := hbot (z (i + 1))
    have b4 := hbot (z (i + 2))
    simp only [hL] at *
    grind

/-- No vertex of a chain lies in the gap cut off by one of its sides. -/
theorem not_gap (l j : ℤ) : ¬ SBtw.sbtw (z (j + 1)) (z l) (z j) := by
  intro h
  have hne := hz.ne_succ j
  rcases le_or_gt j l with hjl | hlj
  · obtain ⟨k, -, -⟩ := hz.stay hA (hz.isLift j) hjl (Or.inl rfl) (Or.inr (Or.inl rfl))
      fun e => hne e.1
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z j)
    simp only [hL] at *
    grind
  · have hx := (hz.isLift l).not_crosses hA (hz.isLift j)
    rw [crosses_iff] at hx
    have hl := hz.ne_succ l
    obtain ⟨-, -, k⟩ := hz.stay hA (p := z (j + 1)) (q := z j) (hz.isLift j).swap hlj.le
      (Or.inr (Or.inr h)) (by
        obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z (j + 1))
        simp only [hL] at *
        grind) fun e => sbtw_irrefl_right (e.1 ▸ h)
    exact k ⟨rfl, rfl⟩

/-- Two gaps which meet are cut off by equal sides. -/
theorem eq_of_gap {i j : ℤ} {u : C} (hi : SBtw.sbtw (z (i + 1)) u (z i))
    (hj : SBtw.sbtw (z (j + 1)) u (z j)) : z i = z j ∧ z (i + 1) = z (j + 1) := by
  have := hz.not_gap hA i j
  have := hz.not_gap hA (i + 1) j
  have := hz.not_gap hA j i
  have := hz.not_gap hA (j + 1) i
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw u
  simp only [hL] at *
  grind

/-- A side is not run through in both directions. -/
theorem not_reverse (i j : ℤ) : ¬ (z i = z (j + 1) ∧ z (i + 1) = z j) := by
  rintro ⟨e1, e2⟩
  have := hz.not_gap hA (i + 2) j
  have := hz.sbtw i
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z i)
  simp only [hL] at *
  grind

end IsBoundaryChain

/-- The cusp `c` lies in no gap, and every other cusp is a vertex or lies in a gap. -/
structure IsCentre (z : ℤ → C) (c : C) : Prop where
  not_gap : ∀ j, ¬ SBtw.sbtw (z (j + 1)) c (z j)
  cover : ∀ u, u = c ∨ (∃ j, u = z j) ∨ ∃ j, SBtw.sbtw (z (j + 1)) u (z j)

/-- A chain seen from a cusp outside its gaps runs in one direction. -/
theorem sbtw_of_forall_sbtw {u : C} (h : ∀ i, SBtw.sbtw (z i) u (z (i + 1))) {i j : ℤ}
    (hij : i < j) : SBtw.sbtw u (z j) (z i) := by
  induction j, (Int.add_one_le_iff.2 hij : i + 1 ≤ j) using Int.leInduction with
  | base => exact sbtw_cyclic_left (h i)
  | succ j hj ih =>
    have := ih (by omega)
    have := h j
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw u
    simp only [hL] at *
    grind

/-- A cusp outside all gaps is between any two successive cusps on the side of the region. -/
theorem forall_sbtw_of_not_gap (hne : ∀ i, z i ≠ z (i + 1)) {u : C}
    (h1 : ∀ j, u ≠ z j) (h2 : ∀ j, ¬ SBtw.sbtw (z (j + 1)) u (z j)) (i : ℤ) :
    SBtw.sbtw (z i) u (z (i + 1)) := by
  rcases sbtw_or_sbtw (h1 i) (h1 (i + 1)) (hne i) with h | h
  · exact absurd (sbtw_cyclic_right h) (h2 i)
  · exact sbtw_cyclic_right h

variable (G C) in
/-- An element fixing a cusp moves every other cusp round the whole circle. -/
def HasTranslations : Prop :=
  ∀ (g : G) (c x u : C), g ≠ 1 → g • c = c → x ≠ c → u ≠ c →
    ∃ m : ℤ, g ^ m • x = u ∨ Crosses s(c, u) s(g ^ m • x, g ^ (m + 1) • x)

omit [CircularOrder C] in
/-- Multiples of the shift act by powers of the monodromy. -/
theorem smul_zpow_chain {k : ℤ} {g : G} (hk : ∀ i, z (i + k) = g • z i) (i m : ℤ) :
    z (i + m * k) = g ^ m • z i := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show i + ((n : ℤ) + 1) * k = i + n * k + k by ring, hk, ih, smul_smul,
      ← zpow_one_add, add_comm (1 : ℤ)]
  | pred n ih =>
    have := hk (i + (-(n : ℤ) - 1) * k)
    rw [show i + (-(n : ℤ) - 1) * k + k = i + -(n : ℤ) * k by ring, ih] at this
    rw [eq_inv_smul_iff.2 this.symm, smul_smul, zpow_sub_one]
    exact congrArg (· • z i) (Commute.self_zpow g _).inv_left.eq

namespace IsBoundaryChain

variable [IsFareyAction G C] (hA : A.Pairwise ArcOrbit.Compatible) (hz : IsBoundaryChain A z)
include hA hz

/-- Each vertex of a closed chain is a centre. -/
theorem isCentre_of_periodic {k : ℤ} (hk : 0 < k) (hper : ∀ i, z (i + k) = z i) (l : ℤ) :
    IsCentre z (z l) := by
  refine ⟨hz.not_gap hA l, fun u => or_iff_not_imp_left.2 fun _ => ?_⟩
  by_contra! h
  have := sbtw_of_forall_sbtw (forall_sbtw_of_not_gap hz.ne_succ h.1 h.2) (i := 0) (j := 0 + k)
    (by omega)
  rw [hper] at this
  exact sbtw_irrefl_right this

variable {k : ℤ} {g : G} {c : C} (hper : ∀ i, z (i + k) = g • z i) (hg : g ≠ 1)
  (hc : g • c = c)
include hper hg hc

/-- The fixed cusp of the monodromy is not a vertex of the chain. -/
theorem ne_fixed (i : ℤ) : z i ≠ c := by
  intro e
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hck : z (i + 1 + k) = z (i + 1) := by rw [hper, e, hc]
  have hyx : z (i + 2) ≠ z i := fun h => sbtw_irrefl_right (h ▸ hz.sbtw i)
  -- each of the two moved neighbours is one of the two neighbours
  have key : ∀ m, (m = i ∨ m = i + 2) → z (m + k) = z i ∨ z (m + k) = z (i + 2) := fun m hm => by
    have hl : IsFamilyLift A (z (i + 1), z (m + k)) ∧ z (i + 1) ≠ z (m + k) := by
      rcases hm with hm | hm <;> subst m
      · have h1 := hz.isLift (i + k)
        have h2 := hz.ne_succ (i + k)
        rw [show i + k + 1 = i + 1 + k by ring, hck] at h1 h2
        exact ⟨h1.swap, h2.symm⟩
      · have h1 := hz.isLift (i + 1 + k)
        have h2 := hz.ne_succ (i + 1 + k)
        rw [hck, show i + 1 + k + 1 = i + 2 + k by ring] at h1 h2
        exact ⟨h1, h2⟩
    obtain ⟨hl, hne⟩ := hl
    have := hz.consecutive i _ hl
    have := hz.not_gap hA (m + k) i
    have hh := hz.not_gap hA (m + k) (i + 1)
    rw [show i + 1 + 1 = i + 2 by ring] at hh
    have := hz.sbtw i
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw (z (i + 1))
    simp only [hL] at *
    grind
  have k1 := key i (Or.inl rfl)
  have k2 := key (i + 2) (Or.inr rfl)
  rw [hper] at k1 k2
  have hxc : z (i + 1) ≠ z i := (hz.ne_succ i).symm
  have hyc : z (i + 1) ≠ z (i + 2) := by
    have := hz.ne_succ (i + 1)
    rwa [show i + 1 + 1 = i + 2 by ring] at this
  rw [← e] at hc
  rcases k1 with k1 | k1
  · exact hg (IsFareyAction.eq_one_of_smul_eq g _ _ hxc hc k1)
  rcases k2 with k2 | k2
  · exact hg (eq_one_of_map_smul_eq (s := s(z i, z (i + 2))) (by simpa using hyx.symm)
      (by rw [Sym2.map_mk, k1, k2, Sym2.eq_swap]))
  · exact hg (IsFareyAction.eq_one_of_smul_eq g _ _ hyc hc k2)

/-- The fixed cusp of the monodromy lies in no gap. -/
theorem not_gap_fixed (j : ℤ) : ¬ SBtw.sbtw (z (j + 1)) c (z j) := by
  intro h
  have h' : SBtw.sbtw (z (j + k + 1)) c (z (j + k)) := by
    rw [show j + k + 1 = j + 1 + k by ring, hper, hper]
    nth_rw 1 [← hc]
    exact (sbtw_smul_iff g).2 h
  obtain ⟨e1, e2⟩ := hz.eq_of_gap hA h h'
  rw [hper] at e1
  rw [show j + k + 1 = j + 1 + k by ring, hper] at e2
  exact hg (IsFareyAction.eq_one_of_smul_eq g _ _ (hz.ne_succ j) e1.symm e2.symm)

/-- Seen from the fixed cusp of the monodromy the chain runs in one direction. -/
theorem sbtw_fixed {i j : ℤ} (hij : i < j) : SBtw.sbtw c (z j) (z i) :=
  sbtw_of_forall_sbtw (forall_sbtw_of_not_gap hz.ne_succ
    (fun i e => hz.ne_fixed hA hper hg hc i e.symm) (hz.not_gap_fixed hA hper hg hc)) hij

/-- The fixed cusp of a parabolic monodromy is a centre. -/
theorem isCentre_of_smul_eq (hk : 0 < k) (htr : HasTranslations G C) : IsCentre z c := by
  refine ⟨hz.not_gap_fixed hA hper hg hc, fun u => or_iff_not_imp_left.2 fun hu => ?_⟩
  by_contra! h
  have hd := forall_sbtw_of_not_gap hz.ne_succ h.1 h.2
  obtain ⟨m, hm⟩ := htr g c (z 0) u hg hc (hz.ne_fixed hA hper hg hc 0) hu
  rw [← smul_zpow_chain hper, ← smul_zpow_chain hper] at hm
  rcases hm with hm | hm
  · exact h.1 _ hm.symm
  · have hlt : (0 : ℤ) + m * k < 0 + (m + 1) * k := by linarith
    have h1 := hz.sbtw_fixed hA hper hg hc hlt
    have h2 := sbtw_of_forall_sbtw hd hlt
    rw [crosses_iff] at hm
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw c
    simp only [hL] at *
    grind

end IsBoundaryChain

/-- Seen from `c` the middle corner of the triangle `b d a` is `b`. -/
def IsMiddle (c b d a : C) : Prop := SBtw.sbtw b d a ∧ (c = a ∨ SBtw.sbtw d c a)

/-- The middle of a side differs from its first end. -/
theorem IsMiddle.ne {c b d a : C} (h : IsMiddle c b d a) : b ≠ c := by
  obtain ⟨h1, h2⟩ := h
  rintro rfl
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw b
  simp only [hL] at *
  grind

/-- Of triangles whose sides do not cross, one has the given middle corner. -/
theorem IsMiddle.unique {c b d a d' a' : C} (h : IsMiddle c b d a) (h' : IsMiddle c b d' a')
    (h1 : ¬ Crosses s(d, a) s(b, d')) (h2 : ¬ Crosses s(d, a) s(b, a'))
    (h3 : ¬ Crosses s(d', a') s(b, d)) (h4 : ¬ Crosses s(d', a') s(b, a))
    (h5 : ¬ Crosses s(d, a) s(d', a')) : d = d' ∧ a = a' := by
  obtain ⟨k1, k2⟩ := h
  obtain ⟨k3, k4⟩ := h'
  simp only [crosses_iff] at *
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw c
  have b1 := hbot a
  have b2 := hbot a'
  have b3 := hbot b
  have b4 := hbot d
  have b5 := hbot d'
  simp only [hL] at *
  grind

/-- Every triangle has a middle corner. -/
theorem exists_isMiddle (c : C) {v x y : C} (h : SBtw.sbtw v x y) :
    IsMiddle c v x y ∨ IsMiddle c x y v ∨ IsMiddle c y v x := by
  unfold IsMiddle
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw c
  have b1 := hbot v
  have b2 := hbot x
  have b3 := hbot y
  simp only [hL] at *
  grind

variable [IsFareyAction G C] (hA : A.Pairwise ArcOrbit.Compatible) (hz : IsBoundaryChain A z)
  {c : C} (hc : IsCentre z c)

/-- The points at which the region of a chain reaches the circle. -/
def InRegion (z : ℤ → C) (c w : C) : Prop := w = c ∨ ∃ j, w = z j

include hA hz hc in
/-- A cusp of the region lies in no gap. -/
theorem InRegion.not_gap {w : C} (hw : InRegion z c w) (j : ℤ) :
    ¬ SBtw.sbtw (z (j + 1)) w (z j) := by
  rcases hw with rfl | ⟨l, rfl⟩
  · exact hc.not_gap j
  · exact hz.not_gap hA l j

include hA hz hc in
/-- A cusp joined to two points of a region by chords crossing no side is in the region or
beyond the side joining them. -/
theorem IsCentre.inRegion {v x w : C} (hv : InRegion z c v) (hx : InRegion z c x) (hne : v ≠ x)
    (h1 : ∀ j, ¬ Crosses s(z j, z (j + 1)) s(v, w))
    (h2 : ∀ j, ¬ Crosses s(z j, z (j + 1)) s(x, w)) :
    InRegion z c w ∨ ∃ j, SBtw.sbtw (z (j + 1)) w (z j) ∧
      ((v = z j ∧ x = z (j + 1)) ∨ (v = z (j + 1) ∧ x = z j)) := by
  rcases hc.cover w with h | h | ⟨j, hj⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  refine Or.inr ⟨j, hj, ?_⟩
  have := hv.not_gap hA hz hc j
  have := hx.not_gap hA hz hc j
  have k1 := h1 j
  have k2 := h2 j
  rw [crosses_iff] at k1 k2
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw w
  simp only [hL] at *
  grind

end FareySet
