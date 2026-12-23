/-
The corner permutation of a pants pattern.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChart
import Canon.Lemmas.Surface.IdealRealization.PantsPattern

/-!
# The corners around the vertices of a pants pattern

Let `Q` be a pants pattern (`Surface.PantsPattern`).  The vertices of its triangulation are the
punctures on the curves, one on each curve, and ten corners of triangles meet at each of them:
five in each of the two pairs of pants along the curve.  This file lists them in the order in
which the corner permutation (`Surface.IdealRealization.cornerPerm`) passes them.

Around the port `j` of a pair of pants `p` the five corners are, from the loop to the loop: the
corner of the hole triangle `j` at the start of the loop, the corner of the front or back
triangle whose sides run in the order of the colour of `p`, the apex of the hole triangle
`j - 1`, the corner of the other one of the front and back triangles, and the corner of the
hole triangle `j` at the end of the loop.  Across the loop the corners of the other pair of
pants on the curve follow.

## Main definitions

* `Surface.PantsPattern.localCorner`, `Surface.PantsPattern.portCorner`: the five corners of a
  pair of pants at a port.
* `Surface.PantsPattern.vertexCorner`: the ten corners at the vertex of a curve, indexed by
  `ZMod 10`.

## Main statements

* `Surface.PantsPattern.cornerPerm_portCorner_castSucc`,
  `Surface.PantsPattern.cornerPerm_portCorner_last`: the corner permutation on the corners of a
  pair of pants.
* `Surface.PantsPattern.cornerPerm_vertexCorner`, `cornerPerm_pow_vertexCorner`,
  `cornerPerm_zpow_vertexCorner`: the corner permutation and its powers shift the index of the
  ten corners at a vertex.
* `Surface.PantsPattern.exists_vertexCorner_eq`: every corner is one of the ten corners at the
  vertex of its curve.
* `Surface.PantsPattern.minimalPeriod_cornerPerm`: every cycle of the corner permutation has
  the length ten.
* `Surface.PantsPattern.sameCycle_cornerPerm_iff`: two corners are in the same cycle exactly
  when they lie on the same curve.
* `Surface.IdealRealization.cornerPerm_congr`: the corner permutation depends only on the
  labelling of the sides.
-/

open Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*}

/-! ### One pair of pants -/

/-- The five corners of a pair of pants of the colour `c` at its port `j`, in the order in which
they follow one another around the port, from the boundary curve to the boundary curve: the
corner of the hole triangle `j` at the start of the curve, the corner of the front or back
triangle with the label `c`, the apex of the hole triangle `j - 1`, the corner of the other one
of the front and back triangles, and the corner of the hole triangle `j` at the end of the
curve. -/
def localCorner (c : Bool) (j : Fin 3) : Fin 5 → (Bool ⊕ Fin 3) × Fin 3 :=
  ![(.inr j, 1), (.inl c, j), (.inr (j - 1), 0), (.inl (!c), -j), (.inr j, 2)]

/-- The five corners at a port are different. -/
theorem localCorner_injective :
    ∀ (c : Bool) (j : Fin 3), Function.Injective (localCorner c j) := by
  decide

/-- The five corners at a port lie at this port. -/
theorem localPort_localCorner :
    ∀ (c : Bool) (j : Fin 3) (i : Fin 5),
      localPort c (localCorner c j i).1 (localCorner c j i).2 = j := by
  decide

/-- Every corner of a triangle of a pair of pants is one of the five corners at its port. -/
theorem exists_localCorner_eq :
    ∀ (c : Bool) (t : Bool ⊕ Fin 3) (k : Fin 3),
      ∃ i, localCorner c (localPort c t k) i = (t, k) := by
  decide

/-- Each of the first four corners at a port is followed by the next one across an arc: the
side which arrives at the corner is glued to the side which starts at the next corner. -/
theorem localSide_localCorner_succ :
    ∀ (c : Bool) (j : Fin 3) (i : Fin 4),
      localCorner c j i.succ ≠
          ((localCorner c j i.castSucc).1, (localCorner c j i.castSucc).2 + 2) ∧
        localSide c (localCorner c j i.succ).1 (localCorner c j i.succ).2 =
          localSide c (localCorner c j i.castSucc).1 ((localCorner c j i.castSucc).2 + 2) := by
  decide

/-! ### The corners of a pattern -/

variable (Q : PantsPattern P Γ)

/-- The five corners of the pair of pants `p` at its port `j`, in the order in which they follow
one another around the vertex on the curve at this port. -/
def portCorner (p : P) (j : Fin 3) (i : Fin 5) : (P × (Bool ⊕ Fin 3)) × Fin 3 :=
  ((p, (localCorner (Q.colour p) j i).1), (localCorner (Q.colour p) j i).2)

/-- The corners at a port of a pair of pants lie on the curve at this port. -/
theorem vert_portCorner (p : P) (j : Fin 3) (i : Fin 5) :
    Q.vert (Q.portCorner p j i).1 (Q.portCorner p j i).2 = Q.curve p j := by
  rw [vert_eq]
  exact congrArg (Q.curve p) (localPort_localCorner (Q.colour p) j i)

/-- Every corner is one of the five corners of its pair of pants at a port. -/
theorem exists_portCorner_eq (c : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    ∃ j i, Q.portCorner c.1.1 j i = c := by
  obtain ⟨⟨p, t⟩, k⟩ := c
  obtain ⟨i, hi⟩ := exists_localCorner_eq (Q.colour p) t k
  refine ⟨localPort (Q.colour p) t k, i, ?_⟩
  simp only [portCorner, hi]

/-- The corner permutation sends each of the first four corners of a pair of pants at a port to
the next one. -/
theorem cornerPerm_portCorner_castSucc (p : P) (j : Fin 3) (i : Fin 4) :
    cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side (Q.portCorner p j i.castSucc) =
      Q.portCorner p j i.succ := by
  obtain ⟨hne, hs⟩ := localSide_localCorner_succ (Q.colour p) j i
  rw [cornerPerm_apply]
  refine (eq_partner Q.sideLeTwo_side (g := (Q.portCorner p j i.succ).1)
    (j := (Q.portCorner p j i.succ).2) (fun h => hne ?_) ?_).symm
  · exact Prod.ext (congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.1.2) h)
      (congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.2) h)
  · exact (Q.side_eq (Q.portCorner p j i.succ).1 (Q.portCorner p j i.succ).2).trans
      ((congrArg (Sum.map (Q.curve p) (Prod.mk p)) hs).trans
        (Q.side_eq (Q.portCorner p j i.castSucc).1 ((Q.portCorner p j i.castSucc).2 + 2)).symm)

variable {Q} in
/-- The corner permutation sends the last corner of a pair of pants at a port, across the loop,
to the first corner of the other pair of pants on the curve. -/
theorem cornerPerm_portCorner_last {p p' : P} {j j' : Fin 3} (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) :
    cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side (Q.portCorner p j 4) =
      Q.portCorner p' j' 0 := by
  rw [cornerPerm_apply]
  refine (eq_partner Q.sideLeTwo_side (g := (Q.portCorner p' j' 0).1)
    (j := (Q.portCorner p' j' 0).2) (fun h0 => ?_) ?_).symm
  · have h1 : p' = p := congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.1.1) h0
    rw [h1] at hc
    cases hp : Q.colour p <;> simp [hp] at hc
  · change Q.side (p', inr j') 1 = Q.side (p, inr j) 1
    simp [side, h]

/-- The ten corners at the vertex on a curve, in the order in which they follow one another
around the vertex: the five corners of the pair of pants `p` at its port `j`, then the five
corners of the pair of pants `p'` at its port `j'`. -/
def vertexCorner (p : P) (j : Fin 3) (p' : P) (j' : Fin 3) :
    ZMod 10 → (P × (Bool ⊕ Fin 3)) × Fin 3 :=
  ![Q.portCorner p j 0, Q.portCorner p j 1, Q.portCorner p j 2, Q.portCorner p j 3,
    Q.portCorner p j 4, Q.portCorner p' j' 0, Q.portCorner p' j' 1, Q.portCorner p' j' 2,
    Q.portCorner p' j' 3, Q.portCorner p' j' 4]

/-- The first five corners at a vertex are the corners of the first pair of pants. -/
theorem vertexCorner_natCast (p : P) (j : Fin 3) (p' : P) (j' : Fin 3) (i : Fin 5) :
    Q.vertexCorner p j p' j' ((i : ℕ) : ZMod 10) = Q.portCorner p j i := by
  fin_cases i <;> rfl

/-- The ten corners at a vertex, listed from the other pair of pants. -/
theorem vertexCorner_add_five (p : P) (j : Fin 3) (p' : P) (j' : Fin 3) (i : ZMod 10) :
    Q.vertexCorner p j p' j' (i + 5) = Q.vertexCorner p' j' p j i := by
  fin_cases i <;> rfl

variable {Q}

/-- The ten corners at a vertex lie on its curve. -/
theorem vert_vertexCorner {p p' : P} {j j' : Fin 3} (h : Q.curve p' j' = Q.curve p j)
    (i : ZMod 10) :
    Q.vert (Q.vertexCorner p j p' j' i).1 (Q.vertexCorner p j p' j' i).2 = Q.curve p j := by
  fin_cases i
  · exact Q.vert_portCorner p j 0
  · exact Q.vert_portCorner p j 1
  · exact Q.vert_portCorner p j 2
  · exact Q.vert_portCorner p j 3
  · exact Q.vert_portCorner p j 4
  · exact (Q.vert_portCorner p' j' 0).trans h
  · exact (Q.vert_portCorner p' j' 1).trans h
  · exact (Q.vert_portCorner p' j' 2).trans h
  · exact (Q.vert_portCorner p' j' 3).trans h
  · exact (Q.vert_portCorner p' j' 4).trans h

/-- The ten corners at a vertex are different. -/
theorem vertexCorner_injective {p p' : P} (hc : Q.colour p' = !Q.colour p) (j j' : Fin 3) :
    Function.Injective (Q.vertexCorner p j p' j') := by
  have hpp : p ≠ p' := by
    rintro rfl
    cases hp : Q.colour p <;> simp [hp] at hc
  have key : ∀ (q : P) (l : Fin 3) (a b : Fin 5), Q.portCorner q l a = Q.portCorner q l b →
      a = b := fun q l a b hab =>
    localCorner_injective (Q.colour q) l (Prod.ext
      (congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.1.2) hab)
      (congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.2) hab))
  have key' : ∀ (a b : Fin 5), Q.portCorner p j a ≠ Q.portCorner p' j' b := fun a b hab =>
    hpp (congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.1.1) hab)
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd hab (key' _ _)
    | exact absurd hab.symm (key' _ _)
    | exact absurd (key p j _ _ hab) (by decide)
    | exact absurd (key p' j' _ _ hab) (by decide)

/-- **The corner permutation at a vertex.**  The corner permutation of a pants pattern sends
each of the ten corners at the vertex on a curve to the next one. -/
theorem cornerPerm_vertexCorner {p p' : P} {j j' : Fin 3} (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (i : ZMod 10) :
    cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side (Q.vertexCorner p j p' j' i) =
      Q.vertexCorner p j p' j' (i + 1) := by
  have hc' : Q.colour p = !Q.colour p' := by
    rw [hc, Bool.not_not]
  fin_cases i
  · exact Q.cornerPerm_portCorner_castSucc p j 0
  · exact Q.cornerPerm_portCorner_castSucc p j 1
  · exact Q.cornerPerm_portCorner_castSucc p j 2
  · exact Q.cornerPerm_portCorner_castSucc p j 3
  · exact cornerPerm_portCorner_last hc h
  · exact Q.cornerPerm_portCorner_castSucc p' j' 0
  · exact Q.cornerPerm_portCorner_castSucc p' j' 1
  · exact Q.cornerPerm_portCorner_castSucc p' j' 2
  · exact Q.cornerPerm_portCorner_castSucc p' j' 3
  · exact cornerPerm_portCorner_last hc' h.symm

/-- The powers of the corner permutation shift the ten corners at a vertex. -/
theorem cornerPerm_pow_vertexCorner {p p' : P} {j j' : Fin 3} (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (n : ℕ) (i : ZMod 10) :
    (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ n) (Q.vertexCorner p j p' j' i) =
      Q.vertexCorner p j p' j' (i + n) := by
  induction n with
  | zero => rw [pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, add_zero]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cornerPerm_vertexCorner hc h, Nat.cast_succ,
      add_assoc]

/-- The integer powers of the corner permutation shift the ten corners at a vertex. -/
theorem cornerPerm_zpow_vertexCorner {p p' : P} {j j' : Fin 3} (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (n : ℤ) (i : ZMod 10) :
    (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ n) (Q.vertexCorner p j p' j' i) =
      Q.vertexCorner p j p' j' (i + n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, cornerPerm_pow_vertexCorner hc h, Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, cornerPerm_pow_vertexCorner hc h,
      Int.cast_neg, Int.cast_natCast, neg_add_cancel_right]

variable (Q)

/-- **Every corner lies at a vertex.**  Every corner of a pants pattern is one of the ten
corners at the vertex on a curve, listed from the pair of pants of a given colour. -/
theorem exists_vertexCorner_eq (c : (P × (Bool ⊕ Fin 3)) × Fin 3) (b : Bool) :
    ∃ (p : P) (j : Fin 3) (p' : P) (j' : Fin 3) (i : ZMod 10), Q.colour p = b ∧
      Q.colour p' = !b ∧ Q.curve p' j' = Q.curve p j ∧ Q.vertexCorner p j p' j' i = c := by
  obtain ⟨l, i, hi⟩ := Q.exists_portCorner_eq c
  by_cases hb : Q.colour c.1.1 = b
  · obtain ⟨p', j', hp', hj'⟩ := Q.exists_curve_eq (Q.curve c.1.1 l) (!b)
    exact ⟨c.1.1, l, p', j', ((i : ℕ) : ZMod 10), hb, hp', hj',
      (Q.vertexCorner_natCast _ _ _ _ i).trans hi⟩
  · obtain ⟨p, j, hp, hj⟩ := Q.exists_curve_eq (Q.curve c.1.1 l) b
    refine ⟨p, j, c.1.1, l, ((i : ℕ) : ZMod 10) + 5, hp, ?_, hj.symm, ?_⟩
    · cases hq : Q.colour c.1.1 <;> cases b <;> simp_all
    · rw [vertexCorner_add_five, vertexCorner_natCast, hi]

/-- **The cycles of the corner permutation of a pants pattern have the length ten.** -/
theorem minimalPeriod_cornerPerm (c : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    Function.minimalPeriod (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) c = 10 := by
  obtain ⟨p, j, p', j', i, hp, hp', h, rfl⟩ := Q.exists_vertexCorner_eq c false
  have hc : Q.colour p' = !Q.colour p := by rw [hp, hp']
  have key : ∀ n : ℕ, Function.IsPeriodicPt
      (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) n (Q.vertexCorner p j p' j' i) ↔
      10 ∣ n := by
    intro n
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
      cornerPerm_pow_vertexCorner hc h, (vertexCorner_injective hc j j').eq_iff, add_eq_left,
      ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_antisymm ((key 10).2 dvd_rfl).minimalPeriod_dvd
    ((key _).1 (Function.isPeriodicPt_minimalPeriod _ _))

/-- **The cycles of the corner permutation of a pants pattern are its vertices**: two corners
are in the same cycle exactly when they lie on the same curve. -/
theorem sameCycle_cornerPerm_iff {c c' : (P × (Bool ⊕ Fin 3)) × Fin 3} :
    (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side).SameCycle c c' ↔
      Q.vert c.1 c.2 = Q.vert c'.1 c'.2 := by
  obtain ⟨p, j, p', j', i, hp, hp', h, rfl⟩ := Q.exists_vertexCorner_eq c false
  have hc : Q.colour p' = !Q.colour p := by rw [hp, hp']
  constructor
  · rintro ⟨n, rfl⟩
    rw [cornerPerm_zpow_vertexCorner hc h, vert_vertexCorner h, vert_vertexCorner h]
  · intro hv
    obtain ⟨q, l, q', l', i', hq, hq', h', rfl⟩ := Q.exists_vertexCorner_eq c' false
    rw [vert_vertexCorner h, vert_vertexCorner h'] at hv
    obtain ⟨rfl, rfl⟩ := Q.curve_injective (hp.trans hq.symm) hv
    obtain ⟨rfl, rfl⟩ := Q.curve_injective (hp'.trans hq'.symm) (h.trans h'.symm)
    refine ⟨((i' - i).val : ℤ), ?_⟩
    rw [cornerPerm_zpow_vertexCorner hc h, Int.cast_natCast, ZMod.natCast_zmod_val,
      add_sub_cancel]

end PantsPattern

namespace IdealRealization

variable {F E : Type*} {side side' : F → Fin 3 → E}

/-- The corner permutation depends only on the labelling of the sides: that of a triangulation
whose sides are labelled as in a pants pattern is the corner permutation of the pattern. -/
theorem cornerPerm_congr (h : side = side') (hs : SideLeTwo side)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) (hs' : SideLeTwo side')
    (hb' : ∀ f k, ¬ IsBoundarySide side' f k) : cornerPerm hs hb = cornerPerm hs' hb' := by
  subst h
  rfl

end IdealRealization

end Surface
