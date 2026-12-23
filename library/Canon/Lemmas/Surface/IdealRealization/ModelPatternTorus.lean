/-
Side labellings of the covers of the once-punctured torus: surfaces of positive genus.
-/
import Canon.Lemmas.Surface.IdealRealization.ModelPattern

/-!
# Patterns of positive genus

The once-punctured torus is a square with opposite sides glued, cut along a diagonal into two
ideal triangles.  A covering of it with sheets `x : Fin m` is given by two permutations of the
sheets, which say on which sheets the squares to the right of and above the square of `x` lie.
Here the first one is the shift `x ↦ x + 1` modulo `m` and the second one, `torusDouble`, is
`x ↦ 2 x + 1` modulo an odd number `d ≤ m` on the sheets `x < d`, and fixes the other sheets.

The cusps of the covering are the orbits of the commutator of the two permutations, which is the
shift by `-1` modulo `d` on the sheets `x < d` and fixes the other sheets: there are `m - d + 1`
cusps.  With `2 m` faces and `3 m` edges, the glued space is a surface of genus `(d + 1) / 2`
with `m - d + 1` punctures.

## Main definitions and results

* `Surface.ModelPattern.torusSide m d`: the side labelling, with faces `Fin m × Bool` (the lower
  and the upper triangle of each square) and edges `Fin m × Fin 3`.
* `Surface.ModelPattern.sideLeTwo_torusSide`, `exists_ne_torusSide_eq`,
  `exists_torusSide_eq`: every edge is a side exactly twice.
* `Surface.ModelPattern.connectedSpace_torusSide`: the glued space is connected.
* `Surface.ModelPattern.card_quot_cornerGlued_torusSide`: it has `m - d + 1` cusps.
-/

namespace Surface

namespace ModelPattern

/-! ### The permutations of the sheets, on natural numbers -/

/-- The shift `x ↦ x + 1` modulo `m`, on the natural numbers below `m`. -/
def shiftUp (m x : ℕ) : ℕ := if x + 1 < m then x + 1 else 0

/-- The shift `x ↦ x - 1` modulo `m`, on the natural numbers below `m`. -/
def shiftDown (m x : ℕ) : ℕ := if x = 0 then m - 1 else x - 1

/-- The map `x ↦ 2 x + 1` modulo `d` on the natural numbers below `d`, extended by the identity
to the other natural numbers. -/
def doubleMod (d x : ℕ) : ℕ :=
  if x < d then (if 2 * x + 1 < d then 2 * x + 1 else 2 * x + 1 - d) else x

/-- The class of a sheet: `0` for the sheets below `d`, and `x - d + 1` for a sheet `x ≥ d`. -/
def sheetClass (d x : ℕ) : ℕ := if x < d then 0 else x - d + 1

variable {m d : ℕ}

/-- The shift up stays below `m`. -/
theorem shiftUp_lt {x : ℕ} (hx : x < m) : shiftUp m x < m := by
  unfold shiftUp
  split_ifs <;> omega

/-- The shift down stays below `m`. -/
theorem shiftDown_lt {x : ℕ} (hx : x < m) : shiftDown m x < m := by
  unfold shiftDown
  split_ifs <;> omega

/-- The doubling map stays below `m`. -/
theorem doubleMod_lt (hdm : d ≤ m) {x : ℕ} (hx : x < m) : doubleMod d x < m := by
  unfold doubleMod
  split_ifs <;> omega

/-- The class of a sheet below `m` is at most `m - d`. -/
theorem sheetClass_lt {x : ℕ} (hx : x < m) : sheetClass d x < m - d + 1 := by
  unfold sheetClass
  split_ifs <;> omega

/-- Shifting down and then up is the identity. -/
theorem shiftUp_shiftDown {x : ℕ} (hx : x < m) : shiftUp m (shiftDown m x) = x := by
  unfold shiftUp shiftDown
  split_ifs <;> omega

/-- Shifting up and then down is the identity. -/
theorem shiftDown_shiftUp {x : ℕ} (hx : x < m) : shiftDown m (shiftUp m x) = x := by
  unfold shiftUp
  split_ifs with h
  · unfold shiftDown
    rw [if_neg (by omega)]
    omega
  · unfold shiftDown
    rw [if_pos rfl]
    omega

/-- The doubling map is injective when `d` is odd. -/
theorem doubleMod_injective (hd : d % 2 = 1) {x y : ℕ} (h : doubleMod d x = doubleMod d y) :
    x = y := by
  unfold doubleMod at h
  split_ifs at h <;> omega

/-- The class of a sheet is invariant under the commutator of the two permutations. -/
theorem sheetClass_doubleMod (hd : d % 2 = 1) (hdm : d ≤ m) {x : ℕ} (hx : x < m) :
    sheetClass d (doubleMod d x) =
      sheetClass d (shiftUp m (doubleMod d (shiftDown m x))) := by
  unfold sheetClass shiftUp doubleMod shiftDown
  split_ifs <;> omega

/-! ### The permutations of the sheets -/

/-- The shift of the sheets: `x ↦ x + 1` modulo `m`. -/
def sheetUp (m : ℕ) (x : Fin m) : Fin m := ⟨shiftUp m x, shiftUp_lt x.2⟩

/-- The inverse shift of the sheets: `x ↦ x - 1` modulo `m`. -/
def sheetDown (m : ℕ) (x : Fin m) : Fin m := ⟨shiftDown m x, shiftDown_lt x.2⟩

/-- The second permutation of the sheets: `x ↦ 2 x + 1` modulo `d` on the sheets below `d`, the
identity on the others.  (When `m < d` the formula may leave `Fin m`, and the sheet is kept.) -/
def torusDouble (m d : ℕ) (x : Fin m) : Fin m :=
  if h : doubleMod d x < m then ⟨doubleMod d x, h⟩ else x

/-- The value of the shift of the sheets. -/
@[simp]
theorem val_sheetUp (x : Fin m) : (sheetUp m x : ℕ) = shiftUp m x := rfl

/-- The value of the inverse shift of the sheets. -/
@[simp]
theorem val_sheetDown (x : Fin m) : (sheetDown m x : ℕ) = shiftDown m x := rfl

/-- The value of the second permutation of the sheets. -/
theorem val_torusDouble (hdm : d ≤ m) (x : Fin m) :
    (torusDouble m d x : ℕ) = doubleMod d x := by
  unfold torusDouble
  rw [dif_pos (doubleMod_lt hdm x.2)]

/-- The shift of the sheets after its inverse is the identity. -/
@[simp]
theorem sheetUp_sheetDown (x : Fin m) : sheetUp m (sheetDown m x) = x :=
  Fin.ext (shiftUp_shiftDown x.2)

/-- The inverse shift of the sheets after the shift is the identity. -/
@[simp]
theorem sheetDown_sheetUp (x : Fin m) : sheetDown m (sheetUp m x) = x :=
  Fin.ext (shiftDown_shiftUp x.2)

/-- The inverse shift of the sheets is injective. -/
theorem sheetDown_injective : Function.Injective (sheetDown m) :=
  Function.LeftInverse.injective sheetUp_sheetDown

/-- The second permutation of the sheets is injective. -/
theorem torusDouble_injective (hd : d % 2 = 1) (hdm : d ≤ m) :
    Function.Injective (torusDouble m d) := fun x y h =>
  Fin.ext (doubleMod_injective hd (by
    rw [← val_torusDouble hdm x, ← val_torusDouble hdm y, h]))

/-- The second permutation of the sheets is surjective. -/
theorem torusDouble_surjective (hd : d % 2 = 1) (hdm : d ≤ m) :
    Function.Surjective (torusDouble m d) :=
  Finite.surjective_of_injective (torusDouble_injective hd hdm)

/-! ### The side labelling -/

/-- The side labelling of the covering of the once-punctured torus with sheets `x : Fin m`: the
face `(x, false)` is the lower triangle of the square of the sheet `x`, with its bottom side
`(x, 0)`, its right side `(x, 1)` and the diagonal `(x, 2)`; the face `(x, true)` is the upper
triangle, with the diagonal `(x, 2)`, its top side, which is the bottom side of the square of the
sheet `torusDouble m d x`, and its left side, which is the right side of the square of the sheet
`x - 1`. -/
def torusSide (m d : ℕ) (f : Fin m × Bool) (k : Fin 3) : Fin m × Fin 3 :=
  if f.2 then ![(f.1, 2), (torusDouble m d f.1, 0), (sheetDown m f.1, 1)] k else (f.1, k)

/-- The sides of a lower triangle. -/
@[simp]
theorem torusSide_false (x : Fin m) (k : Fin 3) : torusSide m d (x, false) k = (x, k) := rfl

/-- The diagonal of an upper triangle. -/
@[simp]
theorem torusSide_true_zero (x : Fin m) : torusSide m d (x, true) 0 = (x, 2) := rfl

/-- The top side of an upper triangle. -/
@[simp]
theorem torusSide_true_one (x : Fin m) :
    torusSide m d (x, true) 1 = (torusDouble m d x, 0) := rfl

/-- The left side of an upper triangle. -/
@[simp]
theorem torusSide_true_two (x : Fin m) : torusSide m d (x, true) 2 = (sheetDown m x, 1) := rfl

/-- Two sides of triangles of the same kind (both lower or both upper) with the same label are
equal. -/
theorem torusSide_injOn (hd : d % 2 = 1) (hdm : d ≤ m) (p q : (Fin m × Bool) × Fin 3)
    (hkind : p.1.2 = q.1.2) (h : torusSide m d p.1 p.2 = torusSide m d q.1 q.2) : p = q := by
  obtain ⟨⟨x, s⟩, k⟩ := p
  obtain ⟨⟨y, t⟩, l⟩ := q
  obtain rfl : s = t := hkind
  cases s
  · simp only [torusSide_false, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, torusSide_true_zero,
        torusSide_true_one, torusSide_true_two, Prod.mk.injEq, Fin.reduceEq, and_false,
        and_true] at h
    · rw [h]
    · rw [torusDouble_injective hd hdm h]
    · rw [sheetDown_injective h]

/-- No edge is a side three times. -/
theorem sideLeTwo_torusSide (hd : d % 2 = 1) (hdm : d ≤ m) : SideLeTwo (torusSide m d) :=
  sideLeTwo_of_injOn (fun f => f.2) (torusSide_injOn hd hdm)

/-- Every edge is a side of a lower triangle. -/
theorem exists_torusSide_eq (e : Fin m × Fin 3) : ∃ f k, torusSide m d f k = e :=
  ⟨(e.1, false), e.2, rfl⟩

/-- Every side is glued to another side: there is no boundary edge. -/
theorem exists_ne_torusSide_eq (hd : d % 2 = 1) (hdm : d ≤ m) (p : (Fin m × Bool) × Fin 3) :
    ∃ q : (Fin m × Bool) × Fin 3,
      q ≠ p ∧ torusSide m d q.1 q.2 = torusSide m d p.1 p.2 := by
  obtain ⟨⟨x, s⟩, k⟩ := p
  cases s
  · fin_cases k
    · obtain ⟨y, rfl⟩ := torusDouble_surjective hd hdm x
      exact ⟨((y, true), 1), by simp, rfl⟩
    · exact ⟨((sheetUp m x, true), 2), by simp, by simp⟩
    · exact ⟨((x, true), 0), by simp, rfl⟩
  · fin_cases k
    · exact ⟨((x, false), 2), by simp, rfl⟩
    · exact ⟨((torusDouble m d x, false), 0), by simp, rfl⟩
    · exact ⟨((sheetDown m x, false), 1), by simp, rfl⟩

/-! ### Connectedness -/

/-- Every lower triangle is joined to the lower triangle of the sheet `0` by a chain of triangles
with common edges. -/
theorem reflTransGen_faceLinked_torusSide_false (hm : 0 < m) (x : Fin m) :
    Relation.ReflTransGen (FaceLinked (torusSide m d)) (x, false) (⟨0, hm⟩, false) := by
  obtain ⟨n, hn⟩ : ∃ n, (x : ℕ) = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    obtain rfl : x = ⟨0, hm⟩ := Fin.ext hn
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    have h1 : FaceLinked (torusSide m d) (x, false) (x, true) := ⟨2, 0, rfl⟩
    have h2 : FaceLinked (torusSide m d) (x, true) (sheetDown m x, false) := ⟨2, 1, rfl⟩
    have h3 : ((sheetDown m x : Fin m) : ℕ) = n := by
      rw [val_sheetDown, shiftDown, if_neg (by omega)]
      omega
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (ih _ h3))

/-- The glued space of the covering of the once-punctured torus is connected. -/
theorem connectedSpace_torusSide (hm : 0 < m) :
    ConnectedSpace (IdealRealization (torusSide m d)) := by
  refine IdealRealization.connectedSpace_of_faceLinked (⟨0, hm⟩, false) fun f => ?_
  obtain ⟨x, s⟩ := f
  cases s
  · exact reflTransGen_faceLinked_torusSide_false hm x
  · exact Relation.ReflTransGen.head ⟨0, 2, rfl⟩ (reflTransGen_faceLinked_torusSide_false hm x)

/-! ### The cusps -/

/-- From the corner `0` of an upper triangle to the corner `0` of the lower triangle of the same
sheet. -/
theorem cornerGlued_torusSide_true_zero (x : Fin m) :
    CornerGlued (torusSide m d) ((x, true), 0) ((x, false), 0) :=
  ⟨by simp, rfl⟩

/-- From the corner `1` of a lower triangle to the corner `0` of the upper triangle of the next
sheet. -/
theorem cornerGlued_torusSide_false_one (x : Fin m) :
    CornerGlued (torusSide m d) ((x, false), 1) ((sheetUp m x, true), 0) :=
  ⟨by simp, by simp⟩

/-- From the corner `1` of an upper triangle to the corner `1` of the lower triangle above it. -/
theorem cornerGlued_torusSide_true_one (x : Fin m) :
    CornerGlued (torusSide m d) ((x, true), 1) ((torusDouble m d x, false), 1) :=
  ⟨by simp, rfl⟩

/-- From the corner `2` of a lower triangle to the corner `1` of the upper triangle of the same
sheet. -/
theorem cornerGlued_torusSide_false_two (x : Fin m) :
    CornerGlued (torusSide m d) ((x, false), 2) ((x, true), 1) :=
  ⟨by simp, rfl⟩

/-- From the corner `2` of an upper triangle to the corner `2` of the lower triangle of the
previous sheet. -/
theorem cornerGlued_torusSide_true_two (x : Fin m) :
    CornerGlued (torusSide m d) ((x, true), 2) ((sheetDown m x, false), 2) :=
  ⟨by simp, rfl⟩

/-- From the corner `0` of the lower triangle above an upper triangle to the corner `2` of that
upper triangle. -/
theorem cornerGlued_torusSide_false_zero (x : Fin m) :
    CornerGlued (torusSide m d) ((torusDouble m d x, false), 0) ((x, true), 2) :=
  ⟨by simp, rfl⟩

/-- The sheet on which the chain of corners through a given corner reaches next the corner `0`
of a lower triangle. -/
def torusRep (m d : ℕ) (p : (Fin m × Bool) × Fin 3) : Fin m :=
  if p.1.2 then
    ![p.1.1, sheetUp m (torusDouble m d p.1.1),
      sheetUp m (torusDouble m d (sheetDown m p.1.1))] p.2
  else ![p.1.1, sheetUp m p.1.1, sheetUp m (torusDouble m d p.1.1)] p.2

/-- Every corner is in the class of the corner `0` of the lower triangle of the sheet
`torusRep`. -/
theorem eqvGen_cornerGlued_torusRep (p : (Fin m × Bool) × Fin 3) :
    Relation.EqvGen (CornerGlued (torusSide m d)) p ((torusRep m d p, false), 0) := by
  have a0 : ∀ x : Fin m, Relation.EqvGen (CornerGlued (torusSide m d)) ((x, true), 0)
      ((x, false), 0) := fun x => Relation.EqvGen.rel _ _ (cornerGlued_torusSide_true_zero x)
  have a1 : ∀ x : Fin m, Relation.EqvGen (CornerGlued (torusSide m d)) ((x, false), 1)
      ((sheetUp m x, false), 0) := fun x =>
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (cornerGlued_torusSide_false_one x))
      (a0 _)
  have a2 : ∀ x : Fin m, Relation.EqvGen (CornerGlued (torusSide m d)) ((x, true), 1)
      ((sheetUp m (torusDouble m d x), false), 0) := fun x =>
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (cornerGlued_torusSide_true_one x))
      (a1 _)
  have a3 : ∀ x : Fin m, Relation.EqvGen (CornerGlued (torusSide m d)) ((x, false), 2)
      ((sheetUp m (torusDouble m d x), false), 0) := fun x =>
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (cornerGlued_torusSide_false_two x))
      (a2 _)
  have a4 : ∀ x : Fin m, Relation.EqvGen (CornerGlued (torusSide m d)) ((x, true), 2)
      ((sheetUp m (torusDouble m d (sheetDown m x)), false), 0) := fun x =>
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (cornerGlued_torusSide_true_two x))
      (a3 _)
  obtain ⟨⟨x, s⟩, k⟩ := p
  cases s
  · fin_cases k
    · exact Relation.EqvGen.refl _
    · exact a1 x
    · exact a3 x
  · fin_cases k
    · exact a0 x
    · exact a2 x
    · exact a4 x

/-- The class of the sheet `torusRep` is the same for two glued corners. -/
theorem sheetClass_torusRep_eq (hd : d % 2 = 1) (hdm : d ≤ m) {a b : (Fin m × Bool) × Fin 3}
    (h : CornerGlued (torusSide m d) a b) :
    sheetClass d (torusRep m d a) = sheetClass d (torusRep m d b) := by
  obtain ⟨⟨x, s⟩, k⟩ := a
  obtain ⟨⟨y, t⟩, l⟩ := b
  obtain ⟨hne, hs⟩ := h
  cases s <;> cases t <;> fin_cases k <;> fin_cases l <;>
    simp [torusRep] at hs hne ⊢
  all_goals first
    | exact absurd hs hne
    | exact absurd (torusDouble_injective hd hdm hs) hne
    | exact absurd (sheetDown_injective hs) hne
    | (subst hs; rfl)
    | (subst hs; rw [val_sheetDown, shiftUp_shiftDown y.2])
    | (subst hs
       rw [val_torusDouble hdm, val_torusDouble hdm, val_sheetDown]
       exact sheetClass_doubleMod hd hdm y.2)

/-- The corners `0` of the lower triangles of the sheets `torusDouble (w + 1)` and
`torusDouble w + 1` are in the same class: the chain of corners from the first one reaches the
second one after six steps. -/
theorem eqvGen_cornerGlued_torusSide_round (w : Fin m) :
    Relation.EqvGen (CornerGlued (torusSide m d))
      ((torusDouble m d (sheetUp m w), false), 0)
      ((sheetUp m (torusDouble m d w), false), 0) := by
  refine Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (cornerGlued_torusSide_false_zero (sheetUp m w))) ?_
  simpa [torusRep] using eqvGen_cornerGlued_torusRep (d := d) ((sheetUp m w, true), 2)

/-- For `1 ≤ b < d` there is a natural number `w` with `2 (w + 1) + 1 ≡ b + 1` and
`(2 w + 1) + 1 ≡ b` modulo `d`, in terms of the maps `doubleMod` and `shiftUp`. -/
theorem exists_doubleMod_shiftUp (hd : d % 2 = 1) (hdm : d ≤ m) {b : ℕ} (hb1 : 1 ≤ b)
    (hbd : b < d) : ∃ w, w < m ∧
      doubleMod d (shiftUp m w) = (if b + 1 < d then b + 1 else 0) ∧
      shiftUp m (doubleMod d w) = b := by
  by_cases hpar : b % 2 = 0
  · refine ⟨(b - 2) / 2, by omega, ?_, ?_⟩
    · unfold doubleMod shiftUp
      split_ifs <;> omega
    · unfold doubleMod shiftUp
      split_ifs <;> omega
  · refine ⟨(b + d - 2) / 2, by omega, ?_, ?_⟩
    · unfold doubleMod shiftUp
      split_ifs <;> omega
    · unfold doubleMod shiftUp
      split_ifs <;> omega

/-- The corners `0` of the lower triangles of the sheets below `d` are all in one class. -/
theorem eqvGen_cornerGlued_torusSide_of_lt (hd : d % 2 = 1) (hdm : d ≤ m) (hm : 0 < m)
    (b : Fin m) (hb : (b : ℕ) < d) :
    Relation.EqvGen (CornerGlued (torusSide m d)) ((b, false), 0) ((⟨0, hm⟩, false), 0) := by
  obtain ⟨n, hn⟩ : ∃ n, d - (b : ℕ) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hb0 : (b : ℕ) = 0
    · obtain rfl : b = ⟨0, hm⟩ := Fin.ext hb0
      exact Relation.EqvGen.refl _
    · obtain ⟨w, hw, h1, h2⟩ := exists_doubleMod_shiftUp hd hdm (b := b) (by omega) hb
      have key := eqvGen_cornerGlued_torusSide_round (d := d) (⟨w, hw⟩ : Fin m)
      have e2 : sheetUp m (torusDouble m d ⟨w, hw⟩) = b :=
        Fin.ext (by rw [val_sheetUp, val_torusDouble hdm]; exact h2)
      rw [e2] at key
      by_cases hlt : (b : ℕ) + 1 < d
      · have e1 : torusDouble m d (sheetUp m ⟨w, hw⟩) = ⟨(b : ℕ) + 1, by omega⟩ :=
          Fin.ext (by rw [val_torusDouble hdm, val_sheetUp, h1, if_pos hlt])
        rw [e1] at key
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ key)
          (ih (d - ((b : ℕ) + 1)) (by omega) ⟨(b : ℕ) + 1, by omega⟩ hlt rfl)
      · have e1 : torusDouble m d (sheetUp m ⟨w, hw⟩) = ⟨0, hm⟩ :=
          Fin.ext (by rw [val_torusDouble hdm, val_sheetUp, h1, if_neg hlt])
        rw [e1] at key
        exact Relation.EqvGen.symm _ _ key

/-- **The cusps of the covering of the once-punctured torus.**  For odd `d ≤ m` the corners of
the triangles of `torusSide m d` form `m - d + 1` classes: one for the sheets below `d` and one
for each of the other sheets. -/
theorem card_quot_cornerGlued_torusSide (hd : d % 2 = 1) (hdm : d ≤ m) :
    Nat.card (Quot (CornerGlued (torusSide m d))) = m - d + 1 := by
  have hm : 0 < m := by omega
  rw [card_quot_eq_of_forall (r := CornerGlued (torusSide m d)) (ι := Fin (m - d + 1))
    (fun p => ⟨sheetClass d (torusRep m d p), sheetClass_lt (torusRep m d p).2⟩)
    (fun a b h => Fin.ext (sheetClass_torusRep_eq hd hdm h)) ?_ ?_, Nat.card_fin]
  · intro i
    by_cases hi : (i : ℕ) = 0
    · refine ⟨((⟨0, hm⟩, false), 0), Fin.ext ?_⟩
      change sheetClass d 0 = i
      rw [sheetClass, if_pos (by omega), hi]
    · have hi2 := i.2
      refine ⟨((⟨d + i - 1, by omega⟩, false), 0), Fin.ext ?_⟩
      change sheetClass d (d + i - 1) = i
      rw [sheetClass, if_neg (by omega)]
      omega
  · intro a b hab
    have hab' : sheetClass d (torusRep m d a) = sheetClass d (torusRep m d b) :=
      congrArg Fin.val hab
    refine Relation.EqvGen.trans _ _ _ (eqvGen_cornerGlued_torusRep a)
      (Relation.EqvGen.trans _ _ _ ?_
        (Relation.EqvGen.symm _ _ (eqvGen_cornerGlued_torusRep b)))
    by_cases ha : (torusRep m d a : ℕ) < d
    · have hb : (torusRep m d b : ℕ) < d := by
        by_contra h
        unfold sheetClass at hab'
        rw [if_pos ha, if_neg h] at hab'
        omega
      exact Relation.EqvGen.trans _ _ _ (eqvGen_cornerGlued_torusSide_of_lt hd hdm hm _ ha)
        (Relation.EqvGen.symm _ _ (eqvGen_cornerGlued_torusSide_of_lt hd hdm hm _ hb))
    · have hb : torusRep m d a = torusRep m d b := by
        have h : ¬ (torusRep m d b : ℕ) < d := by
          intro h
          unfold sheetClass at hab'
          rw [if_neg ha, if_pos h] at hab'
          omega
        unfold sheetClass at hab'
        rw [if_neg ha, if_neg h] at hab'
        exact Fin.ext (by omega)
      rw [hb]
      exact Relation.EqvGen.refl _

end ModelPattern

end Surface
