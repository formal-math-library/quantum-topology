/-
Side labellings of the cyclic covers of the thrice-punctured sphere: punctured spheres.
-/
import Canon.Lemmas.Surface.IdealRealization.ModelPatternTorus

/-!
# Patterns of genus zero

The thrice-punctured sphere is the double of an ideal triangle: two triangles glued along their
three sides.  Its cyclic covering with sheets `x : Fin m`, the map `z ↦ z ^ m` of the sphere
branched over two of the punctures, is again a sphere, with `m + 2` punctures: the two branch
points and the `m` points over the third puncture.  This file gives its side labelling and
counts its cusps.

## Main definitions and results

* `Surface.ModelPattern.sphereSide m`: the side labelling, with faces `Fin m × Bool` (the two
  triangles over each sheet) and edges `Fin m × Fin 3`.
* `Surface.ModelPattern.sideLeTwo_sphereSide`, `exists_ne_sphereSide_eq`,
  `exists_sphereSide_eq`: every edge is a side exactly twice.
* `Surface.ModelPattern.connectedSpace_sphereSide`: the glued space is connected.
* `Surface.ModelPattern.card_quot_cornerGlued_sphereSide`: it has `m + 2` cusps.
-/

namespace Surface

namespace ModelPattern

variable {m : ℕ}

/-- The shift of the sheets is injective. -/
theorem sheetUp_injective : Function.Injective (sheetUp m) :=
  Function.LeftInverse.injective sheetDown_sheetUp

/-- The side labelling of the cyclic covering of the thrice-punctured sphere with sheets
`x : Fin m`: the face `(x, false)` has the sides `(x, 0)`, `(x, 1)`, `(x, 2)`; the face
`(x, true)` is its mirror image, glued to it along the sides `(x, 0)` and `(x, 1)`, and to the
face `(x + 1, false)` of the next sheet along the side `(x + 1, 2)`. -/
def sphereSide (m : ℕ) (f : Fin m × Bool) (k : Fin 3) : Fin m × Fin 3 :=
  if f.2 then ![(f.1, 0), (sheetUp m f.1, 2), (f.1, 1)] k else (f.1, k)

/-- The sides of a triangle of the first kind. -/
@[simp]
theorem sphereSide_false (x : Fin m) (k : Fin 3) : sphereSide m (x, false) k = (x, k) := rfl

/-- The side `0` of a triangle of the second kind. -/
@[simp]
theorem sphereSide_true_zero (x : Fin m) : sphereSide m (x, true) 0 = (x, 0) := rfl

/-- The side `1` of a triangle of the second kind. -/
@[simp]
theorem sphereSide_true_one (x : Fin m) : sphereSide m (x, true) 1 = (sheetUp m x, 2) := rfl

/-- The side `2` of a triangle of the second kind. -/
@[simp]
theorem sphereSide_true_two (x : Fin m) : sphereSide m (x, true) 2 = (x, 1) := rfl

/-- Two sides of triangles of the same kind with the same label are equal. -/
theorem sphereSide_injOn (p q : (Fin m × Bool) × Fin 3) (hkind : p.1.2 = q.1.2)
    (h : sphereSide m p.1 p.2 = sphereSide m q.1 q.2) : p = q := by
  obtain ⟨⟨x, s⟩, k⟩ := p
  obtain ⟨⟨y, t⟩, l⟩ := q
  obtain rfl : s = t := hkind
  cases s
  · simp only [sphereSide_false, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sphereSide_true_zero,
        sphereSide_true_one, sphereSide_true_two, Prod.mk.injEq, Fin.reduceEq, and_false,
        and_true] at h
    · rw [h]
    · rw [sheetUp_injective h]
    · rw [h]

/-- No edge is a side three times. -/
theorem sideLeTwo_sphereSide : SideLeTwo (sphereSide m) :=
  sideLeTwo_of_injOn (fun f => f.2) sphereSide_injOn

/-- Every edge is a side of a triangle of the first kind. -/
theorem exists_sphereSide_eq (e : Fin m × Fin 3) : ∃ f k, sphereSide m f k = e :=
  ⟨(e.1, false), e.2, rfl⟩

/-- Every side is glued to another side: there is no boundary edge. -/
theorem exists_ne_sphereSide_eq (p : (Fin m × Bool) × Fin 3) :
    ∃ q : (Fin m × Bool) × Fin 3, q ≠ p ∧ sphereSide m q.1 q.2 = sphereSide m p.1 p.2 := by
  obtain ⟨⟨x, s⟩, k⟩ := p
  cases s
  · fin_cases k
    · exact ⟨((x, true), 0), by simp, rfl⟩
    · exact ⟨((x, true), 2), by simp, rfl⟩
    · exact ⟨((sheetDown m x, true), 1), by simp, by simp⟩
  · fin_cases k
    · exact ⟨((x, false), 0), by simp, rfl⟩
    · exact ⟨((sheetUp m x, false), 2), by simp, rfl⟩
    · exact ⟨((x, false), 1), by simp, rfl⟩

/-! ### Connectedness -/

/-- Every triangle of the first kind is joined to the one of the sheet `0` by a chain of
triangles with common edges. -/
theorem reflTransGen_faceLinked_sphereSide_false (hm : 0 < m) (x : Fin m) :
    Relation.ReflTransGen (FaceLinked (sphereSide m)) (x, false) (⟨0, hm⟩, false) := by
  obtain ⟨n, hn⟩ : ∃ n, (x : ℕ) = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    obtain rfl : x = ⟨0, hm⟩ := Fin.ext hn
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    have h1 : FaceLinked (sphereSide m) (x, false) (sheetDown m x, true) := ⟨2, 1, by simp⟩
    have h2 : FaceLinked (sphereSide m) (sheetDown m x, true) (sheetDown m x, false) :=
      ⟨0, 0, rfl⟩
    have h3 : ((sheetDown m x : Fin m) : ℕ) = n := by
      rw [val_sheetDown, shiftDown, if_neg (by omega)]
      omega
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (ih _ h3))

/-- The glued space of the cyclic covering of the thrice-punctured sphere is connected. -/
theorem connectedSpace_sphereSide (hm : 0 < m) :
    ConnectedSpace (IdealRealization (sphereSide m)) := by
  refine IdealRealization.connectedSpace_of_faceLinked (⟨0, hm⟩, false) fun f => ?_
  obtain ⟨x, s⟩ := f
  cases s
  · exact reflTransGen_faceLinked_sphereSide_false hm x
  · have h0 : FaceLinked (sphereSide m) (x, true) (x, false) := ⟨0, 0, rfl⟩
    exact Relation.ReflTransGen.head h0 (reflTransGen_faceLinked_sphereSide_false hm x)

/-! ### The cusps -/

/-- The cusp at a corner: `Sum.inr false` and `Sum.inr true` are the two cusps over which the
covering is branched, and `Sum.inl x` is the cusp of the sheet `x` over the third puncture. -/
def sphereCusp (m : ℕ) (p : (Fin m × Bool) × Fin 3) : Fin m ⊕ Bool :=
  if p.1.2 then ![Sum.inl p.1.1, Sum.inr false, Sum.inr true] p.2
  else ![Sum.inr false, Sum.inl p.1.1, Sum.inr true] p.2

/-- Glued corners lie at the same cusp. -/
theorem sphereCusp_eq {a b : (Fin m × Bool) × Fin 3} (h : CornerGlued (sphereSide m) a b) :
    sphereCusp m a = sphereCusp m b := by
  obtain ⟨⟨x, s⟩, k⟩ := a
  obtain ⟨⟨y, t⟩, l⟩ := b
  obtain ⟨hne, hs⟩ := h
  cases s <;> cases t <;> fin_cases k <;> fin_cases l <;>
    simp [sphereCusp] at hs hne ⊢
  all_goals first
    | exact absurd hs hne
    | exact absurd (sheetUp_injective hs) hne
    | exact hs

/-- A chosen corner at each cusp. -/
def sphereCorner (hm : 0 < m) : Fin m ⊕ Bool → (Fin m × Bool) × Fin 3
  | Sum.inl x => ((x, false), 1)
  | Sum.inr false => ((⟨0, hm⟩, false), 0)
  | Sum.inr true => ((⟨0, hm⟩, false), 2)

/-- The corners `0` of the triangles of the first kind are all in one class. -/
theorem eqvGen_cornerGlued_sphereSide_zero (hm : 0 < m) (x : Fin m) :
    Relation.EqvGen (CornerGlued (sphereSide m)) ((x, false), 0) ((⟨0, hm⟩, false), 0) := by
  obtain ⟨n, hn⟩ : ∃ n, (x : ℕ) = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    obtain rfl : x = ⟨0, hm⟩ := Fin.ext hn
    exact Relation.EqvGen.refl _
  | succ n ih =>
    have h1 : CornerGlued (sphereSide m) ((sheetDown m x, false), 0)
        ((sheetDown m x, true), 1) := ⟨by simp, rfl⟩
    have h2 : CornerGlued (sphereSide m) ((sheetDown m x, true), 1) ((x, false), 0) :=
      ⟨by simp, by simp⟩
    have h3 : ((sheetDown m x : Fin m) : ℕ) = n := by
      rw [val_sheetDown, shiftDown, if_neg (by omega)]
      omega
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1) (Relation.EqvGen.rel _ _ h2)))
      (ih _ h3)

/-- The corners `2` of the triangles of the first kind are all in one class. -/
theorem eqvGen_cornerGlued_sphereSide_two (hm : 0 < m) (x : Fin m) :
    Relation.EqvGen (CornerGlued (sphereSide m)) ((x, false), 2) ((⟨0, hm⟩, false), 2) := by
  obtain ⟨n, hn⟩ : ∃ n, (x : ℕ) = n := ⟨_, rfl⟩
  induction n generalizing x with
  | zero =>
    obtain rfl : x = ⟨0, hm⟩ := Fin.ext hn
    exact Relation.EqvGen.refl _
  | succ n ih =>
    have h1 : CornerGlued (sphereSide m) ((x, false), 2) ((sheetDown m x, true), 2) :=
      ⟨by simp, by simp⟩
    have h2 : CornerGlued (sphereSide m) ((sheetDown m x, true), 2)
        ((sheetDown m x, false), 2) := ⟨by simp, rfl⟩
    have h3 : ((sheetDown m x : Fin m) : ℕ) = n := by
      rw [val_sheetDown, shiftDown, if_neg (by omega)]
      omega
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h1)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h2) (ih _ h3))

/-- Every corner is in the class of the chosen corner at its cusp. -/
theorem eqvGen_cornerGlued_sphereCorner (hm : 0 < m) (p : (Fin m × Bool) × Fin 3) :
    Relation.EqvGen (CornerGlued (sphereSide m)) p (sphereCorner hm (sphereCusp m p)) := by
  obtain ⟨⟨x, s⟩, k⟩ := p
  cases s
  · fin_cases k
    · exact eqvGen_cornerGlued_sphereSide_zero hm x
    · exact Relation.EqvGen.refl _
    · exact eqvGen_cornerGlued_sphereSide_two hm x
  · fin_cases k
    · have h2 : CornerGlued (sphereSide m) ((x, true), 0) ((x, false), 1) := ⟨by simp, rfl⟩
      exact Relation.EqvGen.rel _ _ h2
    · have h2 : CornerGlued (sphereSide m) ((x, true), 1) ((sheetUp m x, false), 0) :=
        ⟨by simp, rfl⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h2)
        (eqvGen_cornerGlued_sphereSide_zero hm _)
    · have h2 : CornerGlued (sphereSide m) ((x, true), 2) ((x, false), 2) := ⟨by simp, rfl⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h2)
        (eqvGen_cornerGlued_sphereSide_two hm _)

/-- **The cusps of the cyclic covering of the thrice-punctured sphere.**  The corners of the
triangles of `sphereSide m` form `m + 2` classes. -/
theorem card_quot_cornerGlued_sphereSide (hm : 0 < m) :
    Nat.card (Quot (CornerGlued (sphereSide m))) = m + 2 := by
  rw [card_quot_eq_of_forall (r := CornerGlued (sphereSide m)) (sphereCusp m)
    (fun a b h => sphereCusp_eq h) ?_ ?_]
  · simp [Nat.card_eq_fintype_card]
  · rintro (x | s)
    · exact ⟨((x, false), 1), rfl⟩
    · cases s
      · exact ⟨((⟨0, hm⟩, false), 0), rfl⟩
      · exact ⟨((⟨0, hm⟩, false), 2), rfl⟩
  · intro a b hab
    have hb := eqvGen_cornerGlued_sphereCorner hm b
    rw [← hab] at hb
    exact Relation.EqvGen.trans _ _ _ (eqvGen_cornerGlued_sphereCorner hm a)
      (Relation.EqvGen.symm _ _ hb)

end ModelPattern

end Surface
