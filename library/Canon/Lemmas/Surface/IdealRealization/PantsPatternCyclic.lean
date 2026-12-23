/-
The pants pattern of a closed surface of every genus `g ≥ 2`.
-/
import Canon.Lemmas.Surface.IdealRealization.ModelPatternTorus
import Canon.Lemmas.Surface.IdealRealization.PantsPattern
import Canon.Lemmas.Surface.IdealRealization.TruncatedType

/-!
# A pants pattern of every genus

The closed surface of genus `m + 1`, `m ≥ 1`, is the union of `2 m` pairs of pants `(x, c)`,
`x : Fin m`, `c : Bool`, glued along `3 m` curves `(x, j)`, `j : Fin 3`, in a cycle: the pair of
pants `(x, true)` has the boundary curves `(x, 0)`, `(x, 1)`, `(x, 2)`, and the pair of pants
`(x, false)` has the boundary curves `(x, 0)`, `(x, 1)`, `(x - 1, 2)`.  This is the pants
pattern `Surface.PantsPattern.cyclic m`.

## Main definitions and results

* `Surface.PantsPattern.connectedSpace_of_reflTransGen`: the glued space of a pants pattern is
  connected when its pairs of pants are joined to one of them by chains of pairs of pants with
  common curves.
* `Surface.PantsPattern.cyclic m`, `Surface.PantsPattern.connectedSpace_cyclic`.
* `Surface.PantsPattern.isOfType_cyclic`: the glued space of the `10 m` triangles of the
  pattern `cyclic m` is a surface of genus `m + 1` with `3 m` punctures.
-/

open Sum

namespace Surface

namespace PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-! ### Connectedness -/

/-- The triangles of a pair of pants are joined to its front triangle by chains of triangles with
common edges. -/
theorem reflTransGen_faceLinked_front (p : P) (t : Bool ⊕ Fin 3) :
    Relation.ReflTransGen (FaceLinked Q.side) (p, t) (p, inl false) := by
  have key : ∀ c : Bool, ∀ t : Bool ⊕ Fin 3,
      (∃ k l, localSide c t k = localSide c (inl false) l) ∨
      ∃ j k l k' l', localSide c t k = localSide c (inr j) l ∧
        localSide c (inr j) k' = localSide c (inl false) l' := by
    decide
  have hlink : ∀ (u u' : Bool ⊕ Fin 3) (k l : Fin 3),
      localSide (Q.colour p) u k = localSide (Q.colour p) u' l →
      FaceLinked Q.side (p, u) (p, u') := fun u u' k l h => ⟨k, l, by rw [side_eq, side_eq, h]⟩
  rcases key (Q.colour p) t with ⟨k, l, h⟩ | ⟨j, k, l, k', l', h, h'⟩
  · exact Relation.ReflTransGen.single (hlink _ _ k l h)
  · exact Relation.ReflTransGen.head (hlink _ _ k l h)
      (Relation.ReflTransGen.single (hlink _ _ k' l' h'))

/-- The relation of having sides with the same label is symmetric. -/
theorem reflTransGen_faceLinked_symm {F E : Type*} {side : F → Fin 3 → E} {f g : F}
    (h : Relation.ReflTransGen (FaceLinked side) f g) :
    Relation.ReflTransGen (FaceLinked side) g f := by
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (Relation.reflTransGen_swap.2 h)
  obtain ⟨k, l, hkl⟩ := hab
  exact ⟨l, k, hkl.symm⟩

/-- Two pairs of pants with a common curve: their triangles are joined by chains of triangles
with common edges. -/
theorem reflTransGen_faceLinked_of_curve_eq {p q : P} {j j' : Fin 3}
    (h : Q.curve p j = Q.curve q j') (t t' : Bool ⊕ Fin 3) :
    Relation.ReflTransGen (FaceLinked Q.side) (p, t) (q, t') := by
  obtain ⟨u, k, hu⟩ := exists_localSide_eq (Q.colour p) (inl j)
  obtain ⟨u', k', hu'⟩ := exists_localSide_eq (Q.colour q) (inl j')
  have h1 : FaceLinked Q.side (p, u) (q, u') :=
    ⟨k, k', by rw [side_eq_inl (f := (p, u)) hu, side_eq_inl (f := (q, u')) hu', h]⟩
  exact (Q.reflTransGen_faceLinked_front p t).trans
    ((reflTransGen_faceLinked_symm (Q.reflTransGen_faceLinked_front p u)).trans
      ((Relation.ReflTransGen.single h1).trans
        ((Q.reflTransGen_faceLinked_front q u').trans
          (reflTransGen_faceLinked_symm (Q.reflTransGen_faceLinked_front q t')))))

/-- The glued space of a pants pattern is connected when every pair of pants is joined to one of
them by a chain of pairs of pants in which consecutive ones have a common curve. -/
theorem connectedSpace_of_reflTransGen (p₀ : P)
    (h : ∀ p,
      Relation.ReflTransGen (fun p q : P => ∃ j j', Q.curve p j = Q.curve q j') p p₀) :
    ConnectedSpace (IdealRealization Q.side) := by
  refine IdealRealization.connectedSpace_of_faceLinked (p₀, inl false) fun f => ?_
  obtain ⟨p, t⟩ := f
  have key : ∀ p, Relation.ReflTransGen (fun p q : P => ∃ j j', Q.curve p j = Q.curve q j')
      p p₀ → ∀ t, Relation.ReflTransGen (FaceLinked Q.side) (p, t) (p₀, inl false) := by
    intro p hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun t => Q.reflTransGen_faceLinked_front p₀ t
    | head hab _ ih =>
      obtain ⟨j, j', hj⟩ := hab
      exact fun t => (Q.reflTransGen_faceLinked_of_curve_eq hj t (inl false)).trans (ih _)
  exact key p (h p) t

/-! ### The cyclic pattern -/

open ModelPattern

/-- The pants pattern of the closed surface of genus `m + 1`: the pairs of pants `(x, c)`,
`x : Fin m`, of the colour `c`, and the curves `(x, j)`, `j : Fin 3`; the curve at the port `j`
of the pair of pants `(x, c)` is `(x, j)`, except at the port `2` of the pair of pants
`(x, false)`, which lies on the curve `(x - 1, 2)`. -/
def cyclic (m : ℕ) : PantsPattern (Fin m × Bool) (Fin m × Fin 3) where
  curve p j := (if p.2 = false ∧ j = 2 then sheetDown m p.1 else p.1, j)
  colour p := p.2
  existsUnique c b := by
    by_cases h : b = false ∧ c.2 = 2
    · refine ⟨((sheetUp m c.1, b), c.2), ⟨rfl, Prod.ext (by simp [h]) rfl⟩, ?_⟩
      rintro ⟨⟨y, d⟩, j⟩ ⟨hd, hc⟩
      simp only at hd hc
      subst hd
      obtain rfl : j = c.2 := congrArg Prod.snd hc
      have h1 := congrArg Prod.fst hc
      simp only [h, and_self, if_true] at h1
      rw [← h1, sheetUp_sheetDown]
    · refine ⟨((c.1, b), c.2), ⟨rfl, Prod.ext (by simp [h]) rfl⟩, ?_⟩
      rintro ⟨⟨y, d⟩, j⟩ ⟨hd, hc⟩
      simp only at hd hc
      subst hd
      obtain rfl : j = c.2 := congrArg Prod.snd hc
      have h1 := congrArg Prod.fst hc
      simp only [h, if_false] at h1
      rw [← h1]

variable {m : ℕ}

/-- The curves of the pairs of pants `(x, true)`. -/
@[simp]
theorem cyclic_curve_true (x : Fin m) (j : Fin 3) : (cyclic m).curve (x, true) j = (x, j) := by
  simp [cyclic]

/-- The first two curves of the pairs of pants `(x, false)`. -/
theorem cyclic_curve_false (x : Fin m) {j : Fin 3} (hj : j ≠ 2) :
    (cyclic m).curve (x, false) j = (x, j) := by
  simp [cyclic, hj]

/-- The third curve of the pairs of pants `(x, false)`. -/
@[simp]
theorem cyclic_curve_false_two (x : Fin m) :
    (cyclic m).curve (x, false) 2 = (sheetDown m x, 2) := by
  simp [cyclic]

/-- The glued space of the cyclic pattern is connected. -/
theorem connectedSpace_cyclic (hm : 0 < m) : ConnectedSpace (IdealRealization (cyclic m).side) := by
  refine (cyclic m).connectedSpace_of_reflTransGen (⟨0, hm⟩, false) fun p => ?_
  have key : ∀ x : Fin m, Relation.ReflTransGen
      (fun p q : Fin m × Bool => ∃ j j', (cyclic m).curve p j = (cyclic m).curve q j')
      (x, false) (⟨0, hm⟩, false) := by
    intro x
    obtain ⟨n, hn⟩ : ∃ n, (x : ℕ) = n := ⟨_, rfl⟩
    induction n generalizing x with
    | zero =>
      obtain rfl : x = ⟨0, hm⟩ := Fin.ext hn
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      have h3 : ((sheetDown m x : Fin m) : ℕ) = n := by
        rw [val_sheetDown, shiftDown, if_neg (by omega)]
        omega
      refine Relation.ReflTransGen.head (b := (sheetDown m x, true)) ⟨2, 2, by simp⟩
        (Relation.ReflTransGen.head (b := (sheetDown m x, false)) ⟨0, 0, ?_⟩ (ih _ h3))
      rw [cyclic_curve_true, cyclic_curve_false _ (by decide)]
  obtain ⟨x, c⟩ := p
  cases c
  · exact key x
  · refine Relation.ReflTransGen.head (b := (x, false)) ⟨0, 0, ?_⟩ (key x)
    rw [cyclic_curve_true, cyclic_curve_false _ (by decide)]

/-- **The type of the cyclic pants pattern.**  For `m ≥ 1` the glued space of the `10 m`
triangles of the pattern `cyclic m` is a surface of genus `m + 1` with `3 m` punctures, one on
each curve. -/
theorem isOfType_cyclic (hm : 0 < m) :
    IsOfType (IdealRealization (cyclic m).side) (m + 1) 0 (3 * m) := by
  have := connectedSpace_cyclic hm
  obtain ⟨g, htype, hcount⟩ :=
    IdealRealization.exists_isOfType (side := (cyclic m).side) (cyclic m).sideLeTwo_side
      (cyclic m).side_surjective (cyclic m).exists_ne_side_eq
  rw [card_quot_cornerGlued_side] at htype hcount
  have h1 : Nat.card (Fin m × Fin 3) = 3 * m := by
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]
  have h2 : Fintype.card (Fin m × Fin 3 ⊕ (Fin m × Bool) × Fin 3 × Bool) = 15 * m := by
    simp
    ring
  have h3 : Fintype.card ((Fin m × Bool) × (Bool ⊕ Fin 3)) = 10 * m := by
    simp
    ring
  rw [h1] at htype hcount
  rw [h2, h3] at hcount
  obtain rfl : g = m + 1 := by omega
  exact htype

end PantsPattern

end Surface
