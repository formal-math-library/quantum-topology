import Canon.TemperleyLieb.Diagram
import Mathlib.Tactic.Ring

/-!
# Identity, reflection and juxtaposition of Temperley–Lieb pairings are crossingless

The raw pairing functions `idPartner`, `flipPartner f` and `tensorPartner f g` of
`Canon.TemperleyLieb.Diagram` satisfy `IsDiagram` (for `f`, `g` that do). Also the behaviour of a
colouring that is constant on the arcs of these pairings, which gives the unit, reflection and
interchange laws of stacking through the colouring semantics.
-/

namespace TemperleyLiebB

/-- Boundary positions are smaller than the number of boundary points. -/
theorem boundaryPos_lt {m n : ℕ} (x : Fin m ⊕ Fin n) : boundaryPos x < m + n := by
  rcases x with i | j
  · simp only [boundaryPos]; exact Nat.lt_add_right _ i.2
  · simp only [boundaryPos]; omega

/-- The position of the `i`-th bottom point is `i`. -/
theorem boundaryPos_inl {m n : ℕ} (i : Fin m) : boundaryPos (Sum.inl i : Fin m ⊕ Fin n) = i := rfl

/-- The position of the `j`-th top point is `m + (n - 1 - j)`. -/
theorem boundaryPos_inr {m n : ℕ} (j : Fin n) :
    boundaryPos (Sum.inr j : Fin m ⊕ Fin n) = m + (n - 1 - j) := rfl

/-- Distinct boundary points have distinct positions. -/
theorem boundaryPos_injective {m n : ℕ} : Function.Injective (boundaryPos : Fin m ⊕ Fin n → ℕ) := by
  rintro (i | j) (i' | j') h <;> simp only [boundaryPos] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

/-- The identity pairing is crossingless. -/
theorem isDiagram_idPartner (n : ℕ) : IsDiagram (idPartner n) := by
  refine ⟨fun x => by cases x <;> rfl, fun x => by cases x <;> simp [idPartner], ?_⟩
  rintro (i | i) (j | j) <;> simp only [idPartner, Sum.swap_inl, Sum.swap_inr,
      boundaryPos] <;> omega

/-- Exchanging bottom and top reverses the order of the boundary positions. -/
theorem boundaryPos_swap {m n : ℕ} (x : Fin m ⊕ Fin n) :
    boundaryPos x.swap + boundaryPos x + 1 = m + n := by
  rcases x with i | j <;> simp only [Sum.swap_inl, Sum.swap_inr, boundaryPos] <;> omega

/-- The reflection of a crossingless pairing is crossingless. -/
theorem IsDiagram.flipPartner {m n : ℕ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f) :
    IsDiagram (flipPartner f) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hxy hyx hxx => ?_⟩
  · simp [TemperleyLiebB.flipPartner, h1]
  · apply h2 x.swap
    have := congrArg Sum.swap hx
    simpa [TemperleyLiebB.flipPartner] using this
  · simp only [TemperleyLiebB.flipPartner] at hyx hxx
    have e1 := boundaryPos_swap x
    have e2 := boundaryPos_swap y
    have e3 := boundaryPos_swap (f x.swap)
    have e4 := boundaryPos_swap (f y.swap)
    apply h3 (f y.swap) (f x.swap)
    · omega
    · rw [h1]; omega
    · rw [h1, h1]; omega


/-- Bottom points of the left strip keep their index. -/
theorem tensorEquiv_inl_inl {m n m' n' : ℕ} (i : Fin m) :
    tensorEquiv m n m' n' (Sum.inl (Sum.inl i)) = Sum.inl (Fin.castAdd m' i) := rfl

/-- Top points of the left strip keep their index. -/
theorem tensorEquiv_inl_inr {m n m' n' : ℕ} (j : Fin n) :
    tensorEquiv m n m' n' (Sum.inl (Sum.inr j)) = Sum.inr (Fin.castAdd n' j) := rfl

/-- Bottom points of the right strip are shifted by the number of bottom points on the left. -/
theorem tensorEquiv_inr_inl {m n m' n' : ℕ} (i : Fin m') :
    tensorEquiv m n m' n' (Sum.inr (Sum.inl i)) = Sum.inl (Fin.natAdd m i) := rfl

/-- Top points of the right strip are shifted by the number of top points on the left. -/
theorem tensorEquiv_inr_inr {m n m' n' : ℕ} (j : Fin n') :
    tensorEquiv m n m' n' (Sum.inr (Sum.inr j)) = Sum.inr (Fin.natAdd n j) := rfl

/-- Positions of the points of the left strip after juxtaposition: bottom points keep their
position, top points move past the whole right strip. -/
theorem boundaryPos_tensorEquiv_inl {m n m' n' : ℕ} (u : Fin m ⊕ Fin n) :
    boundaryPos (tensorEquiv m n m' n' (Sum.inl u)) =
      if boundaryPos u < m then boundaryPos u else boundaryPos u + (m' + n') := by
  rcases u with i | j
  · simp [tensorEquiv_inl_inl, boundaryPos]
  · rw [tensorEquiv_inl_inr, if_neg (by rw [boundaryPos_inr]; exact (Nat.le_add_right _ _).not_gt),
      boundaryPos_inr,
      boundaryPos_inr, Fin.val_castAdd]
    omega

/-- Positions of the points of the right strip after juxtaposition: shifted by the number of
bottom points of the left strip. -/
theorem boundaryPos_tensorEquiv_inr {m n m' n' : ℕ} (v : Fin m' ⊕ Fin n') :
    boundaryPos (tensorEquiv m n m' n' (Sum.inr v)) = m + boundaryPos v := by
  rcases v with i | j
  · simp [tensorEquiv_inr_inl, boundaryPos]
  · simp only [tensorEquiv_inr_inr, boundaryPos, Fin.val_natAdd]
    omega

/-- The juxtaposed pairing acts on each strip by its own pairing. -/
theorem tensorPartner_apply {m n m' n' : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (w : (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n')) :
    tensorPartner f g (tensorEquiv m n m' n' w) = tensorEquiv m n m' n' (Sum.map f g w) := by
  simp [tensorPartner]

/-- Two crossingless pairings placed side by side form a crossingless pairing. -/
theorem IsDiagram.tensorPartner {m n m' n' : ℕ} {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    {g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n'} (hf : IsDiagram f) (hg : IsDiagram g) :
    IsDiagram (tensorPartner f g) := by
  obtain ⟨f1, f2, f3⟩ := hf
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective x
    rw [tensorPartner_apply, tensorPartner_apply]
    rcases w with u | v <;> simp [f1, g1]
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective x
    rw [tensorPartner_apply] at hx
    have := (tensorEquiv m n m' n').injective hx
    rcases w with u | v
    · exact f2 u (Sum.inl_injective this)
    · exact g2 v (Sum.inr_injective this)
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective x
    obtain ⟨w', rfl⟩ := (tensorEquiv m n m' n').surjective y
    rw [tensorPartner_apply, tensorPartner_apply]
    rcases w with u | v <;> rcases w' with u' | v' <;>
      simp only [Sum.map_inl, Sum.map_inr, boundaryPos_tensorEquiv_inl,
          boundaryPos_tensorEquiv_inr] <;>
      intro h1 h2 h3
    · apply f3 u u' <;> split_ifs at h1 h2 h3 <;> omega
    · have := boundaryPos_lt v'
      have := boundaryPos_lt (g v')
      split_ifs at h1 h2 h3 <;> omega
    · have := boundaryPos_lt v
      have := boundaryPos_lt (g v)
      split_ifs at h1 h2 h3 <;> omega
    · exact g3 v v' (by omega) (by omega) (by omega)

/-! ### Colourings constant on the arcs -/

/-- A colouring is constant on the arcs of the identity pairing exactly when the `i`-th bottom
point and the `i`-th top point have the same colour for all `i`. -/
theorem forall_idPartner_iff {n : ℕ} {C : Type*} (c : Fin n ⊕ Fin n → C) :
    (∀ w, c (idPartner n w) = c w) ↔ ∀ i, c (Sum.inl i) = c (Sum.inr i) := by
  constructor
  · intro h i
    exact (h (Sum.inr i)).symm ▸ rfl
  · rintro h (i | i)
    · exact (h i).symm
    · exact h i

/-- A colouring is constant on the arcs of a reflected pairing exactly when the reflected
colouring is constant on the arcs of the pairing. -/
theorem forall_flipPartner_iff {m n : ℕ} {C : Type*} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (c : Fin n ⊕ Fin m → C) :
    (∀ w, c (flipPartner f w) = c w) ↔ ∀ w, c (Sum.swap (f w)) = c (Sum.swap w) := by
  constructor
  · intro h w
    simpa [TemperleyLiebB.flipPartner] using h (Sum.swap w)
  · intro h w
    simpa [TemperleyLiebB.flipPartner] using h (Sum.swap w)

/-- A colouring is constant on the arcs of two pairings placed side by side exactly when its
restrictions to the two strips are constant on the arcs of each pairing. -/
theorem forall_tensorPartner_iff {m n m' n' : ℕ} {C : Type*} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (c : Fin (m + m') ⊕ Fin (n + n') → C) :
    (∀ w, c (tensorPartner f g w) = c w) ↔
      (∀ u, c (tensorEquiv m n m' n' (Sum.inl (f u))) = c (tensorEquiv m n m' n' (Sum.inl u))) ∧
      (∀ v, c (tensorEquiv m n m' n' (Sum.inr (g v))) = c (tensorEquiv m n m' n' (Sum.inr v))) := by
  constructor
  · intro h
    exact ⟨fun u => by simpa [tensorPartner_apply] using h (tensorEquiv m n m' n' (Sum.inl u)),
      fun v => by simpa [tensorPartner_apply] using h (tensorEquiv m n m' n' (Sum.inr v))⟩
  · rintro ⟨h1, h2⟩ w
    obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective w
    rw [tensorPartner_apply]
    rcases w with u | v
    · exact h1 u
    · exact h2 v

/-- The colouring `Sum.elim X Y` of the boundary of two strips placed side by side restricts on
the left strip to the colouring by the first `m` bottom and first `n` top colours. -/
theorem elim_tensorEquiv_inl {m n m' n' : ℕ} {C : Type*} (X : Fin (m + m') → C)
    (Y : Fin (n + n') → C) (u : Fin m ⊕ Fin n) :
    Sum.elim X Y (tensorEquiv m n m' n' (Sum.inl u)) =
      Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)) u := by
  rcases u with i | j
  · rw [tensorEquiv_inl_inl]; rfl
  · rw [tensorEquiv_inl_inr]; rfl

/-- The colouring `Sum.elim X Y` of the boundary of two strips placed side by side restricts on
the right strip to the colouring by the last `m'` bottom and last `n'` top colours. -/
theorem elim_tensorEquiv_inr {m n m' n' : ℕ} {C : Type*} (X : Fin (m + m') → C)
    (Y : Fin (n + n') → C) (v : Fin m' ⊕ Fin n') :
    Sum.elim X Y (tensorEquiv m n m' n' (Sum.inr v)) =
      Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)) v := by
  rcases v with i | j
  · rw [tensorEquiv_inr_inl]; rfl
  · rw [tensorEquiv_inr_inr]; rfl

/-- The colouring form of juxtaposition: `Sum.elim X Y` is constant on the arcs of
`tensorPartner f g` exactly when its two halves are constant on the arcs of `f` and of `g`. -/
theorem forall_tensorPartner_elim_iff {m n m' n' : ℕ} {C : Type*}
    (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n')
    (X : Fin (m + m') → C) (Y : Fin (n + n') → C) :
    (∀ w, Sum.elim X Y (tensorPartner f g w) = Sum.elim X Y w) ↔
      (∀ u, Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)) (f u) =
        Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)) u) ∧
      (∀ v, Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)) (g v) =
        Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)) v) := by
  rw [forall_tensorPartner_iff]
  simp only [elim_tensorEquiv_inl, elim_tensorEquiv_inr]

end TemperleyLiebB
