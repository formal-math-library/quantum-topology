import Canon.Published5.Connection.Basic

/-!
# Connections between graphs without multiple edges

A cell in graphs without multiple edges is named by its four vertices. So a connection between such
graphs is a function of four vertices.

## Main definitions

* `Links5.IsCellFunction`: the rules for the numbers of the cells.

## Main results

* `Links5.isCellFunction_iff`: functions with these rules are the numbers of the cells of
  connections.
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace Links5

open Published5

section Matrix

variable {Y Z : Type} {A : Y → Type} {B : Z → Type} (hA : ∀ y, Subsingleton (A y))
  (hB : ∀ z, Subsingleton (B z))

include hA hB

/-- The columns of a matrix whose rows and columns are named by elements of two sets. -/
theorem conjTranspose_mul_of [Fintype Y] [∀ y, Fintype (A y)] [DecidableEq Z]
    [∀ z, DecidableEq (B z)] {c : Y → Z → ℂ} (hc : ∀ y z, IsEmpty (A y) → c y z = 0) :
    (Matrix.of fun (p : Sigma A) (q : Sigma B) => c p.1 q.1)ᴴ *
        (Matrix.of fun (p : Sigma A) (q : Sigma B) => c p.1 q.1) = 1 ↔
      ∀ z z', Nonempty (B z) → Nonempty (B z') →
        ∑ y, conj (c y z) * c y z' = if z = z' then 1 else 0 := by
  have key (p q : Sigma B) : ((Matrix.of fun (p : Sigma A) (q : Sigma B) => c p.1 q.1)ᴴ *
      (Matrix.of fun (p : Sigma A) (q : Sigma B) => c p.1 q.1)) p q =
        ∑ y, conj (c y p.1) * c y q.1 := by
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain h | ⟨⟨r⟩⟩ := isEmpty_or_nonempty (A y)
    · rw [hc y _ h, hc y _ h, mul_zero, Fintype.sum_empty]
    · have := hA y
      exact Fintype.sum_subsingleton _ r
  have hpq (p q : Sigma B) : p = q ↔ p.1 = q.1 := Sigma.fst_injective.eq_iff.symm
  constructor
  · rintro h z z' ⟨m⟩ ⟨m'⟩
    refine (key ⟨z, m⟩ ⟨z', m'⟩).symm.trans ?_
    rw [h, Matrix.one_apply]
    simp only [hpq]
  · intro h
    ext p q
    rw [key, h _ _ ⟨p.2⟩ ⟨q.2⟩, Matrix.one_apply]
    simp only [hpq]

/-- The rows of a matrix whose rows and columns are named by elements of two sets. -/
theorem of_mul_conjTranspose [Fintype Z] [∀ z, Fintype (B z)] [DecidableEq Y]
    [∀ y, DecidableEq (A y)] {c : Y → Z → ℂ} (hc : ∀ y z, IsEmpty (B z) → c y z = 0) :
    (Matrix.of fun (p : Sigma A) (q : Sigma B) => c p.1 q.1) *
        (Matrix.of fun (p : Sigma A) (q : Sigma B) => c p.1 q.1)ᴴ = 1 ↔
      ∀ y y', Nonempty (A y) → Nonempty (A y') →
        ∑ z, c y z * conj (c y' z) = if y = y' then 1 else 0 := by
  have h := conjTranspose_mul_of hB hA (c := fun z y => conj (c y z))
    fun z y h => by rw [hc y z h, map_zero]
  have e : (Matrix.of fun (q : Sigma B) (p : Sigma A) => conj (c p.1 q.1)) =
      (Matrix.of fun (p : Sigma A) (q : Sigma B) => c p.1 q.1)ᴴ := rfl
  rw [e, Matrix.conjTranspose_conjTranspose] at h
  simpa only [Complex.conj_conj] using h

end Matrix

variable {K L : PointedGraph} {left : K.Vertex → L.Vertex → Bool}

/-- Numbers of cells that are named by their vertices, with the rules of a connection. -/
structure IsCellFunction (left : K.Vertex → L.Vertex → Bool)
    (c : K.Vertex → K.Vertex → L.Vertex → L.Vertex → ℂ) : Prop where
  eq_zero : ∀ x y z w,
    ¬(Nonempty (K.Edge x y) ∧ left x z ∧ left y w ∧ Nonempty (L.Edge z w)) → c x y z w = 0
  turn : ∀ x y z w, c y x w z =
    √(K.weight x * L.weight w / (K.weight y * L.weight z)) * conj (c x y z w)
  sum_top : ∀ x w z z', left x z → Nonempty (L.Edge z w) → left x z' → Nonempty (L.Edge z' w) →
    ∑ y, conj (c x y z w) * c x y z' w = if z = z' then 1 else 0
  sum_bottom : ∀ x w y y', Nonempty (K.Edge x y) → left y w → Nonempty (K.Edge x y') → left y' w →
    ∑ z, c x y z w * conj (c x y' z w) = if y = y' then 1 else 0

section Cells

variable {E : K.Vertex → L.Vertex → Type} [∀ x z, Fintype (E x z)] [∀ x z, DecidableEq (E x z)]
  (hK : ∀ x y, Subsingleton (K.Edge x y)) (hL : ∀ z w, Subsingleton (L.Edge z w))
  (hE : ∀ x z, Subsingleton (E x z)) (hl : ∀ x z, Nonempty (E x z) ↔ left x z)
  {c : K.Vertex → K.Vertex → L.Vertex → L.Vertex → ℂ}
  (hc : ∀ x y z w,
    ¬(Nonempty (K.Edge x y) ∧ left x z ∧ left y w ∧ Nonempty (L.Edge z w)) → c x y z w = 0)
  (x : K.Vertex) (w : L.Vertex)

include hK hL hE hl hc

/-- The columns of the matrix of numbers that are named by the vertices of the cells. -/
theorem conjTranspose_mul_cellMatrix :
    (cellMatrix (top := K.Edge) (left := E) (right := E) (bottom := L.Edge)
        (fun {x y z w} _ _ _ _ => c x y z w) x w)ᴴ *
      cellMatrix (top := K.Edge) (left := E) (right := E) (bottom := L.Edge)
        (fun {x y z w} _ _ _ _ => c x y z w) x w = 1 ↔
    ∀ z z', left x z → Nonempty (L.Edge z w) → left x z' → Nonempty (L.Edge z' w) →
      ∑ y, conj (c x y z w) * c x y z' w = if z = z' then 1 else 0 := by
  refine (conjTranspose_mul_of (A := fun y => K.Edge x y × E y w) (B := fun z => E x z × L.Edge z w)
    (fun _ => inferInstance) (fun _ => inferInstance) (c := fun y z => c x y z w)
    fun y z h => hc x y z w fun h' => ?_).trans ?_
  · exact h.false ⟨h'.1.some, ((hl y w).2 h'.2.2.1).some⟩
  · simp only [nonempty_prod, hl, and_imp]

/-- The rows of the matrix of numbers that are named by the vertices of the cells. -/
theorem cellMatrix_mul_conjTranspose :
    cellMatrix (top := K.Edge) (left := E) (right := E) (bottom := L.Edge)
        (fun {x y z w} _ _ _ _ => c x y z w) x w *
      (cellMatrix (top := K.Edge) (left := E) (right := E) (bottom := L.Edge)
        (fun {x y z w} _ _ _ _ => c x y z w) x w)ᴴ = 1 ↔
    ∀ y y', Nonempty (K.Edge x y) → left y w → Nonempty (K.Edge x y') → left y' w →
      ∑ z, c x y z w * conj (c x y' z w) = if y = y' then 1 else 0 := by
  refine (of_mul_conjTranspose (A := fun y => K.Edge x y × E y w) (B := fun z => E x z × L.Edge z w)
    (fun _ => inferInstance) (fun _ => inferInstance) (c := fun y z => c x y z w)
    fun y z h => hc x y z w fun h' => ?_).trans ?_
  · exact h.false ⟨((hl x z).2 h'.2.1).some, h'.2.2.2.some⟩
  · simp only [nonempty_prod, hl, and_imp]

end Cells

/-- The connections between graphs without multiple edges, by the numbers of their cells. -/
theorem isCellFunction_iff (hK : ∀ x y, Subsingleton (K.Edge x y))
    (hL : ∀ z w, Subsingleton (L.Edge z w)) (h : ∀ x z, left x z → L.odd z = K.odd x)
    {c : K.Vertex → K.Vertex → L.Vertex → L.Vertex → ℂ} :
    IsCellFunction left c ↔ ∃ α : Connection K L,
      (∀ x z, Fintype.card (α.Edge x z) = if left x z then 1 else 0) ∧ ∀ x y z w,
        c x y z w = ∑ k : K.Edge x y, ∑ m : α.Edge x z, ∑ m' : α.Edge y w, ∑ l : L.Edge z w,
          α.val k m m' l := by
  constructor
  · intro hc
    have hE : ∀ x z, Subsingleton (PLift (left x z = true)) := fun x z => inferInstance
    have hl : ∀ x z, Nonempty (PLift (left x z = true)) ↔ left x z := fun x z =>
      nonempty_plift.trans nonempty_prop
    refine ⟨{ Edge := fun x z => PLift (left x z = true)
              odd_of_edge := fun e => h _ _ e.down
              val := fun {x y z w} _ _ _ _ => c x y z w
              conjTranspose_mul_matrix := fun x w =>
                (conjTranspose_mul_cellMatrix hK hL hE hl hc.eq_zero x w).2 (hc.sum_top x w)
              matrix_mul_conjTranspose := fun x w =>
                (cellMatrix_mul_conjTranspose hK hL hE hl hc.eq_zero x w).2 (hc.sum_bottom x w)
              val_rev := fun {x y z w} _ _ _ _ => hc.turn x y z w }, fun x z => ?_, ?_⟩
    · change Fintype.card (PLift (left x z = true)) = _
      split_ifs with h'
      · exact Fintype.card_eq_one_iff.2 ⟨⟨h'⟩, fun _ => Subsingleton.elim _ _⟩
      · exact Fintype.card_eq_zero_iff.2 ⟨fun e => h' e.down⟩
    · intro x y z w
      change c x y z w = ∑ _ : K.Edge x y, ∑ _ : PLift (left x z = true),
        ∑ _ : PLift (left y w = true), ∑ _ : L.Edge z w, c x y z w
      by_cases h' : Nonempty (K.Edge x y) ∧ left x z ∧ left y w ∧ Nonempty (L.Edge z w)
      · obtain ⟨⟨k⟩, m, m', ⟨l⟩⟩ := h'
        have := hK x y
        have := hL z w
        rw [Fintype.sum_subsingleton _ k, Fintype.sum_subsingleton _ ⟨m⟩,
          Fintype.sum_subsingleton _ ⟨m'⟩, Fintype.sum_subsingleton _ l]
      · simp [hc.eq_zero x y z w h']
  · rintro ⟨α, hα, hc⟩
    have hE : ∀ x z, Subsingleton (α.Edge x z) := fun x z => by
      rw [← Fintype.card_le_one_iff_subsingleton, hα]
      split_ifs <;> simp
    have hl : ∀ x z, Nonempty (α.Edge x z) ↔ left x z := fun x z => by
      rw [← Fintype.card_pos_iff, hα]
      split_ifs <;> simp [*]
    have hv : ∀ {x y z w} (k : K.Edge x y) (m : α.Edge x z) (m' : α.Edge y w) (l : L.Edge z w),
        α.val k m m' l = c x y z w := fun {x y z w} k m m' l => by
      have := hK x y
      have := hL z w
      rw [hc, Fintype.sum_subsingleton _ k, Fintype.sum_subsingleton _ m,
        Fintype.sum_subsingleton _ m', Fintype.sum_subsingleton _ l]
    have h0 : ∀ x y z w,
        ¬(Nonempty (K.Edge x y) ∧ left x z ∧ left y w ∧ Nonempty (L.Edge z w)) → c x y z w = 0 :=
      fun x y z w h' => (hc x y z w).trans <| Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero
        fun m _ => Finset.sum_eq_zero fun m' _ => Finset.sum_eq_zero fun l _ =>
          absurd ⟨⟨k⟩, (hl x z).1 ⟨m⟩, (hl y w).1 ⟨m'⟩, ⟨l⟩⟩ h'
    have hM (x : K.Vertex) (w : L.Vertex) : α.matrix x w = cellMatrix (top := K.Edge)
        (left := α.Edge) (right := α.Edge) (bottom := L.Edge) (fun {x y z w} _ _ _ _ => c x y z w)
          x w := by
      ext p q
      exact hv _ _ _ _
    refine ⟨h0, fun x y z w => ?_, fun x w => ?_, fun x w => ?_⟩
    · by_cases h' : Nonempty (K.Edge x y) ∧ left x z ∧ left y w ∧ Nonempty (L.Edge z w)
      · obtain ⟨⟨k⟩, m, m', ⟨l⟩⟩ := h'
        obtain ⟨m⟩ := (hl x z).2 m
        obtain ⟨m'⟩ := (hl y w).2 m'
        rw [← hv k m m' l, ← hv (K.rev k) m' m (L.rev l), α.val_rev]
      · rw [h0 x y z w h', map_zero, mul_zero]
        exact h0 y x w z fun h'' => h' ⟨h''.1.map K.rev, h''.2.2.1, h''.2.1, h''.2.2.2.map L.rev⟩
    · exact (conjTranspose_mul_cellMatrix hK hL hE hl h0 x w).1
        (hM x w ▸ α.conjTranspose_mul_matrix x w)
    · exact (cellMatrix_mul_conjTranspose hK hL hE hl h0 x w).1
        (hM x w ▸ α.matrix_mul_conjTranspose x w)

end Links5
