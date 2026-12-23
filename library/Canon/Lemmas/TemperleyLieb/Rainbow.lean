import Canon.Lemmas.TemperleyLieb.ColourRelation
import Canon.Lemmas.TemperleyLieb.Monoidal

/-!
# Nested caps and cups, and the rotation of a diagram

The rainbow cap on `n + n` points joins the `i`-th point to the `i`-th point from the right;
the rainbow cup is its reflection. Rotating a diagram by a half turn exchanges bottom and top
and reverses both orders.

* `Diagram.rainbowCap`, `Diagram.rainbowCup`, `Diagram.rot`: the diagrams;
* `isRel_rainbowCap`, `isRel_rainbowCup`, `IsRel.rot`: their compatible colourings;
* `rainbowCup_zigzag`, `rainbowCap_zigzag`: the two zigzag identities;
* `rotLin_slide`, `slide_rotLin`: a morphism slides through the rainbow cap as its rotation;
* `rainbowCap_nested`: the rainbow cap on `(a + b) + (b + a)` points is a rainbow cap inside
  a rainbow cap;
* `exists_rainbow_closure_left`, `exists_rainbow_closure_right`: closing a diagram with a
  rainbow cup and a rainbow cap, on either side, gives the power of the loop value whose
  exponent is determined by the number of colourings that the diagram fixes;
* `rainbow_closure_left_eq_right`: the two closures of a morphism agree.
-/

namespace TemperleyLiebB

open Sum CategoryTheory MonoidalCategory

section partner

variable {m n : ℕ}

/-- The pairing of the rainbow cap: `n + n` bottom points, the `i`-th joined to the `i`-th
from the right. -/
def rainbowCapPartner (n : ℕ) : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0 :=
  Sum.map Fin.rev id

/-- The pairing of the rainbow cup: `n + n` top points, the `i`-th joined to the `i`-th from
the right. -/
def rainbowCupPartner (n : ℕ) : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n) :=
  Sum.map id Fin.rev

/-- The rainbow cap is a crossingless pairing. -/
theorem isDiagram_rainbowCapPartner (n : ℕ) : IsDiagram (rainbowCapPartner n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j)
    · simp [rainbowCapPartner]
    · exact j.elim0
  · rintro (i | j) h
    · simp only [rainbowCapPartner, Sum.map_inl, Sum.inl.injEq] at h
      have := congrArg Fin.val h
      rw [Fin.val_rev] at this
      omega
    · exact j.elim0
  · rintro (i | j) (i' | j') h1 h2 h3
    · simp only [rainbowCapPartner, Sum.map_inl, boundaryPos, Fin.val_rev] at h1 h2 h3
      omega
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0

/-- The rainbow cup is a crossingless pairing. -/
theorem isDiagram_rainbowCupPartner (n : ℕ) : IsDiagram (rainbowCupPartner n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j)
    · exact i.elim0
    · simp [rainbowCupPartner]
  · rintro (i | j) h
    · exact i.elim0
    · simp only [rainbowCupPartner, Sum.map_inr, Sum.inr.injEq] at h
      have := congrArg Fin.val h
      rw [Fin.val_rev] at this
      omega
  · rintro (i | j) (i' | j') h1 h2 h3
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · simp only [rainbowCupPartner, Sum.map_inr, boundaryPos, Fin.val_rev] at h1 h2 h3
      omega

/-- The half turn of the boundary points of a strip: the `i`-th bottom point becomes the
`i`-th top point from the right, and the `j`-th top point becomes the `j`-th bottom point from
the right. -/
def rotEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin n ⊕ Fin m :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm)

/-- The half turn takes the `i`-th bottom point to the `i`-th top point from the right. -/
theorem rotEquiv_inl (i : Fin m) : rotEquiv m n (inl i) = inr i.rev :=
  rfl

/-- The half turn takes the `j`-th top point to the `j`-th bottom point from the right. -/
theorem rotEquiv_inr (j : Fin n) : rotEquiv m n (inr j) = inl j.rev :=
  rfl

/-- The half turn applied twice is the identity. -/
theorem rotEquiv_rotEquiv (x : Fin m ⊕ Fin n) : rotEquiv n m (rotEquiv m n x) = x := by
  rcases x with i | j
  · rw [rotEquiv_inl, rotEquiv_inr, Fin.rev_rev]
  · rw [rotEquiv_inr, rotEquiv_inl, Fin.rev_rev]

/-- The half turn shifts the boundary positions cyclically by the number of top points. -/
theorem boundaryPos_rotEquiv (x : Fin m ⊕ Fin n) :
    (boundaryPos x < m ∧ boundaryPos (rotEquiv m n x) = boundaryPos x + n) ∨
      (m ≤ boundaryPos x ∧ boundaryPos (rotEquiv m n x) + m = boundaryPos x) := by
  rcases x with i | j
  · left
    rw [rotEquiv_inl]
    simp only [boundaryPos, Fin.val_rev]
    omega
  · right
    rw [rotEquiv_inr]
    simp only [boundaryPos, Fin.val_rev]
    omega

/-- The pairing of a diagram rotated by a half turn. -/
def rotPartner (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) : Fin n ⊕ Fin m → Fin n ⊕ Fin m :=
  fun x => rotEquiv m n (f (rotEquiv n m x))

/-- Rotating twice by a half turn gives the pairing back. -/
theorem rotPartner_rotPartner (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    rotPartner (rotPartner f) = f := by
  funext x
  simp only [rotPartner, rotEquiv_rotEquiv]

/-- The half turn of a crossingless pairing is crossingless. -/
theorem IsDiagram.rotPartner {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f) :
    IsDiagram (rotPartner f) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hxy hyx hxx => ?_⟩
  · simp only [TemperleyLiebB.rotPartner, rotEquiv_rotEquiv, h1]
  · apply h2 (rotEquiv n m x)
    have := congrArg (rotEquiv n m) hx
    simpa only [TemperleyLiebB.rotPartner, rotEquiv_rotEquiv] using this
  · simp only [TemperleyLiebB.rotPartner] at hyx hxx
    set x₀ := rotEquiv n m x with hx₀
    set y₀ := rotEquiv n m y with hy₀
    have ex : rotEquiv m n x₀ = x := by rw [hx₀, rotEquiv_rotEquiv]
    have ey : rotEquiv m n y₀ = y := by rw [hy₀, rotEquiv_rotEquiv]
    have p1 := boundaryPos_rotEquiv x₀
    have p2 := boundaryPos_rotEquiv y₀
    have p3 := boundaryPos_rotEquiv (f x₀)
    have p4 := boundaryPos_rotEquiv (f y₀)
    rw [ex] at p1
    rw [ey] at p2
    have q1 := h3 x₀ y₀
    have q2 := h3 y₀ (f x₀)
    have q3 := h3 (f x₀) (f y₀)
    have q4 := h3 (f y₀) x₀
    rw [h1] at q2 q3 q4
    rw [h1] at q3
    have b1 := boundaryPos_lt x₀
    have b2 := boundaryPos_lt y₀
    have b3 := boundaryPos_lt (f x₀)
    have b4 := boundaryPos_lt (f y₀)
    rcases p1 with ⟨l1, e1⟩ | ⟨l1, e1⟩ <;> rcases p2 with ⟨l2, e2⟩ | ⟨l2, e2⟩ <;>
    rcases p3 with ⟨l3, e3⟩ | ⟨l3, e3⟩ <;> rcases p4 with ⟨l4, e4⟩ | ⟨l4, e4⟩ <;>
    first
      | omega
      | exact q1 (by omega) (by omega) (by omega)
      | exact q2 (by omega) (by omega) (by omega)
      | exact q3 (by omega) (by omega) (by omega)
      | exact q4 (by omega) (by omega) (by omega)

/-- A colouring is compatible with the half turn of a pairing exactly when the colouring
turned back is compatible with the pairing. -/
theorem compat_rotPartner_iff {C : Type*} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (U : Fin n → C)
    (V : Fin m → C) :
    Compat (rotPartner f) (Sum.elim U V) ↔
      Compat f (Sum.elim (fun i => V i.rev) (fun j => U j.rev)) := by
  have key : ∀ w : Fin m ⊕ Fin n, Sum.elim U V (rotEquiv m n w) =
      Sum.elim (fun i => V i.rev) (fun j => U j.rev) w := by
    rintro (i | j) <;> rfl
  unfold Compat
  constructor
  · intro h w
    rw [← key, ← key]
    simpa only [rotPartner, rotEquiv_rotEquiv] using h (rotEquiv m n w)
  · intro h w
    have := h (rotEquiv n m w)
    rw [← key, ← key, rotEquiv_rotEquiv] at this
    exact this

end partner

namespace Diagram

variable {m n : ℕ}

/-- The rainbow cap: `n + n` bottom points and no top point, the `i`-th point joined to the
`i`-th point from the right. -/
def rainbowCap (n : ℕ) : Diagram (n + n) 0 :=
  ⟨rainbowCapPartner n, isDiagram_rainbowCapPartner n⟩

/-- The rainbow cup: no bottom point and `n + n` top points, the `i`-th point joined to the
`i`-th point from the right. -/
def rainbowCup (n : ℕ) : Diagram 0 (n + n) :=
  ⟨rainbowCupPartner n, isDiagram_rainbowCupPartner n⟩

/-- The diagram rotated by a half turn. -/
def rot (D : Diagram m n) : Diagram n m :=
  ⟨rotPartner D.1, D.2.rotPartner⟩

/-- Rotating twice by a half turn gives the diagram back. -/
theorem rot_rot (D : Diagram m n) : D.rot.rot = D :=
  Subtype.ext (rotPartner_rotPartner D.1)

end Diagram

section relations

universe u

variable {k : Type u} [CommRing k] {δ : k} {a b c m n : ℕ}

/-- The rainbow cap has the relation of the colourings of its `n + n` bottom points in which
the `i`-th point and the `i`-th point from the right have one colour. -/
theorem isRel_rainbowCap (n : ℕ) :
    IsRel (Finsupp.single (Diagram.rainbowCap n) (1 : k))
      (fun X _ => ∀ i j, i + j + 1 = n + n → X i = X j) := by
  refine ⟨Diagram.rainbowCap n, rfl, fun X Y => ⟨fun h i j hij => ?_, fun h w => ?_⟩⟩
  · have := h (inl ⟨i, by omega⟩)
    simp only [Diagram.rainbowCap, rainbowCapPartner, Sum.map_inl, Sum.elim_inl, colRestr,
      Fin.val_rev] at this
    rw [← this]
    exact congrArg X (by omega)
  · rcases w with i | j
    · simp only [Diagram.rainbowCap, rainbowCapPartner, Sum.map_inl, Sum.elim_inl, colRestr,
        Fin.val_rev]
      exact h _ _ (by omega)
    · exact j.elim0

/-- The rainbow cup has the relation of the colourings of its `n + n` top points in which the
`i`-th point and the `i`-th point from the right have one colour. -/
theorem isRel_rainbowCup (n : ℕ) :
    IsRel (Finsupp.single (Diagram.rainbowCup n) (1 : k))
      (fun _ Y => ∀ i j, i + j + 1 = n + n → Y i = Y j) := by
  refine ⟨Diagram.rainbowCup n, rfl, fun X Y => ⟨fun h i j hij => ?_, fun h w => ?_⟩⟩
  · have := h (inr ⟨i, by omega⟩)
    simp only [Diagram.rainbowCup, rainbowCupPartner, Sum.map_inr, Sum.elim_inr, colRestr,
      Fin.val_rev] at this
    rw [← this]
    exact congrArg Y (by omega)
  · rcases w with i | j
    · exact i.elim0
    · simp only [Diagram.rainbowCup, rainbowCupPartner, Sum.map_inr, Sum.elim_inr, colRestr,
        Fin.val_rev]
      exact h _ _ (by omega)

/-- The rotation by a half turn, extended linearly to combinations of diagrams. -/
noncomputable def rotLin : (Diagram m n →₀ k) →ₗ[k] (Diagram n m →₀ k) :=
  Finsupp.lmapDomain k k Diagram.rot

/-- The rotation of a multiple of a diagram is the multiple of the rotated diagram. -/
theorem rotLin_single (D : Diagram m n) (r : k) :
    rotLin (Finsupp.single D r) = Finsupp.single D.rot r := by
  simp [rotLin]

/-- Rotating twice by a half turn gives the combination of diagrams back. -/
theorem rotLin_rotLin (x : Diagram m n →₀ k) : rotLin (rotLin x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single D r => rw [rotLin_single, rotLin_single, Diagram.rot_rot]

/-- The relation of a rotated diagram: the colourings are read from the right, and bottom and
top are exchanged. -/
theorem IsRel.rot {f : Diagram m n →₀ k} {R : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hf : IsRel f R) :
    IsRel (rotLin f) (fun X Y => R (fun t => Y (m - 1 - t)) (fun t => X (n - 1 - t))) := by
  obtain ⟨D, rfl, hR⟩ := hf
  refine ⟨D.rot, rotLin_single D 1, fun X Y => ?_⟩
  refine Iff.trans ?_ (hR (fun t => Y (m - 1 - t)) (fun t => X (n - 1 - t)))
  refine (compat_rotPartner_iff D.1 (colRestr n X) (colRestr m Y)).trans ?_
  have e1 : (fun i : Fin m => colRestr m Y i.rev) = colRestr m (fun t => Y (m - 1 - t)) := by
    funext i
    simp only [colRestr, Fin.val_rev]
    exact congrArg Y (by omega)
  have e2 : (fun j : Fin n => colRestr n X j.rev) = colRestr n (fun t => X (n - 1 - t)) := by
    funext j
    simp only [colRestr, Fin.val_rev]
    exact congrArg X (by omega)
  rw [e1, e2]

/-- An identification of equal objects has the relation of equal colourings. -/
theorem isRel_eqToHom (h : a = b) (p : TLCat.obj k δ a = TLCat.obj k δ b) :
    IsRel (eqToHom p : Diagram a b →₀ k) (fun X Y => ∀ i < a, X i = Y i) := by
  subst h
  exact isRel_id a

/-- Composing an identification of equal objects with a morphism does not change the
relation. -/
theorem IsRel.eqToHom_comp {f : Diagram b c →₀ k} {R : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (hf : IsRel f R) (h : a = b) (p : TLCat.obj k δ a = TLCat.obj k δ b) :
    IsRel (compose δ (eqToHom p : Diagram a b →₀ k) f) R := by
  subst h
  have e : compose δ (eqToHom p : Diagram a a →₀ k) f = f := compose_id_left δ f
  rw [e]
  exact hf


/-! ### Zigzag identities, sliding and nesting -/

/-- First zigzag identity: a rainbow cup with `n` strands on its right, followed by `n` strands
with a rainbow cap on their right, is the identity up to the identification of `0 + n` with
`n + 0`. -/
theorem rainbowCup_zigzag (n : ℕ) (p : TLCat.obj k δ (n + n + n) = TLCat.obj k δ (n + (n + n)))
    (q : TLCat.obj k δ (0 + n) = TLCat.obj k δ (n + 0)) :
    compose δ (tensorLin (Finsupp.single (Diagram.rainbowCup n) (1 : k))
        (Finsupp.single (Diagram.id n) 1))
      (compose δ (eqToHom p : Diagram (n + n + n) (n + (n + n)) →₀ k)
        (tensorLin (Finsupp.single (Diagram.id n) (1 : k))
          (Finsupp.single (Diagram.rainbowCap n) 1))) =
      (eqToHom q : Diagram (0 + n) (n + 0) →₀ k) := by
  have h1 := (isRel_rainbowCup (k := k) n).tensor (isRel_id (k := k) n)
  have h3 := ((isRel_id (k := k) n).tensor (isRel_rainbowCap (k := k) n)).eqToHom_comp
    (δ := δ) (Nat.add_assoc n n n) p
  let F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun X Z t =>
    if t < n then Z t else if t < n + n then Z (n + n - 1 - t) else X (t - (n + n))
  have F1 : ∀ X Z t, t < n → F X Z t = Z t := fun X Z t h => if_pos h
  have F2 : ∀ X Z t, n ≤ t → t < n + n → F X Z t = Z (n + n - 1 - t) := fun X Z t h h' =>
    (if_neg (by omega)).trans (if_pos h')
  have F3 : ∀ X Z t, n + n ≤ t → F X Z t = X (t - (n + n)) := fun X Z t h =>
    (if_neg (by omega)).trans (if_neg (by omega))
  have hF : ∀ X Y Z : ℕ → Bool,
      ((∀ i j, i + j + 1 = n + n → Y i = Y j) ∧ ∀ i < n, X (0 + i) = Y (n + n + i)) →
      ((∀ i < n, Y i = Z i) ∧ ∀ i j, i + j + 1 = n + n → Y (n + i) = Y (n + j)) →
      ∀ i < n + n + n, Y i = F X Z i := by
    rintro X Y Z ⟨c1, c2⟩ ⟨c3, c4⟩ i hi
    rcases lt_or_ge i n with g1 | g1
    · rw [F1 X Z i g1]
      exact c3 i g1
    · rcases lt_or_ge i (n + n) with g2 | g2
      · rw [F2 X Z i g1 g2, c1 i (n + n - 1 - i) (by omega)]
        exact c3 _ (by omega)
      · rw [F3 X Z i g2]
        exact (congrArg Y (by omega)).trans
          ((c2 (i - (n + n)) (by omega)).symm.trans (congrArg X (by omega)))
  refine (IsRel.comp δ h1 h3 F hF).ext (isRel_eqToHom (Nat.zero_add n) q) fun X Z => ?_
  beta_reduce
  constructor
  · rintro ⟨⟨c1, c2⟩, c3, c4⟩ i hi
    have e := c4 (n - 1 - i) (n + i) (by omega)
    rw [F2 X Z _ (by omega) (by omega), F3 X Z _ (by omega)] at e
    exact (congrArg X (by omega)).trans (e.symm.trans (congrArg Z (by omega)))
  · intro h
    refine ⟨⟨fun i j hij => ?_, fun i hi => ?_⟩, fun i hi => F1 X Z i hi, fun i j hij => ?_⟩
    · rcases lt_or_ge i n with g | g
      · rw [F1 X Z i g, F2 X Z j (by omega) (by omega)]
        exact congrArg Z (by omega)
      · rw [F2 X Z i g (by omega), F1 X Z j (by omega)]
        exact congrArg Z (by omega)
    · exact (congrArg X (by omega)).trans (F3 X Z _ (by omega)).symm
    · rcases lt_or_ge i n with g | g
      · rw [F2 X Z _ (by omega) (by omega), F3 X Z _ (by omega), h _ (by omega)]
        exact congrArg Z (by omega)
      · rw [F3 X Z _ (by omega), F2 X Z _ (by omega) (by omega), h _ (by omega)]
        exact congrArg Z (by omega)

/-- Second zigzag identity: `n` strands with a rainbow cup on their right, followed by a
rainbow cap with `n` strands on its right, is the identity up to the identification of `n + 0`
with `0 + n`. -/
theorem rainbowCap_zigzag (n : ℕ) (p : TLCat.obj k δ (n + (n + n)) = TLCat.obj k δ (n + n + n))
    (q : TLCat.obj k δ (n + 0) = TLCat.obj k δ (0 + n)) :
    compose δ (tensorLin (Finsupp.single (Diagram.id n) (1 : k))
        (Finsupp.single (Diagram.rainbowCup n) 1))
      (compose δ (eqToHom p : Diagram (n + (n + n)) (n + n + n) →₀ k)
        (tensorLin (Finsupp.single (Diagram.rainbowCap n) (1 : k))
          (Finsupp.single (Diagram.id n) 1))) =
      (eqToHom q : Diagram (n + 0) (0 + n) →₀ k) := by
  have h1 := (isRel_id (k := k) n).tensor (isRel_rainbowCup (k := k) n)
  have h3 := ((isRel_rainbowCap (k := k) n).tensor (isRel_id (k := k) n)).eqToHom_comp
    (δ := δ) (Nat.add_assoc n n n).symm p
  let F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun X Z t =>
    if t < n then X t else if t < n + n then X (n + n - 1 - t) else Z (t - (n + n))
  have F1 : ∀ X Z t, t < n → F X Z t = X t := fun X Z t h => if_pos h
  have F2 : ∀ X Z t, n ≤ t → t < n + n → F X Z t = X (n + n - 1 - t) := fun X Z t h h' =>
    (if_neg (by omega)).trans (if_pos h')
  have F3 : ∀ X Z t, n + n ≤ t → F X Z t = Z (t - (n + n)) := fun X Z t h =>
    (if_neg (by omega)).trans (if_neg (by omega))
  have hF : ∀ X Y Z : ℕ → Bool,
      ((∀ i < n, X i = Y i) ∧ ∀ i j, i + j + 1 = n + n → Y (n + i) = Y (n + j)) →
      ((∀ i j, i + j + 1 = n + n → Y i = Y j) ∧ ∀ i < n, Y (n + n + i) = Z (0 + i)) →
      ∀ i < n + (n + n), Y i = F X Z i := by
    rintro X Y Z ⟨c1, c2⟩ ⟨c3, c4⟩ i hi
    rcases lt_or_ge i n with g1 | g1
    · rw [F1 X Z i g1]
      exact (c1 i g1).symm
    · rcases lt_or_ge i (n + n) with g2 | g2
      · rw [F2 X Z i g1 g2, c3 i (n + n - 1 - i) (by omega)]
        exact (c1 _ (by omega)).symm
      · rw [F3 X Z i g2]
        exact (congrArg Y (by omega)).trans
          ((c4 (i - (n + n)) (by omega)).trans (congrArg Z (by omega)))
  refine (IsRel.comp δ h1 h3 F hF).ext (isRel_eqToHom (by omega : n + 0 = 0 + n) q) fun X Z => ?_
  beta_reduce
  constructor
  · rintro ⟨⟨c1, c2⟩, c3, c4⟩ i hi
    have e := c2 (n - 1 - i) (n + i) (by omega)
    rw [F2 X Z _ (by omega) (by omega), F3 X Z _ (by omega)] at e
    exact (congrArg X (by omega)).trans (e.trans (congrArg Z (by omega)))
  · intro h
    refine ⟨⟨fun i hi => (F1 X Z i hi).symm, fun i j hij => ?_⟩, fun i j hij => ?_,
      fun i hi => ?_⟩
    · rcases lt_or_ge i n with g | g
      · rw [F2 X Z _ (by omega) (by omega), F3 X Z _ (by omega), ← h _ (by omega)]
        exact congrArg X (by omega)
      · rw [F3 X Z _ (by omega), F2 X Z _ (by omega) (by omega), ← h _ (by omega)]
        exact congrArg X (by omega)
    · rcases lt_or_ge i n with g | g
      · rw [F1 X Z i g, F2 X Z j (by omega) (by omega)]
        exact congrArg X (by omega)
      · rw [F2 X Z i g (by omega), F1 X Z j (by omega)]
        exact congrArg X (by omega)
    · exact (F3 X Z _ (by omega)).trans (congrArg Z (by omega))

/-- Sliding, for a single diagram: the rotated diagram with `m` strands on its right, followed
by the rainbow cap, is `n` strands with the diagram on their right, followed by the rainbow
cap. -/
theorem rot_slide (δ : k) (D : Diagram m n) :
    compose δ (tensorLin (Finsupp.single D.rot (1 : k)) (Finsupp.single (Diagram.id m) 1))
        (Finsupp.single (Diagram.rainbowCap m) 1) =
      compose δ (tensorLin (Finsupp.single (Diagram.id n) (1 : k)) (Finsupp.single D 1))
        (Finsupp.single (Diagram.rainbowCap n) 1) := by
  have hD := isRel_single (k := k) D
  have hDrot := hD.rot
  rw [rotLin_single] at hDrot
  have hL1 := hDrot.tensor (isRel_id (k := k) m)
  have hR1 := (isRel_id (k := k) n).tensor hD
  let FL : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun X _ t =>
    if t < m then X (n + (m - 1 - t)) else X (n + (t - m))
  have FL1 : ∀ X Z t, t < m → FL X Z t = X (n + (m - 1 - t)) := fun X Z t h => if_pos h
  have FL2 : ∀ X Z t, m ≤ t → FL X Z t = X (n + (t - m)) := fun X Z t h => if_neg (by omega)
  let FR : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun X _ t =>
    if t < n then X t else X (n + n - 1 - t)
  have FR1 : ∀ X Z t, t < n → FR X Z t = X t := fun X Z t h => if_pos h
  have FR2 : ∀ X Z t, n ≤ t → FR X Z t = X (n + n - 1 - t) := fun X Z t h => if_neg (by omega)
  have hFL : ∀ X Y Z : ℕ → Bool,
      (Compat D.1 (Sum.elim (colRestr m fun t => Y (m - 1 - t))
          (colRestr n fun t => X (n - 1 - t))) ∧
        ∀ i < m, X (n + i) = Y (m + i)) →
      (∀ i j, i + j + 1 = m + m → Y i = Y j) → ∀ i < m + m, Y i = FL X Z i := by
    rintro X Y Z ⟨-, c2⟩ c3 i hi
    rcases lt_or_ge i m with g | g
    · rw [FL1 X Z i g, c3 i (m + m - 1 - i) (by omega), c2 _ (by omega)]
      exact congrArg Y (by omega)
    · rw [FL2 X Z i g, c2 _ (by omega)]
      exact congrArg Y (by omega)
  have hFR : ∀ X Y Z : ℕ → Bool,
      ((∀ i < n, X i = Y i) ∧
        Compat D.1 (Sum.elim (colRestr m fun t => X (n + t)) (colRestr n fun t => Y (n + t)))) →
      (∀ i j, i + j + 1 = n + n → Y i = Y j) → ∀ i < n + n, Y i = FR X Z i := by
    rintro X Y Z ⟨c1, -⟩ c3 i hi
    rcases lt_or_ge i n with g | g
    · rw [FR1 X Z i g]
      exact (c1 i g).symm
    · rw [FR2 X Z i g, c3 i (n + n - 1 - i) (by omega)]
      exact (c1 _ (by omega)).symm
  refine (IsRel.comp δ hL1 (isRel_rainbowCap m) FL hFL).ext
    (IsRel.comp δ hR1 (isRel_rainbowCap n) FR hFR) fun X Z => ?_
  beta_reduce
  have eL : colRestr m (fun t => FL X Z (m - 1 - t)) = colRestr m (fun t => X (n + t)) :=
    colRestr_congr fun i hi => (FL1 X Z _ (by omega)).trans (congrArg X (by omega))
  have eR : colRestr n (fun t => FR X Z (n + t)) = colRestr n (fun t => X (n - 1 - t)) :=
    colRestr_congr fun i hi => (FR2 X Z _ (by omega)).trans (congrArg X (by omega))
  rw [eL, eR]
  constructor
  · rintro ⟨⟨c1, -⟩, -⟩
    refine ⟨⟨fun i hi => (FR1 X Z i hi).symm, c1⟩, fun i j hij => ?_⟩
    rcases lt_or_ge i n with g | g
    · rw [FR1 X Z i g, FR2 X Z j (by omega)]
      exact congrArg X (by omega)
    · rw [FR2 X Z i g, FR1 X Z j (by omega)]
      exact congrArg X (by omega)
  · rintro ⟨⟨-, c1⟩, -⟩
    refine ⟨⟨c1, fun i hi => ?_⟩, fun i j hij => ?_⟩
    · exact (congrArg X (by omega)).trans (FL2 X Z _ (by omega)).symm
    · rcases lt_or_ge i m with g | g
      · rw [FL1 X Z i g, FL2 X Z j (by omega)]
        exact congrArg X (by omega)
      · rw [FL2 X Z i g, FL1 X Z j (by omega)]
        exact congrArg X (by omega)

/-- Sliding: a morphism rotated by a half turn, with strands on its right, followed by the
rainbow cap, is the morphism with strands on its left, followed by the rainbow cap. -/
theorem rotLin_slide (δ : k) (f : Diagram m n →₀ k) :
    compose δ (tensorLin (rotLin f) (Finsupp.single (Diagram.id m) 1))
        (Finsupp.single (Diagram.rainbowCap m) 1) =
      compose δ (tensorLin (Finsupp.single (Diagram.id n) (1 : k)) f)
        (Finsupp.single (Diagram.rainbowCap n) 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single D r =>
    have e : (Finsupp.single D r : Diagram m n →₀ k) = r • Finsupp.single D 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e]
    simp only [map_smul, LinearMap.smul_apply, rotLin_single, rot_slide δ D]

/-- Sliding, the other way: a morphism with strands on its right, followed by the rainbow cap,
is its rotation by a half turn with strands on its left, followed by the rainbow cap. -/
theorem slide_rotLin (δ : k) (f : Diagram m n →₀ k) :
    compose δ (tensorLin f (Finsupp.single (Diagram.id n) 1))
        (Finsupp.single (Diagram.rainbowCap n) 1) =
      compose δ (tensorLin (Finsupp.single (Diagram.id m) (1 : k)) (rotLin f))
        (Finsupp.single (Diagram.rainbowCap m) 1) := by
  have h := rotLin_slide δ (rotLin f)
  rwa [rotLin_rotLin] at h

/-- A rainbow cap inside a rainbow cap is a rainbow cap: on `(x + y) + (y + x)` points, the
rainbow cap on the `y + y` middle points followed by the rainbow cap on the remaining `x + x`
points is the rainbow cap on all the points, up to identifications of equal objects. -/
theorem rainbowCap_nested (x y N : ℕ) (hN : N + N = x + y + (y + x))
    (p : TLCat.obj k δ (x + y + (y + x)) = TLCat.obj k δ (x + (y + y + x)))
    (p' : TLCat.obj k δ (x + (0 + x)) = TLCat.obj k δ (x + x))
    (q : TLCat.obj k δ (x + y + (y + x)) = TLCat.obj k δ (N + N)) :
    compose δ (eqToHom p : Diagram (x + y + (y + x)) (x + (y + y + x)) →₀ k)
      (compose δ (tensorLin (Finsupp.single (Diagram.id x) (1 : k))
          (tensorLin (Finsupp.single (Diagram.rainbowCap y) (1 : k))
            (Finsupp.single (Diagram.id x) 1)))
        (compose δ (eqToHom p' : Diagram (x + (0 + x)) (x + x) →₀ k)
          (Finsupp.single (Diagram.rainbowCap x) 1))) =
      compose δ (eqToHom q : Diagram (x + y + (y + x)) (N + N) →₀ k)
        (Finsupp.single (Diagram.rainbowCap N) 1) := by
  have h1 := (isRel_id (k := k) x).tensor
    ((isRel_rainbowCap (k := k) y).tensor (isRel_id (k := k) x))
  have h2 := (isRel_rainbowCap (k := k) x).eqToHom_comp (δ := δ) (by omega : x + (0 + x) = x + x) p'
  let F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun X _ t =>
    if t < x then X t else X (t + (y + y))
  have F1 : ∀ X Z t, t < x → F X Z t = X t := fun X Z t h => if_pos h
  have F2 : ∀ X Z t, x ≤ t → F X Z t = X (t + (y + y)) := fun X Z t h => if_neg (by omega)
  have hF : ∀ X Y Z : ℕ → Bool,
      ((∀ i < x, X i = Y i) ∧ (∀ i j, i + j + 1 = y + y → X (x + i) = X (x + j)) ∧
        ∀ i < x, X (x + (y + y + i)) = Y (x + (0 + i))) →
      (∀ i j, i + j + 1 = x + x → Y i = Y j) → ∀ i < x + (0 + x), Y i = F X Z i := by
    rintro X Y Z ⟨c1, -, c3⟩ - i hi
    rcases lt_or_ge i x with g | g
    · rw [F1 X Z i g]
      exact (c1 i g).symm
    · rw [F2 X Z i g]
      exact (congrArg Y (by omega)).trans
        ((c3 (i - x) (by omega)).symm.trans (congrArg X (by omega)))
  have hL := (IsRel.comp δ h1 h2 F hF).eqToHom_comp (δ := δ)
    (by omega : x + y + (y + x) = x + (y + y + x)) p
  have hR := (isRel_rainbowCap (k := k) N).eqToHom_comp (δ := δ) hN.symm q
  refine hL.ext hR fun X Z => ?_
  beta_reduce
  constructor
  · rintro ⟨⟨-, c2, -⟩, c4⟩ i j hij
    rcases lt_or_ge i x with g | g
    · have e := c4 i (x + x - 1 - i) (by omega)
      rw [F1 X Z i g, F2 X Z _ (by omega)] at e
      exact e.trans (congrArg X (by omega))
    · rcases lt_or_ge i (x + (y + y)) with g' | g'
      · exact (congrArg X (by omega)).trans
          ((c2 (i - x) (j - x) (by omega)).trans (congrArg X (by omega)))
      · have e := c4 j (x + x - 1 - j) (by omega)
        rw [F1 X Z j (by omega), F2 X Z _ (by omega)] at e
        exact (congrArg X (by omega)).trans e.symm
  · intro h
    refine ⟨⟨fun i hi => (F1 X Z i hi).symm, fun i j hij => h _ _ (by omega), fun i hi => ?_⟩,
      fun i j hij => ?_⟩
    · exact (congrArg X (by omega)).trans (F2 X Z _ (by omega)).symm
    · rcases lt_or_ge i x with g | g
      · rw [F1 X Z i g, F2 X Z j (by omega)]
        exact h _ _ (by omega)
      · rw [F2 X Z i g, F1 X Z j (by omega)]
        exact h _ _ (by omega)

/-! ### Closures -/

/-- The colourings of `n + n` points that are symmetric under the reflection of the points and
whose first half satisfies `Q` are as many as the colourings of `n` points that satisfy `Q`. -/
theorem card_filter_rainbow (n : ℕ) (Q : (Fin n → Bool) → Prop) [DecidablePred Q]
    (P : (Fin (n + n) → Bool) → Prop) [DecidablePred P]
    (h : ∀ Y : Fin (n + n) → Bool, P Y ↔
      (∀ i j : Fin (n + n), (i : ℕ) + j + 1 = n + n → Y i = Y j) ∧
        Q (fun i => Y (Fin.castAdd n i))) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun Y _ => fun i => Y (Fin.castAdd n i)) ?_ ?_ ?_
  · intro Y hY
    rw [Finset.mem_filter] at hY ⊢
    exact ⟨Finset.mem_univ _, ((h Y).1 hY.2).2⟩
  · intro Y₁ h₁ Y₂ h₂ e
    rw [Finset.mem_filter] at h₁ h₂
    have s₁ := ((h Y₁).1 h₁.2).1
    have s₂ := ((h Y₂).1 h₂.2).1
    funext t
    rcases lt_or_ge (t : ℕ) n with g | g
    · exact congrFun e ⟨t, g⟩
    · have e' := congrFun e ⟨n + n - 1 - t, by omega⟩
      have k₁ := s₁ t (Fin.castAdd n ⟨n + n - 1 - t, by omega⟩)
        (by simp only [Fin.val_castAdd]; omega)
      have k₂ := s₂ t (Fin.castAdd n ⟨n + n - 1 - t, by omega⟩)
        (by simp only [Fin.val_castAdd]; omega)
      rw [k₁, k₂]
      exact e'
  · intro U hU
    rw [Finset.mem_filter] at hU
    let Y : Fin (n + n) → Bool := fun t =>
      if g : (t : ℕ) < n then U ⟨t, g⟩ else U ⟨n + n - 1 - t, by omega⟩
    have hlo : (fun i => Y (Fin.castAdd n i)) = U := by
      funext i
      simp only [Y, Fin.val_castAdd, dif_pos i.2]
    refine ⟨Y, ?_, hlo⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (h Y).2 ⟨fun i j hij => ?_, ?_⟩⟩
    · simp only [Y]
      rcases lt_or_ge (i : ℕ) n with g | g
      · rw [dif_pos g, dif_neg (by omega)]
        exact congrArg U (Fin.ext (by simp only; omega))
      · rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg U (Fin.ext (by simp only; omega))
    · rw [hlo]
      exact hU.2

/-- The number of colourings satisfying a condition, as the sum of the entries `1` of its
indicator. -/
theorem card_filter_compat_eq_sum {n : ℕ} (f : Fin n ⊕ Fin n → Fin n ⊕ Fin n)
    [DecidablePred fun U : Fin n → Bool => Compat f (Sum.elim U U)] :
    (Finset.univ.filter fun U : Fin n → Bool => Compat f (Sum.elim U U)).card =
      ∑ U : Fin n → Bool, colMatrix Bool f U U := by
  classical
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun U _ => ?_
  unfold colMatrix wt
  by_cases h : Compat f (Sum.elim U U)
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- Closing a diagram on the right: the rainbow cup, followed by the diagram with `n` strands
on its right, followed by the rainbow cap, is a power of the loop value, and two to the
exponent is the number of colourings of the `n` points that the diagram fixes. -/
theorem exists_rainbow_closure_right (δ : k) (D : Diagram n n) :
    ∃ e : ℕ, compose δ (Finsupp.single (Diagram.rainbowCup n) (1 : k))
        (compose δ (tensorLin (Finsupp.single D (1 : k)) (Finsupp.single (Diagram.id n) 1))
          (Finsupp.single (Diagram.rainbowCap n) 1)) =
        δ ^ e • Finsupp.single (Diagram.id 0) 1 ∧
      2 ^ e = ∑ U : Fin n → Bool, colMatrix Bool D.1 U U := by
  classical
  let F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun _ Z t =>
    if t < n then Z (n + n - 1 - t) else Z t
  have F1 : ∀ X Z t, t < n → F X Z t = Z (n + n - 1 - t) := fun X Z t h => if_pos h
  have F2 : ∀ X Z t, n ≤ t → F X Z t = Z t := fun X Z t h => if_neg (by omega)
  have hF : ∀ X Y Z : ℕ → Bool, (∀ i j, i + j + 1 = n + n → Y i = Y j) →
      (Compat D.1 (Sum.elim (colRestr n Y) (colRestr n Z)) ∧ ∀ i < n, Y (n + i) = Z (n + i)) →
      ∀ i < n + n, Y i = F X Z i := by
    rintro X Y Z c1 ⟨-, c3⟩ i hi
    rcases lt_or_ge i n with g | g
    · rw [F1 X Z i g, c1 i (n + n - 1 - i) (by omega)]
      exact (congrArg Y (by omega)).trans ((c3 (n - 1 - i) (by omega)).trans
        (congrArg Z (by omega)))
    · rw [F2 X Z i g]
      exact (congrArg Y (by omega)).trans ((c3 (i - n) (by omega)).trans (congrArg Z (by omega)))
  have hf := IsRel.comp δ (isRel_rainbowCup (k := k) n)
    ((isRel_single (k := k) D).tensor (isRel_id (k := k) n)) F hF
  obtain ⟨e, he, hcard⟩ := exists_compose_eq_smul_id_zero δ hf (isRel_rainbowCap (k := k) n)
    (fun _ => false) (fun _ => false)
  refine ⟨e, ?_, ?_⟩
  · rw [← compose_assoc]
    exact he
  · rw [hcard, ← card_filter_compat_eq_sum]
    refine card_filter_rainbow n _ _ fun Y => ?_
    beta_reduce
    have ex : ∀ t (h : t < n + n), colExt Y t = Y ⟨t, h⟩ := fun t h => colExt_apply Y h
    constructor
    · rintro ⟨⟨-, c2, -⟩, c4⟩
      have sym : ∀ i j : Fin (n + n), (i : ℕ) + j + 1 = n + n → Y i = Y j := by
        intro i j hij
        have := c4 i j hij
        rwa [ex i i.2, ex j j.2] at this
      refine ⟨sym, ?_⟩
      have e1 : colRestr n (F (fun _ => false) (colExt Y)) = fun i => Y (Fin.castAdd n i) := by
        funext i
        change F (fun _ => false) (colExt Y) i = _
        rw [F1 (fun _ => false) (colExt Y) i i.2, ex _ (by omega)]
        exact sym _ _ (by simp only [Fin.val_castAdd]; omega)
      have e2 : colRestr n (colExt Y) = fun i => Y (Fin.castAdd n i) := by
        funext i
        exact ex i (by omega)
      rw [e1, e2] at c2
      exact c2
    · rintro ⟨sym, c2⟩
      have e1 : colRestr n (F (fun _ => false) (colExt Y)) = fun i => Y (Fin.castAdd n i) := by
        funext i
        change F (fun _ => false) (colExt Y) i = _
        rw [F1 (fun _ => false) (colExt Y) i i.2, ex _ (by omega)]
        exact sym _ _ (by simp only [Fin.val_castAdd]; omega)
      have e2 : colRestr n (colExt Y) = fun i => Y (Fin.castAdd n i) := by
        funext i
        exact ex i (by omega)
      refine ⟨⟨fun i j hij => ?_, ?_, fun i hi => F2 (fun _ => false) (colExt Y) _ (by omega)⟩,
        fun i j hij => ?_⟩
      · rcases lt_or_ge i n with g | g
        · rw [F1 (fun _ => false) (colExt Y) i g, F2 (fun _ => false) (colExt Y) j (by omega)]
          exact congrArg (colExt Y) (by omega)
        · rw [F2 (fun _ => false) (colExt Y) i g, F1 (fun _ => false) (colExt Y) j (by omega)]
          exact congrArg (colExt Y) (by omega)
      · rw [e1, e2]
        exact c2
      · rw [ex i (by omega), ex j (by omega)]
        exact sym _ _ hij

/-- The number of colourings whose reversal a pairing fixes is the number of colourings that
the pairing fixes. -/
theorem card_filter_compat_rev_eq_sum {n : ℕ} (f : Fin n ⊕ Fin n → Fin n ⊕ Fin n)
    [DecidablePred fun U : Fin n → Bool =>
      Compat f (Sum.elim (fun i => U i.rev) (fun i => U i.rev))] :
    (Finset.univ.filter fun U : Fin n → Bool =>
        Compat f (Sum.elim (fun i => U i.rev) (fun i => U i.rev))).card =
      ∑ U : Fin n → Bool, colMatrix Bool f U U := by
  classical
  rw [Finset.card_filter]
  refine Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl Bool)) _ _ fun U => ?_
  have e : (Fin.revPerm.arrowCongr (Equiv.refl Bool)) U = fun i => U i.rev := rfl
  rw [e]
  unfold colMatrix wt
  by_cases h : Compat f (Sum.elim (fun i => U i.rev) (fun i => U i.rev))
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

/-- Closing a diagram on the left: the rainbow cup, followed by `n` strands with the diagram on
their right, followed by the rainbow cap, is a power of the loop value, and two to the
exponent is the number of colourings of the `n` points that the diagram fixes. -/
theorem exists_rainbow_closure_left (δ : k) (D : Diagram n n) :
    ∃ e : ℕ, compose δ (Finsupp.single (Diagram.rainbowCup n) (1 : k))
        (compose δ (tensorLin (Finsupp.single (Diagram.id n) (1 : k)) (Finsupp.single D 1))
          (Finsupp.single (Diagram.rainbowCap n) 1)) =
        δ ^ e • Finsupp.single (Diagram.id 0) 1 ∧
      2 ^ e = ∑ U : Fin n → Bool, colMatrix Bool D.1 U U := by
  classical
  let F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun _ Z t =>
    if t < n then Z t else Z (n + n - 1 - t)
  have F1 : ∀ X Z t, t < n → F X Z t = Z t := fun X Z t h => if_pos h
  have F2 : ∀ X Z t, n ≤ t → F X Z t = Z (n + n - 1 - t) := fun X Z t h => if_neg (by omega)
  have hF : ∀ X Y Z : ℕ → Bool, (∀ i j, i + j + 1 = n + n → Y i = Y j) →
      ((∀ i < n, Y i = Z i) ∧ Compat D.1 (Sum.elim (colRestr n fun t => Y (n + t))
        (colRestr n fun t => Z (n + t)))) →
      ∀ i < n + n, Y i = F X Z i := by
    rintro X Y Z c1 ⟨c2, -⟩ i hi
    rcases lt_or_ge i n with g | g
    · rw [F1 X Z i g]
      exact c2 i g
    · rw [F2 X Z i g, c1 i (n + n - 1 - i) (by omega)]
      exact c2 _ (by omega)
  have hf := IsRel.comp δ (isRel_rainbowCup (k := k) n)
    ((isRel_id (k := k) n).tensor (isRel_single (k := k) D)) F hF
  obtain ⟨e, he, hcard⟩ := exists_compose_eq_smul_id_zero δ hf (isRel_rainbowCap (k := k) n)
    (fun _ => false) (fun _ => false)
  refine ⟨e, ?_, ?_⟩
  · rw [← compose_assoc]
    exact he
  · rw [hcard, ← card_filter_compat_rev_eq_sum]
    refine card_filter_rainbow n _ _ fun Y => ?_
    beta_reduce
    have ex : ∀ t (h : t < n + n), colExt Y t = Y ⟨t, h⟩ := fun t h => colExt_apply Y h
    have e1 : colRestr n (fun t => F (fun _ => false) (colExt Y) (n + t)) =
        fun i : Fin n => Y (Fin.castAdd n i.rev) := by
      funext i
      change F (fun _ => false) (colExt Y) (n + i) = _
      rw [F2 (fun _ => false) (colExt Y) _ (by omega), ex _ (by omega)]
      exact congrArg Y (Fin.ext (by simp only [Fin.val_castAdd, Fin.val_rev]; omega))
    have e2 : (∀ i j : Fin (n + n), (i : ℕ) + j + 1 = n + n → Y i = Y j) →
        colRestr n (fun t => colExt Y (n + t)) = fun i : Fin n => Y (Fin.castAdd n i.rev) := by
      intro sym
      funext i
      change colExt Y (n + i) = _
      rw [ex _ (by omega)]
      exact sym _ _ (by simp only [Fin.val_castAdd, Fin.val_rev]; omega)
    constructor
    · rintro ⟨⟨-, -, c2⟩, c4⟩
      have sym : ∀ i j : Fin (n + n), (i : ℕ) + j + 1 = n + n → Y i = Y j := by
        intro i j hij
        have := c4 i j hij
        rwa [ex i i.2, ex j j.2] at this
      refine ⟨sym, ?_⟩
      rw [e1, e2 sym] at c2
      exact c2
    · rintro ⟨sym, c2⟩
      refine ⟨⟨fun i j hij => ?_, fun i hi => F1 (fun _ => false) (colExt Y) _ hi, ?_⟩,
        fun i j hij => ?_⟩
      · rcases lt_or_ge i n with g | g
        · rw [F1 (fun _ => false) (colExt Y) i g, F2 (fun _ => false) (colExt Y) j (by omega)]
          exact congrArg (colExt Y) (by omega)
        · rw [F2 (fun _ => false) (colExt Y) i g, F1 (fun _ => false) (colExt Y) j (by omega)]
          exact congrArg (colExt Y) (by omega)
      · rw [e1, e2 sym]
        exact c2
      · rw [ex i (by omega), ex j (by omega)]
        exact sym _ _ hij

/-- Closing a morphism on the left or on the right gives the same multiple of the empty
diagram. -/
theorem rainbow_closure_left_eq_right (δ : k) (f : Diagram n n →₀ k) :
    compose δ (Finsupp.single (Diagram.rainbowCup n) (1 : k))
        (compose δ (tensorLin (Finsupp.single (Diagram.id n) (1 : k)) f)
          (Finsupp.single (Diagram.rainbowCap n) 1)) =
      compose δ (Finsupp.single (Diagram.rainbowCup n) (1 : k))
        (compose δ (tensorLin f (Finsupp.single (Diagram.id n) 1))
          (Finsupp.single (Diagram.rainbowCap n) 1)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single D r =>
    have e : (Finsupp.single D r : Diagram n n →₀ k) = r • Finsupp.single D 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    obtain ⟨e₁, h₁, c₁⟩ := exists_rainbow_closure_left δ D
    obtain ⟨e₂, h₂, c₂⟩ := exists_rainbow_closure_right δ D
    rw [e]
    simp only [map_smul, LinearMap.smul_apply]
    rw [h₁, h₂, Nat.pow_right_injective (le_refl 2) (c₁.trans c₂.symm)]

end relations

end TemperleyLiebB
