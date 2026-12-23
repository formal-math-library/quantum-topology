/-
Diagram-level facts about the generators of the Temperley–Lieb algebras: reflection, adding a
strand, absorption by a diagram with an arc at the same place, the identity diagram as the only
diagram without arcs on one side, and the induction principle saying that every diagram is a
product of generators.
-/
import Canon.Lemmas.TemperleyLieb.TensorLaws
import Canon.Lemmas.TemperleyLieb.CupCap
import Canon.Lemmas.TemperleyLieb.GeneratorRelations
import Canon.Lemmas.TemperleyLieb.Rank

namespace TemperleyLiebB

open Sum

/-- The reflection of a generator pairing is the same pairing. -/
theorem flipPartner_cupCapPartner {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    flipPartner (cupCapPartner i h) = cupCapPartner i h := by
  funext w
  rcases w with j | j <;> simp only [flipPartner, Sum.swap_inl, Sum.swap_inr, cupCapPartner] <;>
    split_ifs <;> rfl

/-- A generator pairing with one more strand on the right is the generator pairing at the same
place on one more strand. -/
theorem tensorPartner_cupCapPartner_idPartner {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    tensorPartner (cupCapPartner i h) (idPartner 1) =
      cupCapPartner i (Nat.lt_succ_of_lt h) := by
  funext w
  obtain ⟨w, rfl⟩ := (tensorEquiv n n 1 1).surjective w
  rw [tensorPartner_apply]
  rcases w with (j | j) | (j | j)
  · simp only [Sum.map_inl, tensorEquiv_inl_inl, cupCapPartner, Fin.val_castAdd]
    split_ifs <;> simp only [tensorEquiv_inl_inl, tensorEquiv_inl_inr] <;> rfl
  · simp only [Sum.map_inl, tensorEquiv_inl_inr, cupCapPartner, Fin.val_castAdd]
    split_ifs <;> simp only [tensorEquiv_inl_inl, tensorEquiv_inl_inr] <;> rfl
  · have h1 : ((Fin.natAdd n j : Fin (n + 1)) : ℕ) ≠ i := by simp only [Fin.val_natAdd]; omega
    have h2 : ((Fin.natAdd n j : Fin (n + 1)) : ℕ) ≠ i + 1 := by
      simp only [Fin.val_natAdd]; omega
    simp only [Sum.map_inr, tensorEquiv_inr_inl, cupCapPartner, if_neg h1, if_neg h2]
    rfl
  · have h1 : ((Fin.natAdd n j : Fin (n + 1)) : ℕ) ≠ i := by simp only [Fin.val_natAdd]; omega
    have h2 : ((Fin.natAdd n j : Fin (n + 1)) : ℕ) ≠ i + 1 := by
      simp only [Fin.val_natAdd]; omega
    simp only [Sum.map_inr, tensorEquiv_inr_inr, cupCapPartner, if_neg h1, if_neg h2]
    rfl

namespace Diagram

variable {n : ℕ}

/-- The diagram of a generator is its own reflection. -/
theorem flip_cupCap (i : ℕ) (h : i + 1 < n) : (cupCap i h).flip = cupCap i h :=
  Subtype.ext (flipPartner_cupCapPartner i h)

/-- The diagram of a generator with one more strand on the right is the diagram of the generator
at the same place on one more strand. -/
theorem cupCap_tensor_id (i : ℕ) (h : i + 1 < n) :
    (cupCap i h).tensor (Diagram.id 1) = cupCap i (Nat.lt_succ_of_lt h) :=
  Subtype.ext (tensorPartner_cupCapPartner_idPartner i h)

/-- A diagram with an arc joining the top points `i` and `i + 1` absorbs the generator diagram
stacked above it: the result is the same diagram. -/
theorem comp_cupCap_of_top_arc (i : ℕ) (h : i + 1 < n) {l : ℕ} (D : Diagram l n)
    (hD : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) :
    D.comp (cupCap i h) = D :=
  Subtype.ext (stack_cupCap D.isPairing (isPairing_cupCapPartner i h)
    (isCupCapAt_cupCapPartner i h) fun _ => hD).2

/-- A diagram with an arc joining the top points `i` and `i + 1` absorbs the generator diagram
stacked above it: one closed loop appears. -/
theorem loops_cupCap_of_top_arc (i : ℕ) (h : i + 1 < n) {l : ℕ} (D : Diagram l n)
    (hD : D.1 (inr ⟨i, Nat.lt_of_succ_lt h⟩) = inr ⟨i + 1, h⟩) :
    D.loops (cupCap i h) = 1 :=
  (stack_cupCap D.isPairing (isPairing_cupCapPartner i h)
    (isCupCapAt_cupCapPartner i h) fun _ => hD).1

/-- A diagram with an arc joining the bottom points `i` and `i + 1` absorbs the generator
diagram stacked below it: the result is the same diagram. -/
theorem cupCap_comp_of_bottom_arc (i : ℕ) (h : i + 1 < n) {l : ℕ} (D : Diagram n l)
    (hD : D.1 (inl ⟨i, Nat.lt_of_succ_lt h⟩) = inl ⟨i + 1, h⟩) :
    (cupCap i h).comp D = D :=
  Subtype.ext (cupCap_stack D.isPairing (isPairing_cupCapPartner i h)
    (isCupCapAt_cupCapPartner i h) fun _ => hD).2

/-- A diagram with an arc joining the bottom points `i` and `i + 1` absorbs the generator
diagram stacked below it: one closed loop appears. -/
theorem cupCap_loops_of_bottom_arc (i : ℕ) (h : i + 1 < n) {l : ℕ} (D : Diagram n l)
    (hD : D.1 (inl ⟨i, Nat.lt_of_succ_lt h⟩) = inl ⟨i + 1, h⟩) :
    (cupCap i h).loops D = 1 :=
  (cupCap_stack D.isPairing (isPairing_cupCapPartner i h)
    (isCupCapAt_cupCapPartner i h) fun _ => hD).1

/-- If a stack of two diagrams is the identity diagram, then both are. -/
theorem eq_id_of_comp_eq_id {a b : Diagram n n} (h : a.comp b = Diagram.id n) :
    a = Diagram.id n ∧ b = Diagram.id n := by
  have ha : a = Diagram.id n := by
    apply Diagram.ext
    apply a.2.eq_idPartner
    intro x x' hx
    have h1 := stack_inl_of_inl a.1 b.1 hx
    have h2 : (stack a.1 b.1).1 = idPartner n := congrArg Subtype.val h
    rw [h2] at h1
    cases h1
  refine ⟨ha, ?_⟩
  rw [ha, id_comp] at h
  exact h

/-- A diagram other than the identity has an arc joining two neighbouring top points. -/
theorem exists_inr_succ_of_ne_id {a : Diagram n n} (h : a ≠ Diagram.id n) :
    ∃ (i : ℕ) (hi : i + 1 < n), a.1 (inr ⟨i, by omega⟩) = inr ⟨i + 1, hi⟩ := by
  have key : ∃ b b', a.1 (inr b) = inr b' := by
    by_contra hcon
    apply h
    have hf : a.flip = Diagram.id n := by
      apply Diagram.ext
      apply a.flip.2.eq_idPartner
      intro x x' hx
      apply hcon
      refine ⟨x, x', ?_⟩
      have := congrArg Sum.swap hx
      simpa [Diagram.flip, flipPartner] using this
    rw [← flip_flip a, hf, flip_id]
  obtain ⟨b, b', hb⟩ := key
  exact a.2.exists_inr_succ hb

/-- A diagram whose pairing is a cup–cap pairing at `i` is the generator diagram at `i`. -/
theorem eq_cupCap_of_isCupCapAt {g : Diagram n n} {i : ℕ} (hi : i + 1 < n)
    (h : IsCupCapAt g.1 i) : g = cupCap i hi :=
  Diagram.ext (IsCupCapAt.eq g.isPairing (isPairing_cupCapPartner i hi) h
    (isCupCapAt_cupCapPartner i hi))

/-- A generator diagram is not the identity diagram. -/
theorem cupCap_ne_id (i : ℕ) (hi : i + 1 < n) : cupCap i hi ≠ Diagram.id n := by
  intro h
  have h1 : (cupCap i hi).1 (inl ⟨i, by omega⟩) = inl ⟨i + 1, hi⟩ := cupCapPartner_inl_left i hi
  rw [h] at h1
  cases h1

/-- Adding a strand to the right of a diagram gives the identity diagram only from the identity
diagram. -/
theorem tensor_id_eq_id_iff {a : Diagram n n} :
    a.tensor (Diagram.id 1) = Diagram.id (n + 1) ↔ a = Diagram.id n := by
  constructor
  · intro h
    apply Diagram.ext
    have h1 : tensorPartner a.1 (idPartner 1) = tensorPartner (idPartner n) (idPartner 1) := by
      rw [tensorPartner_idPartner]
      exact congrArg Subtype.val h
    funext w
    have h2 := congrFun h1 (tensorEquiv n n 1 1 (inl w))
    rw [tensorPartner_apply, tensorPartner_apply, Sum.map_inl, Sum.map_inl] at h2
    exact Sum.inl_injective ((tensorEquiv n n 1 1).injective h2)
  · rintro rfl
    exact Diagram.ext (tensorPartner_idPartner n 1)

/-- **Every diagram on `n` strands is a product of generators** (Ridout–Saint-Aubin,
Lemma 2.1), as an induction principle: a property of diagrams on `n` strands that holds for the
identity diagram, and passes from a diagram to the diagram with a generator on top whenever no
loop is closed, holds for every diagram. -/
theorem induction_cupCap {P : Diagram n n → Prop} (hid : P (Diagram.id n))
    (hstep : ∀ (d : Diagram n n) (i : ℕ) (hi : i + 1 < n), P d → d.loops (cupCap i hi) = 0 →
      P (d.comp (cupCap i hi))) (d : Diagram n n) : P d := by
  have key : ∀ hf : IsDiagram d.1, P ⟨d.1, hf⟩ := by
    refine induction_cupCapPartner (P := fun f => ∀ hf : IsDiagram f, P ⟨f, hf⟩) ?_ ?_ d.2
    · intro _
      exact hid
    · intro f i hi hf ih hloop _
      exact hstep ⟨f, hf⟩ i hi (ih hf) hloop
  exact key d.2

end Diagram

end TemperleyLiebB
