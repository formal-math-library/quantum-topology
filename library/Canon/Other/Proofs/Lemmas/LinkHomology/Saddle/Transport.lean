import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Square

/-!
# Saddle matrices under bijections and duality

A bijection of points that respects both partitions of a saddle carries its matrix along, and
exchanging the two labels turns the matrix of the reversed saddle into the transpose, since this
exchange makes the multiplication of Khovanov's algebra dual to the comultiplication.
-/

namespace Canon.LinkHomology

open KhovanovLabel

/-- The exchange of the labels `1` and `x`. -/
def exchangeLabel : Equiv.Perm KhovanovLabel := Equiv.swap one x

theorem exchangeLabel_degree (a : KhovanovLabel) : (exchangeLabel a).degree = -a.degree := by
  cases a <;> rfl

variable {E E' : Type*} {R : Type*} [CommRing R] {r r' : Setoid E} {p q : E}

theorem frobeniusMul_swap (h t : R) (a b c : KhovanovLabel) :
    frobeniusMul h t a b c = frobeniusMul h t b a c := by
  cases a <;> cases b <;> cases c <;> simp [frobeniusMul]

theorem frobeniusComul_swap (h t : R) (a b c : KhovanovLabel) :
    frobeniusComul h t a b c = frobeniusComul h t a c b := by
  cases a <;> cases b <;> cases c <;> simp [frobeniusComul]

/-- The multiplication is the transpose of the comultiplication after exchanging the labels. -/
theorem frobenius_duality {t : R} (a b c : KhovanovLabel) :
    frobeniusMul 0 t a b c =
      frobeniusComul 0 t (exchangeLabel c) (exchangeLabel a) (exchangeLabel b) := by
  cases a <;> cases b <;> cases c <;>
    simp [frobeniusMul, frobeniusComul, exchangeLabel]

open scoped Classical in
/-- Bijections that respect the partitions, and send the marked points to the marked classes,
respect saddle matrices. -/
theorem saddleMatrix_transport (h t : R) (φ : E ≃ E') {s s' : Setoid E'} {p' q' : E'}
    (hr : ∀ x y, s (φ x) (φ y) ↔ r x y) (hr' : ∀ x y, s' (φ x) (φ y) ↔ r' x y)
    (hs : IsSaddle r r' p q)
    (hp : (s p' (φ p) ∧ s q' (φ q)) ∨ (s p' (φ q) ∧ s q' (φ p)))
    (hp' : (s' p' (φ p) ∧ s' q' (φ q)) ∨ (s' p' (φ q) ∧ s' q' (φ p)))
    (l : Labelling r) (l' : Labelling r') (k : Labelling s) (k' : Labelling s')
    (hk : ∀ x, k.1 (φ x) = l.1 x) (hk' : ∀ x, k'.1 (φ x) = l'.1 x) :
    saddleMatrix h t s s' p' q' k k' = saddleMatrix h t r r' p q l l' := by
  have hcl : ∀ z, (¬ s z p' → ¬ s z q' → k.1 z = k'.1 z) ↔
      (¬ r (φ.symm z) p → ¬ r (φ.symm z) q → l.1 (φ.symm z) = l'.1 (φ.symm z)) := by
    intro z
    obtain ⟨w, rfl⟩ := φ.surjective z
    rw [Equiv.symm_apply_apply, hk, hk']
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show s (φ w) p' ↔ r w p from
          ⟨fun e => (hr _ _).1 (s.trans e h1), fun e => s.trans ((hr _ _).2 e) (s.symm h1)⟩,
        show s (φ w) q' ↔ r w q from
          ⟨fun e => (hr _ _).1 (s.trans e h2), fun e => s.trans ((hr _ _).2 e) (s.symm h2)⟩]
    · rw [show s (φ w) p' ↔ r w q from
          ⟨fun e => (hr _ _).1 (s.trans e h1), fun e => s.trans ((hr _ _).2 e) (s.symm h1)⟩,
        show s (φ w) q' ↔ r w p from
          ⟨fun e => (hr _ _).1 (s.trans e h2), fun e => s.trans ((hr _ _).2 e) (s.symm h2)⟩]
      exact ⟨fun H a b => H b a, fun H a b => H b a⟩
  have hall : (∀ z, ¬ s z p' → ¬ s z q' → k.1 z = k'.1 z) ↔
      ∀ z, ¬ r z p → ¬ r z q → l.1 z = l'.1 z :=
    ⟨fun H w => by simpa using (hcl (φ w)).1 (H _), fun H z => (hcl z).2 (H _)⟩
  have hpq : s p' q' ↔ r p q := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun e => (hr _ _).1 (s.trans (s.symm h1) (s.trans e h2)),
        fun e => s.trans h1 (s.trans ((hr _ _).2 e) (s.symm h2))⟩
    · exact ⟨fun e => r.symm ((hr _ _).1 (s.trans (s.symm h1) (s.trans e h2))),
        fun e => s.trans h1 (s.trans ((hr _ _).2 (r.symm e)) (s.symm h2))⟩
  have val : ∀ {a : E'} {b : E}, s a (φ b) → k.1 a = l.1 b := fun e => (k.2 _ _ e).trans (hk _)
  have val' : ∀ {a : E'} {b : E}, s' a (φ b) → k'.1 a = l'.1 b :=
    fun e => (k'.2 _ _ e).trans (hk' _)
  unfold saddleMatrix
  rw [if_congr hall (if_congr hpq rfl rfl) rfl]
  split_ifs with hA hB
  · -- a split: the source has one class at the two points
    have hkp : k.1 p' = l.1 p := by
      rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact val h1
      · exact (val h1).trans (l.2 _ _ (r.symm hB))
    rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hkp, val' h1, val' h2]
    · rw [hkp, val' h1, val' h2, frobeniusComul_swap]
  · -- a merge: the target has one class at the two points
    have hm : r' p q := ((hs.resolve_right fun hm => hB hm.rel)).rel
    have hkp : k'.1 p' = l'.1 p := by
      rcases hp' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact val' h1
      · exact (val' h1).trans (l'.2 _ _ (r'.symm hm))
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hkp, val h1, val h2]
    · rw [hkp, val h1, val h2, frobeniusMul_swap]
  · rfl

open scoped Classical in
/-- The transpose of a saddle matrix is that of the reversed saddle with exchanged labels. -/
theorem saddleMatrix_dual {t : R} (hs : IsSaddle r r' p q) (l : Labelling r) (l' : Labelling r') :
    saddleMatrix 0 t r r' p q l l' =
      saddleMatrix 0 t r' r p q
        ⟨exchangeLabel ∘ l'.1, fun _ _ e => congrArg exchangeLabel (l'.2 _ _ e)⟩
        ⟨exchangeLabel ∘ l.1, fun _ _ e => congrArg exchangeLabel (l.2 _ _ e)⟩ := by
  have key : ∀ {u u' : Setoid E} (m : Labelling u) (m' : Labelling u'), IsMerge u u' p q →
      saddleMatrix 0 t u u' p q m m' =
        saddleMatrix 0 t u' u p q
          ⟨exchangeLabel ∘ m'.1, fun _ _ e => congrArg exchangeLabel (m'.2 _ _ e)⟩
          ⟨exchangeLabel ∘ m.1, fun _ _ e => congrArg exchangeLabel (m.2 _ _ e)⟩ := by
    intro u u' m m' hm
    have hiff : ∀ z, (¬ u' z p → ¬ u' z q → exchangeLabel (m'.1 z) = exchangeLabel (m.1 z)) ↔
        (¬ u z p → ¬ u z q → m.1 z = m'.1 z) := by
      intro z
      have h1 : u' z p ↔ u z p ∨ u z q := hm.rel_left_iff
      have h2 : u' z q ↔ u' z p :=
        ⟨fun e => u'.trans e (u'.symm hm.rel), fun e => u'.trans e hm.rel⟩
      rw [h2, h1, exchangeLabel.injective.eq_iff, not_or]
      exact ⟨fun H a b => (H ⟨a, b⟩ ⟨a, b⟩).symm, fun H a _ => (H a.1 a.2).symm⟩
    unfold saddleMatrix
    simp only [Function.comp_apply, if_neg hm.not_rel, if_pos hm.rel, frobenius_duality]
    exact if_congr (forall_congr' fun z => (hiff z).symm) rfl rfl
  rcases hs with hm | hm
  · exact key l l' hm
  · have := key ⟨exchangeLabel ∘ l'.1, fun _ _ e => congrArg exchangeLabel (l'.2 _ _ e)⟩
      ⟨exchangeLabel ∘ l.1, fun _ _ e => congrArg exchangeLabel (l.2 _ _ e)⟩ hm
    have hinv : ∀ {u : Setoid E} (m : Labelling u),
        (⟨exchangeLabel ∘ (exchangeLabel ∘ m.1),
          fun _ _ e => congrArg exchangeLabel (congrArg exchangeLabel (m.2 _ _ e))⟩ :
            Labelling u) = m :=
      fun m => Subtype.ext (funext fun z => by simp [exchangeLabel])
    rw [this]
    exact congrArg₂ _ (hinv l).symm (hinv l').symm

end Canon.LinkHomology
