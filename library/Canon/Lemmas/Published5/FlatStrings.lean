import Canon.Lemmas.Published5.PathMatrix

/-!
# Multiplication of open strings by flat fields
-/

open scoped Matrix

noncomputable section

namespace Published5

theorem whisker_prolong {V W X : Type} {P : V → Type} {E : V → W → Type} {F G : W → X → Type}
    [DecidableEq V] [DecidableEq W] [∀ v, DecidableEq (P v)] [∀ v w, DecidableEq (E v w)]
    (u : ∀ w x, Matrix (F w x) (G w x) ℂ) (x : X) :
    whisker (Prolong P E) u x = exchange P (fun v x => whisker (E v) u x) x := by
  ext ⟨w, ⟨v, p, e⟩, f⟩ ⟨w', ⟨v', p', e'⟩, g⟩
  by_cases hv : v = v'
  · subst hv
    refine Eq.trans ?_ (exchange_apply x v p p' e f e' g).symm
    by_cases hw : w = w'
    · subst hw
      refine (whisker_apply u x w _ _ f g).trans ?_
      rw [whisker_apply]
      by_cases hp : p = p' <;> by_cases he : e = e' <;> simp [hp, he]
    · refine (whisker_apply_of_ne u x hw _ _).trans ?_
      rw [whisker_apply_of_ne u x hw, ite_self]
  · refine Eq.trans ?_ (exchange_apply_of_ne x hv p p' e f e' g).symm
    by_cases hw : w = w'
    · subst hw
      exact (whisker_apply u x w _ _ f g).trans (if_neg fun h => hv (congrArg Sigma.fst h))
    · exact whisker_apply_of_ne u x hw _ _

theorem amplify_whisker {V W X : Type} {P : V → Type} {E E' : V → W → Type} {F : W → X → Type}
    [DecidableEq V] [DecidableEq W] [∀ v, DecidableEq (P v)] [∀ w x, DecidableEq (F w x)]
    (u : ∀ v w, Matrix (E v w) (E' v w) ℂ) (x : X) :
    amplify F (whisker P u) x = exchange P (fun v x => amplify F (u v) x) x := by
  ext ⟨w, ⟨v, p, e⟩, f⟩ ⟨w', ⟨v', p', e'⟩, g⟩
  by_cases hv : v = v'
  · subst hv
    refine Eq.trans ?_ (exchange_apply x v p p' e f e' g).symm
    by_cases hw : w = w'
    · subst hw
      refine (amplify_apply (whisker P u) x w _ _ f g).trans ?_
      rw [whisker_apply, amplify_apply (u v)]
      by_cases hp : p = p' <;> by_cases hf : f = g <;> simp [hp, hf]
    · refine (amplify_apply_of_ne (whisker P u) x hw _ _).trans ?_
      rw [amplify_apply_of_ne (u v) x hw, ite_self]
  · refine Eq.trans ?_ (exchange_apply_of_ne x hv p p' e f e' g).symm
    by_cases hw : w = w'
    · subst hw
      refine (amplify_apply (whisker P u) x w _ _ f g).trans ?_
      rw [whisker_apply_of_ne u w hv, ite_self]
    · exact amplify_apply_of_ne (whisker P u) x hw _ _

theorem exchange_mul {V W W' W'' X : Type} {P : V → Type} {E : V → W → Type} {F : W → X → Type}
    {E' : V → W' → Type} {F' : W' → X → Type} {E'' : V → W'' → Type} {F'' : W'' → X → Type}
    [DecidableEq V] [Fintype V] [∀ v, DecidableEq (P v)] [∀ v, Fintype (P v)] [Fintype W']
    [∀ v w, Fintype (E' v w)] [∀ w x, Fintype (F' w x)]
    (c : ∀ v x, Matrix (Prolong (E v) F x) (Prolong (E' v) F' x) ℂ)
    (d : ∀ v x, Matrix (Prolong (E' v) F' x) (Prolong (E'' v) F'' x) ℂ) (x : X) :
    exchange P c x * exchange P d x = exchange P (fun v x => c v x * d v x) x := by
  rw [exchange, exchange, exchange, Matrix.submatrix_mul_equiv, whisker_mul]

theorem whisker_mul_exchange {V W W' X : Type} {P : V → Type} {E : V → W → Type}
    {F F' : W → X → Type} {D D' : V → W' → Type} {G : W' → X → Type} [DecidableEq V] [Fintype V]
    [DecidableEq W] [Fintype W] [DecidableEq W'] [Fintype W'] [∀ v, DecidableEq (P v)]
    [∀ v, Fintype (P v)] [∀ v w, DecidableEq (E v w)] [∀ v w, Fintype (E v w)]
    [∀ w x, Fintype (F w x)] [∀ v w, Fintype (D' v w)] [∀ w x, DecidableEq (G w x)]
    [∀ w x, Fintype (G w x)] {u : ∀ w x, Matrix (F' w x) (F w x) ℂ}
    {u' : ∀ v w, Matrix (D' v w) (D v w) ℂ}
    {c : ∀ v x, Matrix (Prolong (E v) F x) (Prolong (D v) G x) ℂ}
    {d : ∀ v x, Matrix (Prolong (E v) F' x) (Prolong (D' v) G x) ℂ}
    (h : ∀ v x, whisker (E v) u x * c v x = d v x * amplify G (u' v) x) (x : X) :
    whisker (Prolong P E) u x * exchange P c x = exchange P d x * amplify G (whisker P u') x := by
  rw [whisker_prolong, amplify_whisker, exchange_mul, exchange_mul]
  simp only [h]

theorem whisker_mul_apply {V W : Type} {P : V → Type} {E F : V → W → Type} [DecidableEq V]
    [Fintype V] [∀ v, DecidableEq (P v)] [∀ v, Fintype (P v)] [∀ v w, Fintype (F v w)] {Y : Type}
    (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) (y : Matrix (Prolong P F w) Y ℂ) (v : V) (p : P v)
    (e : E v w) (j : Y) :
    (whisker P c w * y) ⟨v, p, e⟩ j = ∑ f, c v w e f * y ⟨v, p, f⟩ j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single v, Fintype.sum_prod_type,
    Finset.sum_eq_single p]
  · simp only [whisker_apply, if_pos]
  · exact fun q _ h => Finset.sum_eq_zero fun f _ => by rw [whisker_apply, if_neg h.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ p) h
  · exact fun v' _ h => Finset.sum_eq_zero fun q _ => by
      rw [whisker_apply_of_ne c w h.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ v) h

end Published5
