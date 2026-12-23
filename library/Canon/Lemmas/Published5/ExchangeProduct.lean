import Canon.Published5.Connection
import Canon.Published5.OpenStrings

/-!
# Moving an edge through a product of connections
-/

open Filter
open scoped Matrix

noncomputable section

namespace Published5

/-- Equivalent families of paths have equivalent prolongations. -/
def prolongCongr {V W : Type} {P Q : V → Type} {E : V → W → Type} (e : ∀ v, P v ≃ Q v) {w : W} :
    Prolong P E w ≃ Prolong Q E w :=
  Equiv.sigmaCongrRight fun v => (e v).prodCongr (Equiv.refl _)

theorem amplify_submatrix {V W : Type} {P P' Q Q' : V → Type} {E : V → W → Type} [DecidableEq V]
    [∀ v w, DecidableEq (E v w)] (y : ∀ v, Matrix (P v) (Q v) ℂ) (e : ∀ v, P' v ≃ P v)
    (f : ∀ v, Q' v ≃ Q v) (w : W) : amplify E (fun v => (y v).submatrix (e v) (f v)) w =
      (amplify E y w).submatrix (prolongCongr e) (prolongCongr f) := by
  ext ⟨v, p, s⟩ ⟨v', q, t⟩
  by_cases h : v = v'
  · subst h
    exact (amplify_apply _ w v p q s t).trans (amplify_apply y w v (e v p) (f v q) s t).symm
  · exact (amplify_apply_of_ne _ w h (p, s) (q, t)).trans
      (amplify_apply_of_ne y w h (e v p, s) (f v' q, t)).symm

theorem submatrix_mul_right {I I' J J' : Type} [Fintype J] (A : Matrix I J ℂ) (B : Matrix J J' ℂ)
    (e : I' → I) : A.submatrix e id * B = (A * B).submatrix e id := rfl

theorem amplify_mul_amplify_mul_exchange {V W W' X : Type} {P Q : V → Type} {R : W → Type}
    {E : V → W → Type} {F : W → X → Type} {E' : V → W' → Type} {F' : W' → X → Type}
    {c : ∀ v x, Matrix (Prolong (E v) F x) (Prolong (E' v) F' x) ℂ} [DecidableEq V] [Fintype V]
    [∀ v, DecidableEq (P v)] [∀ v, Fintype (P v)] [∀ v, DecidableEq (Q v)] [∀ v, Fintype (Q v)]
    [Fintype W] [∀ v w, Fintype (E v w)] [∀ w x, Fintype (F w x)] [DecidableEq W]
    [∀ v w, DecidableEq (E v w)] [∀ w x, DecidableEq (F w x)] [Fintype W']
    [∀ v w, Fintype (E' v w)] [∀ w x, Fintype (F' w x)] [DecidableEq W']
    [∀ v w, DecidableEq (E' v w)] [∀ w x, DecidableEq (F' w x)]
    (A : ∀ w, Matrix (R w) (Prolong P E w) ℂ) (y : ∀ v, Matrix (P v) (Q v) ℂ) (x : X) :
    amplify F (fun w => A w * amplify E y w) x * exchange Q c x =
      amplify F A x * exchange P c x * amplify F' (amplify E' y) x := by
  rw [amplify_mul, Matrix.mul_assoc, amplify_amplify_mul_exchange, Matrix.mul_assoc]

theorem whisker_submatrix {V W : Type} {P : V → Type} {E F E' F' : V → W → Type} [DecidableEq V]
    [∀ v, DecidableEq (P v)] (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (f : ∀ v w, E' v w → E v w)
    (g : ∀ v w, F' v w → F v w) (w : W) :
    whisker P (fun v w => (c v w).submatrix (f v w) (g v w)) w =
      (whisker P c w).submatrix (fun p => ⟨p.1, p.2.1, f p.1 w p.2.2⟩)
        fun p => ⟨p.1, p.2.1, g p.1 w p.2.2⟩ := by
  ext ⟨v, p, s⟩ ⟨v', q, t⟩
  by_cases h : v = v'
  · subst h
    exact (whisker_apply _ w v p q s t).trans (whisker_apply c w v p q (f v w s) (g v w t)).symm
  · exact (whisker_apply_of_ne _ w h (p, s) (q, t)).trans
      (whisker_apply_of_ne c w h (p, f v w s) (q, g v' w t)).symm

theorem exchange_refl {V : Type} [DecidableEq V] {P : V → Type} [∀ v, DecidableEq (P v)]
    {E : V → V → Type} [∀ v w, DecidableEq (E v w)] (w : V) :
    exchange P (fun v w => (1 : Matrix (E v w) (E v w) ℂ).submatrix (prolongRefl (E v) w)
        (reflProlong E v w)) w =
      (1 : Matrix (Prolong P E w) (Prolong P E w) ℂ).submatrix (prolongRefl (Prolong P E) w)
        (prolongCongr (prolongRefl P)) := by
  have h1 : (fun p => ⟨p.1, p.2.1, prolongRefl (E p.1) w p.2.2⟩) ∘ prolongAssoc =
      prolongRefl (Prolong P E) w := funext fun ⟨_, ⟨_, _, _⟩, ⟨rfl⟩⟩ => rfl
  have h2 : (fun p => ⟨p.1, p.2.1, reflProlong E p.1 w p.2.2⟩) ∘ prolongAssoc =
      prolongCongr (E := E) (w := w) (prolongRefl P) := funext fun ⟨_, ⟨_, _, ⟨rfl⟩⟩, _⟩ => rfl
  rw [exchange, whisker_submatrix (fun v w => (1 : Matrix (E v w) (E v w) ℂ)), whisker_one,
    Matrix.submatrix_submatrix, h1, h2]

theorem amplify_refl {V : Type} [DecidableEq V] {P Q : V → Type} (a : ∀ v, Matrix (P v) (Q v) ℂ)
    (w : V) : amplify (fun v w => PLift (v = w)) a w =
      (a w).submatrix (prolongRefl P w) (prolongRefl Q w) := by
  ext ⟨v, p, ⟨h⟩⟩ ⟨_, q, ⟨rfl⟩⟩
  subst h
  rw [amplify_apply, if_pos rfl]
  rfl

theorem exchange_refl_mul {V : Type} [DecidableEq V] [Fintype V] {P : V → Type}
    [∀ v, DecidableEq (P v)] [∀ v, Fintype (P v)] {E : V → V → Type} [∀ v w, DecidableEq (E v w)]
    [∀ v w, Fintype (E v w)] (w : V) :
    exchange P (fun v w => (1 : Matrix (E v w) (E v w) ℂ).submatrix (prolongRefl (E v) w)
        (reflProlong E v w)) w *
      amplify E (fun w => (1 : Matrix (P w) (P w) ℂ).submatrix (prolongRefl P w) id) w =
      (1 : Matrix (Prolong P E w) (Prolong P E w) ℂ).submatrix
      (prolongRefl (Prolong P E) w) id := by
  have h := amplify_submatrix (E := E) (fun w => (1 : Matrix (P w) (P w) ℂ)) (prolongRefl P)
    (fun _ => Equiv.refl _) w
  rw [exchange_refl]
  refine (congrArg (_ * ·) h).trans ((Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_)
  rw [amplify_one, Matrix.one_mul]
  rfl

theorem one_submatrix_mul_eq {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] (e : I' ≃ I)
    (a : Matrix I I ℂ) : (1 : Matrix I I ℂ).submatrix e id * a =
      a.submatrix e e * (1 : Matrix I I ℂ).submatrix e id := by
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, submatrix_mul_right, Matrix.one_mul]

namespace Connection

open PointedGraph PathSystem

variable {K L M : PointedGraph} (α : Connection K L) (β : Connection L M)

/-- The exchange of a product of connections is done in two steps. -/
theorem exchange_prod {P : K.Vertex → Type} [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)]
    (u : M.Vertex) : exchange P (α.prod β).matrix u =
      (amplify β.Edge (exchange P α.matrix) u * exchange (Prolong P α.Edge) β.matrix u).submatrix
        prolongAssoc.symm (prolongCongr fun _ => prolongAssoc.symm) := by
  ext ⟨y, ⟨x, p, k⟩, ⟨z', m', q'⟩⟩ ⟨u', ⟨x₁, p₁, ⟨z, m, q⟩⟩, l⟩
  have h1 : (amplify β.Edge (exchange P α.matrix) u * exchange (Prolong P α.Edge) β.matrix u)
      ⟨z', ⟨y, ⟨x, p, k⟩, m'⟩, q'⟩ ⟨u', ⟨z, ⟨x₁, p₁, m⟩, q⟩, l⟩ = ∑ h : L.Edge z z',
        exchange P α.matrix z' ⟨y, ⟨x, p, k⟩, m'⟩ ⟨z, ⟨x₁, p₁, m⟩, h⟩ * β.val h q q' l := by
    refine (amplify_mul_apply _ u _ z' _ q' _).trans ?_
    refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single z (fun z₁ _ h => ?_)
      fun h => absurd (Finset.mem_univ z) h).trans ?_)
    · exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
        (exchange_apply_of_ne (c := β.matrix) u h r.1 _ r.2 q' q l)
    · refine (Fintype.sum_prod_type _).trans ((Finset.sum_eq_single ⟨x₁, p₁, m⟩ (fun r _ h => ?_)
        fun h => absurd (Finset.mem_univ _) h).trans ?_)
      · exact Finset.sum_eq_zero fun h' _ => mul_eq_zero_of_right _
          ((exchange_apply (c := β.matrix) u z r _ h' q' q l).trans (if_neg h))
      · exact Finset.sum_congr rfl fun h' _ => congrArg (_ * ·)
          ((exchange_apply (c := β.matrix) u z _ _ h' q' q l).trans (if_pos rfl))
  refine Eq.trans ?_ h1.symm
  by_cases hx : x = x₁
  · subst hx
    refine (exchange_apply (c := (α.prod β).matrix) u x p p₁ k _ _ l).trans ?_
    by_cases hp : p = p₁
    · rw [if_pos hp]
      exact Finset.sum_congr rfl fun h _ => congrArg (· * β.val h q q' l)
        ((exchange_apply (c := α.matrix) z' x p p₁ k m' m h).trans (if_pos hp)).symm
    · rw [if_neg hp]
      exact (Finset.sum_eq_zero fun h _ => mul_eq_zero_of_left
        ((exchange_apply (c := α.matrix) z' x p p₁ k m' m h).trans (if_neg hp)) _).symm
  · refine (exchange_apply_of_ne (c := (α.prod β).matrix) u hx p p₁ k _ _ l).trans ?_
    exact (Finset.sum_eq_zero fun h _ => mul_eq_zero_of_left
      (exchange_apply_of_ne (c := α.matrix) z' hx p p₁ k m' m h) _).symm

theorem submatrix_mul_eq {I I' J J' P P' : Type} [Fintype J] [Fintype P] [Fintype P']
    {A : Matrix I J ℂ} {B : Matrix J J' ℂ} {C : Matrix I P ℂ} {D : Matrix P J' ℂ}
    (h : A * B = C * D) (e : I' → I) (f : P' ≃ P) :
    A.submatrix e id * B = C.submatrix e f * D.submatrix f id := by
  rw [Matrix.submatrix_mul_equiv, ← h]
  rfl

theorem mulOpen_step {n : ℕ} (y : ∀ w, Matrix (Prolong (K.Path n) α.Edge w) (L.Path n w) ℂ)
    (u : M.Vertex) :
    (amplify β.Edge (fun w => exchange (K.Path n) α.matrix w * amplify L.Edge y w) u).submatrix
        prolongAssoc.symm id * exchange (L.Path n) β.matrix u =
      exchange (K.Path n) (α.prod β).matrix u *
        amplify M.Edge (fun u => (amplify β.Edge y u).submatrix prolongAssoc.symm id :
          ∀ u, Matrix (Prolong (K.Path n) (α.prod β).Edge u) (Prolong (L.Path n) β.Edge u)
          ℂ) u := by
  have h := amplify_submatrix (E := M.Edge) (amplify β.Edge y) (fun _ => prolongAssoc.symm)
    (fun _ => Equiv.refl _) u
  refine (submatrix_mul_eq (amplify_mul_amplify_mul_exchange (exchange (K.Path n) α.matrix) y u)
    prolongAssoc.symm (prolongCongr fun _ => prolongAssoc.symm)).trans
      (congrArg₂ (· * ·) (α.exchange_prod β u).symm h.symm)

end Connection

end Published5
