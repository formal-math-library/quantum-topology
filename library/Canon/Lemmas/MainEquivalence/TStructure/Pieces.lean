import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees

/-!
# Objects without homology that are built from pieces

Let an object be built from finitely many pieces, and let a homological functor vanish at all its
shifts.  If the functor vanishes at all pieces below one degree, it vanishes at the first piece in
this degree, too.

## Main results

* `SatakeTheory.MainEquivalence.isZero_shift_of_pieces`
* `SatakeTheory.MainEquivalence.isZero_shift_of_graded_pieces`: the case of pieces in increasing
  degrees.
-/

universe v v' u

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated ZeroObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The first piece of an object without homology** lies in higher degrees than the bound of all
pieces. -/
theorem isZero_shift_of_pieces {G : C ⥤ AddCommGrpCat.{v'}} [G.IsHomological] {S R : ℕ → C} {n : ℕ}
    (hn : IsZero (R (n + 1))) (hR : ∀ i ≤ n, ∃ (f : S i ⟶ R i) (g : R i ⟶ R (i + 1)) (h : _),
      Triangle.mk f g h ∈ distTriang C) (h₀ : ∀ m : ℤ, IsZero (G.obj ((R 0)⟦m⟧))) {a : ℤ}
    (hS : ∀ i ≤ n, ∀ m < a, IsZero (G.obj ((S i)⟦m⟧))) {m : ℤ} (hm : m ≤ a) :
    IsZero (G.obj ((S 0)⟦m⟧)) := by
  have key (j i : ℕ) (hij : j + i = n + 1) (m : ℤ) (hm : m < a) : IsZero (G.obj ((R i)⟦m⟧)) := by
    induction j generalizing i with
    | zero =>
      obtain rfl : i = n + 1 := by lia
      exact (shiftFunctor C m ⋙ G).map_isZero hn
    | succ j ih =>
      obtain ⟨f, g, h, hT⟩ := hR i (by lia)
      exact ((isHomological_shift G m).exact _ hT).isZero_X₂ ((hS i (by lia) m hm).eq_of_src _ _)
        ((ih (i + 1) (by lia)).eq_of_tgt _ _)
  obtain ⟨f, g, h, hT⟩ := hR 0 n.zero_le
  have h₁ : IsZero (G.obj (((R 1)⟦(-1 : ℤ)⟧)⟦m⟧)) :=
    (key n 1 rfl (-1 + m) (by lia)).of_iso (G.mapIso ((shiftFunctorAdd C (-1 : ℤ) m).app _).symm)
  exact ((isHomological_shift G m).exact _ (inv_rot_of_distTriang _ hT)).isZero_X₂
    (h₁.eq_of_src _ _) ((h₀ m).eq_of_tgt _ _)

/-- **The first piece of an object without homology**, when the pieces are translates by increasing
numbers of objects with one bound. -/
theorem isZero_shift_of_graded_pieces {G : C ⥤ AddCommGrpCat.{v'}} [G.IsHomological] {A R : ℕ → C}
    {n : ℕ} {d : ℤ} (hn : IsZero (R (n + 1))) (hR : ∀ i ≤ n, ∃ (f : (A i)⟦d - i⟧ ⟶ R i)
      (g : R i ⟶ R (i + 1)) (h : _), Triangle.mk f g h ∈ distTriang C)
    (h₀ : ∀ m : ℤ, IsZero (G.obj ((R 0)⟦m⟧))) {a : ℤ}
    (hA : ∀ i ≤ n, ∀ m < a, IsZero (G.obj ((A i)⟦m⟧))) {m : ℤ} (hm : m ≤ a) :
    IsZero (G.obj ((A 0)⟦m⟧)) := by
  have e {i : ℕ} {p q : ℤ} (h : d - i + p = q) :
      G.obj ((A i)⟦q⟧) ≅ G.obj (((A i)⟦d - i⟧)⟦p⟧) :=
    G.mapIso ((shiftFunctorAdd' C _ _ _ h).app (A i))
  exact (isZero_shift_of_pieces (a := a - d) (m := m - d) hn hR h₀
    (fun i hi p hp => (hA i hi _ (by lia)).of_iso (e rfl).symm) (by lia)).of_iso (e (by simp))

end SatakeTheory.MainEquivalence
