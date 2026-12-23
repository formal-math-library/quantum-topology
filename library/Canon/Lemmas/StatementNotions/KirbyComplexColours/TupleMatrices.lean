/-
Functors additive in each variable on tuples of formal sums, as matrices.
-/
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Additive
import Canon.Lemmas.StatementNotions.KirbyComplexColours.GradedMatrices

/-!
# Tuples of formal sums as one formal sum

A functor additive in each variable sends a tuple of formal sums to the formal sum of its values
at the tuples of summands, and a tuple of matrices to the matrix of its values at the tuples of
entries.  For summands with degrees this adds the degrees.

## Main definitions

* `FoamCat.KirbyComplexes.tupleMatrix`: the functor of tuples of formal sums.
* `FoamCat.KirbyComplexes.gradedTuple`: the same on formal sums with degrees.
* `FoamCat.KirbyComplexes.tupleDeg`: the degree of a tuple of summands.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

variable {r : ℕ} {C : Type u} [Category.{v} C] [Preadditive C]
  {E : Type u'} [Category.{v'} E] [Preadditive E]

/-- A functor additive in each entry takes an integral multiple out of an entry. -/
theorem AdditiveInEach.map_update_zsmul {F : (Fin r → C) ⥤ E} (hF : AdditiveInEach F)
    {A B : Fin r → C} (f : A ⟶ B) (i : Fin r) (n : ℤ) (g : A i ⟶ B i) :
    F.map (Function.update f i (n • g)) = n • F.map (Function.update f i g) :=
  map_zsmul (AddMonoidHom.mk' (fun g => F.map (Function.update f i g)) (hF f i)) n g

namespace KirbyComplexes

variable {Φ : (Fin r → C) ⥤ E}

/-- **A functor additive in each variable on tuples of formal sums**, with values in formal
sums. -/
def tupleMatrix (hΦ : AdditiveInEach Φ) : (Fin r → Mat_ C) ⥤ Mat_ E where
  obj M :=
    { ι := summands M
      X := fun s => Φ.obj (summand M s) }
  map {M N} f := fun s t => Φ.map (fun j => f j (s j) (t j) : summand M s ⟶ summand N t)
  map_id M := by
    classical
    let T : Mat_ E := { ι := summands M, X := fun s => Φ.obj (summand M s) }
    refine Mat_.hom_ext _ _ fun s t => ?_
    by_cases h : s = t
    · subst h
      refine (congrArg Φ.map ?_).trans ((Φ.map_id _).trans (Mat_.id_apply_self T s).symm)
      funext j
      exact Mat_.id_apply_self _ _
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      exact (hΦ.map_eq_zero _ j (Mat_.id_apply_of_ne _ _ _ hj)).trans
        (Mat_.id_apply_of_ne T s t h).symm
  map_comp {L M N} f g := by
    refine Mat_.hom_ext _ _ fun s t => ?_
    refine (congrArg Φ.map (funext fun j => Mat_.comp_apply _ _ _ _)).trans ?_
    refine (hΦ.map_sum (A := summand L s) (B := summand N t)
      fun j a => f j (s j) a ≫ g j a (t j)).trans ?_
    exact Finset.sum_congr rfl fun u _ => Φ.map_comp
      (fun j => f j (s j) (u j) : summand L s ⟶ summand M u) fun j => g j (u j) (t j)

/-- The functor of formal sums is additive in each variable. -/
theorem additiveInEach_tupleMatrix (hΦ : AdditiveInEach Φ) :
    AdditiveInEach (tupleMatrix hΦ) := by
  intro M N f i g h
  have key : ∀ (x : M i ⟶ N i) (s : summands M) (t : summands N),
      (fun j => Function.update f i x j (s j) (t j) : summand M s ⟶ summand N t) =
        Function.update (fun j => f j (s j) (t j) : summand M s ⟶ summand N t) i
          (x (s i) (t i)) := by
    intro x s t
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  refine Mat_.hom_ext _ _ fun (s : summands M) (t : summands N) => ?_
  show Φ.map _ = Φ.map _ + Φ.map _
  rw [key, key, key]
  exact hΦ _ i _ _

/-- The degree of a tuple of summands: the sum of their degrees. -/
def tupleDeg (O : Fin r → GradedMat C) (s : summands fun j => (O j).mat) : ℤ :=
  ∑ j, (O j).deg (s j)

/-- The functor on tuples of formal sums with degrees. -/
abbrev gradedTuple (hΦ : AdditiveInEach Φ) : (Fin r → GradedMat C) ⥤ Mat_ E :=
  Functor.pi (fun _ : Fin r => toMat (V := C)) ⋙ tupleMatrix hΦ

/-- Matrices of given degrees give a matrix that changes the degree of tuples by their sum. -/
theorem gradedTuple_map_eq_zero (hΦ : AdditiveInEach Φ) {O O' : Fin r → GradedMat C}
    (f : O ⟶ O') (c : Fin r → ℤ) (hf : ∀ j, IsOfDegree (f j) (c j))
    (s : summands fun j => (O j).mat) (t : summands fun j => (O' j).mat)
    (h : tupleDeg O' t ≠ tupleDeg O s + ∑ j, c j) : (gradedTuple hΦ).map f s t = 0 := by
  by_cases hall : ∀ j, (O' j).deg (t j) = (O j).deg (s j) + c j
  · refine absurd ?_ h
    rw [tupleDeg, tupleDeg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hall j
  · obtain ⟨j, hj⟩ := not_forall.1 hall
    exact hΦ.map_eq_zero _ j (hf j (s j) (t j) hj)

end KirbyComplexes

end FoamCat

end
