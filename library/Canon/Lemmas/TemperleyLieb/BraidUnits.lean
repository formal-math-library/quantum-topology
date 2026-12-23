/-
Braid relations between the elements `a + b eᵢ` of a Temperley–Lieb algebra.
-/
import Canon.Skein.TemperleyLieb.Basic
import Canon.GroupTheory.Coxeter.Basic

/-!
# Braid relations in a Temperley–Lieb algebra

Let `a b = 1` and let the loop value be `d = -a² - b²`.  Then `a + b x` is inverse to `b + a x`
when `x² = d x`, and two such elements `a + b x`, `a + b y` satisfy the braid relation when
moreover `x y x = x` and `y x y = y`.

* `TemperleyLieb.affine_mul_inverse`, `TemperleyLieb.affine_braid`: the two computations.
* `TemperleyLieb.e_sq`, `TemperleyLieb.e_triple`, `TemperleyLieb.e_comm`: the relations of the
  generators of the algebra.
* `CoxeterMatrix.braidRelationsHold_A`: a family indexed by a path satisfies the braid
  relations once distant members commute and neighbours braid.
-/

namespace TemperleyLieb

variable {R : Type*} [CommRing R]

/-- If `x² = d x` and `d = -a² - b²` with `a b = 1`, then `b + a x` is a right inverse of
`a + b x`. -/
theorem affine_mul_inverse {S : Type*} [Ring S] [Algebra R S] {a b d : R} {x : S}
    (hab : a * b = 1) (hd : d = -a ^ 2 - b ^ 2) (hx : x * x = d • x) :
    (a • 1 + b • x) * (b • 1 + a • x) = 1 := by
  subst hd
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hx]
  linear_combination (norm := module) hab • (1 : S) -
    ((a ^ 2 + b ^ 2) * hab) • x

/-- If moreover `y² = d y`, `x y x = x` and `y x y = y`, then `a + b x` and `a + b y` satisfy
the braid relation. -/
theorem affine_braid {S : Type*} [Ring S] [Algebra R S] {a b d : R} {x y : S} (hab : a * b = 1)
    (hd : d = -a ^ 2 - b ^ 2) (hx : x * x = d • x) (hy : y * y = d • y) (hxy : x * y * x = x)
    (hyx : y * x * y = y) :
    (a • 1 + b • x) * (a • 1 + b • y) * (a • 1 + b • x) =
      (a • 1 + b • y) * (a • 1 + b • x) * (a • 1 + b • y) := by
  subst hd
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hx, hy, hxy, hyx]
  linear_combination (norm := module) ((b * a ^ 2 + b ^ 3) * hab) • (y - x)

variable (δ : R) (n : ℕ)

/-- The square of a generator is the loop value times the generator. -/
theorem e_sq (i : Fin (n - 1)) : e R δ n i * e R δ n i = δ • e R δ n i := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel R δ n)
    (show Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R i) (δ • FreeAlgebra.ι R i) from
      Or.inl ⟨i, rfl, rfl⟩)
  rwa [map_mul, map_smul] at h

/-- A generator absorbs a neighbour standing between two copies of it. -/
theorem e_triple {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e R δ n i * e R δ n j * e R δ n i = e R δ n i := by
  have h' := RingQuot.mkAlgHom_rel R (s := Rel R δ n)
    (show Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R j * FreeAlgebra.ι R i)
      (FreeAlgebra.ι R i) from Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩))
  rwa [map_mul, map_mul] at h'

/-- Generators with distant indices commute. -/
theorem e_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    e R δ n i * e R δ n j = e R δ n j * e R δ n i := by
  have h' := RingQuot.mkAlgHom_rel R (s := Rel R δ n)
    (show Rel R δ n (FreeAlgebra.ι R i * FreeAlgebra.ι R j)
      (FreeAlgebra.ι R j * FreeAlgebra.ι R i) from Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩))
  rwa [map_mul, map_mul] at h'

end TemperleyLieb

namespace CoxeterMatrix

/-- A family indexed by `Fin m` satisfies the braid relations of type `A` as soon as members with
distant indices commute and neighbouring members braid. -/
theorem braidRelationsHold_A {m : ℕ} {G : Type*} [Monoid G] (f : Fin m → G)
    (far : ∀ i j : Fin m, (i : ℕ) + 2 ≤ j → f i * f j = f j * f i)
    (near : ∀ i j : Fin m, (i : ℕ) + 1 = j → f i * f j * f i = f j * f i * f j) :
    (CoxeterMatrix.A m).BraidRelationsHold f := by
  intro i j
  rcases eq_or_ne i j with rfl | hne
  · rfl
  have hv : (i : ℕ) ≠ j := Fin.val_ne_of_ne hne
  by_cases hadj : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j
  · have hij : CoxeterMatrix.A m i j = 3 := (if_neg hne).trans (if_pos hadj)
    have hji : CoxeterMatrix.A m j i = 3 := (if_neg hne.symm).trans (if_pos hadj.symm)
    simp only [CoxeterSystem.braidWord, hij, hji, CoxeterSystem.alternatingWord,
      List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    rcases hadj with h | h
    · exact near j i h
    · exact (near i j h).symm
  · have hij : CoxeterMatrix.A m i j = 2 := (if_neg hne).trans (if_neg hadj)
    have hji : CoxeterMatrix.A m j i = 2 :=
      (if_neg hne.symm).trans (if_neg fun h => hadj h.symm)
    simp only [CoxeterSystem.braidWord, hij, hji, CoxeterSystem.alternatingWord,
      List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rcases Nat.lt_or_gt_of_ne hv with h | h
    · exact far i j (by omega)
    · exact (far j i (by omega)).symm

end CoxeterMatrix
