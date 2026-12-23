import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicPrimes

/-!
# The operators of a slice

On a smooth scheme with coordinates a slice is the set of zeros of some of the coordinates. The
coordinates which vanish on the slice and the derivations along it, up to constants, commute.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.sliceOperator`: the operators, with `commute_sliceOperator`.
* `SatakeTheory.CoarseFunctor.sliceOperator_comp`: their restrictions to slices.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory.CoarseFunctor

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

open Classical in
/-- The coordinates which vanish on the slice and the twisted derivations along it. -/
def sliceOperator (s : Set (Fin n)) (a : Fin n → k) (i : Fin n) : differentialOperators k R :=
  if i ∈ s then c.derivOperator i - algebraMap k _ (a i) else mulOperator (c.coord i)

/-- Their action on a module. -/
abbrev sliceEnd (s : Set (Fin n)) (a : Fin n → k) (M : ModuleCat.{u} (differentialOperators k R))
    (i : Fin n) : Module.End ℤ M :=
  Module.toModuleEnd ℤ M (sliceOperator c s a i)

variable {c}

theorem sliceOperator_of_mem {s : Set (Fin n)} {a : Fin n → k} {i : Fin n} (hi : i ∈ s) :
    sliceOperator c s a i = c.derivOperator i - algebraMap k _ (a i) :=
  if_pos hi

theorem sliceOperator_of_notMem {s : Set (Fin n)} {a : Fin n → k} {i : Fin n} (hi : i ∉ s) :
    sliceOperator c s a i = mulOperator (c.coord i) :=
  if_neg hi

/-- The operators of a slice commute. -/
theorem commute_sliceOperator (s : Set (Fin n)) (a : Fin n → k) (i j : Fin n) :
    Commute (sliceOperator c s a i) (sliceOperator c s a j) := by
  classical
  have hk (b : k) (P : differentialOperators k R) : Commute (algebraMap k _ b) P :=
    Algebra.commute_algebraMap_left b P
  have h {i j : Fin n} (hi : i ∈ s) (hj : j ∉ s) :
      Commute (c.derivOperator i - algebraMap k _ (a i)) (mulOperator (c.coord j)) := by
    have h1 : Commute (c.derivOperator i) (mulOperator (c.coord j)) :=
      Subtype.ext (LinearMap.ext fun r => by
        change c.deriv i (c.coord j * r) = c.coord j * c.deriv i r
        rw [Derivation.leibniz, c.deriv_coord, if_neg (ne_of_mem_of_not_mem hi hj), smul_zero,
          add_zero, smul_eq_mul])
    exact Commute.sub_left (R := differentialOperators k R) h1 (hk _ _)
  unfold sliceOperator
  split_ifs with hi hj hj
  · exact Commute.sub_left (R := differentialOperators k R) (Commute.sub_right
      (R := differentialOperators k R) (c.derivOperator_commute i j) (hk _ _).symm) (hk _ _)
  · exact h hi hj
  · exact (h hj hi).symm
  · exact (Commute.all _ _).map mulOperator

variable {A : Type u} [CommRing A] [Algebra k A] {m : ℕ} {c' : CoordinateSystem k A (Fin m)}
  {f : R →ₐ[k] A} {σ : Fin m ↪ Fin n}

/-- The derivations along a slice restrict to it. -/
theorem deriv_slice (h0 : ∀ l ∉ Set.range σ, f (c.coord l) = 0)
    (hc' : ∀ i, c'.coord i = f (c.coord (σ i))) (i : Fin m) (r : R) :
    c'.deriv i (f r) = f (c.deriv (σ i) r) := by
  classical
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  refine (c.deriv_algebraMap (c'.deriv i) r).trans ?_
  have h (l : Fin n) : c'.deriv i (algebraMap R A (c.coord l)) = if σ i = l then 1 else 0 := by
    by_cases hl : l ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hl
      refine (congrArg (c'.deriv i) (hc' j).symm).trans ((c'.deriv_coord i j).trans ?_)
      simp only [σ.injective.eq_iff]
    · rw [if_neg fun h => hl ⟨i, h⟩]
      exact (congrArg (c'.deriv i) (h0 l hl)).trans (map_zero _)
  simp only [h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact (Algebra.algebraMap_eq_smul_one _).symm

/-- **The operators of a slice restrict to those of its slices.** -/
theorem sliceOperator_comp (h0 : ∀ l ∉ Set.range σ, f (c.coord l) = 0)
    (hc' : ∀ i, c'.coord i = f (c.coord (σ i))) {s : Set (Fin n)} {s' : Set (Fin m)}
    (hs : ∀ i, σ i ∈ s ↔ i ∈ s') {a : Fin n → k} {a' : Fin m → k} (ha : ∀ i, a (σ i) = a' i)
    (i : Fin m) (r : R) : (sliceOperator c' s' a' i : Module.End k A) (f r) =
      f ((sliceOperator c s a (σ i) : Module.End k R) r) := by
  by_cases hi : i ∈ s'
  · rw [sliceOperator_of_mem hi, sliceOperator_of_mem ((hs i).2 hi)]
    change c'.deriv i (f r) - a' i • f r = f (c.deriv (σ i) r - a (σ i) • r)
    rw [map_sub, map_smul, deriv_slice h0 hc', ha]
  · rw [sliceOperator_of_notMem hi, sliceOperator_of_notMem fun h => hi ((hs i).1 h),
      mulOperator_apply, mulOperator_apply, map_mul, hc']

end SatakeTheory.CoarseFunctor

end
