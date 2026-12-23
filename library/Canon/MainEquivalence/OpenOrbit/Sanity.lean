import Canon.Lemmas.RefinedNotions.OpenOrbit.PowerAction
import Canon.MainEquivalence.OpenOrbit
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Tests for open orbits

* The multiplicative group acts on the line by `t · x = t² x`.  The line without its origin is the
  orbit of `1`, and its stabiliser are the square roots of `1`.  The orbit map has no section over
  an open piece.
* The whole line is not the orbit of `1`.
* A point is not open in its first order neighbourhood.
* The stabiliser is determined by the point.
-/

noncomputable section

universe u

open MainEquivalence SatakeTheory.DerivedFoundations RefinedNotions.OpenOrbit Polynomial
open scoped TensorProduct

namespace MainEquivalence.OpenOrbitSanity

variable (k : Type u) [Field k]

/-- The line without its origin is the orbit of `1` under the squares of units, and the stabiliser
are the square roots of `1`. -/
theorem isOpenOrbit_square :
    IsOpenOrbit (powerAction k 2) (aeval 1) (rootsHom k 2) (Ideal.span {X}) :=
  isOpenOrbit_powerAction k 2

/-- There the orbit map has no section over an open piece of the line. -/
theorem not_exists_section_square {r : k[X]} (hr : r ≠ 0) :
    ¬ ∃ s : AddMonoidAlgebra k ℤ →ₐ[k] Localization.Away r,
      s.comp (orbitMap (powerAction k 2) (aeval 1)) =
        IsScalarTower.toAlgHom k k[X] (Localization.Away r) :=
  not_exists_section k 2 le_rfl hr

/-- The whole line is not the orbit of `1`: the origin is no multiple of it by a square. -/
theorem not_isOpenOrbit_square_top :
    ¬ IsOpenOrbit (powerAction k 2) (aeval 1) (rootsHom k 2) ⊤ := fun h => by
  have hp : (Ideal.span {(X : k[X])}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).2 prime_X
  obtain ⟨Q, hQ⟩ := h.mem_range (q := ⟨_, hp⟩) fun h' => hp.ne_top (top_le_iff.1 h')
  have hX : X ∈ (PrimeSpectrum.comap (orbitMap (powerAction k 2) (aeval 1)).toRingHom Q).asIdeal :=
    hQ ▸ Ideal.mem_span_singleton_self _
  have h₁ : AddMonoidAlgebra.single (2 : ℤ) (1 : k) ∈ Q.asIdeal := orbitMap_X k 2 ▸ hX
  refine Q.2.ne_top (Q.asIdeal.eq_top_of_isUnit_mem h₁ ?_)
  exact .of_mul_eq_one (.single (-2) 1) (by
    rw [AddMonoidAlgebra.single_mul_single]
    norm_num)

/-- The stabiliser is determined by the point. -/
theorem ker_eq {H R P P' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
    [CommRing P] [HopfAlgebra k P] [CommRing P'] [HopfAlgebra k P'] {c : AffineCoaction k H R}
    {v : R →ₐ[k] k} {π : H →ₐc[k] P} {π' : H →ₐc[k] P'} {I I' : Ideal R}
    (h : IsOpenOrbit c v π I) (h' : IsOpenOrbit c v π' I') :
    RingHom.ker (π : H →ₐ[k] P) = RingHom.ker (π' : H →ₐ[k] P') := by
  obtain ⟨p, hp⟩ := h.exists_comp_eq h'.comp_orbitMap
  obtain ⟨p', hp'⟩ := h'.exists_comp_eq h.comp_orbitMap
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · exact (DFunLike.congr_fun hp x).symm.trans ((congrArg p hx).trans (map_zero p))
  · exact (DFunLike.congr_fun hp' x).symm.trans ((congrArg p' hx).trans (map_zero p'))

/-- The trivial group acts on every affine scheme. -/
def trivialAction (R : Type u) [CommRing R] [Algebra k R] : AffineCoaction k k R where
  coact := Algebra.TensorProduct.includeRight
  counit_coact := AlgHom.ext fun r => by simp
  comul_coact := AlgHom.ext fun r => by simp [Algebra.TensorProduct.one_def]

/-- A point is not open in its first order neighbourhood. -/
theorem not_isOpenOrbit_dualNumber : ¬ IsOpenOrbit (trivialAction k (DualNumber k))
    (TrivSqZeroExt.fstHom k k k) (BialgHom.id k k) ⊤ := fun h => by
  let φ := orbitMap (trivialAction k (DualNumber k)) (TrivSqZeroExt.fstHom k k k)
  have hφ (r : DualNumber k) : φ r = r.fst := by simp [φ, orbitMap, translate, trivialAction]
  let _ : Algebra (DualNumber k) k := φ.toRingHom.toAlgebra
  have : Module.Flat (DualNumber k) k := h.flat_orbitMap
  obtain ⟨l, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (ι := Unit)
    (f := fun _ => (DualNumber.eps : DualNumber k)) (x := fun _ => (1 : k)) (by
      rw [Fintype.sum_unique, Algebra.smul_def]
      exact (mul_one _).trans ((hφ _).trans DualNumber.fst_eps))
  have h₁ (j) : a () j • y j = 0 := by
    have h₂ : (a () j).fst = 0 := by simpa [TrivSqZeroExt.ext_iff] using ha j
    rw [Algebra.smul_def]
    exact (congrArg (· * y j) ((hφ _).trans h₂)).trans (zero_mul _)
  exact one_ne_zero ((hy ()).trans (Finset.sum_eq_zero fun j _ => h₁ j))

end MainEquivalence.OpenOrbitSanity

end
