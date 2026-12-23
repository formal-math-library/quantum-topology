import Canon.Lemmas.MainEquivalence.Levi.Sections
import Canon.Lemmas.MainEquivalence.Reduction.TriangularCohomology
import Canon.Lemmas.SatakeTheory.Parabolic.Filtration

/-!
# The first cohomology of the bundles of an attractor

Let `P` be the attractor of a one-parameter group `l` of automorphisms of an affine group in
characteristic zero, and `M` the subgroup of fixed points. In a basis of weight vectors a
representation of `P` is triangular with the matrix of `M` on the diagonal. So its bundles have no
first cohomology if those of `M` have none.

## Main results

* `SatakeTheory.Parabolic.IsContraction.exists_isTriangular`: groups that are contracted.
* `SatakeTheory.Parabolic.isTriangular_attractor`: the matrix.
* `SatakeTheory.Parabolic.surjective_cech_of_levi`: the cohomology.
-/

noncomputable section

universe u

open PositiveGradedBialgebra LanglandsSpectral ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace SatakeTheory.Parabolic

/-- The matrix of a representation of a group that is contracted is triangular in a basis of weight
vectors, with the matrix of the fixed points on the diagonal. -/
theorem IsContraction.exists_isTriangular {k K L X : Type u} [Field k] [CommRing K]
    [HopfAlgebra k K] [CommRing L] [HopfAlgebra k L] [AddCommGroup X] {T : CharacterAction k K X}
    {l : X →+ ℤ} {r : L →ₐc[k] K} {i : K →ₐc[k] L} (h : IsContraction T l r i) {n : ℕ}
    {x : Fin n → X} {c : Fin n → Fin n → K} (hc : FDComod.IsComatrix (k := k) c)
    (hx : ∀ a b, c a b ∈ T.grading (x a - x b)) :
    ∃ deg : Fin n → ℕ, IsTriangular i deg c fun a b ↦ r (i (c a b)) := by
  obtain ⟨N, hN⟩ := Finite.exists_le fun a ↦ l (x a)
  have hl (a b : Fin n) : l (x a - x b) = l (x a) - l (x b) := map_sub l _ _
  refine ⟨fun a ↦ (N - l (x a)).toNat, hc, isComatrix_comp r (isComatrix_comp i hc),
    fun {a b} hab ↦ h.eq_zero_of_neg ?_ (hx a b),
    fun {a b} hab ↦ (h.apply_apply_of_eq_zero ?_ (hx a b)).symm,
    fun {a b} hab ↦ (congrArg r (h.apply_eq_zero ?_ (hx a b))).trans (map_zero r),
    fun a b ↦ (h.apply_apply _).symm⟩
  all_goals
    have := hN a
    have := hN b
    rw [hl]
    omega

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {T : CharacterAction k H X} {l : X →+ ℤ} {n : ℕ} {x : Fin n → X} {a : Fin n → Fin n → H}
  (ha : ∀ i j, a i j ∈ T.grading (x i - x j))
  (hc : FDComod.IsComatrix (k := k) fun i j ↦ Ideal.Quotient.mk (attractorIdeal T l) (a i j))
include ha hc

/-- The matrix of a representation in a basis of weight vectors is triangular on an attractor, with
the matrix of the fixed subgroup on the diagonal. -/
theorem isTriangular_attractor : ∃ deg : Fin n → ℕ,
    IsTriangular (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)) deg
      (fun i j ↦ Ideal.Quotient.mk (attractorIdeal T l) (a i j))
      fun i j ↦ leviHom T l (Ideal.Quotient.mk (fixedIdeal T l) (a i j)) :=
  (isContraction_attractor T l).exists_isTriangular hc fun i j ↦ mk_mem_grading _ (ha i j)

/-- **Bundles of an attractor** have no first cohomology if those of the fixed subgroup have
none. -/
theorem surjective_cech_of_levi [CharZero k] [Algebra.FiniteType k H] {C : TwoChartCurve k}
    {R : Type u} [CommRing R] [Algebra k R] {V : TwoChartTorsor (H ⧸ fixedIdeal T l) C R}
    {E : TwoChartTorsor (H ⧸ attractorIdeal T l) C R} (v : FamilyAlong (leviHom T l) V E) (m : ℤ)
    (h : Function.Surjective
      (V.cech (fun i j ↦ Ideal.Quotient.mk (fixedIdeal T l) (a i j)) m)) :
    Function.Surjective
      (E.cech (fun i j ↦ Ideal.Quotient.mk (attractorIdeal T l) (a i j)) m) := by
  obtain ⟨deg, hd⟩ := isTriangular_attractor ha hc
  obtain ⟨σ₀, -⟩ := exists_homAlong_comp_eq_id T v.hom₀
  obtain ⟨σ₁, -⟩ := exists_homAlong_comp_eq_id T v.hom₁
  exact hd.surjective_cech σ₀ σ₁ ((v.surjective_cech_iff (isComatrix_comp
    (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l)) hc) m).2 h)

end SatakeTheory.Parabolic

end
