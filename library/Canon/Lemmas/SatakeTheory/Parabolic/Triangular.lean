import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Monomial
import Canon.Lemmas.SatakeTheory.Parabolic.Filtration
import Canon.Lemmas.SatakeTheory.Parabolic.Standard
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Parabolic subgroups by triangular matrices

In a representation with a weight basis, the points of the attractor of a coweight are those with
block triangular matrices.  So are those of a Borel subgroup.

## Main results

* `SatakeTheory.Parabolic.forall_attractorIdeal_iff_mat`
* `HopfAlgebra.BorelTorus.forall_borel_iff`
-/

universe u

open HopfAlgebra PositiveGradedBialgebra Matrix

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)

/-- The degrees of the coefficients of a representation. -/
theorem c_mem_grading (i j : Fin n) : V.c i j ∈ (innerAction T).grading (V.χ i - V.χ j) := by
  let g := CharacterAction.genericPoint (k := k) (H := H) (X := X)
  let t := torusPoint (T : H →ₐ[k] AddMonoidAlgebra k X) (AddMonoidAlgebra.of H X)
  have ht : V.mat t = diagonal fun i ↦ AddMonoidAlgebra.of H X (.ofAdd (V.χ i)) := by
    refine Matrix.ext fun i j ↦ ?_
    change AddMonoidAlgebra.lift k (AddMonoidAlgebra H X) X _ (T (V.c i j)) = _
    rw [V.torus_c, diagonal_apply]
    split_ifs
    · rw [AddMonoidAlgebra.lift_single, one_smul]
    · rw [map_zero]
  have h : V.mat (t * g * t⁻¹) * V.mat t = V.mat t * V.mat g := by
    rw [← V.mat_mul, ← V.mat_mul, inv_mul_cancel_right]
  have h2 := congrFun (congrFun h i) j
  rw [ht, mul_diagonal, diagonal_mul] at h2
  have h3 := congrArg (· * AddMonoidAlgebra.single (-V.χ j) (1 : H)) h2
  change V.mat (t * g * t⁻¹) i j * AddMonoidAlgebra.single (V.χ j) 1 * _ =
    AddMonoidAlgebra.single (V.χ i) 1 * AddMonoidAlgebra.single 0 (V.c i j) * _ at h3
  rw [mul_assoc, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def,
    mul_one, add_zero, one_mul, mul_one, ← sub_eq_add_neg] at h3
  exact h3

/-- **Points of an attractor have block triangular matrices**, and conversely. -/
theorem forall_attractorIdeal_iff_mat (l : X →+ ℤ) {R : Type u} [CommRing R] [Algebra k R]
    (g : Points k H R) : (∀ a ∈ attractorIdeal (innerAction T) l, pointHom g a = 0) ↔
      ∀ i j, l (V.χ i) < l (V.χ j) → V.mat g i j = 0 := by
  refine ⟨fun h i j hij ↦ h _ (Ideal.subset_span ⟨_, ?_, c_mem_grading V i j⟩), fun h ↦ ?_⟩
  · rw [map_sub]
    omega
  have hinv : BlockTriangular (V.mat g⁻¹) (OrderDual.toDual ∘ l ∘ V.χ) := by
    let _ : Invertible (V.mat g) := ⟨_, V.mat_inv_mul g, V.mat_mul_inv g⟩
    have h1 := blockTriangular_inv_of_blockTriangular (M := V.mat g)
      (b := OrderDual.toDual ∘ l ∘ V.χ) fun i j hij ↦ h i j hij
    rwa [← invOf_eq_nonsing_inv] at h1
  let S := (Polynomial.toLaurentAlg (R := R)).range.restrictScalars k
  have key {x : X} {a : H} (ha : a ∈ (innerAction T).grading x) (h0 : l x < 0 → pointHom g a = 0) :
      pointHom (orbit (innerAction T) l g) a ∈ S := by
    rw [pointHom_orbit_of_mem _ l g ha]
    rcases lt_or_ge (l x) 0 with hx | hx
    · rw [h0 hx, map_zero, zero_mul]
      exact S.zero_mem
    · exact ⟨Polynomial.monomial (l x).toNat (pointHom g a),
        (Polynomial.toLaurent_C_mul_T _ _).trans (by rw [Int.toNat_of_nonneg hx])⟩
  have hle := V.adjoin_eq_top.ge.trans (Algebra.adjoin_le
    (S := S.comap (pointHom (orbit (innerAction T) l g))) ?_)
  · exact (forall_attractorIdeal_iff _ l g).2 fun a ↦ hle (Algebra.mem_top (x := a))
  rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
  · refine key (c_mem_grading V i j) fun hij ↦ h i j ?_
    rwa [map_sub, sub_neg] at hij
  · refine key (antipode_mem_grading _ (c_mem_grading V i j)) fun hij ↦ ?_
    rw [map_sub, sub_neg] at hij
    exact (V.mat_inv_apply g i j).symm.trans (hinv hij)

end SatakeTheory.Parabolic

open SatakeTheory.Parabolic

/-- **The Borel subgroup, by triangular matrices**: it is the attractor of every regular dominant
coweight. -/
theorem HopfAlgebra.BorelTorus.forall_borel_iff {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {ι X : Type u} [Finite ι] [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} {n : ℕ}
    {P : BorelTorus k H X} (F : RootDecomposition P.torus D.P) (hb : P.borel = F.borelIdeal b)
    (hD : D.torus = P.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x) (V : WeightRep D.torus n)
    {r : X →+ ℤ} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {R : Type u} [CommRing R] [Algebra k R]
    (g : H →ₐ[k] R) :
    (∀ a ∈ P.borel, g a = 0) ↔ ∀ i j, V.exps r i < V.exps r j → g (V.c i j) = 0 := by
  have h : P.borel = attractorIdeal (innerAction D.torus) r := by
    have hr' {i} (hi : b.IsPos i) : 0 < r (D.P.root i) := (hr i hi).trans_eq (hev _ _)
    let := D.P.indexNeg
    rw [hb, hD]
    refine (attractorIdeal_eq_borelIdeal F r fun i ↦ ⟨fun hi ↦ (hr' hi).le, fun hi ↦ ?_⟩).symm
    by_contra h
    have h1 := hr' ((RootPairing.Base.IsPos.neg_iff_not b i).2 h)
    rw [show D.P.root (-i) = -D.P.root i by simp, map_neg] at h1
    omega
  rw [h]
  refine (forall_attractorIdeal_iff_mat V r (Points.ofAlgHom k H g)).trans ?_
  simp only [WeightRep.exps, hev]
  rfl
