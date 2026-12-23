import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.MainEquivalence.OpenCell.Minors
import Canon.Lemmas.MainEquivalence.Regular.UnipotentMatrices

/-!
# Points of the unipotent radical

The unipotent radical of a Borel subgroup has unipotent matrices in the representations of the
group. So its points are products of root elements of positive roots.

## Main results

* `HopfAlgebra.CellDatum.subgroupPoints_radical_mem`
-/

noncomputable section

universe u

open Matrix PositiveGradedBialgebra

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base}

/-- **Points of the unipotent radical** are products of root elements of positive roots. -/
theorem subgroupPoints_radical_mem (hH : IsReductive k H) {P : BorelTorus k H Λ}
    (hD : D.torus = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {R : Type u}
    [CommRing R] [Algebra k R] (g : Points k (H ⧸ P.radical) R) :
    subgroupPoints P.radical g ∈ D.rootSubgroup {i | b.IsPos i} := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨n, -, V, -⟩ := exists_weightRep D.torus
  let T := CharacterAction.conjugation P.isNormalised_radical
  obtain ⟨-, -, -, -, h₀⟩ := P.exists_isPositiveGrading_radical hH
  have hA : IsPositiveGrading (D.level b) T.grading :=
    P.isPositiveGrading_radical fun x hx ↦ h₀ x fun h ↦ by
      rw [hb] at h
      obtain ⟨i, hi, rfl⟩ := h
      have hi : 0 < b.height i := hi
      rw [D.level_root] at hx
      omega
  -- the coefficients are homogeneous on the radical
  have hc (i j) : Ideal.Quotient.mk P.radical (V.c i j) ∈ T.grading (V.χ i - V.χ j) := by
    rw [CharacterAction.mem_grading]
    change V.mat (subgroupPoints P.radical (T.act (AddMonoidAlgebra.of _ Λ)
      CharacterAction.genericPoint)) i j = _
    rw [CharacterAction.subgroupPoints_act, ← hD, V.mat_mul, V.mat_mul, V.mat_torusPoint,
      V.mat_torusPoint_inv, mul_diagonal, diagonal_mul]
    change AddMonoidAlgebra.single (V.χ i) (1 : H ⧸ P.radical) * AddMonoidAlgebra.single 0
      (Ideal.Quotient.mk P.radical (V.c i j)) * AddMonoidAlgebra.single (-V.χ j) 1 = _
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, add_zero, one_mul,
      mul_one, sub_eq_add_neg]
  refine V.mem_rootSubgroup_of_mat_sub_one_mem b fun i j h ↦ ?_
  by_contra! hlt
  refine h ?_
  have hv : V.mat (subgroupPoints P.radical g) i j = pointHom g (Ideal.Quotient.mk _ (V.c i j)) :=
    rfl
  rw [Matrix.sub_apply, hv, sub_eq_zero]
  by_cases hij : V.χ i = V.χ j
  · obtain ⟨c, hc'⟩ := Submodule.mem_one.1 (hA.zero_le (by simpa [hij] using hc i j))
    have h₁ : c = if i = j then 1 else 0 := by
      have h := congrArg (Coalgebra.counit (R := k)) hc'
      rw [Bialgebra.counit_algebraMap] at h
      exact h.trans (V.isComatrix.2 i j)
    rw [← hc', AlgHom.commutes, h₁, Matrix.one_apply]
    split_ifs <;> simp
  · have h₁ : Ideal.Quotient.mk P.radical (V.c i j) = 0 := by
      have h := hc i j
      rwa [hA.eq_bot _ (sub_ne_zero.2 hij) (by rw [map_sub]; exact Int.lt_add_one_iff.1 hlt),
        Submodule.mem_bot] at h
    rw [h₁, map_zero, Matrix.one_apply_ne (by rintro rfl; exact hij rfl)]

end HopfAlgebra.CellDatum

end
