import Canon.QuantumTeichmuller.InnerChekhovFock
import Canon.Lemmas.QuantumTorus.NotUnit
import Canon.Lemmas.QuantumTorus.NonnegativePart

/-!
# Laurent polynomials in the generators of the inner edges

The Chekhov–Fock algebra on the inner edges of an ideal triangulation sits in its fraction
algebra as the range of `Skein.QuantumTorus.toFractionField`: the Laurent polynomials in the
generators.  The generators and their inverses are Laurent polynomials; the fractions
`(1 + c • Y i)⁻¹` and `(1 + c • (Y i)⁻¹)⁻¹ * Y h` of the coordinate changes are not.

## Main results

* `FareySet.IdealTriangulation.innerFractionGen_mem_range`,
  `FareySet.IdealTriangulation.inv_innerFractionGen_mem_range`: the generators and their
  inverses.
* `FareySet.IdealTriangulation.inv_one_add_smul_innerFractionGen_notMem_range`,
  `FareySet.IdealTriangulation.inv_one_add_smul_inv_innerFractionGen_mul_notMem_range`,
  `FareySet.IdealTriangulation.inv_mul_mul_innerFractionGen_notMem_range`: fractions with a
  binomial in the denominator.
* `FareySet.IdealTriangulation.inv_innerFractionGen_notMem_adjoin`: the inverse of a generator
  is not a polynomial in the generators.
-/

namespace FareySet

namespace IdealTriangulation

open Skein Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (i : ι)
  (hi : T.IsInnerEdge i)

/-- The generator of an inner edge is an element of the Chekhov–Fock algebra. -/
theorem innerFractionGen_mem_range :
    T.innerFractionGen κ i hi ∈ (toFractionField κ T.edgeFormInner).range :=
  ⟨InnerChekhovFock.gen κ T i hi, rfl⟩

/-- The inverse of the generator of an inner edge is a multiple of the basis vector of the
opposite weight. -/
theorem inv_innerFractionGen_eq :
    (T.innerFractionGen κ i hi)⁻¹ =
      ((κ ^ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1) (Pi.single ⟨i, hi⟩ 1) : Rˣ) : R) •
        toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (-Pi.single ⟨i, hi⟩ 1)) :=
  FractionField.inv_toFractionField_e _

/-- The inverse of the generator of an inner edge is an element of the Chekhov–Fock algebra. -/
theorem inv_innerFractionGen_mem_range :
    (T.innerFractionGen κ i hi)⁻¹ ∈ (toFractionField κ T.edgeFormInner).range := by
  rw [inv_innerFractionGen_eq]
  exact (toFractionField κ T.edgeFormInner).range.smul_mem ⟨_, rfl⟩ _

/-- The inverse of a binomial `1 + c • Y i` with `c ≠ 0` is not a Laurent polynomial in the
generators. -/
theorem inv_one_add_smul_innerFractionGen_notMem_range {c : R} (hc : c ≠ 0) :
    (1 + c • T.innerFractionGen κ i hi)⁻¹ ∉ (toFractionField κ T.edgeFormInner).range := by
  have key := FractionField.inv_toFractionField_mul_notMem_range (q := κ)
    (ω := T.edgeFormInner) hc (a := Pi.single ⟨i, hi⟩ 1)
    (Pi.evalAddMonoidHom (fun _ : {i : ι // T.IsInnerEdge i} => ℤ) ⟨i, hi⟩) (by simp)
    (one_ne_zero (α := T.InnerChekhovFock R κ)) isUnit_one
  rw [mul_one, map_one, mul_one, map_add, map_one, map_smul] at key
  exact key

/-- The fraction `(1 + c • (Y i)⁻¹)⁻¹ * Y h` with `c ≠ 0` is not a Laurent polynomial in the
generators. -/
theorem inv_one_add_smul_inv_innerFractionGen_mul_notMem_range {c : R} (hc : c ≠ 0) (h : ι)
    (hh : T.IsInnerEdge h) :
    (1 + c • (T.innerFractionGen κ i hi)⁻¹)⁻¹ * T.innerFractionGen κ h hh ∉
      (toFractionField κ T.edgeFormInner).range := by
  have key := FractionField.inv_toFractionField_mul_notMem_range (q := κ)
    (ω := T.edgeFormInner) (mul_ne_zero hc (Units.ne_zero
      (κ ^ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1) (Pi.single ⟨i, hi⟩ 1))))
    (a := -Pi.single ⟨i, hi⟩ 1)
    (Pi.evalAddMonoidHom (fun _ : {i : ι // T.IsInnerEdge i} => ℤ) ⟨i, hi⟩) (by simp)
    (one_ne_zero (α := T.InnerChekhovFock R κ)) (isUnit_e (Pi.single ⟨h, hh⟩ 1))
  rw [mul_one, map_add, map_one, map_smul, mul_smul, ← inv_innerFractionGen_eq] at key
  exact key

/-- The fraction `((1 + c • (Y i)⁻¹) * (1 + c' • (Y i)⁻¹))⁻¹ * Y h` with `c ≠ 0` is not a
Laurent polynomial in the generators. -/
theorem inv_mul_mul_innerFractionGen_notMem_range {c : R} (hc : c ≠ 0) (c' : R) (h : ι)
    (hh : T.IsInnerEdge h) :
    ((1 + c • (T.innerFractionGen κ i hi)⁻¹) * (1 + c' • (T.innerFractionGen κ i hi)⁻¹))⁻¹ *
        T.innerFractionGen κ h hh ∉ (toFractionField κ T.edgeFormInner).range := by
  have ha : (-Pi.single ⟨i, hi⟩ 1 : {i : ι // T.IsInnerEdge i} → ℤ) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨i, hi⟩
    simp at h1
  have key := FractionField.inv_toFractionField_mul_notMem_range (q := κ)
    (ω := T.edgeFormInner) (mul_ne_zero hc (Units.ne_zero
      (κ ^ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1) (Pi.single ⟨i, hi⟩ 1))))
    (a := -Pi.single ⟨i, hi⟩ 1)
    (Pi.evalAddMonoidHom (fun _ : {i : ι // T.IsInnerEdge i} => ℤ) ⟨i, hi⟩) (by simp)
    (one_add_smul_e_ne_zero (q := κ) (ω := T.edgeFormInner)
      (c' * ((κ ^ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1) (Pi.single ⟨i, hi⟩ 1) : Rˣ) : R)) ha)
    (isUnit_e (Pi.single ⟨h, hh⟩ 1))
  rw [map_mul, map_add, map_one, map_smul, mul_smul, ← inv_innerFractionGen_eq, map_add,
    map_one, map_smul, mul_smul, ← inv_innerFractionGen_eq] at key
  exact key

/-- The inverse of the generator of an inner edge is not a polynomial in the generators: it does
not lie in the subalgebra of the fraction algebra generated by the generators of the inner
edges. -/
theorem inv_innerFractionGen_notMem_adjoin :
    (T.innerFractionGen κ i hi)⁻¹ ∉ Algebra.adjoin R
      {y : FractionField R κ T.edgeFormInner |
        ∃ (j : ι) (hj : T.IsInnerEdge j), y = T.innerFractionGen κ j hj} := by
  intro hmem
  have hle : Algebra.adjoin R {y : FractionField R κ T.edgeFormInner |
        ∃ (j : ι) (hj : T.IsInnerEdge j), y = T.innerFractionGen κ j hj} ≤
      (Algebra.adjoin R (e κ T.edgeFormInner ''
        Set.range fun j : {j : ι // T.IsInnerEdge j} => Pi.single j (1 : ℤ))).map
          (toFractionField κ T.edgeFormInner) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, Algebra.subset_adjoin ⟨_, ⟨⟨j, hj⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨P, hP, hPeq⟩ := hle hmem
  change toFractionField κ T.edgeFormInner P = _ at hPeq
  rw [inv_innerFractionGen_eq] at hPeq
  have hPeq' : P = ((κ ^ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1) (Pi.single ⟨i, hi⟩ 1) : Rˣ) : R) •
      e κ T.edgeFormInner (-Pi.single ⟨i, hi⟩ 1) := by
    apply toFractionField_injective
    rw [map_smul]
    exact hPeq
  refine e_notMem_adjoin (q := κ) (ω := T.edgeFormInner)
    (Pi.evalAddMonoidHom (fun _ : {i : ι // T.IsInnerEdge i} => ℤ) ⟨i, hi⟩)
    (s := Set.range fun j : {j : ι // T.IsInnerEdge j} => Pi.single j (1 : ℤ))
    (b := -Pi.single ⟨i, hi⟩ 1) ?_ (by simp) ?_
  · rintro _ ⟨j, rfl⟩
    change 0 ≤ (Pi.single j (1 : ℤ) : {j : ι // T.IsInnerEdge j} → ℤ) ⟨i, hi⟩
    rw [Pi.single_apply]
    split_ifs <;> decide
  · have h2 := Subalgebra.smul_mem _ hP
      ((κ ^ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1) (Pi.single ⟨i, hi⟩ 1))⁻¹ : Rˣ).1
    rwa [hPeq', smul_smul, Units.inv_mul, one_smul] at h2

end IdealTriangulation

end FareySet
