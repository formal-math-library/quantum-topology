/-
Homotopy equivalent complexes over a polynomial ring in one variable have isomorphic homologies.
-/
import Canon.BorderedKnot.VHomology
import Canon.Lemmas.StatementNotions.BorderedKnot.HomotopyEquivalence

/-!
# Isomorphisms of the homology over one variable

A matrix over `F[v]` gives a linear map between the free modules on two homogeneous bases.  The
maps of a homotopy equivalence carry cycles to cycles and boundaries to boundaries and keep the
bidegrees, and they are inverse to each other on homology.

This file contains lemmas and an auxiliary definition for them only.

## Main results

* `BorderedKnot.BigradedVComplex.HomotopyEquivalent.exists_isHomologyIso`.
-/

namespace BorderedKnot.BigradedVComplex

open Polynomial

set_option maxSynthPendingDepth 3

attribute [local instance] Classical.propDecidable

variable {w : ℚ} {C C' C'' : BigradedVComplex w}

/-- The linear map with a given matrix in the bases of two complexes. -/
noncomputable def linearMap (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) :
    (C.Gen →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] C'.Gen →₀ (ZMod 2)[X] :=
  Finsupp.linearCombination (ZMod 2)[X] fun g => ∑ h, Finsupp.single h (P g h)

/-- The coordinates of the image under the map of a matrix. -/
theorem linearMap_apply (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) (v : C.Gen →₀ (ZMod 2)[X])
    (h : C'.Gen) : linearMap P v h = ∑ g, v g * P g h := by
  rw [linearMap, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single h, Finsupp.single_eq_same,
    smul_eq_mul]
  · exact fun k _ hk => Finsupp.single_eq_of_ne hk.symm
  · simp

/-- The differential is the map of its matrix. -/
theorem differential_eq_linearMap (C : BigradedVComplex w) : C.differential = linearMap C.matrix :=
  rfl

/-- The map of a product of matrices. -/
theorem linearMap_mul (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) (Q : Matrix C'.Gen C''.Gen (ZMod 2)[X])
    (v : C.Gen →₀ (ZMod 2)[X]) : linearMap (P * Q) v = linearMap Q (linearMap P v) := by
  ext1 k
  simp only [linearMap_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- The map of a sum of matrices. -/
theorem linearMap_add (P Q : Matrix C.Gen C'.Gen (ZMod 2)[X]) (v : C.Gen →₀ (ZMod 2)[X]) :
    linearMap (P + Q) v = linearMap P v + linearMap Q v := by
  ext1 k
  simp only [Finsupp.add_apply, linearMap_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- The map of the identity matrix. -/
theorem linearMap_one (v : C.Gen →₀ (ZMod 2)[X]) :
    linearMap (1 : Matrix C.Gen C.Gen (ZMod 2)[X]) v = v := by
  ext1 k
  simp [linearMap_apply, Matrix.one_apply]

/-- The map of a matrix of degree `e` moves the bidegree of a vector by `(e, 0)`. -/
theorem IsGradedMatrix.isHomogeneous {e : ℤ} {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix C C' e P) {v : C.Gen →₀ (ZMod 2)[X]} {d : ℤ} {s : ℚ}
    (hv : C.IsHomogeneous d s v) : C'.IsHomogeneous (d + e) s (linearMap P v) := by
  intro h n hn
  rw [linearMap_apply, finsetSum_coeff] at hn
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [coeff_mul] at hg
  obtain ⟨p, hp, hpq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨h1, h2⟩ := hv g p.1 (left_ne_zero_of_mul hpq)
  obtain ⟨h3, h4⟩ := hP g h p.2 (right_ne_zero_of_mul hpq)
  rw [← Finset.mem_antidiagonal.1 hp]
  push_cast
  exact ⟨by omega, by linarith⟩

/-- **Homotopy equivalent complexes have isomorphic homologies** as bigraded modules. -/
theorem HomotopyEquivalent.exists_isHomologyIso (h : HomotopyEquivalent C C') :
    ∃ e : C.homology ≃ₗ[(ZMod 2)[X]] C'.homology, IsHomologyIso e := by
  obtain ⟨P, Q, A, B, ⟨hP, hQ⟩, ⟨hA, hB⟩, ⟨gP, gQ⟩, -, -⟩ := h
  -- A graded matrix that commutes with the differentials acts on homology.
  have key : ∀ {D D' : BigradedVComplex w} (M : Matrix D.Gen D'.Gen (ZMod 2)[X]),
      D.matrix * M = M * D'.matrix → IsGradedMatrix D D' 0 M →
        ∃ F : D.homology →ₗ[(ZMod 2)[X]] D'.homology, ∀ z : D.cycles,
          ∃ hz : linearMap M z ∈ D'.cycles,
            F (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨linearMap M z, hz⟩ := by
    intro D D' M hM gM
    have hc : ∀ v, D'.differential (linearMap M v) = linearMap M (D.differential v) := fun v => by
      rw [differential_eq_linearMap, differential_eq_linearMap, ← linearMap_mul, ← linearMap_mul,
        hM]
    have hcyc : D.cycles ≤ D'.cycles.comap (linearMap M) := Submodule.span_le.2
      fun v ⟨h0, d, s, hv⟩ => Submodule.subset_span ⟨LinearMap.mem_ker.2 (by
        rw [hc, LinearMap.mem_ker.1 h0, map_zero]), _, s, gM.isHomogeneous hv⟩
    have hbd : D.boundaries ≤ D'.boundaries.comap (linearMap M) := Submodule.span_le.2
      fun v ⟨⟨u, hu⟩, d, s, hv⟩ => Submodule.subset_span
        ⟨⟨linearMap M u, (hc u).trans (congrArg _ hu)⟩, _, s, gM.isHomogeneous hv⟩
    exact ⟨Submodule.mapQ _ _ (((linearMap M).domRestrict _).codRestrict _ fun z => hcyc z.2)
      fun z hz => hbd hz, fun z => ⟨hcyc z.2, rfl⟩⟩
  -- A homotopy from the composite to the identity moves a cycle by a boundary.
  have inv : ∀ {D D' : BigradedVComplex w} {M : Matrix D.Gen D'.Gen (ZMod 2)[X]}
      {N : Matrix D'.Gen D.Gen (ZMod 2)[X]} {H : Matrix D.Gen D.Gen (ZMod 2)[X]},
      M * N + 1 = D.matrix * H + H * D.matrix → IsGradedMatrix D D' 0 M →
        IsGradedMatrix D' D 0 N → ∀ z : D.cycles,
          linearMap N (linearMap M z) - (z : D.Gen →₀ (ZMod 2)[X]) ∈ D.boundaries := by
    intro D D' M N H hH gM gN z
    have hle : D.cycles ≤ D.boundaries.comap (linearMap (M * N + 1)) := Submodule.span_le.2
      fun v ⟨h0, d, s, hv⟩ => Submodule.subset_span ⟨⟨linearMap H v, by
        rw [hH, linearMap_add, linearMap_mul, linearMap_mul,
          show linearMap D.matrix v = 0 from LinearMap.mem_ker.1 h0, map_zero, zero_add]
        rfl⟩, _, s, ((gM.mul gN).add isGradedMatrix_one).isHomogeneous hv⟩
    have h1 := hle z.2
    rwa [Submodule.mem_comap, linearMap_add, linearMap_mul, linearMap_one, ← sub_neg_eq_add,
      show -(z : D.Gen →₀ (ZMod 2)[X]) = z from
        Finsupp.ext fun a => Polynomial.ext fun n => (show ∀ r : ZMod 2, -r = r by decide) _] at h1
  obtain ⟨Φ, hΦ⟩ := key P hP gP
  obtain ⟨Ψ, hΨ⟩ := key Q hQ gQ
  have h1 : Ψ ∘ₗ Φ = LinearMap.id := Submodule.linearMap_qext _ (LinearMap.ext fun z => by
    obtain ⟨h, e⟩ := hΦ z
    obtain ⟨h', e'⟩ := hΨ ⟨_, h⟩
    exact (congrArg Ψ e).trans (e'.trans ((Submodule.Quotient.eq _).2 (inv hA gP gQ z))))
  have h2 : Φ ∘ₗ Ψ = LinearMap.id := Submodule.linearMap_qext _ (LinearMap.ext fun z => by
    obtain ⟨h, e⟩ := hΨ z
    obtain ⟨h', e'⟩ := hΦ ⟨_, h⟩
    exact (congrArg Φ e).trans (e'.trans ((Submodule.Quotient.eq _).2 (inv hB gQ gP z))))
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ h2 h1, fun d s => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨h, e⟩ := hΦ z
    exact ⟨⟨_, h⟩, by simpa using gP.isHomogeneous hz, e.symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h, e⟩ := hΨ z
    exact ⟨Ψ (Submodule.Quotient.mk z), ⟨⟨_, h⟩, by simpa using gQ.isHomogeneous hz, e.symm⟩,
      LinearMap.congr_fun h2 _⟩

end BorderedKnot.BigradedVComplex
