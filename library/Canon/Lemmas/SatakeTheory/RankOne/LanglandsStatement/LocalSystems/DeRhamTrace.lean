import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.DeRhamDuality

/-!
# The top de Rham cohomology of a curve

The top de Rham cohomology of the trivial connection on a curve is a line: the horizontal
regular functionals of the trivial bundle are the constants, so by duality the cokernel of the
differential on first cohomology is one-dimensional. A form with a simple pole at one place
gives a class that the trace does not kill, as its residue is `1`. This is the class by which
derived deformations of a rank one local system pair with the components of the Picard stack.

## Main results

* `CurveField.exists_form_residues`: forms with simple poles of prescribed residues with sum zero,
  so that line bundles of degree zero carry connections.
-/

open scoped TensorProduct
open AlgebraicSet KaehlerDifferential Module

namespace SatakeTheory.RankOne.CurveField

open _root_.CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

variable [CharZero k]

/-- **Forms with prescribed residues**: for residues with sum zero there is a form that differs at
each place from the simple pole of that residue by a regular form. -/
theorem exists_form_residues (r : Place k K →₀ k) (hr : (r.sum fun _ c => c) = 0)
    (π : Place k K → K) (hπ : ∀ x, ord x (π x) = 1) :
    ∃ ω : Ω[K⁄k], ∀ x, r x • ((π x)⁻¹ • D k K (π x)) - ω ∈ regularForms x := by
  classical
  have hM := isLatticeFamily_formLattice (isLatticeFamily_regular (k := k) (K := K))
  let a : adeles (formLattice (regular : Place k K → Submodule k K)) :=
    ⟨fun x => 1 ⊗ₜ (r x • ((π x)⁻¹ • D k K (π x))), r.support.finite_toSet.subset fun x hx => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h
      refine hx ?_
      simp [h]⟩
  have h0 : (Submodule.Quotient.mk a : H1 _) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun μ => ?_
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := (bijective_dualityPairing hM).2 μ
    obtain ⟨s, rfl⟩ := exists_twistFunctional_eq φ
    have hs := (twistFunctional_mem_dualForms_iff s).1 hφ
    have h1 : s 1 ∈ H0 (regular : Place k K → Submodule k K) := by
      rw [H0, Submodule.mem_iInf]
      exact fun x => hs x 1 (mem_regular.2 (one_mem x.ring))
    rw [H0_regular] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    change formPairing hM (twistFunctional s) a = 0
    rw [formPairing_apply, finsum_eq_sum_of_support_subset _ (s := r.support) fun x hx => by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h
      refine hx ?_
      simp [a, h]]
    have key : ∀ x ∈ r.support, placeResidue x (twistFunctional s (a.1 x)) = c * r x := by
      intro x _
      show placeResidue x (twistFunctional s (1 ⊗ₜ (r x • ((π x)⁻¹ • D k K (π x))))) = _
      rw [twistFunctional_tmul, ← hc, ← algebraMap_smul K (r x), smul_assoc, one_smul,
        algebraMap_smul, map_smul, map_smul, placeResidue_inv_smul_D x (hπ x), smul_eq_mul,
        smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
    rw [Finsupp.sum] at hr
    rw [hr, mul_zero]
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨b, hb, _, ⟨v, rfl⟩, hab⟩ := Submodule.mem_sup.1 h0
  refine ⟨TensorProduct.lid K Ω[K⁄k] v, fun x => ?_⟩
  have hbx : TensorProduct.lid K Ω[K⁄k] (b x) ∈ regularForms x := by
    suffices ∀ w ∈ formLattice (regular : Place k K → Submodule k K) x,
        TensorProduct.lid K Ω[K⁄k] w ∈ regularForms x from this _ (mem_boundedAdeles.1 hb x)
    intro w h
    induction h using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f, hf, ω, hω, rfl⟩ := hw
      rw [TensorProduct.lid_tmul]
      exact smul_mem_regularForms (mem_regular.1 hf) hω
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul c w _ hw =>
      rw [← LinearEquiv.coe_coe, LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ c hw
  have e : b x + v = 1 ⊗ₜ (r x • ((π x)⁻¹ • D k K (π x))) := congrFun hab x
  have e' := congrArg (TensorProduct.lid K Ω[K⁄k]) e
  rw [map_add, TensorProduct.lid_tmul, one_smul] at e'
  rwa [← e', add_sub_cancel_right]

end SatakeTheory.RankOne.CurveField
