/-
Tensor products of simple modules of a quantum group are spanned by simple submodules.
-/
import Canon.Lemmas.QuantumGroup.BraidSum
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.HighestWeight.TensorCharacter
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent

/-!
# Tensor products of simple modules over any field

For a Cartan datum of finite type, `q` not a root of unity and a field in which `2 ≠ 0`, the
tensor product of two modules `V_x`, `V_y` of dominant highest weights is semisimple, hence
spanned by the images of homomorphisms from the modules `V_z` with `z` dominant
(`span_range_isRepHom_tensorRep_eq_top`).
-/

open scoped TensorProduct

namespace QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- The tensor product of two simple modules of dominant highest weights is spanned by the
images of homomorphisms from such modules. -/
theorem span_range_isRepHom_tensorRep_eq_top (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x y : {x : I → ℤ // C.IsDominant x}) :
    Submodule.span k {u | ∃ (z : {x : I → ℤ // C.IsDominant x})
        (φ : SimpleModule q (RootDatum.rootLattice C) (C.weight z) →ₗ[k]
          SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
            SimpleModule q (RootDatum.rootLattice C) (C.weight y)),
      Hopf.IsRepHom (Algebra.lsmul k k _)
          (Hopf.tensorRep (A := Uq k q (RootDatum.rootLattice C))
            (Algebra.lsmul k k _) (Algebra.lsmul k k _)) φ ∧
        ∃ v, φ v = u} = ⊤ := by
  classical
  have hfx := finiteDimensional_simpleModule (k := k) (q := q) hC hq x.2
  have hfy := finiteDimensional_simpleModule (k := k) (q := q) hC hq y.2
  have htx := isTypeOne_simpleModule (C := C) (k := k) (q := q) x.1
  have hty := isTypeOne_simpleModule (C := C) (k := k) (q := q) y.1
  let ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        SimpleModule q (RootDatum.rootLattice C) (C.weight y)) :=
    Hopf.tensorRep (Algebra.lsmul k k _) (Algebra.lsmul k k _)
  have hfin : FiniteDimensional k (RepModule ρ) :=
    inferInstanceAs (FiniteDimensional k
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[k]
        SimpleModule q (RootDatum.rootLattice C) (C.weight y)))
  have hV := isTypeOne_tensorRep hq htx hty
  have hss : IsSemisimpleModule (Uq k q (RootDatum.rootLattice C)) (RepModule ρ) :=
    Uq.isSemisimpleModule_of_two_ne_zero h2 hC hq (addSubgroup_closure_range_single_one I)
  obtain ⟨n, z, hz, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hC hq hV
  rw [eq_top_iff]
  rintro u -
  have hu : u = ∑ j, (RepModule.of ρ).symm
      (e.symm (Pi.single j (e (RepModule.of ρ u) j))) := by
    rw [← map_sum, ← map_sum, Finset.univ_sum_single, e.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  rw [hu]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨⟨z j, hz j⟩,
    (RepModule.of ρ).symm.toLinearMap ∘ₗ (e.symm.restrictScalars k).toLinearMap ∘ₗ
      LinearMap.single k (fun j => SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) j,
    fun a => LinearMap.ext fun v => ?_, e (RepModule.of ρ u) j, rfl⟩
  change (RepModule.of ρ).symm (e.symm (Pi.single j (a • v))) =
    ρ a ((RepModule.of ρ).symm (e.symm (Pi.single j v)))
  rw [Pi.single_smul, map_smul]
  apply (RepModule.of ρ).injective
  rw [LinearEquiv.apply_symm_apply, ← RepModule.smul_of, LinearEquiv.apply_symm_apply]

end QuantumGroup
