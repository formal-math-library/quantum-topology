/-
The small quantum group acts on the moduli algebra through its finite quotient.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Object
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctionalAction

/-!
# The action of the small quantum group on the moduli algebra

* `StatementNotions.AzumayaFibre.exists_act_eq`: it acts through its quotient `SmallHopf G q`.
* `StatementNotions.AzumayaFibre.act_eq_zero_of_mem_kernel`: elements that are zero on the objects of
  finite rank are zero on the moduli algebra.
-/

open Coalgebra TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.AzumayaFibre

open SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The coproduct of the class of an element of the small quantum group. -/
theorem sum_mk_tmul_mk (a : G.smallSubalgebra q) :
    ∑ i ∈ (ℛ ℂ a).index, Ideal.Quotient.mk (kernel G q) ((ℛ ℂ a).left i) ⊗ₜ[ℂ]
      Ideal.Quotient.mk (kernel G q) ((ℛ ℂ a).right i) =
        comul (R := ℂ) (Ideal.Quotient.mk (kernel G q) a) := by
  change _ = TensorProduct.map (Ideal.Quotient.mkₐ ℂ (kernel G q)).toLinearMap
    (Ideal.Quotient.mkₐ ℂ (kernel G q)).toLinearMap (comul a)
  rw [← (ℛ ℂ a).eq, map_sum]
  rfl

/-- **The small quantum group acts on the moduli algebra through its finite quotient.** -/
theorem exists_act_eq (x : moduliAlgebra D g) : ∃ f : SmallHopf G q →ₗ[ℂ] moduliAlgebra D g,
    ∀ a : G.smallSubalgebra q,
      (moduliAlgebra.action D g).act a x = f (Ideal.Quotient.mk (kernel G q) a) := by
  let S : Subalgebra ℂ (moduliAlgebra D g) :=
    { carrier := {x | ∃ f : SmallHopf G q →ₗ[ℂ] moduliAlgebra D g, ∀ a : G.smallSubalgebra q,
        (moduliAlgebra.action D g).act a x = f (Ideal.Quotient.mk (kernel G q) a)}
      mul_mem' := by
        rintro x y ⟨f, hf⟩ ⟨f', hf'⟩
        refine ⟨LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map f f' ∘ₗ comul, fun a => ?_⟩
        rw [act_coe_mul, LinearMap.comp_apply, LinearMap.comp_apply, ← sum_mk_tmul_mk]
        simp [hf, hf']
      add_mem' := by
        rintro x y ⟨f, hf⟩ ⟨f', hf'⟩
        exact ⟨f + f', fun a => by rw [map_add, hf, hf', LinearMap.add_apply]⟩
      algebraMap_mem' := fun c => ⟨(LinearMap.toSpanSingleton ℂ _ (algebraMap ℂ _ c)) ∘ₗ counit,
        fun a => by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, (moduliAlgebra.action D g).act_one,
            counit_coe, smul_comm]
          rfl⟩ }
  have hS : S = ⊤ := FurtherNotions.ModuliAlgebra.eq_top_of_entriesOf_mem fun l V ξ =>
    ⟨entriesOf (loopMatrix D g l V) ∘ₗ LinearMap.llcomp ℂ _ _ _ ξ ∘ₗ conjMap (rep V), fun a => by
      rw [act_entriesOf_loopMatrix, LinearMap.comp_apply, LinearMap.comp_apply, ← conjMap_coe]
      rfl⟩
  exact (hS ▸ trivial : x ∈ S)

/-- **Elements that are zero on the objects of finite rank** are zero on the moduli algebra. -/
theorem act_eq_zero_of_mem_kernel {a : G.smallSubalgebra q} (ha : a ∈ kernel G q)
    (x : moduliAlgebra D g) : (moduliAlgebra.action D g).act a x = 0 := by
  obtain ⟨f, hf⟩ := exists_act_eq x
  rw [hf, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

end StatementNotions.AzumayaFibre

end
