/-
The small quantum group as a finite-dimensional Hopf algebra.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.TransparentCover
import Canon.Lemmas.StatementNotions.SmallHopf.Definition

/-!
# The small quantum group is finite-dimensional

At an allowed root of unity the small quantum group that acts on the objects of finite rank of
`Rep_q(G)` acts faithfully on one of them, so it is finite-dimensional.

* `StatementNotions.SmallHopf.exists_injective_rep`: it acts faithfully on one of them.
* `StatementNotions.SmallHopf.rep_tensorObj`: its action on tensor products.
-/

open TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The action on some object of finite rank is faithful. -/
theorem exists_injective_rep (hq : G.IsFrobeniusOrder q) :
    ∃ P : FreeLusztigRep G ℂ q, Function.Injective (rep P) := by
  obtain ⟨P, hP⟩ := SmallImage.exists_faithful_object hq
  refine ⟨P, (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.2 fun V => hP V a a.2 ha

/-- The action on the invariant vectors is the counit. -/
theorem rep_apply_of_mem_smallInvariants {V : FreeLusztigRep G ℂ q} {v : V.obj.V}
    (hv : v ∈ V.obj.smallInvariants) (h : SmallHopf G q) :
    rep V h v = Coalgebra.counit (R := ℂ) h • v := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective h
  have h := hv a a.2
  rw [counit_coe] at h
  exact h

/-- The action on a tensor product. -/
theorem rep_tensorObj (V W : FreeLusztigRep G ℂ q) :
    rep (ModuliGenerators.tensorObj V W) = Hopf.tensorRep (rep V) (rep W) := by
  refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a => ?_)
  change RestrictedUq.tensorRep G.isFiniteType V.obj.ρ W.obj.ρ a =
    Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W)
        (TensorProduct.map (Ideal.Quotient.mkₐ ℂ (kernel G q)).toLinearMap
          (Ideal.Quotient.mkₐ ℂ (kernel G q)).toLinearMap (Coalgebra.comul a)))
  rw [restrictedTensorRep_eq, tensorRep_coe]
  change Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (Algebra.TensorProduct.map
    (V.obj.ρ.comp (G.smallSubalgebra q).val) (W.obj.ρ.comp (G.smallSubalgebra q).val)
      (Coalgebra.comul a)) = _
  congr 1
  generalize Coalgebra.comul (R := ℂ) a = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The small quantum group is finite-dimensional at an allowed root of unity. -/
instance [hq : Fact (G.IsFrobeniusOrder q)] : Module.Finite ℂ (SmallHopf G q) := by
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  exact Module.Finite.of_injective (rep P).toLinearMap hP

end StatementNotions.SmallHopf
