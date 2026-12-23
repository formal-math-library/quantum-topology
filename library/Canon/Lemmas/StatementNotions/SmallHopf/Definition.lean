/-
The small quantum group that acts on the objects of finite rank.
-/
import Canon.Lemmas.Hopf.SubalgebraHopf
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorHopf
import Canon.Lemmas.QuantumGroup.RestrictedAntipodeHom
import Canon.Lemmas.QuantumGroup.SmallFrobenius.Normal
import Canon.Lemmas.StatementNotions.SmallHopf.FamilyKernel
import Canon.QuantumGroup.LusztigRepDual
import Canon.QuantumGroup.SmallInvariants

/-!
# The small quantum group as a quotient

The small quantum group `u_q` inside the divided power quantum group is infinite-dimensional, as
the `K_μ` have infinite order there.  The elements that act by zero on all objects of finite rank of
`Rep_q(G)` are a Hopf ideal of it, and the quotient is the Hopf algebra that acts on these objects.

* `StatementNotions.SmallHopf G q`: the Hopf algebra.
* `StatementNotions.SmallHopf.rep V`: its action on an object of finite rank.
-/

open TensorProduct QuantumGroup

noncomputable section

namespace StatementNotions

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (q : ℂˣ)

namespace SmallHopf

/-- The small quantum group is a Hopf subalgebra. -/
theorem isHopfSubalgebra : HopfAlgebra.IsHopfSubalgebra (G.smallSubalgebra q) :=
  RestrictedUq.isHopfSubalgebra_firstPowers G.latticeDatum ℂ q

/-- The Hopf structure of the small quantum group. -/
instance smallSubalgebra : HopfAlgebra ℂ (G.smallSubalgebra q) :=
  (G.smallSubalgebra q).hopfAlgebraOfFractionRing (K := ℂ)
    (fun x => by
      obtain ⟨y, hy⟩ := (isHopfSubalgebra G q).comul_mem x x.2
      refine ⟨y, ?_⟩
      rw [← hy]
      clear hy
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [map_add, ha, hb])
    (fun x => ⟨_, rfl⟩) fun x => (isHopfSubalgebra G q).antipode_mem x x.2

theorem counit_coe (x : G.smallSubalgebra q) :
    Coalgebra.counit (R := ℂ) (x : RestrictedUq G.latticeDatum ℂ q) =
      Coalgebra.counit (R := ℂ) x :=
  ((G.smallSubalgebra q).algebraMap_counitOfFractionRing (K := ℂ) _ x).symm

theorem antipode_coe (x : G.smallSubalgebra q) :
    HopfAlgebra.antipode ℂ (x : RestrictedUq G.latticeDatum ℂ q) =
      (HopfAlgebra.antipode ℂ x : G.smallSubalgebra q) :=
  rfl

theorem tensorRep_coe {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ V)
    (σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ W) (x : G.smallSubalgebra q) :
    Hopf.tensorRep ρ σ x = Hopf.tensorRep (ρ.comp (G.smallSubalgebra q).val)
      (σ.comp (G.smallSubalgebra q).val) x := by
  change Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map ρ σ (Coalgebra.comul (x : RestrictedUq G.latticeDatum ℂ q))) =
    Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (ρ.comp (G.smallSubalgebra q).val)
        (σ.comp (G.smallSubalgebra q).val) (Coalgebra.comul x))
  have h : (G.smallSubalgebra q).tensorVal (K := ℂ) (Coalgebra.comul x) =
      Coalgebra.comul (x : RestrictedUq G.latticeDatum ℂ q) :=
    (G.smallSubalgebra q).tensorVal_comulOfFractionRing _ x
  rw [← h]
  congr 1
  generalize Coalgebra.comul (R := ℂ) x = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The elements of the small quantum group that act by zero on every object of finite rank. -/
def kernel : Ideal (G.smallSubalgebra q) where
  carrier := {a | ∀ V : FreeLusztigRep G ℂ q, V.obj.ρ a = 0}
  add_mem' ha hb V := by rw [Subalgebra.coe_add, map_add, ha V, hb V, add_zero]
  zero_mem' V := by rw [Subalgebra.coe_zero, map_zero]
  smul_mem' c a ha V := by rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, ha V, mul_zero]

instance : (kernel G q).IsTwoSided :=
  ⟨fun b ha V => by rw [Subalgebra.coe_mul, map_mul, ha V, zero_mul]⟩

/-- The trivial object is the trivial representation of the quantum group. -/
private theorem trivialRep_eq : RestrictedUq.trivialRep G.latticeDatum ℂ q =
    Hopf.trivialRep ℂ (RestrictedUq G.latticeDatum ℂ q) := by
  have h (a : RestrictedUq G.latticeDatum ℂ q) :
      Hopf.trivialRep ℂ (RestrictedUq G.latticeDatum ℂ q) a = Coalgebra.counit (R := ℂ) a • 1 :=
    LinearMap.ext fun _ => rfl
  refine RestrictedUq.algHom_ext _ _ _ (fun i n => ?_) (fun i n => ?_) fun μ => ?_
  · rw [h, RestrictedUq.trivialRep_E, RestrictedUq.counit_E]
    split_ifs
    exacts [(one_smul _ _).symm, (zero_smul _ _).symm]
  · rw [h, RestrictedUq.trivialRep_F, RestrictedUq.counit_F]
    split_ifs
    exacts [(one_smul _ _).symm, (zero_smul _ _).symm]
  · rw [h, RestrictedUq.trivialRep_K, RestrictedUq.counit_K, one_smul]

/-- The tensor product of `Rep_q(G)` is that of the Hopf structure of the quantum group. -/
private theorem tensorRep_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ V)
    (σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ W) :
    RestrictedUq.tensorRep G.isFiniteType ρ σ = Hopf.tensorRep ρ σ := by
  have h := RestrictedUq.hopfAlgebraOfIsFiniteType_eq G.latticeDatum G.isFiniteType ℂ q
  rw [RestrictedUq.tensorRep_eq_tensorRep_hopfAlgebraOfIsFiniteType]
  congr!

/-- The elements that act by zero on every object of finite rank form a Hopf ideal. -/
instance : (kernel G q).IsHopfIdeal ℂ := by
  refine Supplements.SmallHopf.isHopfIdeal_of_forall
    (fun V : FreeLusztigRep G ℂ q => V.obj.ρ.comp (G.smallSubalgebra q).val) (fun a => Iff.rfl)
    (fun a ha => ?_) (fun a ha V W => ?_) fun a ha V => ?_
  · have h := LinearMap.congr_fun (ha ⟨LusztigRep.trivial G ℂ q,
      inferInstanceAs (Module.Finite ℂ ℂ), inferInstanceAs (Module.Free ℂ ℂ)⟩) (1 : ℂ)
    change RestrictedUq.trivialRep G.latticeDatum ℂ q (a : RestrictedUq G.latticeDatum ℂ q) 1 =
      0 at h
    rw [trivialRep_eq] at h
    exact (counit_coe G q a).symm.trans ((mul_one _).symm.trans h)
  · have : Module.Finite ℂ V.obj.V := V.property.1
    have : Module.Finite ℂ W.obj.V := W.property.1
    have h := ha ⟨LusztigRep.tensorObj V.obj W.obj,
      inferInstanceAs (Module.Finite ℂ (V.obj.V ⊗[ℂ] W.obj.V)),
      inferInstanceAs (Module.Free ℂ (V.obj.V ⊗[ℂ] W.obj.V))⟩
    change RestrictedUq.tensorRep G.isFiniteType V.obj.ρ W.obj.ρ a = 0 at h
    rwa [tensorRep_eq, tensorRep_coe] at h
  · have : Module.Finite ℂ V.obj.V := V.property.1
    have h := ha ⟨V.obj.dual, Module.dual_finite, Module.dual_free⟩
    change RestrictedUq.contragredient V.obj.ρ (a : RestrictedUq G.latticeDatum ℂ q) = 0 at h
    rw [RestrictedUq.contragredient_eq_dualRep] at h
    exact h

end SmallHopf

/-- **The small quantum group** that acts on the objects of finite rank of `Rep_q(G)`. -/
abbrev SmallHopf : Type _ := G.smallSubalgebra q ⧸ SmallHopf.kernel G q

namespace SmallHopf

variable {G q}

/-- The action on an object of finite rank. -/
def rep (V : FreeLusztigRep G ℂ q) : SmallHopf G q →ₐ[ℂ] Module.End ℂ V.obj.V :=
  Ideal.Quotient.liftₐ _ (V.obj.ρ.comp (G.smallSubalgebra q).val) fun _ ha => ha V

theorem rep_mk (V : FreeLusztigRep G ℂ q) (a : G.smallSubalgebra q) :
    rep V (Ideal.Quotient.mk _ a) = V.obj.ρ a :=
  rfl

end SmallHopf

end StatementNotions
