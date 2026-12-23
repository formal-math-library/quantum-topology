import Canon.Lemmas.Hopf.Representation
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra

/-!
# Vector spaces as trivial representations of a bialgebra

* `StatementNotions.VectorProduct.trivialModules k U`: the monoidal functor that lets the bialgebra
  `U` act on vector spaces through its counit.
-/

noncomputable section

open CategoryTheory Coalgebra MonoidalCategory TensorProduct

universe u

namespace StatementNotions.VectorProduct

variable {k : Type u} [Field k] {U : Type u} [Ring U] [Bialgebra k U]

/-- On the tensor product of a trivial representation and another one `U` acts on the second
factor. -/
theorem tensorRep_of_counit {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {τ : U →ₐ[k] Module.End k V} (hτ : ∀ a v, τ a v = counit (R := k) a • v)
    (σ : U →ₐ[k] Module.End k W) (a : U) : Hopf.tensorRep τ σ a = (σ a).lTensor V := by
  refine TensorProduct.ext' fun v w => ?_
  have hs (i) : TensorProduct.map (τ ((ℛ k a).left i)) (σ ((ℛ k a).right i)) (v ⊗ₜ[k] w) =
      v ⊗ₜ[k] σ (counit (R := k) ((ℛ k a).left i) • (ℛ k a).right i) w := by
    rw [TensorProduct.map_tmul, hτ, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  rw [Hopf.tensorRep_eq_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => hs i,
    ← TensorProduct.tmul_sum, ← LinearMap.sum_apply, ← map_sum, Coalgebra.sum_counit_smul,
    LinearMap.lTensor_tmul]

/-- The tensor product of two trivial representations is trivial. -/
theorem trivial_tensor_ρ (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (a : U) : ((BialgebraRep.trivial U V).tensor (BialgebraRep.trivial U W)).ρ a =
      (BialgebraRep.trivial (k := k) U (V ⊗[k] W)).ρ a := by
  refine (tensorRep_of_counit (V := V) (W := W) (τ := (BialgebraRep.trivial U V).ρ)
    (fun _ _ => rfl) (BialgebraRep.trivial U W).ρ a).trans ?_
  change (counit (R := k) a • (1 : Module.End k W)).lTensor V = counit (R := k) a • 1
  rw [LinearMap.lTensor_smul]
  congr 1
  exact LinearMap.lTensor_id V W

variable (k U) in
/-- The functor from vector spaces to trivial representations. -/
def trivialModules : ModuleCat.{u} k ⥤ BialgebraRep k U where
  obj V := BialgebraRep.trivial U V
  map f := ⟨f.hom, fun _ => LinearMap.ext fun v => map_smul f.hom _ v⟩

instance : (trivialModules k U).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun V W => BialgebraRep.isoMk
        (X := (BialgebraRep.trivial U V).tensor (BialgebraRep.trivial U W))
        (Y := BialgebraRep.trivial U (V ⊗[k] W)) (LinearEquiv.refl k _) (trivial_tensor_ρ V W)
      μIso_hom_natural_left := fun _ _ =>
        BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ =>
        BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun V W Z => by
        apply BialgebraRep.Hom.ext
        apply TensorProduct.ext_threefold
        intro x y z
        change (α_ V W Z).hom (TensorProduct.map LinearMap.id LinearMap.id
            ((x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
          TensorProduct.map LinearMap.id LinearMap.id
            ((TensorProduct.assoc k V W Z) ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
        rfl
      left_unitality := fun _ => BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl) }

end StatementNotions.VectorProduct
