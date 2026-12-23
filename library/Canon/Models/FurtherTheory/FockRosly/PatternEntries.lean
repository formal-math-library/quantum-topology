/-
The entries of the loops in the algebra of a gluing pattern over the h-adic quantum group.
-/
import Canon.Lemmas.FurtherTheory.AGS.FactorIncl
import Canon.Lemmas.FurtherTheory.FockRosly.HandleCrossing
import Canon.Lemmas.FurtherTheory.HadicRep.Coend
import Canon.Lemmas.FurtherTheory.HadicRep.Crossing
import Canon.Lemmas.FurtherTheory.HadicRep.TensorPow
import Canon.Models.FurtherTheory.AGS.FactorExchange

/-!
# The entries of the loops in the algebra of a gluing pattern

For a coend algebra in the category of representations of the h-adic quantum group, the algebra of
a gluing pattern contains for each handle the matrix entries of the weight representations. They
are natural, the entries of the trivial representation are scalars, and they multiply by the braids
of the coend algebra and by the crossings of the handles.

## Main results

* `FurtherTheory.HadicRep.loopMul_self`, `FurtherTheory.HadicRep.loopMul_exchange`
* `FurtherTheory.HadicRep.elemTensor_eq_prod`: an elementary tensor is the ordered product of its
  factors.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics.CiliatedGraph

noncomputable section

namespace FurtherTheory.HadicRep

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {b : BraidedCategory (HadicWeightRep Λ B α)} {n : ℕ} (P : GluingPattern n)
  (F : CoendAlgebra (HadicRep Λ B α))

/-- The entries of the `i`-th loop in the algebra of a gluing pattern. -/
def loopEntry (i : Fin n) (W : HadicWeightRep Λ B α) :
    EntrySpace W →ₗ[ℂ⟦X⟧] HadicRepAlgebra.ofMon (P.algebra F) :=
  (F.ι (ofRep W) ≫ AGS.factorIncl F.one n i).hom

variable {P F} {i j : Fin n} {W W' : HadicWeightRep Λ B α}

theorem loopEntry_natural (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    loopEntry P F i W (LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] v) =
      loopEntry P F i W' (φ ⊗ₜ[ℂ⟦X⟧] g.hom v) :=
  congrArg (AGS.factorIncl F.one n i).hom
    (dinatural_apply (g := F.ι) F.dinatural (ofRep W') (ofHom g).comm φ v)

theorem loopEntry_trivial (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (r : ℂ⟦X⟧) :
    loopEntry P F i (HadicWeightRep.trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] r) =
      algebraMap ℂ⟦X⟧ (HadicRepAlgebra.ofMon (P.algebra F)) (φ r) := by
  have h₀ : LinearMap.dualMap LinearMap.id (pairing (𝟙_ (HadicRep Λ B α)) (φ 1)) = φ :=
    LinearMap.ext_ring (one_smul ℂ⟦X⟧ (φ 1))
  have h₁ := dinatural_apply (g := F.ι) F.dinatural (𝟙_ (HadicRep Λ B α))
    (W := HadicWeightRep.trivial Λ B α) (f := LinearMap.id)
    (fun g => by obtain x | i | i := g <;> rfl) (φ 1) r
  have h₂ : F.one.hom (φ r) = (F.ι (𝟙_ (HadicRep Λ B α))).hom (φ 1 ⊗ₜ[ℂ⟦X⟧] r) := by
    rw [F.one_eq]
    refine congrArg (F.ι (𝟙_ (HadicRep Λ B α))).hom (?_ : (1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] φ r = φ 1 ⊗ₜ[ℂ⟦X⟧] r)
    have e : φ r = φ 1 * r := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [e, ← smul_eq_mul, ← smul_tmul, smul_eq_mul, mul_one]
  have h₃ := (AGS.factor_algebra P F (f := AGS.factorIncl F.one) (fun _ => rfl) i).2
  exact (congrArg (AGS.factorIncl F.one n i).hom ((congrArg (fun ψ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧ =>
    (F.ι (ofRep (HadicWeightRep.trivial Λ B α))).hom (ψ ⊗ₜ[ℂ⟦X⟧] r)) h₀.symm).trans
      (h₁.trans h₂.symm))).trans ((LinearMap.congr_fun (congrArg Hom.hom h₃) (φ r)).trans
        (HadicRepAlgebra.algebraMap_ofMon _ _).symm)

section Tensor

variable (W W')

attribute [local instance] hasRightDualTensor

/-- The identity is an equivariant map to the tensor product of two weight representations. -/
theorem isEquivariant_id :
    IsEquivariant (ofRep W ⊗ ofRep W').op (W ⊗ W') LinearMap.id := fun g => by
  have h := tensorOp_ofRep W W' g 0 1
  rw [generatorMatrix_zero_one] at h
  exact h.symm

/-- The pairing of the right dual of a tensor product. -/
theorem pairing_tensor (y : (dual W').M ⊗[ℂ⟦X⟧] (dual W).M) :
    pairing (ofRep W ⊗ ofRep W') y = FockRosly.tensorForm W' W y := by
  have e {C : Type _} [Category C] [MonoidalCategory C] (X X' Y Y' : C) [ExactPairing X X']
      [ExactPairing Y Y'] : ε_ (X ⊗ Y) (Y' ⊗ X') = (α_ Y' X' (X ⊗ Y)).hom ≫
        Y' ◁ (α_ X' X Y).inv ≫ Y' ◁ ε_ X X' ▷ Y ≫ Y' ◁ (λ_ Y).hom ≫ ε_ Y Y' := by
    rw [ExactPairing.tensor_evaluation]
    monoidal
  exact LinearMap.ext fun t => (LinearMap.congr_fun (congrArg Hom.hom (e (ofRep W)
    (ofRep (dual W)) (ofRep W') (ofRep (dual W')))) (y ⊗ₜ[ℂ⟦X⟧] t)).trans
    (FockRosly.nested_apply (W := W') (W' := W) y t)

/-- The coend map of a tensor product of two weight representations. -/
theorem ι_tensor (z : ((dual W').M ⊗[ℂ⟦X⟧] (dual W).M) ⊗[ℂ⟦X⟧] (W.M ⊗[ℂ⟦X⟧] W'.M)) :
    (F.ι (ofRep W ⊗ ofRep W')).hom z = (F.ι (ofRep (W ⊗ W'))).hom
      (TensorProduct.map (FockRosly.tensorForm W' W) LinearMap.id z) := by
  refine LinearMap.congr_fun (f := (F.ι (ofRep W ⊗ ofRep W')).hom)
    (g := (F.ι (ofRep (W ⊗ W'))).hom ∘ₗ
      TensorProduct.map (FockRosly.tensorForm W' W) LinearMap.id)
    (TensorProduct.ext' fun y t => ?_) z
  refine (dinatural_apply (g := F.ι) F.dinatural (ofRep W ⊗ ofRep W') (isEquivariant_id W W') y
    t).symm.trans ?_
  exact congrArg (fun φ : Module.Dual ℂ⟦X⟧ (W ⊗ W').M =>
    (F.ι (ofRep (W ⊗ W'))).hom (φ ⊗ₜ[ℂ⟦X⟧] t)) (pairing_tensor W W' y)

end Tensor

variable (P F i j W W') in
/-- The products of the entries of two loops. -/
def loopMul : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧] HadicRepAlgebra.ofMon (P.algebra F) :=
  LinearMap.mul' ℂ⟦X⟧ _ ∘ₗ TensorProduct.map (loopEntry P F i W) (loopEntry P F j W')

theorem loopMul_eq : loopMul P F i j W W' = (((F.ι (ofRep W) ≫ AGS.factorIncl F.one n i) ⊗ₘ
    (F.ι (ofRep W') ≫ AGS.factorIncl F.one n j)) ≫ (P.algebra F).mon.mul).hom :=
  congrArg (· ∘ₗ TensorProduct.map (loopEntry P F i W) (loopEntry P F j W'))
    (HadicRepAlgebra.mul'_ofMon _)

/-- Two entries of one loop multiply by the braid of the coend algebra. -/
theorem loopMul_self : loopMul P F i i W W' = loopEntry P F i (W ⊗ W') ∘ₗ
    TensorProduct.map (FockRosly.tensorForm W' W) LinearMap.id ∘ₗ
      homMap (coendBraid (dual W) W (dual W') W') := by
  let f := AGS.factorIncl F.one n i
  have h₁ := (AGS.factor_algebra P F (f := AGS.factorIncl F.one) (fun _ => rfl) i).1
  have h₂ : ((F.ι (ofRep W) ≫ f) ⊗ₘ (F.ι (ofRep W') ≫ f)) ≫ (P.algebra F).mon.mul =
      coendBraid ((ofRep W)ᘁ) (ofRep W) ((ofRep W')ᘁ) (ofRep W') ≫
        @CoendAlgebra.ι _ _ _ _ F (ofRep W ⊗ ofRep W') hasRightDualTensor ≫ f := by
    refine (congrArg (· ≫ (P.algebra F).mon.mul) (tensorHom_comp_tensorHom _ _ _ _).symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((F.ι (ofRep W) ⊗ₘ F.ι (ofRep W')) ≫ ·) h₁).trans ?_))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (F.mul_ι _ _)).trans
      (Category.assoc _ _ _))
  refine loopMul_eq.trans ((congrArg Hom.hom h₂).trans (LinearMap.ext fun z =>
    congrArg f.hom (Eq.trans ?_ (ι_tensor W W' _))))
  exact congrArg (@CoendAlgebra.ι _ _ _ _ F (ofRep W ⊗ ofRep W') hasRightDualTensor).hom
    (LinearMap.congr_fun (coendBraid_ofRep (dual W) W (dual W') W') z)

/-- The entries of two loops are exchanged by the crossing of their handles. -/
theorem loopMul_exchange (h : i ≠ j) : loopMul P F i j W W' = loopMul P F j i W' W ∘ₗ
    homMap (pairCrossing (P.feet i) (P.feet j) (dual W) W (dual W') W').hom := by
  rw [loopMul_eq (i := j), ← pairCrossing_ofRep]
  exact loopMul_eq.trans (congrArg Hom.hom (AGS.factorIncl_exchange P F h (ofRep W) (ofRep W')))

omit b in
/-- An elementary tensor is the product of its factors in the algebra of a gluing pattern. -/
theorem elemTensor_eq_prod {b : BraidedCategory (HadicRep Λ B α)} (P : GluingPattern n)
    (F : CoendAlgebra (HadicRep Λ B α)) (x : Fin n → F.X.M) :
    (elemTensor n x : HadicRepAlgebra.ofMon (P.algebra F)) =
      (List.ofFn fun i => (show HadicRepAlgebra.ofMon (P.algebra F) from
        (AGS.factorIncl F.one n i).hom (x i))).prod := by
  have h := hom_elemTensor (N := P.algebra F) F.one_mul F.mul_one F.mul_assoc
    (P.crossing F.linkedCrossing F.nestedCrossing) n
    (fun i j hij hj => GluingPattern.isPassing_crossing F P (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩)
      (by simp [Fin.ext_iff, hij.ne]))
    (fun i j l hij hjl hl => GluingPattern.isBraided_crossing F P (i := ⟨i, by omega⟩)
      (j := ⟨j, by omega⟩) (l := ⟨l, hl⟩) (by simp [Fin.ext_iff, hij.ne])
      (by simp [Fin.ext_iff, (hij.trans hjl).ne]) (by simp [Fin.ext_iff, hjl.ne]))
    (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans
      ((congrArg (· ≫ (P.algebra F).mon.mul) (id_tensorHom_id _ _)).trans
        (Category.id_comp _)).symm) x
  exact h

end FurtherTheory.HadicRep

