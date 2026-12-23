/-
Maps from a graph algebra to the algebra of a gluing pattern.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.TensorPower
import Canon.Lemmas.FurtherTheory.HadicRepAlgebra.CrossedProduct
import Canon.Models.FurtherTheory.FockRosly.PatternEntries

/-!
# Maps from a graph algebra to the algebra of a gluing pattern

A map of algebras from the graph algebra of a ciliated graph commutes with the action of the quantum
group at a vertex when it does on the entries of the edges, and a map to the algebra of a gluing
pattern is bijective when it carries the entries of the edges to the factors of the algebra.

## Main results

* `FurtherNotions.FockRosly.map_gaugeOp`
* `FurtherNotions.FockRosly.bijective_of_coendEntry`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory FurtherTheory.FockRosly FurtherTheory.HadicRep

noncomputable section

namespace FurtherNotions.FockRosly

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}
  (hS : Γ.IsOrientation S) {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- On the entries of a handle in the algebra of a gluing pattern the quantum group acts as on
`W* ⊗ W`. -/
theorem isEquivariant_loopEntry {b : BraidedCategory (HadicWeightRep Λ B α)} {n : ℕ}
    (P : GluingPattern n) (F : BraidedCategory.CoendAlgebra (HadicRep Λ B α)) (i : Fin n)
    (W : HadicWeightRep Λ B α) :
    IsEquivariant (HadicRepAlgebra.ofMon (P.algebra F)).op (dual W ⊗ W) (loopEntry P F i W) :=
  (F.ι (ofRep W) ≫ AGS.factorIncl F.one n i).isEquivariant_comp (isEquivariant_id (dual W) W)

variable [BraidedCategory (HadicWeightRep Λ B α)]

theorem corner_gaugeMatrix_zero (u : V) :
    corner (gaugeMatrix (Λ := Λ) (B := B) (α := α) hS u (.inl 0)) = 0 := by
  classical
  exact (isPowerGenerated_gaugeMatrix hS).corner_zero u

section Action

variable {A : HadicRepAlgebra Λ B α} {u : V}
  {Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧] A}
  (h : ∀ (e : S) (W : HadicWeightRep Λ B α), ∃ (T : HadicWeightRep Λ B α)
    (κ : EntrySpace W →ₗ[ℂ⟦X⟧] T.M) (m : T.M →ₗ[ℂ⟦X⟧] A), IsEquivariant A.op T m ∧
      (∀ z, Φ (RelationAlgebra.mk Γ S (freeEntry S e W z)) = m (κ z)) ∧
        ∀ g, Intertwines κ (entryMatrix Γ u e.1 W g) (generatorMatrix T g))
include h

/-- A map of algebras commutes with the matrix of a generator at a vertex if on the entries of each
edge it is an equivariant map from a weight representation. -/
theorem map_gaugeMatrix (g : 𝔥 ⊕ ι ⊕ ι)
    (a : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) (i j : Fin 2) :
    Φ (gaugeMatrix hS u g a i j) = A.act (quantumEntry g i j) (Φ a) := by
  have ha : a ∈ Algebra.adjoin ℂ⟦X⟧ _ := adjoin_entries.ge (Algebra.mem_top (x := a))
  induction ha using Algebra.adjoin_induction generalizing i j with
  | mem a ha =>
    obtain ⟨e, W, z, rfl⟩ := ha
    obtain ⟨T, κ, m, hm, hκ, hT⟩ := h e W
    rw [gaugeMatrix_entry, matrixMap_apply]
    refine (hκ _).trans (Eq.trans ?_ (congrArg (A.act (quantumEntry g i j)) (hκ z)).symm)
    exact (congrArg m (LinearMap.congr_fun (hT g i j) z)).trans
      (IsHadicRep.act_apply A.iSup_range (quantumEntry g i j) hm (κ z)).symm
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one (A := A), map_smul,
      HadicRepAlgebra.act_of_invariant _ A.op_one, Matrix.algebraMap_matrix_apply,
      Matrix.one_apply, apply_ite Φ, map_zero, AlgHom.commutes, ite_smul, smul_ite, one_smul,
      zero_smul, smul_zero, Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => rw [map_add, Matrix.add_apply, map_add, ha, hb, map_add, map_add]
  | mul a b _ _ ha hb =>
    rw [map_mul, Matrix.mul_apply, map_sum, map_mul, HadicRepAlgebra.act_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, ha, hb]

/-- Such a map of algebras commutes with the action of the quantum group at the vertex. -/
theorem map_gaugeOp [DecidableEq V] (g : 𝔥 ⊕ ι ⊕ ι)
    (a : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) :
    Φ (gaugeOp hS (atFactor u g) a) = A.op g (Φ a) := by
  have h₀ : gaugeOp (Λ := Λ) (B := B) (α := α) hS (atFactor u g) = corner (gaugeMatrix hS u g) :=
    powerOp_atFactor (op := fun u g => corner (gaugeMatrix hS u g)) (corner_gaugeMatrix_zero hS) u g
  exact (congrArg Φ (LinearMap.congr_fun h₀ a)).trans ((map_gaugeMatrix hS h g a 0 1).trans
    (LinearMap.congr_fun (IsHadicRep.act_quantumEntry_zero_one A.iSup_range g) (Φ a)))

end Action

section Bijective

variable {n : ℕ} {P : GluingPattern n} {b : BraidedCategory (HadicRep Λ B α)}
  {F : BraidedCategory.CoendAlgebra (HadicRep Λ B α)}

include hS in
/-- A map of algebras to the algebra of a gluing pattern is bijective if it carries the entries of
the edges to the factors of the algebra. -/
theorem bijective_of_coendEntry (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
    (σ : Fin n ≃ S) (κ : EntryCoend Λ B α ≃ₗ[ℂ⟦X⟧] F.X.M)
    {Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧]
      HadicRepAlgebra.ofMon (P.algebra F)}
    (hΦ : ∀ i c, Φ (coendEntry Γ S (σ i) c) = (AGS.factorIncl F.one n i).hom (κ c)) :
    Function.Bijective Φ := by
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_coend Γ hS hβ σ
  obtain ⟨θ, hθ⟩ := exists_equiv_tensorPow (M := F.X) n
  have h : Φ.toLinearMap ∘ₗ Ψ.toLinearMap =
      θ.toLinearMap ∘ₗ (PiTensorProduct.congr fun _ => κ).toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun c => ?_)
    have h : Φ (Ψ (⨂ₜ[ℂ⟦X⟧] i, c i)) =
        θ (PiTensorProduct.congr (fun _ => κ) (⨂ₜ[ℂ⟦X⟧] i, c i)) := by
      rw [hΨ, PiTensorProduct.congr_tprod, hθ, map_list_prod, List.map_ofFn]
      refine Eq.trans ?_ (elemTensor_eq_prod P F fun i => κ (c i)).symm
      exact congrArg (fun g : Fin n → HadicRepAlgebra.ofMon (P.algebra F) => (List.ofFn g).prod)
        (funext fun i => hΦ i (c i))
    exact h
  exact (Function.Bijective.of_comp_iff Φ Ψ.bijective).1 ((congrArg
    (fun f : (⨂[ℂ⟦X⟧] _ : Fin n, EntryCoend Λ B α) →ₗ[ℂ⟦X⟧] HadicRepAlgebra.ofMon (P.algebra F) =>
      Function.Bijective f) h).mpr ((PiTensorProduct.congr fun _ => κ).trans θ).bijective)

end Bijective

end FurtherNotions.FockRosly
