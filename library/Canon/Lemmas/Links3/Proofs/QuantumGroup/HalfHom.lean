import Canon.Bridge.Proofs.QuantumGroup.Halves
import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Lemmas.Links.QuantumGroup.PlusMinusRelations
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation

/-!
# The maps from Lusztig's algebra to the quantum group

`Canon.QuantumGroup.posHom` and `Canon.QuantumGroup.negHom` map the algebra presented by the quantum
Serre relations to the quantum group of the root lattice, over any field and at any parameter. Over
`ℚ(q)`, at the parameter `q` or `q⁻¹`, that algebra is Lusztig's algebra `f`, and they are the
official maps `x ↦ x⁺` and `x ↦ x⁻` for the root lattice.

## Main definitions and results

* `lusztigAlgebraEquiv`, `lusztigAlgebraEquiv_theta`: the isomorphism with Lusztig's algebra.
* `quantumGroupEquiv_posHom`, `quantumGroupEquiv_negHom`: the maps correspond.
-/

noncomputable section

namespace Published3.Links.RootDatum

open _root_.QuantumGroup Canon.RootDatum.TriangularModel

variable {I : Type*} (D : Canon.CartanDatum I) {v : (RatFunc ℚ)ˣ}

/-- The quantum Serre elements at the parameter `q` or `q⁻¹` are the official ones at `q`. -/
theorem quantumSerre_generic (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹)
    {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (x : I → A) (i j : I) :
    D.quantumSerre v x i j =
      qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ (cartanDatum D).d i)
        ((cartanDatum D).serreExp i j) (x i) (x j) := by
  rw [← otherQuantumSerre_eq]
  rcases hv with rfl | rfl
  · rfl
  · exact D.quantumSerre_inv_param _ x i j

variable (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹)

include hv in
/-- The elements `θ_i` of the algebra presented by the quantum Serre relations give a map from
Lusztig's algebra. -/
private theorem existsUnique_toPos :
    ∃! φ : LusztigAlgebraB (cartanDatum D) →ₐ[RatFunc ℚ] Pos D v,
      ∀ i, φ (LusztigAlgebraB.theta (cartanDatum D) i) = theta D v i :=
  LusztigAlgebraB.existsUnique_algHom_of_qSerre (cartanDatum D) (theta D v) fun i j hij =>
    (quantumSerre_generic D hv _ i j).symm.trans (quantumSerre_theta v hij)

/-- The algebra presented by the quantum Serre relations over `ℚ(q)`, at the parameter `q` or `q⁻¹`,
is isomorphic to Lusztig's algebra `f`. -/
def lusztigAlgebraEquiv : Pos D v ≃ₐ[RatFunc ℚ] LusztigAlgebraB (cartanDatum D) :=
  AlgEquiv.ofAlgHom
    (Pos.lift (LusztigAlgebraB.theta (cartanDatum D)) fun i j hij =>
      (quantumSerre_generic D hv _ i j).trans (LusztigAlgebraB.qSerre_theta _ hij))
    (existsUnique_toPos D hv).choose
    ((LusztigAlgebraB.existsUnique_algHom_of_qSerre (cartanDatum D) (LusztigAlgebraB.theta _)
      fun _ _ hij => LusztigAlgebraB.qSerre_theta _ hij).unique
      (fun i => (congrArg _ ((existsUnique_toPos D hv).choose_spec.1 i)).trans
        (Pos.lift_theta _ _ i)) fun _ => rfl)
    (Pos.hom_ext fun i => (congrArg _ (Pos.lift_theta _ _ i)).trans
      ((existsUnique_toPos D hv).choose_spec.1 i))

/-- The isomorphism with Lusztig's algebra keeps the generators `θ_i`. -/
theorem lusztigAlgebraEquiv_theta (i : I) :
    lusztigAlgebraEquiv D hv (theta D v i) = LusztigAlgebraB.theta (cartanDatum D) i :=
  Pos.lift_theta _ _ i

/-- **The map `x ↦ x⁺`.** The isomorphisms of the algebras carry `Canon.QuantumGroup.posHom` to the
official map for the root lattice. -/
theorem quantumGroupEquiv_posHom (x : Pos D v) :
    quantumGroupEquiv D.rootLattice v (Canon.QuantumGroup.posHom D v x) =
      Published.QuantumGroup.plusHom hv (latticeDatum D.rootLattice)
        (lusztigAlgebraEquiv D hv x) := by
  refine AlgHom.congr_fun (φ₁ := (quantumGroupEquiv D.rootLattice v).toAlgHom.comp
    (Canon.QuantumGroup.posHom D v)) (φ₂ := (Published.QuantumGroup.plusHom hv _).comp
      (lusztigAlgebraEquiv D hv).toAlgHom) (Pos.hom_ext fun i => ?_) x
  exact ((congrArg _ (Canon.QuantumGroup.posHom_theta i)).trans (quantumGroupEquiv_E _ v i)).trans
    ((congrArg _ (lusztigAlgebraEquiv_theta D hv i)).trans
      (Published.QuantumGroup.plusHom_theta hv _ i)).symm

/-- **The map `x ↦ x⁻`.** The isomorphisms of the algebras carry `Canon.QuantumGroup.negHom` to the
official map for the root lattice. -/
theorem quantumGroupEquiv_negHom (x : Pos D v) :
    quantumGroupEquiv D.rootLattice v (Canon.QuantumGroup.negHom D v x) =
      Published.QuantumGroup.minusHom hv (latticeDatum D.rootLattice)
        (lusztigAlgebraEquiv D hv x) := by
  refine AlgHom.congr_fun (φ₁ := (quantumGroupEquiv D.rootLattice v).toAlgHom.comp
    (Canon.QuantumGroup.negHom D v)) (φ₂ := (Published.QuantumGroup.minusHom hv _).comp
      (lusztigAlgebraEquiv D hv).toAlgHom) (Pos.hom_ext fun i => ?_) x
  exact ((congrArg _ (Canon.QuantumGroup.negHom_theta i)).trans (quantumGroupEquiv_F _ v i)).trans
    ((congrArg _ (lusztigAlgebraEquiv_theta D hv i)).trans
      (Published.QuantumGroup.minusHom_theta hv _ i)).symm

end Published3.Links.RootDatum
