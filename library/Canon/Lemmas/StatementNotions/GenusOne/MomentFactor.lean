/-
The moment map of a handle as a product of two commuting maps of the quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.HandleAction
import Canon.Lemmas.StatementNotions.GenusOne.InnerCommutant
import Canon.Lemmas.StatementNotions.GenusOne.LoopGenerators
import Canon.Lemmas.StatementNotions.GenusOne.LoopInner
import Canon.Lemmas.StatementNotions.GenusOne.MomentAction
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# The second factor of the moment map of a handle

Let the quantum group `U` of `G` act by `l` as one loop of a handle and by `m` as its boundary.
Then `m` is the product of `l` and an algebra map that commutes with it.

## Main results

* `StatementNotions.GenusOne.IsRMatrixLeg.exists_factor`: this algebra map, with the laws of the other
  loop.
-/

open QuantumGroup ChainFactorization TensorProduct WithConv

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {P : HalfRMatrix G q}

/-- The coproduct of a central torus element, with its first leg on an object. -/
theorem firstLeg_weightAction_K (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    (V : LusztigRep G ℂ q) (y : Λ) :
    firstLeg (weightAction D V) (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      1 ⊗ₜ Uq.latticeSpecialization.K ℂ _ q (orderOf q • y) := by
  classical
  rw [firstLeg, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    Uq.latticeSpecialization.comul_K (injective_rootSum_weightDatum G) G.isFiniteType
      SmallHopf.isGoodValue, Algebra.TensorProduct.map_tmul, weightAction_K]
  congr 1
  exact V.linearMap_ext fun z v hv => by simp [V.scale_apply_of_mem _ hv, hD]

/-- **The second factor of the moment map of a handle**: an algebra map `r` that commutes with the
map `l` of one loop, such that the moment map is `l * r`.  The other loop commutes with the moment
map and carries the coproduct of `l` to `l`. -/
theorem IsRMatrixLeg.exists_factor
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {B : Type*} [Ring B] [Algebra ℂ B]
    {e : moduliAlgebra D 1 →ₐ[ℂ] B} {l m : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B}
    (hl : ∀ V, secondLeg _ l (P.matrix V) = secondLeg _ e (loopMatrix D 1 (.b 0) V))
    (hlK : ∀ y b, Commute (l (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y))) b)
    (hm : ∀ V, secondLeg _ m (P.matrix V) = secondLeg _ e (momentMatrix D 1 V))
    (hmK : ∀ y b, Commute (m (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y))) b) :
    ∃ r : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B,
      toConv m.toLinearMap = toConv l.toLinearMap * toConv r.toLinearMap ∧
      (∀ u v, Commute (l u) (r v)) ∧ ∀ V, ∃ C : Module.End ℂ V.obj.V ⊗[ℂ] B, IsUnit C ∧
        (∀ u, Commute C (secondLeg _ m (firstLeg (weightAction D V.obj) u))) ∧
        (∀ u, secondLeg _ l (P.lowerMatrix V) * C *
            secondLeg _ l (firstLeg (weightAction D V.obj) u) =
          1 ⊗ₜ l u * (secondLeg _ l (P.lowerMatrix V) * C)) ∧
        secondLeg _ m (P.upperMatrix V * P.lowerMatrix V) * C *
            secondLeg _ l (P.upperMatrix V * P.lowerMatrix V) =
          twistSqInv D V ⊗ₜ 1 * secondLeg _ l (P.upperMatrix V * P.lowerMatrix V) * C := by
  let Z := Set.range fun y => Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • y)
  have hH := P.adjoin_entries_eq_top (Fact.out : G.IsFrobeniusOrder q)
  have hZ : ∀ z ∈ Z, ∀ V : FreeLusztigRep G ℂ q, firstLeg (weightAction D V.obj) z = 1 ⊗ₜ z := by
    rintro _ ⟨y, rfl⟩ V
    exact firstLeg_weightAction_K hD V.obj y
  have hlZ : ∀ z ∈ Z, ∀ b, Commute (l z) b := Set.forall_mem_range.2 hlK
  have hmZ : ∀ z ∈ Z, ∀ b, Commute (m z) b := Set.forall_mem_range.2 hmK
  have hc := hR.commute_loopMatrix hH hZ hmZ hm
  obtain ⟨r, hr, hlr⟩ := exists_algHom_commute l m
    (hR.innerAct_eq hH hlZ fun V u => (hl V).symm ▸ hc (.b 0) V u)
  refine ⟨r, hr, hlr, fun V => ⟨secondLeg _ e (loopMatrix D 1 (.aInv 0) V), ?_, hc _ V,
    hR.mul_firstLeg hH hZ hlZ hl V, ?_⟩⟩
  · exact .map (secondLeg _ e) ⟨⟨_, _, loopMatrix_mul_loopMatrix_inv (.aInv 0) V,
      loopMatrix_mul_loopMatrix_inv (.a 0) V⟩, rfl⟩
  · have h := congrArg (secondLeg _ e) (momentMatrix_mul_mul D V)
    simp only [map_mul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at h
    rw [← HalfRMatrix.matrix, hm, hl]
    exact h

end StatementNotions.GenusOne

end
