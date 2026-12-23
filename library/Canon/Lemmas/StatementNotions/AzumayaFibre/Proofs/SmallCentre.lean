/-
The `ℓ`-centre in the small quantum group.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.SmallQuotient
import Canon.RingTheory.Bialgebra.ExtAlgebra.Proofs.SmallQuotient

/-!
# The `ℓ`-centre in the small quantum group

The map of `U_q` to the small quantum group that acts on the objects of finite rank is the counit on
the `ℓ`-centre: there the map to Lusztig's quantum group with `K_i ^ ℓ = 1` is the counit, and this
one acts on the objects of finite rank.

## Main results

* `StatementNotions.SmallHopf.specToSmallHopf_of_mem_lCenter`: on the `ℓ`-centre it is the counit.
* `StatementNotions.SmallHopf.lTensor_comulSpec_of_mem_lCenter`: so an element `x` of the `ℓ`-centre
  has the coproduct `x ⊗ 1` with the second factor in the small quantum group.
* `StatementNotions.SmallHopf.rTensor_comulSpec_of_mem_lCenter`: with the first factor in the small
  quantum group it has the coproduct `1 ⊗ x`.
-/

open TensorProduct QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **On the `ℓ`-centre the map is the counit.** -/
theorem specToSmallHopf_of_mem_lCenter {w : List I} (hw : G.cartan.IsLongestWord w)
    {x : Uq.deConciniKacSpecialization ℂ G.cartan q}
    (hx : x ∈ Uq.deConciniKacSpecialization.lCenter ℂ G.cartan q w (orderOf q)) :
    specToSmallHopf G q x = algebraMap ℂ _ (Uq.counitSpec ℂ G.cartan q x) := by
  have hC := G.isFiniteType
  rw [← Uq.range_lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw] at hx
  obtain ⟨f, rfl⟩ := hx
  refine (Ideal.Quotient.eq (I := kernel G q)).2 fun V => ?_
  -- the objects of finite rank are representations of the reduced quantum group
  let φ : G.cartan.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V.obj.V :=
    V.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum ℂ q)
  have hφ {a b} (h : CartanDatum.TorusPowRel G.cartan ℂ q (orderOf q) a b) : φ a = φ b := by
    obtain ⟨i⟩ := h
    rw [map_pow, map_one]
    have h1 := congrArg (rep V) (K_pow_orderOf (G := G) (q := q) (G.latticeDatum.root i))
    rw [map_pow, map_one] at h1
    refine Eq.trans (congrArg (· ^ orderOf q) ?_) h1
    refine (congrArg V.obj.ρ (RestrictedUq.ofRootLattice_K G.latticeDatum ℂ q _)).trans ?_
    exact congrArg (fun μ => V.obj.ρ (RestrictedUq.K _ ℂ q μ)) (Uq.rootSum_root _ i)
  let φ' : G.cartan.reducedLusztigQuantumGroup ℂ q (orderOf q) →ₐ[ℂ] Module.End ℂ V.obj.V :=
    RingQuot.liftAlgHom ℂ ⟨φ, fun _ _ => hφ⟩
  have h2 := congrArg φ' (Uq.specToLusztig_lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime
    isPrimitiveRoot hw f)
  rw [AlgHom.commutes, ← Uq.counitSpec_lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime
    isPrimitiveRoot hw] at h2
  rw [Subalgebra.coe_sub, map_sub, sub_eq_zero]
  refine Eq.trans ?_ (h2.trans (AlgHom.commutes V.obj.ρ _).symm)
  exact (RingQuot.liftAlgHom_mkAlgHom_apply ℂ φ (fun _ _ => hφ) _).symm

/-- The coproduct of an element of the `ℓ`-centre, with the second factor in the small quantum
group. -/
theorem lTensor_comulSpec_of_mem_lCenter {w : List I} (hw : G.cartan.IsLongestWord w)
    {x : Uq.deConciniKacSpecialization ℂ G.cartan q}
    (hx : x ∈ Uq.deConciniKacSpecialization.lCenter ℂ G.cartan q w (orderOf q)) :
    (specToSmallHopf G q).toLinearMap.lTensor _ (Uq.comulSpec G.isFiniteType isGoodValue x) =
      x ⊗ₜ 1 := by
  have hC := G.isFiniteType
  rw [← Uq.range_lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw] at hx
  obtain ⟨f, rfl⟩ := hx
  let e := Uq.lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw
  let ε := LaurentCotangent.aug ℂ (Fin w.length) I (Fin w.length)
  have h1 (f) : specToSmallHopf G q (e f) = algebraMap ℂ _ (ε f) := by
    rw [specToSmallHopf_of_mem_lCenter hw (by
      rw [← Uq.range_lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw]
      exact ⟨f, rfl⟩), Uq.counitSpec_lCenterHom]
  have h2 (t) : (specToSmallHopf G q).toLinearMap.lTensor _ (Algebra.TensorProduct.map e e t) =
      e (InfinitesimalTranslation.contractRight ε.toLinearMap t) ⊗ₜ 1 := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
    | tmul x y => simp [h1, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  have h3 := h2 (Uq.lCenterComul hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw f)
  rwa [Uq.map_lCenterComul, Uq.contractRight_aug_lCenterComul] at h3

/-- The coproduct of an element of the `ℓ`-centre, with the first factor in the small quantum
group. -/
theorem rTensor_comulSpec_of_mem_lCenter {w : List I} (hw : G.cartan.IsLongestWord w)
    {x : Uq.deConciniKacSpecialization ℂ G.cartan q}
    (hx : x ∈ Uq.deConciniKacSpecialization.lCenter ℂ G.cartan q w (orderOf q)) :
    (specToSmallHopf G q).toLinearMap.rTensor _ (Uq.comulSpec G.isFiniteType isGoodValue x) =
      1 ⊗ₜ x := by
  have hC := G.isFiniteType
  rw [← Uq.range_lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw] at hx
  obtain ⟨f, rfl⟩ := hx
  let e := Uq.lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw
  let ε := LaurentCotangent.aug ℂ (Fin w.length) I (Fin w.length)
  have h1 (f) : specToSmallHopf G q (e f) = algebraMap ℂ _ (ε f) := by
    rw [specToSmallHopf_of_mem_lCenter hw (by
      rw [← Uq.range_lCenterHom hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw]
      exact ⟨f, rfl⟩), Uq.counitSpec_lCenterHom]
  have h2 (t) : (specToSmallHopf G q).toLinearMap.rTensor _ (Algebra.TensorProduct.map e e t) =
      1 ⊗ₜ e (InfinitesimalTranslation.contractLeft ε.toLinearMap t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.tmul_add]
    | tmul x y => simp [h1, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  have h3 := h2 (Uq.lCenterComul hC hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw f)
  rwa [Uq.map_lCenterComul, Uq.contractLeft_aug_lCenterComul] at h3

end StatementNotions.SmallHopf

end
