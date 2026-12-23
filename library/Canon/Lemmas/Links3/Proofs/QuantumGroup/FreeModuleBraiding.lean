import Canon.Hadic.ModuleCategory
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalTensorPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IsUniversalRMatrixFor
import Canon.Other.Proofs.Lemmas.QuantumGroup.FormalModuleBraided

/-!
# The braiding of topologically free modules of the quantum group

A module `V[[ℏ]]` of the quantum group over formal power series is given in the proofs by series of
endomorphisms of `V` for the symbols `H i`, `E i`, `F i`.  When `V` is free it is an official
topologically free module over the quantum group.  For the coproduct of the symbols and the class of
a series `R` which exchanges the coproduct and its opposite, the official braiding is the map of the
proofs: the action of `R` followed by the exchange of the two factors.

## Main definitions and results

* `toHadic`: a module of the proofs as an official topologically free module.
* `tensorAction_toHadic`: the two actions of the completed tensor square agree.
* `tensorObj_toHadic`: the tensor products of two modules agree.
* `braidHom_toHadic`: the official braiding is the series `braidingSeries`.
* `braidHom_toHadic_eq_braidIso`: it is the isomorphism `braidIso`.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries Canon Canon.FormalQuantumGroup Canon.FormalQuantumGroup.TopologicallyFreeModule

open scoped TensorProduct

universe u

variable {I : Type} {k : Type u} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

/-- The action of the quantum group on a module given by an action of the symbols. -/
def moduleAction (V : TopologicallyFreeModule a d) :
    Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] Hadic.FormalSeries (Module.End k V.space) where
  toRingHom := (definingIdeal a d).ringCon.lift
    ((Hadic.FormalSeries.toPowerSeries (S := Module.End k V.space)).symm.toRingHom.comp
      (HAdic.extend V.action).toRingHom)
    fun x y h => by
      refine sub_eq_zero.1 ?_
      rw [← map_sub]
      exact congrArg Hadic.FormalSeries.toPowerSeries.symm
        (HAdic.extend_eq_zero_of_mem_closedSpan V.action (fun r hr => V.rel r hr)
          ((TwoSidedIdeal.rel_iff _ _ _).1 h))
  commutes' r := congrArg (Hadic.FormalSeries.toPowerSeries (S := Module.End k V.space)).symm
    (HAdic.extend_scalarSeries V.action r)

/-- The action of the class of a series. -/
theorem moduleAction_mk (V : TopologicallyFreeModule a d) (u : PowerSeries (Free I k)) :
    Hadic.FormalSeries.toPowerSeries (moduleAction V (mk a d u)) = HAdic.extend V.action u :=
  rfl

/-- A module of the proofs over a free space, as an official topologically free module. -/
@[simps V ρ]
def toHadic (V : TopologicallyFreeModule a d) [Module.Free k V.space] :
    Hadic.TopologicallyFreeModule k (Canon.FormalQuantumGroup a d) where
  V := V.space
  ρ := moduleAction V

/-- An element in a leg of the completed tensor square. -/
theorem square_symm_tensorLeg (i : Fin 2) (x : Canon.FormalQuantumGroup a d) :
    (square a d).symm (tensorLeg a d i x) = ![Hadic.tmul k x 1, Hadic.tmul k 1 x] i := by
  rw [AlgEquiv.symm_apply_eq]
  fin_cases i <;> simp [square_tmul]

variable (V W : TopologicallyFreeModule a d) [Module.Free k V.space] [Module.Free k W.space]

/-- **The action of the completed tensor square.**  The class of a series acts on the tensor product
of two modules in the same way on both sides. -/
theorem tensorAction_toHadic (R : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    Hadic.FormalSeries.toPowerSeries
        (Hadic.TopologicallyFreeModule.tensorAction (toHadic V) (toHadic W)
          ((square a d).symm (tensorMk a d R))) =
      HAdic.extend (pairAction V W) R := by
  let φ := Hadic.TopologicallyFreeModule.tensorAction (toHadic V) (toHadic W)
  refine congrArg Hadic.FormalSeries.toPowerSeries (DFunLike.congr_fun (seriesHom_ext (k := k)
    (f := (φ.comp (square a d).symm.toAlgHom).toRingHom.comp (tensorMk a d).toRingHom)
    (g := (Hadic.FormalSeries.toPowerSeries
      (S := Module.End k (V.space ⊗[k] W.space))).symm.toRingHom.comp
        (HAdic.extend (pairAction V W)).toRingHom) ?_ ?_ (fun c => ?_) fun i u => ?_) R)
  · simp [tensorMk_X]
  · refine Hadic.FormalSeries.toPowerSeries.injective ?_
    refine (HAdic.extend_X (pairAction V W)).trans ?_
    rw [Hadic.FormalSeries.toPowerSeries_smul, map_one, mul_one, map_X]
    rfl
  · refine Hadic.FormalSeries.toPowerSeries.injective ?_
    refine Eq.trans ?_ (HAdic.extend_apply_C (pairAction V W) _).symm
    refine (congrArg (fun z => Hadic.FormalSeries.toPowerSeries
      (φ.comp (square a d).symm.toAlgHom z)) (tensorMk_C_algebraMap c)).trans ?_
    rw [AlgHom.commutes, Hadic.FormalSeries.algebraMap_apply, map_C]
    exact ((AlgHom.commutes (pairAction V W) c).trans algebraMap_apply).symm
  · refine Hadic.FormalSeries.toPowerSeries.injective ?_
    change Hadic.FormalSeries.toPowerSeries (Hadic.TopologicallyFreeModule.tensorAction (toHadic V)
      (toHadic W) ((square a d).symm (tensorLeg a d i (mk a d u)))) =
        HAdic.extend (pairAction V W) (legSeries i u)
    rw [square_symm_tensorLeg]
    fin_cases i
    · refine Eq.trans (congrArg _ (Hadic.TopologicallyFreeModule.tensorAction_tmul _ _ _ _)) ?_
      rw [map_one, map_one, mul_one]
      exact (extend_pairAction_legSeries V W u).1.symm
    · refine Eq.trans (congrArg _ (Hadic.TopologicallyFreeModule.tensorAction_tmul _ _ _ _)) ?_
      rw [map_one, map_one, one_mul]
      exact (extend_pairAction_legSeries V W u).2.symm

/-- The exchange of the two factors of the completed tensor square is that of the series. -/
theorem completedTensorComm_square_symm (R : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    Hadic.completedTensorComm k _ _ ((square a d).symm (tensorMk a d R)) =
      (square a d).symm (tensorMk a d (HAdic.flip R)) := by
  refine DFunLike.congr_fun (seriesHom_ext (k := k)
    (f := ((Hadic.completedTensorComm k _ _).comp (square a d).symm.toAlgHom).toRingHom.comp
      (tensorMk a d).toRingHom)
    (g := (square a d).symm.toAlgHom.toRingHom.comp
      ((tensorMk a d).toRingHom.comp HAdic.flip.toRingHom)) ?_ ?_ (fun c => ?_) fun i u => ?_) R
  · simp [tensorMk_X]
  · simp [tensorMk_X, HAdic.flip, mapAlgHom_apply]
  · have hc : HAdic.flip (PowerSeries.C (algebraMap k (⨂[k] _ : Fin 2, Free I k) c)) =
        PowerSeries.C (algebraMap k _ c) := by
      rw [HAdic.flip, mapAlgHom_apply, map_C]
      exact congrArg _ (AlgHom.commutes (placeLegs ⟨![(1 : Fin 2), 0], by decide⟩) c)
    refine (congrArg ((Hadic.completedTensorComm k _ _).comp (square a d).symm.toAlgHom)
      (tensorMk_C_algebraMap c)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (square a d).symm.toAlgHom (tensorMk a d z)) hc).symm
    rw [tensorMk_C_algebraMap, AlgHom.commutes, AlgHom.commutes]
  · change Hadic.completedTensorComm k _ _ ((square a d).symm (tensorLeg a d i (mk a d u))) =
      (square a d).symm (tensorMk a d (HAdic.flip (legSeries i u)))
    rw [HAdic.flip, HAdic.mapAlgHom_placeLegs_legSeries]
    change _ = (square a d).symm (tensorLeg a d _ (mk a d u))
    rw [square_symm_tensorLeg, square_symm_tensorLeg]
    fin_cases i <;> simp [Hadic.completedTensorComm_tmul]

/-- When the coproduct of the symbols respects the relations it gives a coproduct of the quantum
group with values in the completed tensor square. -/
theorem exists_comul (h : IsCompatible a d) :
    ∃ Δ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧]
        Hadic.completedTensor k (Canon.FormalQuantumGroup a d) (Canon.FormalQuantumGroup a d),
      ∀ u, square a d (Δ (mk a d u)) = tensorMk a d (HAdic.extend (comul d) u) := by
  obtain ⟨Δ, hΔ⟩ := exists_comul_iff.2 h.1
  exact ⟨(square a d).symm.toAlgHom.comp Δ, fun u =>
    ((square a d).apply_symm_apply _).trans (hΔ u)⟩

section Comultiplication

variable {Δ : Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧]
    Hadic.completedTensor k (Canon.FormalQuantumGroup a d) (Canon.FormalQuantumGroup a d)}
  (hΔ : ∀ u, square a d (Δ (mk a d u)) = tensorMk a d (HAdic.extend (comul d) u))

include hΔ

/-- A series which exchanges the coproduct of the symbols and its opposite does so for the quantum
group. -/
theorem mul_comul {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR : ∀ x, HAdic.flip (comul d x) * R - R * comul d x ∈ relationIdeal d a 2)
    (x : Canon.FormalQuantumGroup a d) :
    (square a d).symm (tensorMk a d R) * Δ x =
      Hadic.completedTensorComm k _ _ (Δ x) * (square a d).symm (tensorMk a d R) := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  rw [show Δ (mk a d u) = (square a d).symm (tensorMk a d (HAdic.extend (comul d) u)) from
    (AlgEquiv.eq_symm_apply _).2 (hΔ u), completedTensorComm_square_symm, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul]
  refine congrArg (square a d).symm (tensorMk_eq_tensorMk_iff.2 ?_).symm
  rw [show HAdic.flip (HAdic.extend (comul d) u) = HAdic.extend (HAdic.flip.comp (comul d)) u from
    (HAdic.extend_map_left _ (comul d) u).symm]
  exact HAdic.extend_mul_sub_mul_extend_mem_closedSpan (F := HAdic.flip.comp (comul d))
    (G := comul d) hR u

variable (V W : TopologicallyFreeModule a d) [Module.Free k V.space] [Module.Free k W.space]

/-- The action on a tensor product. -/
theorem tensorAction_comp (h : IsCompatible a d) :
    (Hadic.TopologicallyFreeModule.tensorAction (toHadic V) (toHadic W)).comp Δ =
      moduleAction (tensor h V W) := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨u, rfl⟩ := mk_surjective x
  refine Hadic.FormalSeries.toPowerSeries.injective ?_
  have e := tensorAction_toHadic V W (HAdic.extend (comul d) u)
  rw [← hΔ, AlgEquiv.symm_apply_apply, ← HAdic.extend_extend] at e
  exact e

/-- **The tensor product** of two modules is the same on both sides. -/
theorem tensorObj_toHadic (h : IsCompatible a d) :
    Hadic.TopologicallyFreeModule.tensorObj Δ (toHadic V) (toHadic W) =
      toHadic (tensor h V W) := by
  rw [Hadic.TopologicallyFreeModule.tensorObj, tensorAction_comp hΔ V W h]
  rfl

/-- **The braiding.**  When `R` exchanges the coproduct of the symbols and its opposite, the
official braiding of the class of `R` is the action of `R` followed by the exchange of the two
factors. -/
theorem braidHom_toHadic {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR : ∀ x, HAdic.flip (comul d x) * R - R * comul d x ∈ relationIdeal d a 2) :
    (Hadic.TopologicallyFreeModule.braidHom Δ ((square a d).symm (tensorMk a d R)) (toHadic V)
      (toHadic W)).1 = braidingSeries V W R := by
  have h := tensorAction_toHadic V W R
  rw [← Hadic.TopologicallyFreeModule.braidElement_of_forall Δ (mul_comul hΔ hR)] at h
  exact (FormalHom.const_comp _ _).trans (funext fun N => congrArg
    (fun s : PowerSeries (Module.End k (V.space ⊗[k] W.space)) =>
      (TensorProduct.comm k V.space W.space).toLinearMap ∘ₗ PowerSeries.coeff N s) h)

/-- **The braiding isomorphism.**  The official braiding of the class of an invertible `R` is the
isomorphism of the proofs. -/
theorem braidHom_toHadic_eq_braidIso (h : IsCompatible a d)
    {R R' : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hR' : R * R' - 1 ∈ relationIdeal d a 2 ∧ R' * R - 1 ∈ relationIdeal d a 2)
    (hR : ∀ x, HAdic.flip (comul d x) * R - R * comul d x ∈ relationIdeal d a 2) :
    (Hadic.TopologicallyFreeModule.braidHom Δ ((square a d).symm (tensorMk a d R)) (toHadic V)
      (toHadic W)).1 = (braidIso h hR' hR V W).hom.series :=
  braidHom_toHadic hΔ V W hR

end Comultiplication

end Published3.Links.FormalQuantumGroup
