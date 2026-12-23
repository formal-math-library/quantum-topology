/-
The coproducts of the quantum group over formal power series into sets of legs.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.DrinfeldLattice
import Canon.Published3.QuantumGroup.Defect

/-!
# Coproducts into sets of legs

The proofs define the iterated coproduct of the quantum group over `k⟦ℏ⟧` into a set `T` of legs by
its values on the symbols.  The official coproduct `Δ_T` puts the legs of the iterated coproduct of
order `|T|` into the places of `T`.  The isomorphisms of the quantum groups and of their completed
tensor powers match these maps and their alternating sums.

## Main results

* `power_legsComul_eq_comulLegs`: the coproducts into sets of legs agree.
* `power_defect_eq_defect`: the defects agree.
-/

noncomputable section

namespace Published3.Links.CoproductLegs

open PowerSeries Canon Canon.FormalQuantumGroup
open QuantumGroup (UhB)
open QuantumGroup.UhB (halfParameter)
open Published3.DrinfeldJimbo (comulLegs placeTensor_apply)
open Published3.Links.CompletedPower
open Published3.Links.DrinfeldLattice (place legsComul_map power_legsComul)
open Published3.Links.FormalQuantumGroup (equiv powerLift_tensorLeg algHom_ext_legs)

open scoped TensorProduct

variable {I : Type*} {k : Type*} [CommRing k] {n : ℕ}

/-- The official map of tensor powers takes the leg `i` to the `i`-th leg of the set. -/
theorem placeLegs_single {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (T : Finset (Fin n)) (i : Fin T.card) (x : A) :
    DrinfeldJimbo.placeLegs (R := R) T
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Fin T.card => A) i x) =
      PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Fin n => A) (T.orderEmbOfFin rfl i)
        x := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    DrinfeldJimbo.placeLegs, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    placeTensor_apply]
  congr 1 with j
  have hi : (T.orderEmbOfFin rfl i : Fin n) = T.orderIsoOfFin rfl i := rfl
  simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_apply]
  split_ifs with hj h1 h2 h2 h2
  · rfl
  · exact absurd (by rw [hi, ← h1, OrderIso.apply_symm_apply]) h2
  · exact absurd ((OrderIso.symm_apply_eq _).2 (Subtype.ext (h2.trans hi))) h1
  · rfl
  · exact absurd (h2 ▸ T.orderEmbOfFin_mem rfl i) hj
  · rfl

variable [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

section

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (e : Canon.FormalQuantumGroup a d ≃ₐ[k⟦X⟧] A)

omit [Algebra ℚ k] in
/-- The official map of completed tensor powers takes the leg `i` to the `i`-th leg of the set. -/
theorem completionMap_placeLegs_leg (T : Finset (Fin n)) (i : Fin T.card) (x : A) :
    Hadic.completionMap k (DrinfeldJimbo.placeLegs T) (leg k A i x) =
      leg k A (T.orderEmbOfFin rfl i) x := by
  rw [leg, AlgHom.comp_apply, Hadic.completionMap_toCompletion, placeLegs_single]
  rfl

/-- The isomorphisms of completed tensor powers match the maps that put legs into places. -/
theorem power_place (T : Finset (Fin n)) (x : TensorPower a d T.card) :
    power n e (place a d (T.orderEmbOfFin rfl).toEmbedding x) =
      Hadic.completionMap k (DrinfeldJimbo.placeLegs T) (power T.card e x) := by
  have h : (power n e).toAlgHom.comp (place a d (T.orderEmbOfFin rfl).toEmbedding) =
      (Hadic.completionMap k (DrinfeldJimbo.placeLegs T)).comp (power T.card e).toAlgHom :=
    algHom_ext_legs fun i y => by
      have h1 : place a d (T.orderEmbOfFin rfl).toEmbedding (tensorLeg a d i y) =
          tensorLeg a d (T.orderEmbOfFin rfl i) y := powerLift_tensorLeg _ _ i y
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h1]
      exact (power_tensorLeg e _ y).trans ((completionMap_placeLegs_leg T i (e y)).symm.trans
        (congrArg _ (power_tensorLeg e i y).symm))
  exact DFunLike.congr_fun h x

omit [Algebra ℚ k] in
/-- With all legs in the set the counit is applied nowhere. -/
theorem gMap_univ (ε : A →ₐ[k⟦X⟧] k⟦X⟧) (x : Hadic.completedPower k A n) :
    Export.DrinfeldLattice.gMap ε Finset.univ x = x := by
  have h : Export.DrinfeldLattice.gMap ε Finset.univ =
      AlgHom.id k⟦X⟧ (Hadic.completedPower k A n) :=
    completedPower_algHom_ext fun i y => by
      rw [Published3.Links.DrinfeldLattice.leg_eq, Export.DrinfeldLattice.gMap_pure]
      simp
  exact DFunLike.congr_fun h x

end

variable {C : QuantumGroup.CartanDatum I} {w : List I} (h : IsStandardData C.toOther d w)
  (hd : ∀ i, (d i : k) = C.d i)

/-- **The coproducts into sets of legs agree.** -/
theorem power_legsComul_eq_comulLegs (T : Finset (Fin n))
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    power n (equiv C d hd) (h.legsComul T x) =
      comulLegs k C (halfParameter k) T (equiv C d hd x) := by
  have hT : Finset.univ.map (T.orderEmbOfFin rfl).toEmbedding = T := by simp
  conv_lhs => rw [← hT, legsComul_map, power_place, power_legsComul, gMap_univ]
  rfl

/-- **The defects agree.** -/
theorem power_defect_eq_defect (S : Finset (Fin n)) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    power n (equiv C d hd) (h.defect S x) =
      DrinfeldJimbo.defect k C (halfParameter k) S (equiv C d hd x) := by
  rw [IsStandardData.defect, DrinfeldJimbo.defect, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, power_legsComul_eq_comulLegs,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hT)]

end Published3.Links.CoproductLegs
