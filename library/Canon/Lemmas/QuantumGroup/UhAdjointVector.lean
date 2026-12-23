import Canon.Hadic.TensorSquare
import Canon.Lemmas.Lie.AdjointSquare
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhHighestWeight
import Canon.Lemmas.Lie.Cabling.Pull

/-!
# Top vectors of the adjoint module pulled back to `U_h`

Let `g` be a finite-dimensional Lie algebra over a field `K` of characteristic zero and
`ψ : U_h → U(g)[[h]]` an algebra map from the `h`-adic quantum group.  Through `ψ` and the
adjoint representation, `g[[h]]` is a topologically free module of `U_h`
(`QuantumGroup.UhB.adjointPullback`), and the completed tensor square of `U_h` acts on
`(g ⊗ g)[[h]]` through its image in `(U(g) ⊗ U(g))[[h]]` and the tensor square of the adjoint
representation.

The main result is `QuantumGroup.UhB.exists_adjoint_topVector`: if `ψ(H_i)` has constant term
`h_i` and `e` spans a joint weight space of the `ad h_i`, of weight `θ`, above which no weight
occurs, then `e` is the constant term of a formal vector `m` of weight `θ` for the `ψ(H_i)`,
killed by the `ψ(E_i)`, and the image of the universal R-matrix and its flip multiply `m ⊗ m`
by `exp (-t h ∑ d_i c_ij d_j θ_i θ_j)`.
-/

universe u

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {S T U : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T]
  [Ring U] [Algebra k U]

/-- Applying two algebra maps to the coefficients one after the other is applying their
composite. -/
theorem map_map (f : S →ₐ[k] T) (f' : T →ₐ[k] U) (x : FormalSeries S) :
    map f' (map f x) = map (f'.comp f) x := by
  apply toPowerSeries.injective
  rw [toPowerSeries_map, toPowerSeries_map, toPowerSeries_map]
  ext n
  rw [coeff_map, coeff_map, coeff_map]
  rfl

end FormalSeries

end Hadic

namespace UniversalEnvelopingAlgebra

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

/-- The exchange of the two factors of the tensor square of `U(g)` sends an element placed in
a factor to the same element placed in the other factor. -/
theorem tensorPowerMap_swap_singleAlgHom (i : Fin 2) (a : UniversalEnvelopingAlgebra k g) :
    tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))
        (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i a) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) (Equiv.swap 0 1 i) a := by
  rw [← pull_fin, ← legs_eq_pull k g (Equiv.swap (0 : Fin 2) 1).toEmbedding _ (by decide),
    legs_singleAlgHom]
  rfl

end UniversalEnvelopingAlgebra

namespace QuantumGroup

namespace UhB

open Hadic UniversalEnvelopingAlgebra

variable {K : Type u} [Field K] {g : Type u} [LieRing g] [LieAlgebra K g]

section Pullback

variable {A : Type*} [Ring A] [Algebra K⟦X⟧ A]

/-- The adjoint module `g[[h]]` of `U(g)[[h]]`, as a topologically free module of a
`K⟦X⟧`-algebra `A` through an algebra map `ψ : A → U(g)[[h]]`. -/
noncomputable def adjointPullback (ψ : A →ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g)) :
    TopologicallyFreeModule K A where
  V := g
  ρ := (FormalSeries.map (adjoint K g)).comp ψ

/-- The action of `A ⊗̂ A` on `(g ⊗ g)[[h]]`, for the adjoint module pulled back along `ψ`, is
the action of the image in `(U(g) ⊗ U(g))[[h]]` through the tensor square of the adjoint
representation. -/
theorem toPowerSeries_tensorAction_adjointPullback
    (ψ : A →ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g)) (z : completedTensor K A A) :
    FormalSeries.toPowerSeries (TopologicallyFreeModule.tensorAction (adjointPullback ψ)
        (adjointPullback ψ) z) =
      PowerSeries.map (adjointSq K g).toRingHom (FormalSeries.toPowerSeries
        (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
          (completedTensorMap K ψ ψ z))) := by
  have e0 : (adjointSq K g).comp (PiTensorProduct.singleAlgHom (R := K)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K g) 0) =
      (Module.End.rTensorAlgHom K g g).comp (adjoint K g) :=
    AlgHom.ext fun x => PiTensorProduct.liftCommute_single (adjointSqLeg K g)
      (adjointSqLeg_commute K g) 0 x
  have e1 : (adjointSq K g).comp (PiTensorProduct.singleAlgHom (R := K)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K g) 1) =
      (Module.End.lTensorAlgHom K g g).comp (adjoint K g) :=
    AlgHom.ext fun x => PiTensorProduct.liftCommute_single (adjointSqLeg K g)
      (adjointSqLeg_commute K g) 1 x
  have h : TopologicallyFreeModule.tensorAction (adjointPullback ψ) (adjointPullback ψ) =
      (FormalSeries.map (adjointSq K g)).comp
        ((FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)).comp
          (completedTensorMap K ψ ψ)) := by
    refine completedTensor_algHom_ext K (fun a => ?_) fun b => ?_
    · change TopologicallyFreeModule.tensorAction (adjointPullback ψ) (adjointPullback ψ)
          (tmul K a 1) = FormalSeries.map (adjointSq K g) (FormalSeries.tensorSquare K
            (UniversalEnvelopingAlgebra K g) (completedTensorMap K ψ ψ (tmul K a 1)))
      rw [TopologicallyFreeModule.tensorAction_tmul, completedTensorMap_tmul,
        FormalSeries.tensorSquare, FormalSeries.tensorLift_tmul, map_one, map_one, map_one,
        map_one, mul_one, mul_one, FormalSeries.map_map, e0, ← FormalSeries.map_map]
      rfl
    · change TopologicallyFreeModule.tensorAction (adjointPullback ψ) (adjointPullback ψ)
          (tmul K 1 b) = FormalSeries.map (adjointSq K g) (FormalSeries.tensorSquare K
            (UniversalEnvelopingAlgebra K g) (completedTensorMap K ψ ψ (tmul K 1 b)))
      rw [TopologicallyFreeModule.tensorAction_tmul, completedTensorMap_tmul,
        FormalSeries.tensorSquare, FormalSeries.tensorLift_tmul, map_one, map_one, map_one,
        map_one, one_mul, one_mul, FormalSeries.map_map, e1, ← FormalSeries.map_map]
      rfl
  exact congrArg FormalSeries.toPowerSeries (AlgHom.congr_fun h z)

/-- The identification of the completed tensor square of `U(g)[[h]]` with
`(U(g) ⊗ U(g))[[h]]` turns the flip into the exchange of the two factors. -/
theorem toPowerSeries_tensorSquare_completedTensorComm
    (z : completedTensor K (FormalSeries (UniversalEnvelopingAlgebra K g))
      (FormalSeries (UniversalEnvelopingAlgebra K g))) :
    FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
        (completedTensorComm K _ _ z)) =
      PowerSeries.map
        (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
        (FormalSeries.toPowerSeries
          (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g) z)) := by
  have e0 : (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).comp
        (PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K g) 0) =
      PiTensorProduct.singleAlgHom (R := K)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K g) 1 :=
    AlgHom.ext fun x => tensorPowerMap_swap_singleAlgHom K g 0 x
  have e1 : (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).comp
        (PiTensorProduct.singleAlgHom (R := K)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K g) 1) =
      PiTensorProduct.singleAlgHom (R := K)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K g) 0 :=
    AlgHom.ext fun x => tensorPowerMap_swap_singleAlgHom K g 1 x
  have h : (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)).comp
        (completedTensorComm K _ _) =
      (FormalSeries.map
        (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2)))).comp
          (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)) := by
    refine completedTensor_algHom_ext K (fun a => ?_) fun b => ?_
    · rw [inl_apply, AlgHom.comp_apply, AlgHom.comp_apply, completedTensorComm_tmul,
        FormalSeries.tensorSquare, FormalSeries.tensorLift_tmul, FormalSeries.tensorLift_tmul,
        map_one, map_one, one_mul, mul_one, FormalSeries.map_map, e0]
    · rw [inr_apply, AlgHom.comp_apply, AlgHom.comp_apply, completedTensorComm_tmul,
        FormalSeries.tensorSquare, FormalSeries.tensorLift_tmul, FormalSeries.tensorLift_tmul,
        map_one, map_one, one_mul, mul_one, FormalSeries.map_map, e1]
  exact congrArg FormalSeries.toPowerSeries (AlgHom.congr_fun h z)

/-- The map `ψ ⊗̂ ψ` commutes with the flips of the completed tensor squares. -/
theorem completedTensorMap_completedTensorComm
    (ψ : A →ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g))
    (z : completedTensor K A A) :
    completedTensorMap K ψ ψ (completedTensorComm K A A z) =
      completedTensorComm K _ _ (completedTensorMap K ψ ψ z) := by
  have h : (completedTensorMap K ψ ψ).comp (completedTensorComm K A A) =
      (completedTensorComm K _ _).comp (completedTensorMap K ψ ψ) :=
    completedTensor_algHom_ext K (fun _ => rfl) fun _ => rfl
  exact AlgHom.congr_fun h z

/-- The image of `a ⊗̂ b` in `(U(g) ⊗ U(g))[[h]]` acts on the tensor product of two formal
vectors of `g[[h]]` factor by factor. -/
theorem endEquiv_map_adjointSq_tmul
    (ψ : A →ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g)) (a b : A)
    (v w : FormalHom.Series g) :
    FormalHom.Series.endEquiv (PowerSeries.map (adjointSq K g).toRingHom
        (FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
          (completedTensorMap K ψ ψ (Hadic.tmul K a b))))) (FormalHom.Series.tmul K v w) =
      FormalHom.Series.tmul K
        (FormalHom.Series.endEquiv (PowerSeries.map (adjoint K g).toRingHom
          (FormalSeries.toPowerSeries (ψ a))) v)
        (FormalHom.Series.endEquiv (PowerSeries.map (adjoint K g).toRingHom
          (FormalSeries.toPowerSeries (ψ b))) w) := by
  rw [← toPowerSeries_tensorAction_adjointPullback]
  exact TopologicallyFreeModule.rep₂_tmul (adjointPullback ψ) (adjointPullback ψ) a b v w

end Pullback

variable [CharZero K] {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (t : K⟦X⟧)

/-- Let `ψ : U_h → U(g)[[h]]` be an algebra map with `ψ(H_i) ≡ h_i` modulo `h`,
and let `e` be a top vector of `g` of weight `θ`: the `ad h_i` are simultaneously diagonalisable
on `g` with integral weights, the weight space of `θ` is the line of `e`, and no weight
`θ + (nonzero sum of simple roots)` occurs.  Then there is a formal vector `m` of `g[[h]]` with
constant term `e`, killed by the `ψ(E_i)`, of weight `θ` exactly for the `ψ(H_i)`, on whose
tensor square the image `R'` of the universal R-matrix in `(U(g) ⊗ U(g))[[h]]` and its flip act
by the scalar `exp(-t h ∑ d_i c_ij d_j θ_i θ_j)`, and the image of the coproduct of `H_i` by
`2 θ_i`. -/
theorem exists_adjoint_topVector [Module.Finite K g] (ht : constantCoeff t ≠ 0)
    (ψ : UhB K C t →ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K g)) (hh : I → g)
    (hψ : ∀ i, constantCoeff (FormalSeries.toPowerSeries (ψ (H K C t i))) = ι K (hh i))
    (w : List I) (hw : C.IsReducedWord w) (e : g) (he0 : e ≠ 0) (θ : I → ℤ)
    (hdiag : ⨆ ν : I → ℤ, ⨅ i, Module.End.eigenspace (LieAlgebra.ad K g (hh i)) (ν i : K) = ⊤)
    (he : ∀ i, ⁅hh i, e⁆ = (θ i : K) • e)
    (hline : ∀ v : g, (∀ i, ⁅hh i, v⁆ = (θ i : K) • v) → ∃ a : K, v = a • e)
    (htop : ∀ b : I → ℕ, b ≠ 0 → ∀ v : g,
      (∀ i, ⁅hh i, v⁆ = ((θ i + ∑ j, C.cartan i j * (b j : ℤ) : ℤ) : K) • v) → v = 0) :
    ∃ m : FormalHom.Series g, m.coeff 0 = e ∧
      (∀ i, FormalHom.Series.endEquiv (PowerSeries.map (adjoint K g).toRingHom
        (FormalSeries.toPowerSeries (ψ (E K C t i)))) m = 0) ∧
      (∀ i, FormalHom.Series.endEquiv (PowerSeries.map (adjoint K g).toRingHom
        (FormalSeries.toPowerSeries (ψ (H K C t i)))) m = ((θ i : ℤ) : K⟦X⟧) • m) ∧
      (∀ i, FormalHom.Series.endEquiv (PowerSeries.map (adjointSq K g).toRingHom
        (FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
          (completedTensorMap K ψ ψ (UhB.comul K C t (H K C t i))))))
          (FormalHom.Series.tmul K m m) =
        ((2 * θ i : ℤ) : K⟦X⟧) • FormalHom.Series.tmul K m m) ∧
      FormalHom.Series.endEquiv (PowerSeries.map (adjointSq K g).toRingHom
        (FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
          (completedTensorMap K ψ ψ (UhB.rMatrix.quasi K C t w * UhB.rMatrix.cartan K C t (-t))))))
          (FormalHom.Series.tmul K m m) =
        (PowerSeries.exp K).subst (X * (-t) * PowerSeries.C (algebraMap ℚ K
          (∑ i, ∑ j, C.d i * UhB.rMatrix.invPairing C i j * C.d j * θ i * θ j))) •
            FormalHom.Series.tmul K m m ∧
      FormalHom.Series.endEquiv (PowerSeries.map (adjointSq K g).toRingHom
        (PowerSeries.map
          (tensorPowerMap K g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          (FormalSeries.toPowerSeries (FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K g)
            (completedTensorMap K ψ ψ
              (UhB.rMatrix.quasi K C t w * UhB.rMatrix.cartan K C t (-t)))))))
          (FormalHom.Series.tmul K m m) =
        (PowerSeries.exp K).subst (X * (-t) * PowerSeries.C (algebraMap ℚ K
          (∑ i, ∑ j, C.d i * UhB.rMatrix.invPairing C i j * C.d j * θ i * θ j))) •
            FormalHom.Series.tmul K m m := by
  -- the module and its classical Cartan operators
  have hD : ∀ i, constantCoeff (FormalSeries.toPowerSeries
      ((adjointPullback ψ).ρ (H K C t i))) = LieAlgebra.ad K g (hh i) := by
    intro i
    change constantCoeff (PowerSeries.map (adjoint K g).toRingHom
      (FormalSeries.toPowerSeries (ψ (H K C t i)))) = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hψ]
    exact adjoint_ι K g (hh i)
  have hrep₂ : ∀ z : completedTensor K (UhB K C t) (UhB K C t),
      TopologicallyFreeModule.rep₂ (adjointPullback ψ) (adjointPullback ψ) z =
        FormalHom.Series.endEquiv (PowerSeries.map (adjointSq K g).toRingHom
          (FormalSeries.toPowerSeries (FormalSeries.tensorSquare K
            (UniversalEnvelopingAlgebra K g) (completedTensorMap K ψ ψ z)))) := by
    intro z
    rw [← toPowerSeries_tensorAction_adjointPullback]
    rfl
  have : Module.Finite K (adjointPullback ψ).V := ‹Module.Finite K g›
  -- the highest weight vector; the action of `a` is that of the series `ψ a` through `adjoint`
  obtain ⟨m, hm0, hE, hH, hroot⟩ : ∃ m : FormalHom.Series g, m.coeff 0 = e ∧
      (∀ i, FormalHom.Series.endEquiv (PowerSeries.map (adjoint K g).toRingHom
        (FormalSeries.toPowerSeries (ψ (E K C t i)))) m = 0) ∧
      (∀ i, FormalHom.Series.endEquiv (PowerSeries.map (adjoint K g).toRingHom
        (FormalSeries.toPowerSeries (ψ (H K C t i)))) m = ((θ i : ℤ) : K⟦X⟧) • m) ∧
      ∀ r : Fin w.length, FormalHom.Series.endEquiv (PowerSeries.map (adjoint K g).toRingHom
        (FormalSeries.toPowerSeries (ψ (rootVectorE (q K (-t)) C (E K C t) (F K C t)
          (fun i => (((UhB.K K C t i)⁻¹ : (UhB K C t)ˣ) : UhB K C t))
          (fun i => ((UhB.K K C t i : (UhB K C t)ˣ) : UhB K C t)) w r)))) m = 0 :=
    exists_highestWeightVector C t (adjointPullback ψ) ht w hw e he0 θ
      (by simp only [hD]; exact hdiag) (fun i => by rw [hD]; exact he i)
      (fun v hv => hline v fun i => by have h := hv i; rw [hD] at h; exact h)
      (fun b hb v hv => htop b hb v fun i => by have h := hv i; rw [hD] at h; exact h)
  have hR : TopologicallyFreeModule.rep₂ (adjointPullback ψ) (adjointPullback ψ)
        (rMatrix.quasi K C t w * rMatrix.cartan K C t (-t)) (FormalHom.Series.tmul K m m) =
      (PowerSeries.exp K).subst (X * (-t) * PowerSeries.C (algebraMap ℚ K
        (∑ i, ∑ j, C.d i * UhB.rMatrix.invPairing C i j * C.d j * θ i * θ j))) •
          FormalHom.Series.tmul K m m ∧
      TopologicallyFreeModule.rep₂ (adjointPullback ψ) (adjointPullback ψ)
        (completedTensorComm K _ _ (rMatrix.quasi K C t w * rMatrix.cartan K C t (-t)))
        (FormalHom.Series.tmul K m m) =
      (PowerSeries.exp K).subst (X * (-t) * PowerSeries.C (algebraMap ℚ K
        (∑ i, ∑ j, C.d i * UhB.rMatrix.invPairing C i j * C.d j * θ i * θ j))) •
          FormalHom.Series.tmul K m m :=
    rep₂_rMatrix_apply C t (adjointPullback ψ) w θ hH hroot
  refine ⟨m, hm0, hE, hH, fun i => ?_, ?_, ?_⟩
  · have h1 : FormalHom.Series.endEquiv (PowerSeries.map (adjoint K g).toRingHom
        (FormalSeries.toPowerSeries (ψ (1 : UhB K C t)))) m = m := by
      rw [map_one, map_one, map_one, map_one, Module.End.one_apply]
    rw [comul_H, map_add, map_add, map_add, map_add, map_add, LinearMap.add_apply,
      endEquiv_map_adjointSq_tmul, endEquiv_map_adjointSq_tmul, h1, hH i,
      FormalHom.Series.smul_tmul, FormalHom.Series.tmul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  · rw [← hrep₂]
    exact hR.1
  · rw [← toPowerSeries_tensorSquare_completedTensorComm, ← completedTensorMap_completedTensorComm,
      ← hrep₂]
    exact hR.2

end UhB

end QuantumGroup
