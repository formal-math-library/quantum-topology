/-
The relation of the closed torus on invariants of quantum D-modules.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.TurnedInvariance
import Canon.Lemmas.QuantumGroup.QuantumDModule.InvariantOperators
import Canon.Lemmas.BraidGroup.PuncturedTorus.ClosedTorus

/-!
# The closed torus relation

The monodromy of `V^{⊗ n}` with one more factor `V` is the loop of that factor around the others
(`monodromy_tensor`, `map_pointLoop_eq`). With `commutator_eq_monodromy` this gives on the
invariants of `V^{⊗ (n + 1)} ⊗ M` the relation `A⁻¹ B A B⁻¹ = pointLoop T n` that turns a
representation of the braid group of the punctured torus into one of the closed torus
(`commutator_eq_pointLoop`).
-/

open TensorProduct EllipticBraidRelations

set_option maxSynthPendingDepth 4

namespace EllipticBraidRelations

variable {G H : Type*} [Group G] [Group H]

/-- The loop of the first point, peeled at that point. -/
theorem pointLoop_succ' (T : ℕ → G) (n : ℕ) :
    pointLoop T (n + 1) = T 0 * pointLoop (fun i => T (i + 1)) n * T 0 := by
  have h : ∀ j, ascProd T (j + 1) = T 0 * ascProd (fun i => T (i + 1)) j := fun j => by
    induction j with
    | zero => simp [ascProd_succ]
    | succ j ih => rw [ascProd_succ T (j + 1), ih, ascProd_succ, mul_assoc]
  rw [pointLoop_eq_mul, pointLoop_eq_mul, h, List.range_succ_eq_map, List.map_cons,
    List.map_map, List.reverse_cons, List.prod_append, List.prod_singleton]
  simp only [mul_assoc]
  rfl

/-- Homomorphisms carry the loop of the first point to the loop of the images. -/
theorem map_pointLoop (f : G →* H) :
    ∀ (n : ℕ) (T : ℕ → G), f (pointLoop T n) = pointLoop (fun i => f (T i)) n
  | 0, _ => by simp
  | n + 1, T => by rw [pointLoop_succ', pointLoop_succ', map_mul, map_mul, map_pointLoop f n]

end EllipticBraidRelations

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- **The monodromy of `P ⊗ V` with `V`** is that of `P` with `V`, conjugated by the braiding of
the last two factors. -/
theorem monodromy_tensor (P V : FDRep k U) (hP : 𝓡.category P) (hV : 𝓡.category V) :
    ((𝓡.rMatrixSwap (P.tensor V) V (𝓡.tensor_mem P V hP hV) hV).val *
        (𝓡.rMatrix (P.tensor V) V (𝓡.tensor_mem P V hP hV) hV).val :
        Module.End k ((P.V ⊗[k] V.V) ⊗[k] V.V)) =
      (TensorProduct.assoc k P.V V.V V.V).symm.conj ((𝓡.braiding V V hV hV).lTensor P.V) *
        ((𝓡.rMatrixSwap P V hP hV).val * (𝓡.rMatrix P V hP hV).val).rTensor V.V *
        (TensorProduct.assoc k P.V V.V V.V).symm.conj ((𝓡.braiding V V hV hV).lTensor P.V) := by
  let C : Module.End k (V.V ⊗[k] V.V) →ₐ[k] Module.End k ((P.V ⊗[k] V.V) ⊗[k] V.V) :=
    ((TensorProduct.assoc k P.V V.V V.V).symm.conjAlgEquiv k).toAlgHom.comp
      (Module.End.lTensorAlgHom k (V.V ⊗[k] V.V) P.V)
  let τ : Module.End k (V.V ⊗[k] V.V) := (TensorProduct.comm k V.V V.V).toLinearMap
  have hC : ∀ f, C f = (TensorProduct.assoc k P.V V.V V.V).symm.conj (f.lTensor P.V) := fun _ => rfl
  have hrc : ∀ f : Module.End k ((P.V ⊗[k] V.V) ⊗[k] V.V),
      (TensorProduct.rightComm k P.V V.V V.V).conj f = C τ * f * C τ := fun f => by
    have h : (TensorProduct.rightComm k P.V V.V V.V).toLinearMap = C τ :=
      TensorProduct.ext_threefold fun _ _ _ => rfl
    have h' : (TensorProduct.rightComm k P.V V.V V.V).symm.toLinearMap = C τ :=
      TensorProduct.ext_threefold fun _ _ _ => rfl
    rw [LinearEquiv.conj_apply, h, h']
    rfl
  have hτ : τ * τ = 1 := TensorProduct.ext' fun x y => rfl
  have hs : (𝓡.rMatrixSwap V V hV hV).val * τ = 𝓡.braiding V V hV hV :=
    TensorProduct.ext' fun x y => by
      simp [τ, braiding, rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply]
  rw [𝓡.rMatrix_tensor_left P V V hP hV hV, 𝓡.rMatrixSwap_tensor_left P V hP hV V hV, hrc, hrc,
    ← hC, ← hC, ← hC, ← hs, map_mul, Module.End.mul_eq_comp (𝓡.rMatrixSwap P V hP hV).val,
    LinearMap.rTensor_comp, ← Module.End.mul_eq_comp]
  have e₁ : C τ * C τ = 1 := by rw [← map_mul, hτ, map_one]
  have e₂ : C (𝓡.rMatrixSwap V V hV hV).val * C τ = C τ * C (𝓡.rMatrix V V hV hV).val := by
    rw [← map_mul, ← map_mul, hs]
    rfl
  calc _ = C (𝓡.rMatrixSwap V V hV hV).val * C τ * (𝓡.rMatrixSwap P V hP hV).val.rTensor V.V *
        (C τ * C τ) * (𝓡.rMatrix P V hP hV).val.rTensor V.V *
          (C τ * C (𝓡.rMatrix V V hV hV).val) := by simp only [mul_assoc]
    _ = _ := by rw [e₁, mul_one, ← e₂, mul_assoc (C _ * C τ)]

/-- **The loop of a point around the others acts as the monodromy**, in every image of the
operators of a tensor power. -/
theorem map_pointLoop_eq (V : FDRep k U) (hV : 𝓡.category V) {N : Type*} [Monoid N] :
    ∀ (n : ℕ) (F : Module.End k (tensorPower V (n + 1)).V →* N) (T : ℕ → Nˣ),
      (∀ i < n, (T i).val = F (𝓡.powerBraiding V hV (n + 1) (n - 1 - i))) →
        (pointLoop T n).val = F (
          (𝓡.rMatrixSwap (tensorPower V n) V (𝓡.tensorPower_mem hV n) hV).val *
          (𝓡.rMatrix (tensorPower V n) V (𝓡.tensorPower_mem hV n) hV).val)
  | 0, F, T, _ => by
    have h1 : (𝓡.rMatrixSwap (tensorPower V 0) V (𝓡.tensorPower_mem hV 0) hV).val = 1 :=
      rMatrixSwap_trivial_left 𝓡 V 𝓡.trivial_mem hV
    have h2 : (𝓡.rMatrix (tensorPower V 0) V (𝓡.tensorPower_mem hV 0) hV).val = 1 :=
      rMatrix_trivial_left 𝓡 V 𝓡.trivial_mem hV
    rw [h1, h2, mul_one, pointLoop_zero, Units.val_one]
    exact (map_one F).symm
  | n + 1, F, T, hT => by
    let F' : Module.End k (tensorPower V (n + 1)).V →* N :=
      F.comp (Module.End.rTensorAlgHom k (tensorPower V (n + 1)).V V.V).toMonoidHom
    have hstep : ∀ i < n, (T (i + 1)).val = F' (𝓡.powerBraiding V hV (n + 1) (n - 1 - i)) := by
      intro i hi
      rw [hT (i + 1) (by omega), show n + 1 - 1 - (i + 1) = n - 1 - i by omega,
        powerBraiding_of_ne V hV (by omega : n - 1 - i ≠ n)]
      rfl
    rw [pointLoop_succ', Units.val_mul, Units.val_mul,
      map_pointLoop_eq V hV n F' _ hstep, hT 0 (by omega),
      powerBraiding_self V hV (by omega : n + 1 - 1 - 0 = n)]
    refine Eq.trans ?_ (congrArg F
      (monodromy_tensor (tensorPower V n) V (𝓡.tensorPower_mem hV n) hV).symm)
    exact ((map_mul F _ _).trans (congrArg (· * _) (map_mul F _ _))).symm

/-- The pairs of an automorphism of a subspace and one of the space that restricts to it. -/
def restrictPairs {N : Type*} [AddCommGroup N] [Module k N] (I : Submodule k N) :
    Subgroup ((I ≃ₗ[k] I) × (Module.End k N)ˣ) where
  carrier := {p | ∀ z : I, ((p.1 z : I) : N) = p.2.val z.1}
  mul_mem' {p q} hp hq z := by
    change ((p.1 (q.1 z) : I) : N) = p.2.val (q.2.val z.1)
    rw [hp, hq]
  one_mem' z := rfl
  inv_mem' {p} hp z := by
    have h := hp (p.1⁻¹ z)
    rw [show p.1 (p.1⁻¹ z) = z from p.1.apply_symm_apply z] at h
    change ((p.1⁻¹ z : I) : N) = (p.2⁻¹).val z.1
    rw [h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

/-- The space automorphism of a pair restricts to the automorphism of the subspace. -/
theorem restrictPairs_apply {N : Type*} [AddCommGroup N] [Module k N] {I : Submodule k N}
    {p : (I ≃ₗ[k] I) × (Module.End k N)ˣ} (h : p ∈ restrictPairs I) (z : I) :
    (p.1 z : N) = p.2.val z :=
  h z

variable {M : Type*} [AddCommGroup M] [Module k M]
  {α : 𝓡.EllipticDouble →ₐ[k] Module.End k M}
  {σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M}

/-- **The relation of the closed torus on invariants**, if the moment operators are `1` on them. -/
theorem commutator_eq_pointLoop
    (hinv : ∀ W Z hW hZ, ∀ z ∈ momentInvariants σ Z, ∀ w : W.V,
      𝓡.momentOperator α W Z hW hZ (w ⊗ₜ[k] z) = w ⊗ₜ[k] z)
    (V : FDRep k U) (hV : 𝓡.category V) (n : ℕ) :
    let I := momentInvariants σ (tensorPower V (n + 1))
    ∀ (T : Fin n → (I ≃ₗ[k] I)) (A B : I ≃ₗ[k] I), PuncturedTorusBraid.GenRel T A B →
      (∀ (i : Fin n) (z : I), ((T i z : I) : (tensorPower V (n + 1)).V ⊗[k] M) =
        𝓡.braidOperator M V hV (n + 1) i z.1) →
      (∀ z : I, ((A z : I) : (tensorPower V (n + 1)).V ⊗[k] M) =
        lastFactorOperator α V n (EllipticDouble.matA 𝓡 V hV) z.1) →
      (∀ z : I, ((B z : I) : (tensorPower V (n + 1)).V ⊗[k] M) =
        lastFactorOperator α V n (EllipticDouble.matB 𝓡 V hV) z.1) →
      A⁻¹ * B * A * B⁻¹ = pointLoop (PuncturedTorusBraid.fromLast T) n := by
  intro I T A B _ hT hA hB
  have ha := EllipticDouble.isFusionFamily_matA 𝓡
  have hb := EllipticDouble.isFusionFamily_matB 𝓡
  obtain ⟨a', ha'⟩ := ha.isUnit V hV
  obtain ⟨b', hb'⟩ := hb.isUnit V hV
  let P := tensorPower V n
  let G := Units.map (lastSite (M := M) α P V).toMonoidHom
  let c : (Module.End k (V.V ⊗[k] V.V))ˣ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm (𝓡.braidingEquiv V V hV hV)
  let ρ₂ := Module.End.rTensorAlgHom k (tensorPower V (n + 1)).V M
  let u : Fin n → (Module.End k ((tensorPower V (n + 1)).V ⊗[k] M))ˣ := fun i =>
    Units.map (ρ₂.comp (EllipticTower.braidSite (P := fun n => (tensorPower V n).V)
      (powerTower V) n i)).toMonoidHom c
  have hu : ∀ i : Fin n, (u i).val = ρ₂ (𝓡.powerBraiding V hV (n + 1) i) := fun i => by
    change ρ₂ (EllipticTower.braidSite (P := fun n => (tensorPower V n).V) (powerTower V) n i
      (𝓡.braiding V V hV hV)) = _
    rw [braidSite_powerTower]
  have hA2 : (A, G a') ∈ restrictPairs I := fun z => by
    rw [hA z, ← ha']
    rfl
  have hB2 : (B, G b') ∈ restrictPairs I := fun z => by
    rw [hB z, ← hb']
    rfl
  have hT2 : ∀ i, (PuncturedTorusBraid.fromLast T i, PuncturedTorusBraid.fromLast u i) ∈
      restrictPairs I := by
    intro i
    by_cases h : i < n
    · rw [PuncturedTorusBraid.fromLast_of_lt T h, PuncturedTorusBraid.fromLast_of_lt u h]
      intro z
      rw [hT _ z, hu]
      rfl
    · simp only [PuncturedTorusBraid.fromLast, dif_neg h]
      exact (restrictPairs I).one_mem
  let τ : ℕ → restrictPairs I := fun i => ⟨_, hT2 i⟩
  have hL : (pointLoop (PuncturedTorusBraid.fromLast T) n,
      pointLoop (PuncturedTorusBraid.fromLast u) n) ∈ restrictPairs I := by
    have h2 := map_pointLoop ((MonoidHom.fst _ _).comp (restrictPairs I).subtype) n τ
    have h3 := map_pointLoop ((MonoidHom.snd _ _).comp (restrictPairs I).subtype) n τ
    have h4 : (pointLoop (PuncturedTorusBraid.fromLast T) n,
        pointLoop (PuncturedTorusBraid.fromLast u) n) = (pointLoop τ n).1 :=
      Prod.ext h2.symm h3.symm
    rw [h4]
    exact (pointLoop τ n).2
  have hC := (restrictPairs I).mul_mem ((restrictPairs I).mul_mem ((restrictPairs I).mul_mem
    ((restrictPairs I).inv_mem hA2) hB2) hA2) ((restrictPairs I).inv_mem hB2)
  refine LinearEquiv.ext fun z => Subtype.ext ?_
  refine (restrictPairs_apply hC z).trans (Eq.trans ?_ (restrictPairs_apply hL z).symm)
  have hz : ∀ e : V.dual.V, 𝓡.momentOperator α V.dual (P.tensor V) (𝓡.dual_mem V hV)
      (𝓡.tensor_mem P V (𝓡.tensorPower_mem hV n) hV) (e ⊗ₜ[k] z.1) = e ⊗ₜ[k] z.1 :=
    hinv V.dual (P.tensor V) _ _ z.1 z.2
  have hGa : (G a').val = (TensorProduct.assoc k P.V V.V M).symm.conj
      ((actOn k V.V 𝓡.EllipticDouble α (EllipticDouble.matA 𝓡 V hV)).lTensor P.V) := by
    rw [← ha']
    rfl
  have hGb : (G b').val = (TensorProduct.assoc k P.V V.V M).symm.conj
      ((actOn k V.V 𝓡.EllipticDouble α (EllipticDouble.matB 𝓡 V hV)).lTensor P.V) := by
    rw [← hb']
    rfl
  refine (commutator_eq_monodromy α P V (𝓡.tensorPower_mem hV n) hV (G a') (G b') hGa hGb
    hz).trans ?_
  exact LinearMap.congr_fun (map_pointLoop_eq V hV n ρ₂.toMonoidHom
    (PuncturedTorusBraid.fromLast u) fun i hi => by
      rw [PuncturedTorusBraid.fromLast_of_lt u hi, hu]; rfl).symm z.1

end Hopf.RibbonCompletion
