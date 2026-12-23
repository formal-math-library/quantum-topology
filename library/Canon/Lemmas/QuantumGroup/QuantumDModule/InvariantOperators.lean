/-
The relations of the punctured torus on the invariants of `V^{⊗ n} ⊗ M`.
-/
import Canon.Lemmas.FurtherTheory.EllipticDouble.Conjugated
import Canon.Lemmas.FurtherNotions.QuantumDModule.MomentMapInvariants
import Canon.Lemmas.QuantumGroup.QuantumDModule.CrossedFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.YangBaxter

/-!
# The elliptic braid operators on the invariants

An automorphism of `Z ⊗ M` that commutes with the action of `U'` keeps the invariants
(`mem_unitsStabilizer_momentInvariants`).  So for a module `M` over `D_q(U)` the braidings `T_i` and
the two operators on the last factor and `M` restrict to automorphisms of the invariants of
`V^{⊗ (m + 1)} ⊗ M`, and these satisfy the relations of the punctured torus
(`exists_genRel_momentInvariants`).
-/

open TensorProduct FurtherNotions.QuantumDModule FurtherTheory.EllipticAction

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- The braiding of the last two factors of a tensor power. -/
theorem powerBraiding_self (V : FDRep k U) (hV : 𝓡.category V) {n i : ℕ} (h : i = n) :
    𝓡.powerBraiding V hV (n + 2) i =
      (TensorProduct.assoc k (tensorPower V n).V V.V V.V).symm.conj
        ((𝓡.braiding V V hV hV).lTensor (tensorPower V n).V) :=
  if_pos h

/-- The braiding of lower factors of a tensor power. -/
theorem powerBraiding_of_ne (V : FDRep k U) (hV : 𝓡.category V) {n i : ℕ} (h : i ≠ n) :
    𝓡.powerBraiding V hV (n + 2) i = (𝓡.powerBraiding V hV (n + 1) i).rTensor V.V :=
  if_neg h

/-- The braidings of the factors of a tensor power are homomorphisms. -/
theorem isRepHom_powerBraiding (V : FDRep k U) (hV : 𝓡.category V) : ∀ n i,
    IsRepHom (tensorPower V n).ρ (tensorPower V n).ρ (𝓡.powerBraiding V hV n i)
  | 0, _ => IsRepHom.id _
  | 1, _ => IsRepHom.id _
  | n + 2, i => by
    by_cases h : i = n
    · have ha := isRepHom_assoc (tensorPower V n).ρ V.ρ V.ρ
      refine (congrArg (IsRepHom _ _) (powerBraiding_self V hV h)).mpr ?_
      exact ha.symm.comp
        (((IsRepHom.id (tensorPower V n).ρ).tensor (𝓡.isRepHom_braidingEquiv V V hV hV)).comp ha)
    · refine (congrArg (IsRepHom _ _) (powerBraiding_of_ne V hV h)).mpr ?_
      exact (isRepHom_powerBraiding V hV (n + 1) i).tensor (IsRepHom.id V.ρ)

/-- The tensor powers form a tower. -/
noncomputable def powerTower (V : FDRep k U) (n : ℕ) :
    (tensorPower V (n + 1)).V ≃ₗ[k] (tensorPower V n).V ⊗[k] V.V :=
  LinearEquiv.refl k _

/-- The braiding at a site of the tower of tensor powers. -/
theorem braidSite_powerTower (V : FDRep k U) (hV : 𝓡.category V) : ∀ (m : ℕ) (i : Fin m),
    EllipticTower.braidSite (P := fun n => (tensorPower V n).V) (powerTower V) m i
        (𝓡.braiding V V hV hV) =
      𝓡.powerBraiding V hV (m + 1) i
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      rw [EllipticTower.braidSite_last]
      refine Eq.trans ?_ (powerBraiding_self V hV (Fin.val_last m)).symm
      have he : EllipticTower.split₂ (P := fun n => (tensorPower V n).V) (powerTower V) m =
          TensorProduct.assoc k (tensorPower V m).V V.V V.V :=
        LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun _ _ _ => rfl)
      rw [EllipticTower.lastPair, he]
      exact LinearMap.ext fun _ => rfl
    | cast i =>
      rw [EllipticTower.braidSite_castSucc, AlgHom.comp_apply, braidSite_powerTower V hV m i]
      refine Eq.trans ?_ (powerBraiding_of_ne V hV (by simp; omega)).symm
      exact LinearMap.ext fun _ => rfl

variable {X : Type*} [Ring X] [Algebra k X] {M : Type*} [AddCommGroup M] [Module k M]
  (α : X →ₐ[k] Module.End k M)

/-- The loop at the last factor of the tower of tensor powers. -/
theorem loopSite_powerTower (V : FDRep k U) (n : ℕ) (e : Module.End k V.V ⊗[k] X) :
    EllipticTower.loopSite (P := fun n => (tensorPower V n).V) (powerTower V) α n e =
      lastFactorOperator α V n e := by
  have he : LinearEquiv.rTensor M (powerTower V n) ≪≫ₗ
      TensorProduct.assoc k (tensorPower V n).V V.V M =
      TensorProduct.assoc k (tensorPower V n).V V.V M :=
    LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun _ _ _ => rfl)
  rw [EllipticTower.loopSite, he]
  exact LinearMap.ext fun _ => rfl

section Invariants

variable (σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M)

/-- A unit that commutes with the action of `U'` keeps the invariants. -/
theorem mem_unitsStabilizer_momentInvariants (Z : FDRep k U) (u : (Module.End k (Z.V ⊗[k] M))ˣ)
    (h : ∀ x, Commute (momentAction σ Z x) u.val) :
    u ∈ EllipticLeg.unitsStabilizer (momentInvariants σ Z) := by
  have key : ∀ v : Module.End k (Z.V ⊗[k] M), (∀ x, Commute (momentAction σ Z x) v) →
      ∀ z ∈ momentInvariants σ Z, v z ∈ momentInvariants σ Z := fun v hv z hz x => by
    have e := LinearMap.congr_fun (hv x).eq z
    rw [Module.End.mul_apply, Module.End.mul_apply, hz x, map_smul] at e
    exact e
  exact ⟨key _ h, key _ fun x => (h x).units_inv_right⟩

variable {σ} {α : 𝓡.EllipticDouble →ₐ[k] Module.End k M}

/-- **The operators `T_i`, `∂_A`, `∂_B` on the invariants of a module over `D_q(U)`** are invertible
and satisfy the relations of the punctured torus. -/
theorem exists_genRel_momentInvariants {V : FDRep k U} {hV : 𝓡.category V}
    (hσ : ∀ x, Commute (momentAction σ V x)
        (actOn k V.V 𝓡.EllipticDouble α (EllipticDouble.matA 𝓡 V hV)) ∧
      Commute (momentAction σ V x)
        (actOn k V.V 𝓡.EllipticDouble α (EllipticDouble.matB 𝓡 V hV))) (m : ℕ) :
    let I := momentInvariants σ (tensorPower V (m + 1))
    ∃ (T : Fin m → (I ≃ₗ[k] I)) (A B : I ≃ₗ[k] I),
      PuncturedTorusBraid.GenRel T A B ∧
        (∀ (i : Fin m) (z : I), ((T i z : I) : (tensorPower V (m + 1)).V ⊗[k] M) =
          𝓡.braidOperator M V hV (m + 1) i z.1) ∧
        (∀ z : I, ((A z : I) : (tensorPower V (m + 1)).V ⊗[k] M) =
          lastFactorOperator α V m (EllipticDouble.matA 𝓡 V hV) z.1) ∧
        ∀ z : I, ((B z : I) : (tensorPower V (m + 1)).V ⊗[k] M) =
          lastFactorOperator α V m (EllipticDouble.matB 𝓡 V hV) z.1 := by
  intro I
  have ha := EllipticDouble.isFusionFamily_matA 𝓡
  have hb := EllipticDouble.isFusionFamily_matB 𝓡
  obtain ⟨A₀, hA₀⟩ := ha.isUnit V hV
  obtain ⟨B₀, hB₀⟩ := hb.isUnit V hV
  let c : (Module.End k (V.V ⊗[k] V.V))ˣ :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).symm (𝓡.braidingEquiv V V hV hV)
  have hc : c.val = 𝓡.braiding V V hV hV := rfl
  have h := EllipticTower.genRel (P := fun n => (tensorPower V n).V) (powerTower V) α c
    (𝓡.rMatrix V V hV hV).val ((𝓡.rMatrix V V hV hV)⁻¹).val hc (Units.mul_inv _)
    (by rw [hc]; exact braiding_yangBaxter V hV) A₀ B₀
    ?_ ?_ ?_ m
  · have hT : ∀ i : Fin m, (EllipticTower.braidUnit (P := fun n => (tensorPower V n).V)
          (powerTower V) c m (M := M) i).val =
        𝓡.braidOperator M V hV (m + 1) i := fun i => by
      change LinearMap.rTensor M (EllipticTower.braidSite (P := fun n => (tensorPower V n).V)
        (powerTower V) m i c.val) = _
      rw [hc, braidSite_powerTower]
      rfl
    have hA : (EllipticTower.loopUnit (P := fun n => (tensorPower V n).V) (powerTower V) α A₀
          m).val =
        lastFactorOperator α V m (EllipticDouble.matA 𝓡 V hV) := by
      rw [← hA₀]
      exact loopSite_powerTower α V m A₀.val
    have hB : (EllipticTower.loopUnit (P := fun n => (tensorPower V n).V) (powerTower V) α B₀
          m).val =
        lastFactorOperator α V m (EllipticDouble.matB 𝓡 V hV) := by
      rw [← hB₀]
      exact loopSite_powerTower α V m B₀.val
    refine ⟨_, _, _, EllipticTower.genRel_restrict h I
      (fun i => mem_unitsStabilizer_momentInvariants σ _ _ fun x => by
        rw [hT i]
        exact (coactAction_comp_rTensor (locallyFinitePart k U).2.1 σ
          (isRepHom_powerBraiding V hV (m + 1) i) x).symm)
      (mem_unitsStabilizer_momentInvariants σ _ _ fun x => by
        rw [hA]
        exact commute_coactAction_lTensor (locallyFinitePart k U).2.1 σ (tensorPower V m) V
          (fun y => (hσ y).1) x)
      (mem_unitsStabilizer_momentInvariants σ _ _ fun x => by
        rw [hB]
        exact commute_coactAction_lTensor (locallyFinitePart k U).2.1 σ (tensorPower V m) V
          (fun y => (hσ y).2) x),
      fun i z => ?_, fun z => ?_, fun z => ?_⟩
    · exact LinearMap.congr_fun (hT i) z.1
    · exact LinearMap.congr_fun hA z.1
    · exact LinearMap.congr_fun hB z.1
  all_goals
    have es : (TensorProduct.comm k V.V V.V).toLinearMap * (𝓡.rMatrix V V hV hV).val *
        (TensorProduct.comm k V.V V.V).toLinearMap = (𝓡.rMatrixSwap V V hV hV).val :=
      TensorProduct.ext' fun x y => by
        simp [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply]
    have es' : (TensorProduct.comm k V.V V.V).toLinearMap * ((𝓡.rMatrix V V hV hV)⁻¹).val *
        (TensorProduct.comm k V.V V.V).toLinearMap = ((𝓡.rMatrixSwap V V hV hV)⁻¹).val :=
      TensorProduct.ext' fun x y => by
        simp [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply]
    simp only [es, es', hA₀, hB₀, EllipticLeg.firstLeg, EllipticLeg.secondLeg, ← firstLeg_eq,
      ← secondLeg_eq]
  · exact ha.reflection V V hV hV
  · exact hb.reflection V V hV hV
  · exact EllipticDouble.cross_matB_matA 𝓡 V V hV hV

end Invariants

end Hopf.RibbonCompletion
