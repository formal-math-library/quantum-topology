/-
The universal property of Jordan's algebra of differential operators.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.DiagonalFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpFamily

/-!
# Homomorphisms out of `D_U`

Let `σ : U → X` be a homomorphism of algebras and `P_W ∈ End W ⊗ X` a diagonal family that carries
the action of `U` on the last factor to the diagonal one. Then there is a homomorphism `D_U → X`
that is `σ` on `U` and takes `A_W` to `P_W L_W`, with `L_W` the L-operator of `W` over `X`
(`DiffOp.exists_algHom`).
-/

open TensorProduct QuantumDModule FurtherTheory

namespace Hopf.RibbonCompletion.DiffOp

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

section Antipode

variable (W : FDRep k U)

/-- `∑ (ρ(S x₍₁₎) ⊗ 1) (ρ x₍₂₎ ⊗ x₍₃₎)`, as a function of the coproduct. -/
private noncomputable def antipodeDiag : U ⊗[k] U →ₗ[k] Module.End k W.V ⊗[k] U :=
  TensorProduct.lift ((LinearMap.mul k _).compl₁₂
    ((TensorProduct.mk k _ _).flip 1 ∘ₗ W.ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k)
    (diagHom k W.ρ (AlgHom.id k U)).toLinearMap)

private theorem antipodeDiag_tmul (a b : U) :
    antipodeDiag W (a ⊗ₜ[k] b) = (W.ρ (HopfAlgebra.antipode k a) ⊗ₜ[k] (1 : U)) *
      diagHom k W.ρ (AlgHom.id k U) b := rfl

/-- `∑ S x₍₁₎ x₍₂₎ ⊗ x₍₃₎ = 1 ⊗ x`, on `W`. -/
private theorem antipodeDiag_comul (x : U) :
    antipodeDiag W (Coalgebra.comul x) = (1 : Module.End k W.V) ⊗ₜ[k] x := by
  let Ξ : U ⊗[k] (U ⊗[k] U) →ₗ[k] Module.End k W.V ⊗[k] U :=
    TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      ((TensorProduct.mk k _ _).flip 1 ∘ₗ W.ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k)
      (Algebra.TensorProduct.map W.ρ (AlgHom.id k U)).toLinearMap)
  have hΦ : antipodeDiag W (Coalgebra.comul x) =
      Ξ ((Coalgebra.comul (R := k) (A := U)).lTensor U (Coalgebra.comul x)) := by
    generalize (Coalgebra.comul x : U ⊗[k] U) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul a b => rfl
  have e : ∀ t : U ⊗[k] U, Ξ (TensorProduct.assoc k U U U
      ((Coalgebra.comul (R := k) (A := U)).rTensor U t)) =
      (1 : Module.End k W.V) ⊗ₜ[k]
        TensorProduct.lid k U ((Coalgebra.counit (R := k)).rTensor U t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
    | tmul a b =>
      have e' : ∀ s : U ⊗[k] U, Ξ (TensorProduct.assoc k U U U (s ⊗ₜ[k] b)) =
          W.ρ (LinearMap.mul' k U ((HopfAlgebra.antipode k).rTensor U s)) ⊗ₜ[k] b := fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
        | tmul c d => simp [Ξ]
      rw [LinearMap.rTensor_tmul, e', HopfAlgebra.mul_antipode_rTensor_comul_apply,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, smul_tmul]
  rw [hΦ, show ((Coalgebra.comul (R := k) (A := U)).lTensor U (Coalgebra.comul x)) = _ from
    (LinearMap.congr_fun Coalgebra.coassoc x).symm, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, e, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

end Antipode

variable {𝓡 : RibbonCompletion k U} [𝓡.LOperators] {X : Type*} [Ring X] [Algebra k X]
  {σ : U →ₐ[k] X} {P : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

private theorem move_abstract {M : Type*} [Monoid M] {S D P B L L' : M} (hc : L * L' = 1)
    (hm : D * P = P * B) : S * (P * L) * (L' * (B * L)) = S * D * (P * L) := by
  calc S * (P * L) * (L' * (B * L)) = S * P * (L * L') * (B * L) := by simp only [mul_assoc]
    _ = S * (P * B) * L := by rw [hc, mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← hm]; simp only [mul_assoc]

/-- The rule for moving `U` past `A_W` holds for `P_W L_W`. -/
private theorem map_moveRight (W : FDRep k U) (hW : 𝓡.category W)
    (hd : ∀ u, diagHom k W.ρ σ u * P W hW = P W hW * ((1 : Module.End k W.V) ⊗ₜ[k] σ u))
    (ψ : TensorAlgebra k (𝓡.coefficientSpace × U) →ₐ[k] X)
    (hU : ∀ x, ψ (generatorU 𝓡 x) = σ x)
    (hgen : Algebra.TensorProduct.map (AlgHom.id k _) ψ (generatorMatrix 𝓡 W hW) =
      P W hW * (lPlusOver 𝓡 σ W hW).val) (t : U ⊗[k] U) :
    Algebra.TensorProduct.map (AlgHom.id k _) ψ (moveRight 𝓡 W hW t) =
      Algebra.TensorProduct.map (AlgHom.id k _) σ (antipodeDiag W t) *
        (P W hW * (lPlusOver 𝓡 σ W hW).val) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | tmul a b =>
    have eU : ∀ s : Module.End k W.V ⊗[k] U,
        Algebra.TensorProduct.map (AlgHom.id k _) ψ ((generatorU 𝓡).lTensor _ s) =
          Algebra.TensorProduct.map (AlgHom.id k _) σ s := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul f u => simp [hU]
      | add p q hp hq => simp only [map_add, hp, hq]
    have eD : ∀ u, Algebra.TensorProduct.map (AlgHom.id k _) σ (diagHom k W.ρ (AlgHom.id k U) u) =
        diagHom k W.ρ σ u := fun u => by
      change Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map _ _ (Coalgebra.comul u)) =
        Algebra.TensorProduct.map _ _ (Coalgebra.comul u)
      generalize (Coalgebra.comul u : U ⊗[k] U) = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
    simp only [moveRight, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      AlgHom.toLinearMap_apply, antipodeDiag_tmul, map_mul, hgen, eU, eD, map_id_tmul_one]
    exact move_abstract (lPlusOver 𝓡 σ W hW).mul_inv (hd b)

/-- **The universal property of `D_U`.** -/
theorem exists_algHom (hP : IsDiagonalFamily 𝓡 σ P)
    (hd : ∀ W hW u, diagHom k W.ρ σ u * P W hW = P W hW * ((1 : Module.End k W.V) ⊗ₜ[k] σ u)) :
    ∃ ψ : 𝓡.DiffOp →ₐ[k] X, (∀ x, ψ (ofU 𝓡 x) = σ x) ∧ ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) ψ (matA 𝓡 W hW) =
        P W hW * (lPlusOver 𝓡 σ W hW).val := by
  obtain ⟨a, ha, hf⟩ : ∃ a : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X,
      (∀ W hW, a W hW = P W hW * (lPlusOver 𝓡 σ W hW).val) ∧ 𝓡.IsFusionFamily a :=
    ⟨_, fun _ _ => rfl, hP.isFusionFamily⟩
  obtain ⟨F, hF⟩ := exists_linearMap_of_natural a hf.natural
  let ψ : TensorAlgebra k (𝓡.coefficientSpace × U) →ₐ[k] X :=
    TensorAlgebra.lift k (F.coprod σ.toLinearMap)
  have hU : ∀ x, ψ (generatorU 𝓡 x) = σ x := fun x => by simp [ψ, generatorU]
  have hgen : ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k _) ψ (generatorMatrix 𝓡 W hW) = a W hW := by
    intro W hW
    refine lid_rTensor_ext fun ω => ?_
    rw [map_id_eq_lTensor, generatorMatrix, ← LinearMap.lTensor_comp_apply,
      lid_rTensor_canonicalElement]
    exact (by simp [ψ] : _ = F (𝓡.coefficient W hW ω)).trans (hF W hW ω)
  have he : ∀ {E : Type _} [AddCommGroup E] [Module k E] (ω : Module.Dual k (Module.End k E))
      (t : Module.End k E ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × U)),
      ψ (entry _ ω t) = entry X ω (Algebra.TensorProduct.map (AlgHom.id k _) ψ t) := fun ω t => by
    rw [map_id_eq_lTensor]
    exact (lid_rTensor_lTensor ω ψ.toLinearMap t).symm
  have hrel : ∀ ⦃s t⦄, Rel 𝓡 s t → ψ s = ψ t := by
    rintro s t (⟨ω, rfl, rfl⟩ | ⟨V, W, hV, hW, ω, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩ |
      ⟨W, hW, x, ω, rfl, rfl⟩)
    · rw [he, he]
      exact congrArg (entry _ ω) ((hgen _ _).trans (hf.trivial.trans (map_one _).symm))
    · rw [he, he]
      refine congrArg (entry _ ω) ?_
      simp only [map_mul, map_id_firstLeg, map_id_secondLeg, map_id_tmul_one, hgen]
      exact (hf.fusion V W hV hW).trans (congrArg _ (hgen _ _).symm)
    · rw [hU, map_one, map_one]
    · rw [map_mul, hU, hU, hU, map_mul]
    · rw [he, he]
      refine congrArg (entry _ ω) ?_
      rw [map_moveRight W hW (hd W hW) ψ hU ((hgen W hW).trans (ha W hW)), map_mul, hgen, ha,
        Algebra.TensorProduct.map_tmul, hU, antipodeDiag_comul, Algebra.TensorProduct.map_tmul]
  have hψ : ∀ t, (RingQuot.liftAlgHom k ⟨ψ, hrel⟩ : 𝓡.DiffOp →ₐ[k] X) (proj 𝓡 t) = ψ t :=
    RingQuot.liftAlgHom_mkAlgHom_apply k ψ hrel
  refine ⟨RingQuot.liftAlgHom k ⟨ψ, hrel⟩, fun x => (hψ _).trans (hU x), fun W hW => ?_⟩
  refine (map_id_eq_lTensor _ _).trans ((LinearMap.lTensor_comp_apply _ _ _ _).symm.trans ?_)
  refine (congrArg (fun e : _ →ₗ[k] X => e.lTensor (Module.End k W.V) (generatorMatrix 𝓡 W hW))
    (LinearMap.ext hψ : _ = ψ.toLinearMap)).trans ?_
  exact (map_id_eq_lTensor _ _).symm.trans ((hgen W hW).trans (ha W hW))

end Hopf.RibbonCompletion.DiffOp
