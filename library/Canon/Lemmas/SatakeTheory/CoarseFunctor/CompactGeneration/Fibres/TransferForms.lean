import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Transport
import Canon.Lemmas.LanglandsStatement.Whittaker.InverseImageTransfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.ConstantAction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Logarithm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.PullbackForms

/-!
# Forms with values in the transfer module

Let `S → C` be a map of algebras on which a Lie algebra acts, with `S` smooth.  The operators from
`S` to `C` are the tensor product of `C` with the operators of `S`.  So forms with values in
`E' ⊗ T`, where `T` is the module of these operators and `E'` a module over a third algebra `A`, are
forms with values in `C ⊗ (E ⊗ D)` if the extensions of scalars of `E'` and `E` to `C` agree.

## Main results

* `SatakeTheory.CoarseFunctor.Fibres.finite_homology_of_equiv`: transport of cohomology.
* `SatakeTheory.CoarseFunctor.Fibres.exists_transferEquiv`: the transfer module.
* `SatakeTheory.CoarseFunctor.Fibres.finite_homology_transfer`: forms with values in it.
-/

universe u v

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm DerivedGeometry
open DerivedGeometry.SmoothCrystals (contract_bijective operators mem_operators)
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Fibres

attribute [local instance] rightModule rightModule_smulCommClass rightModule_isHorizontalSMul

section Equiv

variable {k : Type*} [CommRing k] {Λ : Type*} [Ring Λ] {L L' : Type v} [LieRing L] [Module k L]
  [LieRing L'] [Module k L'] [LieRingModule L k] [LieRinehartRing k L] [LieRingModule L' k]
  [LieRinehartRing k L'] {N N' : Type u} [AddCommGroup N] [Module k N] [LieRingModule L N]
  [IsFlatConnection k L N] [Module Λ N] [SMulCommClass k Λ N] [IsHorizontalSMul Λ L N]
  [AddCommGroup N'] [Module k N'] [LieRingModule L' N'] [IsFlatConnection k L' N'] [Module Λ N']
  [SMulCommClass k Λ N'] [IsHorizontalSMul Λ L' N'] (γ : L' ≃ₗ[k] L)
  (hγ : ∀ x y, γ ⁅x, y⁆ = ⁅γ x, γ y⁆) (j : N ≃ₗ[k] N') (hj : ∀ x n, j ⁅γ x, n⁆ = ⁅x, j n⁆)
  (hΛ : ∀ (r : Λ) n, j (r • n) = r • j n)

include hγ hj hΛ in
/-- Isomorphic connections over isomorphic Lie algebras have the same cohomology. -/
theorem finite_homology_of_equiv {p : ℕ}
    (h : Module.Finite Λ ((formsComplex k Λ L N).homology p)) :
    Module.Finite Λ ((formsComplex k Λ L' N').homology p) := by
  let e (p : ℕ) : (L [⋀^Fin p]→ₗ[k] N) ≃ₗ[Λ] (L' [⋀^Fin p]→ₗ[k] N') :=
    { Spencer.pullbackForm γ.toLinearMap j.toLinearMap p with
      map_smul' := fun r θ => AlternatingMap.ext fun v => hΛ r _
      invFun := Spencer.pullbackForm γ.symm.toLinearMap j.symm.toLinearMap p
      left_inv := fun θ => AlternatingMap.ext fun v => by simp
      right_inv := fun θ => AlternatingMap.ext fun v => by simp }
  let f : formsComplex k Λ L N ≅ formsComplex k Λ L' N' :=
    HomologicalComplex.Hom.isoOfComponents (fun p => (e p).toModuleIso) fun p q hpq => by
      obtain rfl : p + 1 = q := hpq
      rw [formsComplex_d, formsComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun θ => Spencer.diff_pullbackForm hγ hj p θ)
  let g : (formsComplex k Λ L N).homology p ≅ (formsComplex k Λ L' N').homology p :=
    (HomologicalComplex.homologyFunctor _ _ p).mapIso f
  exact .equiv g.toLinearEquiv

end Equiv

section Bimodule

variable {k A S C D D' T L L' E E' : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing S]
  [Algebra k S] [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra S C]
  [IsScalarTower k S C] [Ring D] [Ring D'] [AddCommGroup T] [Module D' T] [Module Dᵐᵒᵖ T]
  [SMulCommClass D' Dᵐᵒᵖ T] [LieRing L] [Module k L] [LieRing L'] [Module k L'] [LieRingModule L S]
  [LieRingModule L' A] [LieRingModule L C] [IsEquivariantModule S L C] [AddCommGroup E]
  [Module S E] [LieRingModule L E] [IsEquivariantModule S L E]
  [AddCommGroup E'] [Module A E'] [Module k E'] [IsScalarTower k A E'] [LieRingModule L' E']
  [IsEquivariantModule A L' E'] {ρ : ConstantAction k S L D} {ρ' : ConstantAction k A L' D'}
  (γ : L' → L)
  (e : (C ⊗[A] E') ⊗[S] ρ.Representation D ≃ₗ[k] E' ⊗[A] ρ'.Representation T) {τ : C → D → T}
  (he : ∀ a x P, e ((a ⊗ₜ x) ⊗ₜ ρ.toRepresentation P) = x ⊗ₜ ρ'.toRepresentation (τ a P))
  (hr : ∀ a P r, τ a (P * r) = MulOpposite.op r • τ a P)
  (hL : ∀ x a P, ρ'.field x • τ a P = τ ⁅γ x, a⁆ P + τ a (ρ.field (γ x) * P))
  (Ψ : C ⊗[A] E' ≃ₗ[C] C ⊗[S] E)
  (hΨ : ∀ (x : L') a e, ⁅γ x, Ψ (a ⊗ₜ e)⁆ = Ψ (⁅γ x, a⁆ ⊗ₜ e + a ⊗ₜ ⁅x, e⁆))

include he hr hL hΨ in
/-- Representations with values in a bimodule that is an extension of scalars. -/
theorem exists_bimoduleEquiv : ∃ e : C ⊗[S] (E ⊗[S] ρ.Representation D) ≃ₗ[k]
    E' ⊗[A] ρ'.Representation T, (∀ (x : L') t, e ⁅γ x, t⁆ = ⁅x, e t⁆) ∧
      ∀ (r : Dᵐᵒᵖ) t, e (r • t) = r • e t := by
  have h₁ (r : Dᵐᵒᵖ) (z : C ⊗[A] E') (P : ρ.Representation D) :
      e (z ⊗ₜ (r • P)) = r • e (z ⊗ₜ P) := by
    induction z using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, smul_zero]
    | tmul a x =>
      obtain ⟨P, rfl⟩ := ρ.toRepresentation.surjective P
      refine (he a x (P * r.unop)).trans ?_
      rw [he, hr]
      rfl
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, smul_add, hy, hz]
  have h₂ (x : L') (z : C ⊗[A] E') (P : ρ.Representation D) :
      ⁅x, e (z ⊗ₜ P)⁆ = e (Ψ.symm ⁅γ x, Ψ z⁆ ⊗ₜ P) + e (z ⊗ₜ ⁅γ x, P⁆) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      obtain ⟨P, rfl⟩ := ρ.toRepresentation.surjective P
      rw [he, lie_tmul, hΨ, LinearEquiv.symm_apply_apply, TensorProduct.add_tmul, map_add,
        ConstantAction.lie_toRepresentation, ConstantAction.lie_toRepresentation, smul_eq_mul, he,
        he, he, hL, map_add, TensorProduct.tmul_add, add_left_comm, add_assoc]
    | add y z hy hz =>
      simp only [TensorProduct.add_tmul, map_add, lie_add, hy, hz]
      exact add_add_add_comm _ _ _ _
  let e₁ := (TensorProduct.assoc S C E (ρ.Representation D)).symm
  let e₂ : (C ⊗[S] E) ⊗[S] ρ.Representation D ≃ₗ[S] (C ⊗[A] E') ⊗[S] ρ.Representation D :=
    TensorProduct.congr (Ψ.symm.restrictScalars S) (.refl S _)
  let e₃ := (e₁ ≪≫ₗ e₂).restrictScalars k ≪≫ₗ e
  have he₃ (a : C) (x : E) (P : ρ.Representation D) :
      e₃ (a ⊗ₜ (x ⊗ₜ P)) = e (Ψ.symm (a ⊗ₜ x) ⊗ₜ P) := rfl
  refine ⟨e₃, fun x t => ?_, fun r t => ?_⟩
  · induction t using TensorProduct.induction_on with
    | zero => simp only [lie_zero, map_zero]
    | tmul a t =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, lie_zero, map_zero]
      | tmul y P =>
        rw [lie_tmul, lie_tmul, TensorProduct.tmul_add, map_add, map_add, he₃, he₃, he₃, he₃, h₂,
          LinearEquiv.apply_symm_apply, lie_tmul, map_add, TensorProduct.add_tmul, map_add,
          add_assoc]
      | add s t hs ht => simp only [TensorProduct.tmul_add, lie_add, map_add, hs, ht]
    | add s t hs ht => simp only [lie_add, map_add, hs, ht]
  · induction t using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul a t =>
      induction t using TensorProduct.induction_on with
      | zero => rw [TensorProduct.tmul_zero, smul_zero, map_zero, smul_zero]
      | tmul y P => rw [op_smul_tmul, op_smul_tmul, he₃, he₃, h₁]
      | add s t hs ht => rw [TensorProduct.tmul_add, smul_add, map_add, map_add, smul_add, hs, ht]
    | add s t hs ht => rw [smul_add, map_add, map_add, smul_add, hs, ht]

end Bimodule

section Transfer

variable {k S C : Type u} [CommRing k] [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing C]
  [Algebra k C] [Algebra S C] [IsScalarTower k S C] {L : Type*} [LieRing L] [Module k L]
  [LieRingModule L S] (ρ : ConstantAction k S L (differentialOperators k S))
  (hρ : ρ.coeff = (mulOperator (k := k)).toRingHom)

include hρ in
/-- The operators from `S` to `C` are the tensor product of `C` with the operators of `S`. -/
theorem exists_transferEquiv : ∃ e : C ⊗[S] ρ.Representation (differentialOperators k S) ≃ₗ[C]
    transferOperators k S C, ∀ (a : C) (P : differentialOperators k S) s,
      (e (a ⊗ₜ ρ.toRepresentation P)).1 s = a * algebraMap S C (P.1 s) := by
  have hs (s : S) (P : differentialOperators k S) :
      s • ρ.toRepresentation P = ρ.toRepresentation (mulOperator s * P) :=
    congrArg (fun f : S →+* differentialOperators k S => ρ.toRepresentation (f s * P)) hρ
  let j : ρ.Representation (differentialOperators k S) ≃ₗ[S] operators k S S :=
    { toFun := fun P => ⟨(ρ.toRepresentation.symm P).1,
        (mem_operators k S S).2 (ρ.toRepresentation.symm P).2⟩
      invFun := fun P => ρ.toRepresentation ⟨P.1, (mem_operators k S S).1 P.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun s P => Subtype.ext <| congrArg (fun Q => (ρ.toRepresentation.symm Q).1)
        (hs s (ρ.toRepresentation.symm P))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : ρ.Representation (differentialOperators k S) →ₗ[S] transferOperators k S C :=
    { toFun := fun P => MulOpposite.op (ρ.toRepresentation.symm P) • transferUnit k S C
      map_add' := fun P Q => add_smul (MulOpposite.op (ρ.toRepresentation.symm P)) _ _
      map_smul' := fun s P => by
        refine Subtype.ext (LinearMap.ext fun a => ?_)
        refine (congrArg (fun Q => algebraMap S C ((ρ.toRepresentation.symm Q).1 a))
          (hs s (ρ.toRepresentation.symm P))).trans ?_
        exact (map_mul (algebraMap S C) s _).trans (Algebra.smul_def s _).symm }
  let g := f.liftBaseChange C
  have hg (x : C ⊗[S] ρ.Representation (differentialOperators k S)) :
      (g x).1 = SmoothCrystals.contract k S C (j.toLinearMap.lTensor C x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a P =>
      refine LinearMap.ext fun s => ?_
      rw [LinearMap.lTensor_tmul, SmoothCrystals.contractOn_tmul, Algebra.smul_def, mul_comm]
      rfl
    | add x y hx hy => rw [map_add, map_add, map_add, ← hx, ← hy]; rfl
  have hinj : Function.Injective g := fun x y h => by
    refine (j.lTensor C).injective ((contract_bijective k S C).1 ?_)
    exact (hg x).symm.trans ((congrArg Subtype.val h).trans (hg y))
  have hsurj : Function.Surjective g := fun t => by
    obtain ⟨x, hx⟩ := exists_contract_eq t
    refine ⟨(j.lTensor C).symm x, Subtype.ext ((hg _).trans (LinearMap.ext fun s => ?_))⟩
    refine Eq.trans ?_ (hx s)
    exact congrArg (fun y => SmoothCrystals.contract k S C y s) ((j.lTensor C).apply_symm_apply x)
  exact ⟨.ofBijective g ⟨hinj, hsurj⟩, fun a P s => rfl⟩

variable {A L' : Type*} [CommRing A] [Algebra k A] [Algebra A C] [IsScalarTower k A C] [LieRing L']
  [Module k L'] [LieRingModule L' A] (ρ' : ConstantAction k A L' (differentialOperators k C))
  (hρ' : ρ'.coeff = (mulOperator (k := k)).toRingHom.comp (algebraMap A C))
  (E' : Type*) [AddCommGroup E'] [Module A E'] [Module k E'] [IsScalarTower k A E']

include hρ hρ' in
/-- Values in the operators from `S` to `C` in terms of the tensor product with `C`. -/
theorem exists_transferTensorEquiv :
    ∃ e : (C ⊗[A] E') ⊗[S] ρ.Representation (differentialOperators k S) ≃ₗ[k]
      E' ⊗[A] ρ'.Representation (transferOperators k S C),
      ∀ (a : C) (x : E') (P : differentialOperators k S) (t : transferOperators k S C),
        (∀ s, t.1 s = a * algebraMap S C (P.1 s)) →
          e ((a ⊗ₜ x) ⊗ₜ ρ.toRepresentation P) = x ⊗ₜ ρ'.toRepresentation t := by
  obtain ⟨e₀, he₀⟩ := exists_transferEquiv (C := C) ρ hρ
  let j : transferOperators k S C ≃ₗ[A] ρ'.Representation (transferOperators k S C) :=
    { ρ'.toRepresentation with
      map_smul' := fun a t => by
        refine Eq.trans ?_ (congrArg (fun f : A →+* differentialOperators k C =>
          ρ'.toRepresentation (f a • t)) hρ').symm
        exact congrArg ρ'.toRepresentation (Subtype.ext (LinearMap.ext fun s =>
          Algebra.smul_def a (t.1 s))) }
  let e₁ := (TensorProduct.AlgebraTensorModule.cancelBaseChange S C C (C ⊗[A] E')
    (ρ.Representation (differentialOperators k S))).symm
  let e₂ := TensorProduct.congr (.refl C (C ⊗[A] E')) e₀
  let e₃ := TensorProduct.comm C (C ⊗[A] E') (transferOperators k S C)
  let e₄ := TensorProduct.AlgebraTensorModule.cancelBaseChange A C C (transferOperators k S C) E'
  let e₅ := TensorProduct.comm A (transferOperators k S C) E'
  let e₆ := TensorProduct.congr (.refl A E') j
  refine ⟨(e₁ ≪≫ₗ e₂ ≪≫ₗ e₃ ≪≫ₗ e₄).restrictScalars k ≪≫ₗ (e₅ ≪≫ₗ e₆).restrictScalars k,
    fun a x P t ht => ?_⟩
  have h : a • e₀ (1 ⊗ₜ ρ.toRepresentation P) = t := Subtype.ext (LinearMap.ext fun s => by
    rw [ht, Submodule.coe_smul, LinearMap.smul_apply, he₀, one_mul, smul_eq_mul])
  exact congrArg (fun t => x ⊗ₜ[A] ρ'.toRepresentation t) h

end Transfer

section Cohomology

variable {k A S C E E' : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing S] [Algebra k S]
  [Algebra.Smooth k S] [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra S C]
  [IsScalarTower k S C] {L L' : Type v} [LieRing L] [Module k L] [LieRingModule L k]
  [LieRinehartRing k L] [LieRing L'] [Module k L'] [LieRingModule L' k] [LieRinehartRing k L']
  [LieRingModule L S] [IsFlatConnection k L S] [LieRingModule L C] [IsFlatConnection k L C]
  [IsEquivariantModule C L C] [IsEquivariantModule S L C] [LieRingModule L' A]
  [IsFlatConnection k L' A] [AddCommGroup E] [Module S E] [Module k E] [IsScalarTower k S E]
  [LieRingModule L E] [IsEquivariantModule S L E] [IsFlatConnection k L E] [AddCommGroup E']
  [Module A E'] [Module k E'] [IsScalarTower k A E'] [LieRingModule L' E']
  [IsEquivariantModule A L' E'] [IsFlatConnection k L' E']
  {ρ : ConstantAction k S L (differentialOperators k S)}
  {ρ' : ConstantAction k A L' (differentialOperators k C)} {γ : L' ≃ₗ[k] L}

/-- **Forms with values in the transfer module have finitely generated cohomology** if this holds
for the isomorphic values in an extension of scalars of operators. -/
theorem finite_homology_transfer (hγ : ∀ x y, γ ⁅x, y⁆ = ⁅γ x, γ y⁆)
    (hρ : ρ.coeff = (mulOperator (k := k)).toRingHom) (hfield : ∀ x s, (ρ.field x).1 s = ⁅x, s⁆)
    (hρ' : ρ'.coeff = (mulOperator (k := k)).toRingHom.comp (algebraMap A C))
    (hfield' : ∀ x a, (ρ'.field x).1 a = ⁅γ x, a⁆) (Ψ : C ⊗[A] E' ≃ₗ[C] C ⊗[S] E)
    (hΨ : ∀ (x : L') a e, ⁅γ x, Ψ (a ⊗ₜ e)⁆ = Ψ (⁅γ x, a⁆ ⊗ₜ e + a ⊗ₜ ⁅x, e⁆)) {p : ℕ}
    (h : Module.Finite (differentialOperators k S)ᵐᵒᵖ
      ((formsComplex k (differentialOperators k S)ᵐᵒᵖ L
        (C ⊗[S] (E ⊗[S] ρ.Representation (differentialOperators k S)))).homology p)) :
    Module.Finite (differentialOperators k S)ᵐᵒᵖ
      ((formsComplex k (differentialOperators k S)ᵐᵒᵖ L'
        (E' ⊗[A] ρ'.Representation (transferOperators k S C))).homology p) := by
  have hS (x : L) (s : S) : ⁅x, algebraMap S C s⁆ = algebraMap S C ⁅x, s⁆ := by
    have h := IsEquivariantModule.lie_smul x s (1 : C)
    rwa [lie_one, smul_zero, add_zero, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one] at h
  obtain ⟨e, he⟩ := exists_transferTensorEquiv (C := C) ρ hρ ρ' hρ' E'
  obtain ⟨e, he, hr⟩ := exists_bimoduleEquiv γ e
    (τ := fun a P => a • MulOpposite.op P • transferUnit k S C)
    (fun a x P => he a x P _ fun _ => rfl) (fun a P r => rfl)
    (fun x a P => Subtype.ext (LinearMap.ext fun s => by
      refine (hfield' x (a * algebraMap S C (P.1 s))).trans ?_
      change _ = ⁅γ x, a⁆ * algebraMap S C (P.1 s) +
        a * algebraMap S C ((ρ.field (γ x)).1 (P.1 s))
      rw [hfield, ← hS]
      exact IsEquivariantModule.lie_smul (γ x) a (algebraMap S C (P.1 s)))) Ψ hΨ
  exact finite_homology_of_equiv γ hγ e he hr h

end Cohomology

end SatakeTheory.CoarseFunctor.Fibres
