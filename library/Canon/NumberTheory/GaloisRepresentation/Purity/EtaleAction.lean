import Canon.AlgebraicGeometry.EtaleCohomology.LAdic
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Cohomology

/-!
# The Galois action on `ℓ`-adic étale cohomology

An isomorphism `φ : X ⟶ Y` of schemes gives pullbacks `φ^* : Hʳ(Y, ℚ_ℓ) → Hʳ(X, ℚ_ℓ)`. For a scheme
`X` over a field `K` the automorphisms `1 × Spec σ` of `X_{K̄}`, `σ ∈ Gal(K̄/K)`, make
`Hʳ(X_{K̄}, ℚ_ℓ)` a representation of `Gal(K̄/K)`.

## Main definitions

* `ComplementaryLemmas.EtaleAction.ellAdicMap`: the pullback `φ^*`.
* `ComplementaryLemmas.EtaleAction.galoisRep`: the representation.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

section Pullback

variable {X Y Z : Scheme.{u}} (φ : X ⟶ Y) [IsIso φ] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)

attribute [local instance] etaleCohomologyZModPowObjModule

theorem smul_eq_nsmul (n : ℕᵒᵖ) (c : ℤ_[ℓ]) (y : (X.etaleCohomologyZModPow ℓ r).obj n) :
    c • y = (PadicInt.toZModPow (p := ℓ) (n.unop + 1) c).val • y := by
  have hk (x : (X.etaleCohomologyZModPow ℓ r).obj n) : ℓ ^ (n.unop + 1) • x = 0 :=
    (X.constantEllAdicSystem ℓ).pow_succ_nsmul_etaleCohomology r n.unop x
  let _ := AddCommGroup.zmodModule hk
  change (PadicInt.toZModPow (n.unop + 1) c) • y = _
  conv_lhs => rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow (n.unop + 1) c)]
  exact Nat.cast_smul_eq_nsmul _ _ _

/-- The pullback of the inverse systems `n ↦ Hʳ(-, ℤ/ℓⁿ)` of groups. -/
def zmodPowMap (ℓ : ℕ) : Y.etaleCohomologyZModPow ℓ r ⟶ X.etaleCohomologyZModPow ℓ r :=
  Functor.whiskerLeft _ (constantMap φ r)

/-- The pullback of the inverse systems `n ↦ Hʳ(-, ℤ/ℓⁿ)` of `ℤ_ℓ`-modules. -/
def levelMap : Y.etaleCohomologyZModPowModule ℓ r ⟶ X.etaleCohomologyZModPowModule ℓ r where
  app n := ModuleCat.ofHom
    { toFun := (zmodPowMap φ r ℓ).app n
      map_add' := map_add _
      map_smul' c y := by
        rw [RingHom.id_apply, smul_eq_nsmul, smul_eq_nsmul, map_nsmul] }
  naturality m n f := ModuleCat.hom_ext (LinearMap.ext fun y ↦
    ConcreteCategory.congr_hom ((zmodPowMap φ r ℓ).naturality f) y)

/-- The pullback `φ^* : Hʳ(Y, ℚ_ℓ) → Hʳ(X, ℚ_ℓ)` along an isomorphism `φ : X ⟶ Y`, the limit of the
pullbacks with coefficients in `ℤ/ℓⁿ`. -/
def ellAdicMap : Y.etaleCohomologyEllAdicRat ℓ r →ₗ[ℚ_[ℓ]] X.etaleCohomologyEllAdicRat ℓ r :=
  (limMap (levelMap φ ℓ r)).hom.baseChange ℚ_[ℓ]

theorem ellAdicMap_id : ellAdicMap (𝟙 X) ℓ r = LinearMap.id := by
  have h : limMap (levelMap (𝟙 X) ℓ r) = 𝟙 _ := by
    refine (congrArg limMap ?_).trans (lim.map_id _)
    ext n y
    exact ConcreteCategory.congr_hom (constantMap_id_app r _) y
  rw [ellAdicMap, h]
  exact LinearMap.baseChange_id

theorem ellAdicMap_comp (ψ : Y ⟶ Z) [IsIso ψ] :
    ellAdicMap (φ ≫ ψ) ℓ r = ellAdicMap φ ℓ r ∘ₗ ellAdicMap ψ ℓ r := by
  have h : limMap (levelMap (φ ≫ ψ) ℓ r) =
      limMap (levelMap ψ ℓ r) ≫ limMap (levelMap φ ℓ r) := by
    refine (congrArg limMap ?_).trans (lim.map_comp _ _)
    ext n y
    exact ConcreteCategory.congr_hom (constantMap_comp_app φ r ψ _) y
  rw [ellAdicMap, h]
  exact LinearMap.baseChange_comp _ _

end Pullback

section Galois

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

/-- The projection `X_{K̄} → X`. -/
def toBase : geometricBaseChange f ⟶ X := pullback.fst _ _

/-- The projection `X_{K̄} → Spec K̄`. -/
def toSpec : geometricBaseChange f ⟶ Spec (.of (AlgebraicClosure K)) := pullback.snd _ _

theorem geometricBaseChangeMap_toBase (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) :
    geometricBaseChangeMap f σ ≫ toBase f = toBase f :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem geometricBaseChangeMap_toSpec (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) :
    geometricBaseChangeMap f σ ≫ toSpec f = toSpec f ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  pullback.lift_snd _ _ _

theorem geometricBaseChangeMap_id : geometricBaseChangeMap f (AlgHom.id K _) = 𝟙 _ := by
  refine pullback.hom_ext ((geometricBaseChangeMap_toBase f _).trans (Category.id_comp _).symm)
    ((geometricBaseChangeMap_toSpec f _).trans ?_)
  rw [AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, CommRingCat.ofHom_id, Spec.map_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem geometricBaseChangeMap_comp (σ τ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) :
    geometricBaseChangeMap f (σ.comp τ) =
      geometricBaseChangeMap f σ ≫ geometricBaseChangeMap f τ := by
  refine pullback.hom_ext (?_ : _ ≫ toBase f = _ ≫ toBase f) (?_ : _ ≫ toSpec f = _ ≫ toSpec f)
  · simp only [Category.assoc, geometricBaseChangeMap_toBase]
  · rw [Category.assoc, geometricBaseChangeMap_toSpec, geometricBaseChangeMap_toSpec,
      ← Category.assoc, geometricBaseChangeMap_toSpec, Category.assoc, ← Spec.map_comp]
    rfl

instance isIso_geometricBaseChangeMap (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    IsIso (geometricBaseChangeMap f σ) :=
  ⟨geometricBaseChangeMap f σ.symm, by
    rw [← geometricBaseChangeMap_comp, AlgEquiv.comp_symm, geometricBaseChangeMap_id], by
    rw [← geometricBaseChangeMap_comp, AlgEquiv.symm_comp, geometricBaseChangeMap_id]⟩

variable (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ)

/-- The representation of `Gal(K̄/K)` on `Hᵐ(X_{K̄}, ℚ_ℓ)`: `σ` acts as the pullback along the
automorphism `1 × Spec σ` of `X_{K̄}`. -/
def galoisRep : Representation ℚ_[ℓ] (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    ((geometricBaseChange f).etaleCohomologyEllAdicRat ℓ m) where
  toFun σ := ellAdicMap (geometricBaseChangeMap f σ) ℓ m
  map_one' := by
    have h : geometricBaseChangeMap f (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = 𝟙 _ :=
      geometricBaseChangeMap_id f
    simp only [h]
    exact ellAdicMap_id ℓ m
  map_mul' σ τ := by
    have h : geometricBaseChangeMap f (σ * τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) =
        geometricBaseChangeMap f σ ≫ geometricBaseChangeMap f τ :=
      geometricBaseChangeMap_comp f σ τ
    simp only [h]
    exact ellAdicMap_comp _ ℓ m _

end Galois

end ComplementaryLemmas.EtaleAction
