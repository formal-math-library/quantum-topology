import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceRestrict
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Exchange.SatakeReadings
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.Reads

/-!
# The readings of a pair and its opposite are exchanged

Let the pair `(A, A')` be read at a point `t` other than zero and the pair `(A', A)` at `-t`.  When
both readings are injective and the products have as many classes as there are tensors, some
morphism `A ⊗ A' ⟶ A' ⊗ A` turns the first reading into the second one followed by the exchange of
the factors.

## Main results

* `SatakeTheory.exists_exchange_of_pairReads`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra

open scoped Polynomial TensorProduct

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

open SatakePackage

section Transports

variable {K : Type u} [Field K] {V₁ V₂ W : Type u} [AddCommGroup V₁] [_root_.Module K V₁]
  [AddCommGroup V₂] [_root_.Module K V₂] [AddCommGroup W] [_root_.Module K W]

variable (K V₁) in
/-- The transport of one object which reads every class as itself. -/
private def selfFactorTransport : FactorTransport.{u, u} K V₁ V₁ where
  classes := ModuleCat.of K V₁
  generic := ModuleCat.of K V₁
  res₀ := LinearMap.id
  res₁ := LinearMap.id
  res₁_surjective := Function.surjective_id
  source := LinearMap.id

/-- A linear injection to tensors, from enough classes, as the transport of a pair. -/
private def selfPairTransport (R : W →ₗ[K] V₁ ⊗[K] V₂) (hR : Function.Injective R)
    (h : _root_.Module.finrank K (V₁ ⊗[K] V₂) ≤ _root_.Module.finrank K W) :
    PairTransport (selfFactorTransport K V₁) (LinearMap.id : V₁ ⊗[K] V₂ →ₗ[K] V₁ ⊗[K] V₂) R where
  classes := ModuleCat.of K (V₁ ⊗[K] V₂)
  generic := ModuleCat.of K (V₁ ⊗[K] V₂)
  res₀ := LinearMap.id
  res₁ := LinearMap.id
  res₀_injective := Function.injective_id
  res₁_injective := Function.injective_id
  box := LinearMap.id
  box₁ := LinearMap.id
  sign := LinearEquiv.refl K V₂
  res₀_box := by ext; rfl
  res₁_box := by ext; rfl
  family := R
  family_injective := hR
  family_mem₀ := fun x => ⟨x, rfl⟩
  family_mem₁ := fun x => ⟨R x, by
    change (LinearMap.id : V₁ →ₗ[K] V₁).rTensor V₂ (R x) = R x
    rw [LinearMap.rTensor_id, LinearMap.id_apply]⟩
  finrank_le := h

/-- Tensors are read as themselves. -/
private theorem eq_id_rTensor_id (z : V₁ ⊗[K] V₂) :
    z = (LinearMap.id : V₁ ⊗[K] V₂ →ₗ[K] V₁ ⊗[K] V₂)
      ((LinearMap.id : V₁ →ₗ[K] V₁).rTensor V₂ z) := by
  rw [LinearMap.rTensor_id]
  rfl

end Transports

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_latticeAmbient_baseOver smooth_prod
  smooth_coordinates smooth_graphAmbient_baseOver quasiCompact_graphAmbient_baseOver
  smooth_smoothVariety smooth_prodObj quasiCompact_prodObj HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback smooth_prodVariety
  quasiCompact_prodVariety smooth_ambientPair smooth_baseOver preservesFiniteLimits_latticeSlice
  preservesFiniteColimits_latticeSlice additive_latticeSlice linear_latticeSlice
  preservesFiniteLimits_levelSlice preservesFiniteColimits_levelSlice additive_levelSlice
  linear_levelSlice

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H)
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R'] {A A' : ρ.SatakeCategory P} {N a b : ℕ}
  {t : k} {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ₀ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
  {γ₀ : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X]))
    ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj Z) 1}
  {r : (ρ.cohomology P γ).obj (A ⊗ A') → (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj A'}

/-- The readings of a pair are linear. -/
private theorem PairReads.exists_linear (h : PairReads ρ γ hγ R' A A' N a b t κ₀ γ₀ r) :
    ∃ R : (ρ.cohomology P γ).obj (A ⊗ A') →ₗ[k]
      (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj A', ∀ x, R x = r x := by
  cases h with
  | intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ θ₁ hg₁ _ e _ _ _ _ _ κ _ f₁ =>
  exact ⟨κ.symm.toLinearMap ∘ₗ gradedPostLinear k _ f₁ ∘ₗ (sliceFactorFibre prod.fst
    (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])) θ₁ hg₁).restrict ∘ₗ
      e.toLinearMap, fun _ => rfl⟩

set_option maxHeartbeats 2000000 in
-- the data of both pairs are put into one statement
include hG in
/-- **The readings of a pair and its opposite are exchanged** by a morphism. -/
theorem exists_exchange_of_pairReads (hA : HasSatakeLevel ρ P A N) (hA' : HasSatakeLevel ρ P A' a)
    (hAA : StableSystem.start (A ⊗ A').obj ≤ b) (hA'A : StableSystem.start (A' ⊗ A).obj ≤ b)
    (hM : supportedModules ρ b (StableSystem.obj (A ⊗ A').obj b))
    (hM' : supportedModules ρ b (StableSystem.obj (A' ⊗ A).obj b))
    (hhol : IsHolonomicDModule (windowObj ρ P (A ⊗ A') 0 b : (windowSpace ρ 0 b).Modules))
    (hhol' : IsHolonomicDModule (windowObj ρ P (A' ⊗ A) 0 b : (windowSpace ρ 0 b).Modules))
    (ht : t ≠ 0) [IsIso κ₀] (e₀ : structureModule (graphAmbient ρ 0 b) ≅ Z)
    (hγ₀ : γ₀ = (sliceClass (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
        (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ b)
          (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map e₀.hom)) (add_zero 1))
    {r' : (ρ.cohomology P γ).obj (A' ⊗ A) →
      (ρ.cohomology P γ).obj A' ⊗[k] (ρ.cohomology P γ).obj A}
    (h : PairReads ρ γ hγ R' A A' N a b t κ₀ γ₀ r)
    (h' : PairReads ρ γ hγ R' A' A a N b (-t) κ₀ γ₀ r')
    (hr : Function.Injective r ∧
      _root_.Module.finrank k ((ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj A') ≤
        _root_.Module.finrank k ((ρ.cohomology P γ).obj (A ⊗ A')))
    (hr' : Function.Injective r' ∧
      _root_.Module.finrank k ((ρ.cohomology P γ).obj A' ⊗[k] (ρ.cohomology P γ).obj A) ≤
        _root_.Module.finrank k ((ρ.cohomology P γ).obj (A' ⊗ A))) :
    ∃ f : A ⊗ A' ⟶ A' ⊗ A, ∀ x, r' (((ρ.cohomology P γ).map f).hom x) =
      TensorProduct.comm k _ _ (r x) := by
  obtain ⟨R₁, h₁⟩ := h.exists_linear
  obtain ⟨R₂, h₂⟩ := h'.exists_linear
  let S₁ := selfPairTransport R₁ ((funext h₁ : ⇑R₁ = r).symm ▸ hr.1) hr.2
  let S₂ := selfPairTransport R₂ ((funext h₂ : ⇑R₂ = r').symm ▸ hr'.1) hr'.2
  have hf : ∃ f : A ⊗ A' ⟶ A' ⊗ A, ∀ x, ∃ s, S₁.res₁ (S₁.family x) =
        S₁.box₁ ((selfFactorTransport k ((ρ.cohomology P γ).obj A)).source.rTensor _ s) ∧
      S₂.res₁ (S₂.family (((ρ.cohomology P γ).map f).hom x)) =
        S₂.box₁ ((selfFactorTransport k ((ρ.cohomology P γ).obj A')).source.rTensor _
          (TensorProduct.comm k _ _ s)) := by
    cases h with
    | intro hb hs hq ψ hψ σ₀ hσ₀ hL _ hquot θR θ₀ hg₀ _ _ θ₁ hg₁ f₀ e he v G hG' hdeg κ hκ f₁ =>
    cases h' with
    | intro hb' _ hq' ψ' hψ' σ₀' hσ₀' hL' hsub' _ θR' θ₀' hg₀' _ hcut' θ₁' hg₁' f₀' e' he' v' G' _
        hdeg' κ' hκ' f₁' =>
    exact Exchange.exists_exchanged_readings_satake hG ρ γ hγ hb hb' hA hA' hAA hA'A hM hM' hhol
      hhol' hs hq hq' ht ψ ψ' hψ hψ' σ₀ hσ₀ σ₀' hσ₀' hL hL' hquot hsub' θR θR' θ₀ θ₀' θ₁ θ₁' κ₀ e₀
      f₀ f₀' hγ₀ rfl rfl hg₀ hg₀' hg₁ hg₁'
      (bijective_restrict_sliceFactorFibre _ _ θ₁' hg₁' hcut') e e' he he' v v' G hG' hdeg G' hdeg'
      κ hκ κ' hκ' S₁ S₂ f₁ f₁' (fun x => (h₁ x).trans (eq_id_rTensor_id _))
      (fun x => (h₂ x).trans (eq_id_rTensor_id _))
  refine hf.imp fun f hf x => (hf x).elim fun s hs => ?_
  rw [← h₂, ← h₁]
  exact (hs.2.trans (eq_id_rTensor_id _).symm).trans
    (congrArg _ (hs.1.trans (eq_id_rTensor_id s).symm).symm)

end SatakePackage.SatakeTheory

end
