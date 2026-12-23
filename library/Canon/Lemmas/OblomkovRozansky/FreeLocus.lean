/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InvariantComap
import Canon.Lemmas.OblomkovRozansky.KoszulColumns
import Canon.Lemmas.OblomkovRozansky.RelativeAugmentation
import Canon.MatrixFactorization.Equivariant.Tensor

/-!
# Free factorisations on an invariant subset and their columns

The forms on an invariant subset with values in the representation of a factorisation carry its
operator. On the whole space this is the free module, the source of every chain of augmentations.
Such an operator is given by its columns; those of a tensor product are the products of the
columns, those of a pullback are pulled back, and columns satisfying the conditions of a Koszul
model give a relative Koszul model.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.locusTotal`: the operator on the forms on `Z`.
* `MatrixFactorization.EquivariantFactorization.totalColumn`,
  `MatrixFactorization.BorelSpace.locusColumn`.

## Main results

* `MatrixFactorization.EquivariantFactorization.isTotallyAcyclicFrom_toLocus_top`.
* `MatrixFactorization.IsRelativeKoszulModel.of_columns`,
  `MatrixFactorization.RelativeAugmentation.locusColumn_bottomTotal`.
* `MatrixFactorization.EquivariantFactorization.totalColumn_tensorObj`,
  `MatrixFactorization.EquivariantFactorization.totalColumn_pullbackObj`.
-/

noncomputable section

open OblomkovRozansky TensorProduct

namespace OblomkovRozansky

variable {K : Type*} [Field K] {Ω : Type*} [Ring Ω] [Algebra K Ω] {S : Type*} [Monoid S]
  {σ : Ω →ₐ[K] Ω} {χ : S →* Kˣ} {W : Type*} [AddCommGroup W] [Module K W]
  {ρ : S →* Module.End K W} {DX : Module.End K (Ω ⊗[K] W)}
  {M N : Type*} [AddCommGroup M] [Module K M] [Module Ω M] [IsScalarTower K Ω M]
  [AddCommGroup N] [Module K N] [Module Ω N] [IsScalarTower K Ω N] {ρM : S →* Module.End K M}
  {ρN : S →* Module.End K N} {DM : Module.End K M} {D : Module.End K N}

/-- The cycles in the cone of a bijective map are boundaries. -/
theorem isExactFrom_of_bijective {τ τ' : Ω →ₐ[K] Ω} (hτ : σ.comp τ = τ') (hτ' : σ.comp τ' = τ)
    (c : K) {f : M →ₗ[K] N} (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f)
    (hbij : Function.Bijective f) :
    IsExactFrom χ ρ DX τ τ' c (moduleConeAction σ χ ρN ρM) (moduleConeOperator σ D DM f) := by
  intro θ h hh hc
  obtain ⟨u, v, rfl⟩ := exists_eq_prod h
  obtain ⟨hu, -⟩ := intertwinesUpTo_moduleCone_iff.1 hh
  rw [homDifferential_moduleConeOperator hτ', neg_neg, ← prod_toTwisted_zero (σ := σ),
    prod_toTwisted_inj] at hc
  let e := LinearEquiv.ofBijective f hbij
  set k : W →ₗ[K] M := e.symm.toLinearMap ∘ₗ u with hk
  have hfk : f ∘ₗ k = u := LinearMap.ext fun w => e.apply_symm_apply (u w)
  refine ⟨(0 : W →ₗ[K] N).prod ((toTwisted σ M).toLinearMap ∘ₗ k),
    intertwinesUpTo_moduleCone_iff.2 ⟨fun s w => by simp, fun s w => hbij.1 ?_⟩, ?_⟩
  · have h1 : ∀ w, f (k w) = u w := fun w => e.apply_symm_apply (u w)
    have h2 := hf.intertwines s (k w)
    simp only [MonoidHom.one_apply, Units.val_one, one_smul] at h2
    rw [← h2, map_smul, h1, h1, mul_comm θ]
    exact hu s w
  · rw [homDifferential_moduleConeOperator hτ, map_zero, zero_add, hfk, prod_toTwisted_inj]
    refine ⟨rfl, LinearMap.ext fun w => hbij.1 ?_⟩
    have h1 := LinearMap.congr_fun (homDifferential_comp hf DX τ' (-c) k) w
    rw [hfk, LinearMap.comp_apply] at h1
    rw [LinearMap.neg_apply, map_neg, ← h1]
    exact neg_eq_of_add_eq_zero_right (LinearMap.congr_fun hc.1 w)

/-- The cone of a bijective map is acyclic in every degree. -/
theorem isTotallyAcyclicFrom_of_bijective (hσσ : ∀ ω, σ (σ ω) = ω) {f : M →ₗ[K] N}
    (hf : IsModuleHom (Ω := Ω) ρM ρN DM D f) (hbij : Function.Bijective f) :
    IsTotallyAcyclicFrom σ χ ρ DX (moduleConeAction σ χ ρN ρM) (moduleConeOperator σ D DM f) :=
  have h : σ.comp σ = AlgHom.id K Ω := AlgHom.ext hσσ
  ⟨isExactFrom_of_bijective h (AlgHom.comp_id σ) 1 hf hbij,
    isExactFrom_of_bijective (AlgHom.comp_id σ) h (-1) hf hbij⟩

end OblomkovRozansky

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

namespace BorelSpace

variable {Z : SubMulAction (EquivGroup G n ℓ) S.Point} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The values of an operator on the constant forms. -/
def locusColumn (D : Module.End ℂ (S.LocusForms Z W)) :
    W →ₗ[ℂ] Finset (Root n ℓ) → Z → W :=
  S.locusEval Z W ∘ₗ D ∘ₗ (S.toLocus Z W).restrictScalars ℂ ∘ₗ
    TensorProduct.mk ℂ S.InvariantForms W 1

theorem locusColumn_apply (D : Module.End ℂ (S.LocusForms Z W)) (w : W) (T : Finset (Root n ℓ))
    (z : Z) :
    locusColumn D w T z =
      S.locusEval Z W (D (S.toLocus Z W ((1 : S.InvariantForms) ⊗ₜ w))) T z :=
  rfl

end BorelSpace

open BorelSpace

section Model

variable {Z Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point} {ι : Type} [LinearOrder ι]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : S.InvariantForms} {D : Module.End ℂ (S.LocusForms Z W)}
  {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W} {Φ : W ≃ₗ[ℂ] (Finset ι → V)}
  {row : ι → S.leftInvariants}

/-- Columns satisfying the conditions give a relative Koszul model. -/
theorem IsRelativeKoszulModel.of_columns
    (hD : IsSemilinearFactor ScalarForms.parity S.invariantCe P D)
    (hw : IntertwinesUpTo (S.locusAction Z ρ) (S.locusAction Z ρ) (degreeCharacter n ℓ 1) D)
    (hρ : ⨆ χ, weightVectors ρ χ = ⊤)
    (hgr : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρ x (monomialAt Φ A v)) = 0)
    (hcol : IsKoszulColumns Φ (locusColumn D) fun a z => (row a : S.Point → ℂ) z.1) :
    IsRelativeKoszulModel P D ρ Φ row where
  semilinear := hD
  weight := hw
  diagonalisable := hρ
  graded := hgr
  low A A' h v := ext_locusEval fun T z => by
    rw [locusEval_locusBaseChange, map_zero, ← locusColumn_apply, hcol.low A A' h v T z]
    rfl
  lead A A' h v T z := by
    rw [← locusColumn_apply, hcol.lead A A' h v T z]
    rfl

/-- The columns of the induced operator are those induced on the bottom. -/
theorem RelativeAugmentation.locusColumn_bottomTotal [Fintype ι]
    (hM : IsRelativeKoszulModel P D ρ Φ row) (hP : IsRelativePresentation S Z Z₂ row) :
    locusColumn (bottomTotal hM hP) =
      bottomColumn Φ (fun z : Z₂ => (⟨z.1, hP.le z.2⟩ : Z)) (locusColumn D) := by
  refine LinearMap.ext fun v => funext fun T => funext fun z => ?_
  have h : S.toLocus Z₂ V ((1 : S.InvariantForms) ⊗ₜ v) = RelativeAugmentation.augmentation Φ hP
      (S.toLocus Z W ((1 : S.InvariantForms) ⊗ₜ monomialAt Φ ∅ v)) := by
    rw [RelativeAugmentation.augmentation_apply, locusBaseChange_toLocus, locusRestrict_toLocus,
      LinearMap.baseChange_tmul, componentAt_monomialAt_self]
  rw [locusColumn_apply, h, augmentation_operator hM hP, RelativeAugmentation.augmentation_apply,
    locusEval_locusRestrict, locusEval_locusBaseChange, bottomColumn_apply, locusColumn_apply]

end Model

namespace EquivariantFactorization

variable {F F' : S.Point → ℂ} {X : MixedFactorization S F}
  {Y : MixedFactorization S F'} (hX : X.LeftTrivial) (hF : F ∈ S.leftInvariants)
  (Z : SubMulAction (EquivGroup G n ℓ) S.Point)

/-- The operator of a factorisation on the forms on `Z`. -/
def locusTotal : Module.End ℂ (S.LocusForms Z X.carrier) :=
  locusMap (freeTotal hX) fun _ hx =>
    semilinear_mem_vanishingForms (isSemilinearFactor_freeTotal hX hF).map_smul hx

theorem locusTotal_toLocus (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    locusTotal hX hF Z (S.toLocus Z X.carrier x) = S.toLocus Z X.carrier (freeTotal hX x) :=
  locusMap_mk _ _ x

/-- The forms on `Z` are a semilinear factorisation. -/
theorem isSemilinearFactor_locusTotal :
    IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF)
      (locusTotal hX hF Z) where
  map_smul ω y := by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z X.carrier).mkQ_surjective y
    rw [← map_smul, locusTotal_toLocus, locusTotal_toLocus,
      (isSemilinearFactor_freeTotal hX hF).map_smul, map_add, map_smul, map_smul]
  sq y := by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z X.carrier).mkQ_surjective y
    rw [locusTotal_toLocus, locusTotal_toLocus, (isSemilinearFactor_freeTotal hX hF).sq, map_smul]

/-- The operator on the forms on `Z` has the weight of `t`. -/
theorem intertwinesUpTo_locusTotal :
    IntertwinesUpTo (S.locusAction Z X.generatorAction) (S.locusAction Z X.generatorAction)
      (degreeCharacter n ℓ 1) (locusTotal hX hF Z) := fun s y => by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z X.carrier).mkQ_surjective y
  rw [locusTotal_toLocus, locusAction_toLocus, locusAction_toLocus, locusTotal_toLocus,
    intertwinesUpTo_freeTotal hX s x, LinearMap.map_smul_of_tower]

/-- The class on `Z` is a map of modules. -/
theorem isModuleHom_toLocus :
    IsModuleHom (Ω := S.InvariantForms) X.freeAction (S.locusAction Z X.generatorAction)
      (freeTotal hX) (locusTotal hX hF Z) ((S.toLocus Z X.carrier).restrictScalars ℂ) where
  map_smul' ω x := map_smul (S.toLocus Z X.carrier) ω x
  comm := locusTotal_toLocus hX hF Z
  intertwines s x := by
    simp only [MonoidHom.one_apply, Units.val_one, one_smul, LinearMap.restrictScalars_apply]
    exact locusAction_toLocus _ s x

/-- On the whole space the cone of the class is acyclic. -/
theorem isTotallyAcyclicFrom_toLocus_top {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {ρQ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ Q}
    {DQ : Module.End ℂ (S.InvariantForms ⊗[ℂ] Q)} :
    IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) ρQ DQ
      (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
        (degreeCharacter n ℓ 1) (S.locusAction ⊤ X.generatorAction) X.freeAction)
      (moduleConeOperator ScalarForms.parity (locusTotal hX hF ⊤) (freeTotal hX)
        ((S.toLocus ⊤ X.carrier).restrictScalars ℂ)) :=
  isTotallyAcyclicFrom_of_bijective ScalarForms.parity_parity (isModuleHom_toLocus hX hF ⊤)
    ⟨(injective_iff_map_eq_zero _).2 fun _ hx => tensorToForms_injective
      ((funext fun T => funext fun z => toLocus_eq_zero_iff.1 hx T z trivial).trans
        (map_zero _).symm), (S.vanishingForms ⊤ X.carrier).mkQ_surjective⟩

variable (X) in
/-- The values of the total operator on the constant forms. -/
def totalColumn : X.carrier →ₗ[ℂ] Finset (Root n ℓ) → S.Point → X.carrier :=
  X.toForms ∘ₗ freeTotal hX ∘ₗ TensorProduct.mk ℂ S.InvariantForms X.carrier 1

theorem totalColumn_eq (v : X.carrier) :
    totalColumn X hX v = X.total (Forms.single ∅ fun _ => v) := by
  rw [totalColumn, LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
    toForms_freeTotal, toForms_one_tmul]

theorem locusColumn_locusTotal (v : X.carrier) (T : Finset (Root n ℓ)) (z : Z) :
    locusColumn (locusTotal hX hF Z) v T z = totalColumn X hX v T z.1 := by
  rw [locusColumn_apply, locusTotal_toLocus]
  rfl

/-- The group `G` acts trivially on a tensor product of such representations. -/
theorem LeftTrivial.tensorObj (hX : X.LeftTrivial) (hY : Y.LeftTrivial) : (tensorObj X Y).LeftTrivial := fun g t => by
  refine LinearMap.congr_fun (g := LinearMap.id) (TensorProduct.ext' fun w v => ?_) t
  show X.rep _ w ⊗ₜ[ℂ] Y.rep _ v = w ⊗ₜ v
  rw [hX g w, hY g v]

/-- The columns of a tensor product are the products of the columns. -/
theorem totalColumn_tensorObj (hY : Y.LeftTrivial) :
    totalColumn (tensorObj X Y) (LeftTrivial.tensorObj hX hY) =
      tensorColumn X.sign (totalColumn X hX) (totalColumn Y hY) :=
  TensorProduct.ext' fun w v => funext fun T => funext fun z => by
    refine (congrFun (congrFun (totalColumn_eq (hX.tensorObj hY) (w ⊗ₜ[ℂ] v)) T) z).trans ?_
    refine Eq.trans ?_ (tensorColumn_tmul X.sign (totalColumn X hX) (totalColumn Y hY) w v T z).symm
    rw [totalColumn_eq, totalColumn_eq]
    show S.totalOp (X.rep.tprod Y.rep) (TensorProduct.map X.sign Y.sign) (tensorDiff X Y)
      (Forms.single ∅ fun _ => w ⊗ₜ v) T z = _
    rw [← Forms.tensor_const X.sign w v,
      totalOp_tensor X Y (const_mem_cochains w) (const_mem_cochains v)]
    simp [Forms.tensor, Forms.mul_single_empty, Forms.single_empty_mul, Forms.totalSign_single,
      pow_succ, Module.End.mul_apply]

variable {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} (φ : BorelSpace.Morphism S' S)

/-- The columns of a pullback are pulled back. -/
theorem totalColumn_pullbackObj (v : X.carrier) :
    totalColumn (φ.pullbackObj X) (hX.pullbackObj φ) v = φ.comap (totalColumn X hX v) := by
  refine (totalColumn_eq (hX.pullbackObj φ) v).trans ?_
  rw [totalColumn_eq]
  refine (congrArg (φ.pullbackObj X).total (φ.comap_single_empty v).symm).trans ?_
  exact φ.comap_totalOp X.rational _ _ (const_mem_cochains v)

end EquivariantFactorization

end MatrixFactorization
