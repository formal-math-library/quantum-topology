/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationBridge
import Canon.Lemmas.OblomkovRozansky.KoszulCoefficients
import Canon.Lemmas.OblomkovRozansky.VanishingForms

/-!
# The augmentation of a Koszul stabilisation with coefficients

Let the space of a factorisation with trivial `G` split along monomials `θ^A` as copies of a space
`V`, preserved by the torus, so that the differential lowers `|A|` by at most one, the part doing
so being the contraction with a weakly regular sequence of invariant functions cutting out `Z`.
Then the coefficient of `θ^∅`, restricted to `Z`, is a chain map to the forms on `Z` with values in
`V`, with the operator induced by the differential, and its cone is acyclic. Two such
factorisations inducing one operator on `Z` are isomorphic up to homotopy. This replaces the
uniqueness lemma for the extension of a Koszul complex.

## Main results

* `MatrixFactorization.KoszulAugmentation.isSemilinearFactor_locusTotal`.
* `MatrixFactorization.KoszulAugmentation.isEquivariantChainMap_augmentation`.
* `MatrixFactorization.KoszulAugmentation.isAcyclicFrom_augmentation`.
* `MatrixFactorization.KoszulAugmentation.nonempty_iso`.
-/

noncomputable section

open CategoryTheory OblomkovRozansky TensorProduct MatrixFactorization.Perturbation

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The equations of a complete intersection of invariant functions: invariant, weakly regular in
the regular functions and generating the ideal of their common zeros among the invariant ones. -/
structure IsInvariantPresentation (S : BorelSpace G R₀ n ℓ)
    (Z : SubMulAction (EquivGroup G n ℓ) S.Point) {ι : Type} [LinearOrder ι]
    (row : ι → S.leftInvariants) (l : List ι) (r : S.ring →ₐ[ℂ] S.leftInvariants) : Prop where
  nodup : l.Nodup
  mem : ∀ a, a ∈ l
  retract : ∀ (a : S.leftInvariants) (h : (a : S.Point → ℂ) ∈ S.ring), r ⟨a, h⟩ = a
  regular : RingTheory.Sequence.IsWeaklyRegular S.ring
    (l.map fun a => (⟨row a, (row a).2.1⟩ : S.ring))
  vanishes : ∀ a, ∀ z ∈ Z, (row a : S.Point → ℂ) z = 0
  mem_span : ∀ a : S.ring, (∀ z ∈ Z, (a : S.Point → ℂ) z = 0) →
    (a : S.Point → ℂ) ∈ S.leftInvariants →
    a ∈ Ideal.ofList (l.map fun a => (⟨row a, (row a).2.1⟩ : S.ring)) • (⊤ : Submodule S.ring S.ring)

/-- The cochains of the image of a form under a linear map of the coefficients. -/
theorem tensorToForms_baseChange {S : BorelSpace G R₀ n ℓ} {W V : Type*} [AddCommGroup W]
    [Module ℂ W] [AddCommGroup V] [Module ℂ V] (f : W →ₗ[ℂ] V) (x : S.InvariantForms ⊗[ℂ] W)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    tensorToForms (Root n ℓ) S.leftInvariants V (f.baseChange S.InvariantForms x) T z =
      f (tensorToForms (Root n ℓ) S.leftInvariants W x T z) := by
  induction x with
  | zero => simp
  | tmul ω v => simp
  | add a b ha hb => simp [ha, hb]

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A factorisation with trivial `G` whose space splits along monomials `θ^A` preserved by the
torus, such that the differential lowers `|A|` by at most one, the part doing so being the
contraction with `row`. -/
structure IsKoszulModel (X : MixedFactorization S F) (hX : X.LeftTrivial)
    (Φ : X.carrier ≃ₗ[ℂ] (Finset ι → V)) (row : ι → S.leftInvariants) : Prop where
  graded : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (X.generatorAction x (monomialAt Φ A v)) = 0
  low : ∀ A A' : Finset ι, A'.card + 1 < A.card → ∀ v,
    coeffAt _ Φ A' (freeTotal hX ((1 : S.InvariantForms) ⊗ₜ monomialAt Φ A v)) = 0
  lead : ∀ A A' : Finset ι, A'.card + 1 = A.card → ∀ v T z,
    tensorToForms (Root n ℓ) S.leftInvariants V
        (coeffAt _ Φ A' (freeTotal hX ((1 : S.InvariantForms) ⊗ₜ monomialAt Φ A v))) T z =
      if T = ∅ then koszulCoeff (fun a => (row a : S.Point → ℂ)) z A A' • v else 0

end EquivariantFactorization

namespace KoszulAugmentation

open EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {X Y : MixedFactorization S F} {hX : X.LeftTrivial} {hY : Y.LeftTrivial}
  {Φ : X.carrier ≃ₗ[ℂ] (Finset ι → V)} {row : ι → S.leftInvariants}
  (hM : X.IsKoszulModel hX Φ row)

section Blocks

variable (hX Φ) in
/-- The component of the differential from `θ^A` to `θ^A'`. -/
def block (A A' : Finset ι) : Module.End ℂ (S.InvariantForms ⊗[ℂ] V) :=
  (coeffAt S.InvariantForms Φ A').restrictScalars ℂ ∘ₗ freeTotal hX ∘ₗ
    (placeAt S.InvariantForms Φ A).restrictScalars ℂ

omit [Fintype ι] in
theorem block_apply (A A' : Finset ι) (x : S.InvariantForms ⊗[ℂ] V) :
    block hX Φ A A' x =
      coeffAt _ Φ A' (freeTotal hX (placeAt S.InvariantForms Φ A x)) :=
  rfl

omit [Fintype ι] in
theorem block_smul (hF : F ∈ S.leftInvariants) (A A' : Finset ι) (ω : S.InvariantForms)
    (x : S.InvariantForms ⊗[ℂ] V) :
    block hX Φ A A' (ω • x) =
      (if A = A' then S.invariantCe ω • x else 0) +
        ScalarForms.parity ω • block hX Φ A A' x := by
  rw [block_apply, map_smul, (isSemilinearFactor_freeTotal hX hF).map_smul, map_add, map_smul,
    map_smul]
  congr 1
  split_ifs with h
  · rw [h, coeffAt_placeAt_self]
  · rw [coeffAt_placeAt_of_ne Φ (Ne.symm h), smul_zero]

theorem coeffAt_freeTotal (x : S.InvariantForms ⊗[ℂ] X.carrier) (A' : Finset ι) :
    coeffAt _ Φ A' (freeTotal hX x) = ∑ A, block hX Φ A A' (coeffAt _ Φ A x) := by
  conv_lhs => rw [← sum_placeAt_coeffAt Φ x, map_sum, map_sum]
  rfl

include hM in
omit [Fintype ι] in
theorem block_eq_zero (hF : F ∈ S.leftInvariants) {A A' : Finset ι} (h : A'.card + 1 < A.card)
    (x : S.InvariantForms ⊗[ℂ] V) : block hX Φ A A' x = 0 := by
  induction x with
  | zero => simp
  | tmul ω v =>
    rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
      rw [smul_tmul', smul_eq_mul, mul_one], block_smul hF,
      if_neg (fun e => by subst e; omega), block_apply, LinearMap.baseChange_tmul,
      hM.low A A' h, smul_zero, add_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

include hM in
omit [Fintype ι] in
/-- The component lowering `|A|` by one is the contraction. -/
theorem tensorToForms_block (hF : F ∈ S.leftInvariants) {A A' : Finset ι}
    (h : A'.card + 1 = A.card) (x : S.InvariantForms ⊗[ℂ] V) (T : Finset (Root n ℓ))
    (z : S.Point) :
    tensorToForms (Root n ℓ) S.leftInvariants V (block hX Φ A A' x) T z =
      ((-1 : ℂ) ^ T.card * koszulCoeff (fun a => (row a : S.Point → ℂ)) z A A') •
        tensorToForms (Root n ℓ) S.leftInvariants V x T z := by
  induction x with
  | zero => simp
  | tmul ω v =>
    rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
      rw [smul_tmul', smul_eq_mul, mul_one], block_smul hF,
      if_neg (fun e => by subst e; omega), zero_add, block_apply, LinearMap.baseChange_tmul]
    have hw : tensorToForms (Root n ℓ) S.leftInvariants V
        (coeffAt _ Φ A' (freeTotal hX ((1 : S.InvariantForms) ⊗ₜ monomialAt Φ A v))) =
        Forms.single ∅ fun w => koszulCoeff (fun a => (row a : S.Point → ℂ)) w A A' • v := by
      funext U w
      rw [hM.lead A A' h v U w]
      by_cases hU : U = ∅
      · subst hU
        simp [Forms.single_apply_self]
      · simp [hU, Forms.single_apply_ne hU]
    have h1 := congrArg Subtype.val (formsInEquiv_smul (ScalarForms.parity ω)
      (coeffAt _ Φ A' (freeTotal hX ((1 : S.InvariantForms) ⊗ₜ monomialAt Φ A v))))
    have h2 := congrArg Subtype.val (formsInEquiv_smul ω ((1 : S.InvariantForms) ⊗ₜ[ℂ] v))
    rw [coe_formsInEquiv] at h1 h2
    rw [h1, h2, coe_smul_formsIn, coe_smul_formsIn, coe_formsInEquiv, coe_formsInEquiv, hw]
    have h3 : tensorToForms (Root n ℓ) S.leftInvariants V ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) =
        Forms.single ∅ fun _ => v := by
      funext U w
      by_cases hU : U = ∅
      · subst hU
        simp [ScalarForms.coeff_one, Forms.single_apply_self]
      · simp [ScalarForms.coeff_one, Forms.single_apply_ne hU]
    rw [h3, Forms.mul_single_empty, Forms.mul_single_empty]
    simp [ScalarForms.coeff_parity, Forms.totalSign, smul_smul, mul_assoc,
      mul_left_comm]
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, hx, hy, map_add, Pi.add_apply,
      Pi.add_apply, smul_add]

variable {Z : SubMulAction (EquivGroup G n ℓ) S.Point}

include hM in
theorem block_empty_mem_vanishingForms (hF : F ∈ S.leftInvariants)
    (hv : ∀ a, ∀ z ∈ Z, (row a : S.Point → ℂ) z = 0) {A : Finset ι} (hA : A ≠ ∅)
    (x : S.InvariantForms ⊗[ℂ] V) : block hX Φ A ∅ x ∈ S.vanishingForms Z V := by
  have hA' := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hA)
  rcases (show A.card = 1 ∨ 1 < A.card by omega) with h | h
  · intro T z hz
    rw [tensorToForms_block hM hF (by simp [h]) x T z, koszulCoeff,
      Finset.sum_eq_zero fun a _ => by simp [hv a z hz], mul_zero, zero_smul]
  · rw [block_eq_zero hM hF (by simpa using h)]
    exact zero_mem _

variable (hX Φ) in
/-- The operator induced on the forms on `Z` with values in `V`. -/
def locusTotal (hF : F ∈ S.leftInvariants) (Z : SubMulAction (EquivGroup G n ℓ) S.Point) :
    Module.End ℂ (S.LocusForms Z V) :=
  BorelSpace.locusMap (block hX Φ ∅ ∅) fun _ hx =>
    BorelSpace.semilinear_mem_vanishingForms
      (fun ω x => by rw [block_smul hF, if_pos rfl]) hx

omit [Fintype ι] in
theorem locusTotal_toLocus (hF : F ∈ S.leftInvariants) (x : S.InvariantForms ⊗[ℂ] V) :
    locusTotal hX Φ hF Z (S.toLocus Z V x) = S.toLocus Z V (block hX Φ ∅ ∅ x) :=
  rfl

include hM in
/-- The coefficient of `θ^∅` on `Z` commutes with the differential. -/
theorem toLocus_coeffAt_freeTotal (hF : F ∈ S.leftInvariants)
    (hv : ∀ a, ∀ z ∈ Z, (row a : S.Point → ℂ) z = 0) (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    S.toLocus Z V (coeffAt _ Φ ∅ (freeTotal hX x)) =
      locusTotal hX Φ hF Z (S.toLocus Z V (coeffAt _ Φ ∅ x)) := by
  rw [locusTotal_toLocus, coeffAt_freeTotal, map_sum,
    Finset.sum_eq_single ∅ (fun A _ hA => BorelSpace.toLocus_eq_zero_iff.2
      (block_empty_mem_vanishingForms hM hF hv hA _)) (by simp)]

include hM in
/-- The forms on `Z` with values in `V` are a semilinear factorisation of the potential. -/
theorem isSemilinearFactor_locusTotal (hF : F ∈ S.leftInvariants)
    (hv : ∀ a, ∀ z ∈ Z, (row a : S.Point → ℂ) z = 0) :
    IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF)
      (locusTotal hX Φ hF Z) where
  map_smul ω y := by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
    rw [← map_smul, locusTotal_toLocus, locusTotal_toLocus, block_smul hF, if_pos rfl, map_add,
      map_smul, map_smul]
  sq y := by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
    have h := toLocus_coeffAt_freeTotal hM hF hv (freeTotal hX (placeAt _ Φ ∅ x))
    rw [(isSemilinearFactor_freeTotal hX hF).sq, map_smul, coeffAt_placeAt_self, map_smul,
      toLocus_coeffAt_freeTotal hM hF hv, coeffAt_placeAt_self] at h
    exact h.symm

end Blocks

section Action

variable {Z : SubMulAction (EquivGroup G n ℓ) S.Point}

include hM in
theorem componentAt_generatorAction (x : ScaledTorus n ℓ × ℤˣ) (A : Finset ι) (w : X.carrier) :
    componentAt Φ A (X.generatorAction x w) =
      componentAt Φ A (X.generatorAction x (monomialAt Φ A (componentAt Φ A w))) := by
  conv_lhs => rw [← sum_monomialAt_componentAt Φ w, map_sum, map_sum]
  exact Finset.sum_eq_single A (fun B _ hB => hM.graded x B A hB _) (by simp)

include hM in
theorem generatorAction_monomialAt (x : ScaledTorus n ℓ × ℤˣ) (A : Finset ι) (v : V) :
    X.generatorAction x (monomialAt Φ A v) =
      monomialAt Φ A (componentAt Φ A (X.generatorAction x (monomialAt Φ A v))) := by
  conv_lhs => rw [← sum_monomialAt_componentAt Φ (X.generatorAction x (monomialAt Φ A v))]
  exact Finset.sum_eq_single A (fun B _ hB => by rw [hM.graded x A B (Ne.symm hB), map_zero])
    (by simp)

/-- The torus and the parity on the coefficients of `θ^∅`. -/
def bottomAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V where
  toFun x := componentAt Φ ∅ ∘ₗ X.generatorAction x ∘ₗ monomialAt Φ ∅
  map_one' := LinearMap.ext fun v => by simp [componentAt_monomialAt_self]
  map_mul' x y := LinearMap.ext fun v => by
    simp only [map_mul, LinearMap.comp_apply, Module.End.mul_apply]
    exact componentAt_generatorAction hM x ∅ _

theorem bottomAction_componentAt (x : ScaledTorus n ℓ × ℤˣ) (w : X.carrier) :
    bottomAction hM x (componentAt Φ ∅ w) = componentAt Φ ∅ (X.generatorAction x w) :=
  (componentAt_generatorAction hM x ∅ w).symm

theorem monomialAt_bottomAction (x : ScaledTorus n ℓ × ℤˣ) (v : V) :
    monomialAt Φ ∅ (bottomAction hM x v) = X.generatorAction x (monomialAt Φ ∅ v) :=
  (generatorAction_monomialAt hM x ∅ v).symm

theorem iSup_weightVectors_bottomAction : ⨆ χ, weightVectors (bottomAction hM) χ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← componentAt_monomialAt_self Φ ∅ v]
  have hw : monomialAt Φ ∅ v ∈ ⨆ χ, weightVectors X.generatorAction χ :=
    X.iSup_weightVectors_generatorAction ▸ Submodule.mem_top
  generalize monomialAt Φ ∅ v = w at hw
  induction hw using Submodule.iSup_induction' with
  | mem χ w hw =>
    exact Submodule.mem_iSup_of_mem χ fun s => by
      rw [bottomAction_componentAt, hw s, map_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

theorem tensorAction_coeffAt (x : ScaledTorus n ℓ × ℤˣ)
    (y : S.InvariantForms ⊗[ℂ] X.carrier) :
    tensorAction S.invariantAction (bottomAction hM) x (coeffAt _ Φ ∅ y) =
      coeffAt _ Φ ∅ (X.freeAction x y) := by
  induction y with
  | zero => simp
  | tmul ω w => simp [tensorAction_tmul, bottomAction_componentAt]
  | add a b ha hb => simp [ha, hb]

theorem placeAt_tensorAction (x : ScaledTorus n ℓ × ℤˣ) (y : S.InvariantForms ⊗[ℂ] V) :
    placeAt _ Φ ∅ (tensorAction S.invariantAction (bottomAction hM) x y) =
      X.freeAction x (placeAt _ Φ ∅ y) := by
  induction y with
  | zero => simp
  | tmul ω w => simp [tensorAction_tmul, monomialAt_bottomAction]
  | add a b ha hb => simp [ha, hb]

/-- The induced operator has the weight of `t`. -/
theorem intertwinesUpTo_locusTotal (hF : F ∈ S.leftInvariants) :
    IntertwinesUpTo (S.locusAction Z (bottomAction hM)) (S.locusAction Z (bottomAction hM))
      (degreeCharacter n ℓ 1) (locusTotal hX Φ hF Z) := fun s y => by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rw [locusTotal_toLocus, BorelSpace.locusAction_toLocus, BorelSpace.locusAction_toLocus,
    locusTotal_toLocus, block_apply, tensorAction_coeffAt, intertwinesUpTo_freeTotal hX,
    ← placeAt_tensorAction hM, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  rfl

end Action

section Augmentation

variable {Z : SubMulAction (EquivGroup G n ℓ) S.Point}

variable (Φ) in
/-- The coefficient of `θ^∅` on `Z`. -/
def augmentation (Z : SubMulAction (EquivGroup G n ℓ) S.Point) :
    X.carrier →ₗ[ℂ] S.LocusForms Z V :=
  (S.toLocus Z V).restrictScalars ℂ ∘ₗ TensorProduct.mk ℂ S.InvariantForms V 1 ∘ₗ componentAt Φ ∅

omit [Fintype ι] [LinearOrder ι] in
theorem extend_augmentation (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    extend (AlgHom.id ℂ S.InvariantForms) (augmentation Φ Z) x =
      S.toLocus Z V (coeffAt _ Φ ∅ x) := by
  induction x with
  | zero => simp
  | tmul ω v =>
    rw [extend_tmul, LinearMap.baseChange_tmul]
    simp only [AlgHom.id_apply, augmentation, LinearMap.comp_apply, TensorProduct.mk_apply,
      LinearMap.restrictScalars_apply]
    rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
  | add x y hx hy => simp [hx, hy]

include hM in
theorem intertwinesUpTo_augmentation :
    IntertwinesUpTo X.generatorAction (S.locusAction Z (bottomAction hM)) 1
      (augmentation Φ Z) := fun x w => by
  simp only [MonoidHom.one_apply, Units.val_one, one_smul, augmentation, LinearMap.comp_apply,
    TensorProduct.mk_apply, LinearMap.restrictScalars_apply]
  rw [BorelSpace.locusAction_toLocus, tensorAction_tmul, BorelSpace.invariantAction_one,
    bottomAction_componentAt]

include hM in
/-- The augmentation is an equivariant chain map. -/
theorem isEquivariantChainMap_augmentation (hF : F ∈ S.leftInvariants)
    (hv : ∀ a, ∀ z ∈ Z, (row a : S.Point → ℂ) z = 0) :
    IsEquivariantChainMap X.generatorAction (S.locusAction Z (bottomAction hM))
      (freeTotal hX) (locusTotal hX Φ hF Z) (augmentation Φ Z) := by
  refine ⟨intertwinesUpTo_augmentation hM, LinearMap.ext fun w => ?_⟩
  rw [homDifferential_apply, extend_augmentation, toLocus_coeffAt_freeTotal hM hF hv,
    LinearMap.baseChange_tmul, neg_smul, one_smul, LinearMap.zero_apply]
  exact add_neg_cancel _

/-- The cone of the augmentation. -/
abbrev Cone (X : MixedFactorization S F) (Z : SubMulAction (EquivGroup G n ℓ) S.Point)
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Type _ :=
  S.LocusForms Z V ×
    Twisted (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
      (S.InvariantForms ⊗[ℂ] X.carrier)

variable (Φ Z) in
/-- The grading of the cone by `|A|`, the forms on `Z` in degree `-1`. -/
def coneGrading : FiniteGrading (Cone X Z V) where
  lo := -1
  hi := Fintype.card ι + 1
  π i :=
    { toFun := fun y => (if i = -1 then y.1 else 0, toTwisted _ _
        ((degreePart Φ i).baseChange S.InvariantForms ((toTwisted _ _).symm y.2)))
      map_zero' := by simp
      map_add' := fun y y' => by refine Prod.ext ?_ ?_ <;> simp [ite_add_ite] }
  π_self i y := by
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeffAt Φ fun A => ?_))
    · show (if i = -1 then (if i = -1 then y.1 else 0) else 0) = _
      split_ifs <;> rfl
    · simp only [coeffAt_degreePart, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        LinearEquiv.symm_apply_apply]
      split_ifs <;> rfl
  π_of_ne {i j} hij y := by
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeffAt Φ fun A => ?_))
    · show (if i = -1 then (if j = -1 then y.1 else 0) else 0) = (0 : S.LocusForms Z V)
      split_ifs with h h' <;> first | omega | rfl
    · simp [coeffAt_degreePart]
      intro h h'
      omega
  π_eq_zero {i} hi y := by
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeffAt Φ fun A => ?_))
    · exact if_neg (by omega)
    · have : (A.card : ℤ) ≠ i := by
        have := Finset.card_le_univ A
        omega
      simp [coeffAt_degreePart, this]
  sum_π y := by
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeffAt Φ fun A => ?_))
    · rw [Prod.fst_sum]
      show ∑ i ∈ _, (if i = -1 then y.1 else 0) = y.1
      rw [Finset.sum_ite_eq', if_pos (by simp; omega)]
    · have := Finset.card_le_univ A
      simp only [Prod.snd_sum, map_sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        LinearEquiv.symm_apply_apply, coeffAt_degreePart]
      rw [Finset.sum_ite_eq, if_pos (by simp; omega)]

theorem coneGrading_apply (i : ℤ) (y : S.LocusForms Z V) (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    (coneGrading Φ Z).π i (y, toTwisted _ _ x) =
      (if i = -1 then y else 0, toTwisted _ _ ((degreePart Φ i).baseChange S.InvariantForms x)) :=
  rfl

/-- The projections are linear over the forms. -/
theorem coneGrading_smul (i : ℤ) (ω : S.InvariantForms) (y : Cone X Z V) :
    (coneGrading Φ Z).π i (ω • y) = ω • (coneGrading Φ Z).π i y := by
  obtain ⟨y, x⟩ := y
  obtain ⟨x, rfl⟩ := (toTwisted _ _).surjective x
  rw [Prod.smul_mk, smul_toTwisted, coneGrading_apply, coneGrading_apply, Prod.smul_mk,
    smul_toTwisted, map_smul, smul_ite, smul_zero]

/-- The projections are linear over `ℂ`. -/
theorem coneGrading_smul_const (i : ℤ) (c : ℂ) (y : Cone X Z V) :
    (coneGrading Φ Z).π i (c • y) = c • (coneGrading Φ Z).π i y := by
  rw [← algebraMap_smul S.InvariantForms c y, coneGrading_smul, algebraMap_smul]

include hM in
/-- The projections commute with the torus and the parity. -/
theorem coneAction_coneGrading (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V) (i : ℤ)
    (x : ScaledTorus n ℓ × ℤˣ) (y : Cone X Z V) :
    coneAction ScalarForms.parity (degreeCharacter n ℓ 1) (S.locusAction Z ρ) X.freeAction x
        ((coneGrading Φ Z).π i y) =
      (coneGrading Φ Z).π i (coneAction ScalarForms.parity (degreeCharacter n ℓ 1)
        (S.locusAction Z ρ) X.freeAction x y) := by
  obtain ⟨y, v⟩ := y
  obtain ⟨v, rfl⟩ := (toTwisted _ _).surjective v
  have hdeg : ∀ w, degreePart Φ i (X.generatorAction x w) =
      X.generatorAction x (degreePart Φ i w) := fun w => Φ.injective (funext fun A => by
    show componentAt Φ A _ = componentAt Φ A _
    rw [componentAt_degreePart, componentAt_generatorAction hM x A (degreePart Φ i w),
      componentAt_degreePart]
    split_ifs
    · exact componentAt_generatorAction hM x A w
    · simp)
  have hbc : ∀ v, (degreePart Φ i).baseChange S.InvariantForms (X.freeAction x v) =
      X.freeAction x ((degreePart Φ i).baseChange S.InvariantForms v) := fun v => by
    induction v with
    | zero => simp
    | tmul ω w => simp [tensorAction_tmul, hdeg]
    | add a b ha hb => simp [ha, hb]
  rw [coneGrading_apply, coneAction_apply, coneAction_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  refine Prod.ext ?_ ((toTwisted _ _).symm.injective ?_)
  · show S.locusAction Z ρ x (if i = -1 then y else 0) =
      (if i = -1 then S.locusAction Z ρ x y else 0)
    split_ifs <;> simp
  · simp [coneGrading, hbc, LinearMap.map_smul_of_tower]

include hM in
/-- In degree one less only the contraction is left. -/
theorem tensorToForms_leading (hF : F ∈ S.leftInvariants)
    {x : S.InvariantForms ⊗[ℂ] X.carrier} {i : ℤ}
    (hx : ∀ A : Finset ι, (A.card : ℤ) ≠ i → coeffAt _ Φ A x = 0) {A' : Finset ι}
    (hA' : (A'.card : ℤ) + 1 = i) (T : Finset (Root n ℓ)) (z : S.Point) :
    tensorToForms (Root n ℓ) S.leftInvariants V (coeffAt _ Φ A' (freeTotal hX x)) T z =
      (-1 : ℂ) ^ T.card • KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z) Finset.univ
        (fun A => tensorToForms (Root n ℓ) S.leftInvariants V (coeffAt _ Φ A x) T z) A' := by
  rw [coeffAt_freeTotal, map_sum, Finset.sum_apply, Finset.sum_apply, ← sum_mul_koszulCoeff,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : (A.card : ℤ) = i
  · rw [tensorToForms_block hM hF (by omega), mul_smul]
  · simp [hx A hA]

include hM in
/-- The operator of the cone lowers the degree by at most one. -/
theorem coneOperator_low (hF : F ∈ S.leftInvariants) (i j : ℤ) (hij : j < i + (-1))
    (y : Cone X Z V) :
    (coneGrading Φ Z).π j (coneOperator ScalarForms.parity (locusTotal hX Φ hF Z) (freeTotal hX)
      (augmentation Φ Z) ((coneGrading Φ Z).π i y)) = 0 := by
  obtain ⟨y, x⟩ := y
  obtain ⟨x, rfl⟩ := (toTwisted _ _).surjective x
  rw [coneGrading_apply, coneOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg,
    coneGrading_apply]
  refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeffAt Φ fun A' => ?_))
  · simp only [Prod.fst_zero]
    split_ifs with hj hi
    · omega
    · rw [map_zero, zero_add, extend_augmentation, coeffAt_degreePart,
        if_neg (by simp only [Finset.card_empty, Nat.cast_zero]; omega), map_zero]
    · rfl
  · simp only [LinearEquiv.symm_apply_apply, coeffAt_degreePart, Prod.snd_zero, map_zero, map_neg]
    split_ifs with hA'
    · rw [coeffAt_freeTotal, Finset.sum_eq_zero, neg_zero]
      intro A _
      rw [coeffAt_degreePart]
      split_ifs with hA
      · rw [block_eq_zero hM hF (by omega)]
      · simp
    · simp

variable {l : List ι} {r : S.ring →ₐ[ℂ] S.leftInvariants}
  (hP : IsInvariantPresentation S Z row l r)

include hP in
/-- A family of invariant functions that is a cycle of the contraction in positive degree, or in
degree zero vanishes on `Z`, is the contraction of an invariant family of one degree more. -/
theorem exists_invariant_contraction {j : ℕ} (c : Finset ι → S.leftInvariants)
    (hc : ∀ A, A.card ≠ j → c A = 0)
    (hcyc : j = 0 → ∀ z ∈ Z, (c ∅ : S.Point → ℂ) z = 0)
    (hd : j ≠ 0 → ∀ z A', A'.card + 1 = j → KoszulForms.contraction
      (fun a => (row a : S.Point → ℂ) z) Finset.univ (fun A => (c A : S.Point → ℂ) z) A' = 0) :
    ∃ y : Finset ι → S.leftInvariants, (∀ A, A.card ≠ j + 1 → y A = 0) ∧
      ∀ z A', A'.card = j → KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z) Finset.univ
        (fun A => (y A : S.Point → ℂ) z) A' = (c A' : S.Point → ℂ) z := by
  classical
  have hlu : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a =>
    List.mem_toFinset.2 (hP.mem a)
  set rowR : ι → S.ring := fun a => ⟨row a, (row a).2.1⟩ with hrowR
  let cR : Finset ι → S.ring := fun A => ⟨c A, (c A).2.1⟩
  have heval : ∀ (m : Finset ι → S.ring) z A',
      ((KoszulForms.contraction rowR Finset.univ m A' : S.ring) : S.Point → ℂ) z = KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z) Finset.univ
        (fun A => (m A : S.Point → ℂ) z) A' := fun m z A' => by
    simp [KoszulForms.contraction_apply, Finset.sum_apply, rowR]
  obtain ⟨y, hy, hyc⟩ : ∃ y : Finset ι → S.ring, KoszulForms.IsSupported l.toFinset (j + 1) y ∧
      ∀ A', A'.card = j → KoszulForms.contraction rowR l.toFinset y A' = cR A' := by
    have hsupp : KoszulForms.IsSupported l.toFinset j cR := fun A hA => by
      refine Subtype.ext ?_
      show (c A : S.Point → ℂ) = 0
      rw [hc A fun h => hA ⟨hlu ▸ Finset.subset_univ A, h⟩]
      rfl
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain ⟨y, hy, hy'⟩ := KoszulForms.exists_eq_contraction_empty rowR l
        (hP.mem_span (cR ∅) (hcyc rfl) (c ∅).2)
      exact ⟨y, hy, fun A' hA' => by rw [Finset.card_eq_zero.1 hA', hy']⟩
    · obtain ⟨y, hy, hy'⟩ := KoszulForms.exists_contraction_eq rowR hP.nodup hP.regular hj.ne' hsupp
        (funext fun A' => Subtype.ext (funext fun z => by
          rw [hlu, heval]
          by_cases hA' : A'.card + 1 = j
          · exact hd hj.ne' z A' hA'
          · refine Finset.sum_eq_zero fun a ha => ?_
            show KoszulForms.insertSign a A' • (row a : S.Point → ℂ) z •
              (c (insert a A') : S.Point → ℂ) z = 0
            rw [hc _ (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 ha).2]; exact hA')]
            simp))
      exact ⟨y, hy, fun A' _ => by rw [hy']⟩
  refine ⟨fun A => r (y A), fun A hA => ?_, fun z A' hA' => ?_⟩
  · show r (y A) = 0
    rw [hy A fun h => hA h.2, map_zero]
  · have h := congrArg r (hyc A' hA')
    rw [hlu] at h
    rw [show r (cR A') = c A' from hP.retract (c A') (c A').2.1,
      show r (KoszulForms.contraction rowR Finset.univ y A') =
        KoszulForms.contraction row Finset.univ (fun A => r (y A)) A' by
          simp [KoszulForms.contraction_apply, map_sum, rowR, hP.retract]] at h
    rw [← h]
    simp [KoszulForms.contraction_apply, Finset.sum_apply]

omit [Fintype ι] in
/-- The contraction commutes with linear maps of the coefficients. -/
theorem map_contraction {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M']
    [Module ℂ M'] (f : M →ₗ[ℂ] M') (w : ι → ℂ) (s : Finset ι) (m : Finset ι → M)
    (A' : Finset ι) :
    f (KoszulForms.contraction w s m A') = KoszulForms.contraction w s (fun A => f (m A)) A' := by
  simp [KoszulForms.contraction_apply, map_sum]

include hM hP in
/-- The lowest component of the cone of the augmentation is exact. -/
theorem coneOperator_exact (hF : F ∈ S.leftInvariants) (i : ℤ) (y : Cone X Z V)
    (hy : (coneGrading Φ Z).π i y = y)
    (hcyc : (coneGrading Φ Z).π (i + (-1)) (coneOperator ScalarForms.parity
      (locusTotal hX Φ hF Z) (freeTotal hX) (augmentation Φ Z) y) = 0) :
    ∃ w, (coneGrading Φ Z).π i (coneOperator ScalarForms.parity (locusTotal hX Φ hF Z)
      (freeTotal hX) (augmentation Φ Z) ((coneGrading Φ Z).π (i - (-1)) w)) = y := by
  obtain ⟨y, x⟩ := y
  obtain ⟨x, rfl⟩ := (toTwisted _ _).surjective x
  rw [coneGrading_apply, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hy
  rw [coneOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg, coneGrading_apply,
    Prod.mk_eq_zero, LinearEquiv.map_eq_zero_iff] at hcyc
  have hx : ∀ A : Finset ι, (A.card : ℤ) ≠ i → coeffAt _ Φ A x = 0 := fun A hA => by
    rw [← hy.2, coeffAt_degreePart, if_neg hA]
  by_cases hi : i = -1
  · subst hi
    obtain ⟨ω, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
    refine ⟨(0, toTwisted _ _ (placeAt _ Φ ∅ ω)), ?_⟩
    rw [coneGrading_apply, coneOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg,
      coneGrading_apply]
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeffAt Φ fun A => ?_))
    · simp [extend_augmentation, coeffAt_degreePart, coeffAt_placeAt_self]
    · simp only [LinearEquiv.symm_apply_apply, coeffAt_degreePart]
      rw [if_neg (by omega), hx A (by omega)]
  obtain ⟨j, rfl⟩ | hneg : (∃ j : ℕ, (j : ℤ) = i) ∨ i < -1 := by
    rcases lt_or_ge i (-1) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨i.toNat, Int.toNat_of_nonneg (by omega)⟩
  swap
  · have hx0 : x = 0 := ext_coeffAt Φ fun A => by rw [hx A (by omega), map_zero]
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, map_zero, hx0, map_zero]
    exact Prod.ext (by rw [← hy.1, if_neg hi]; rfl) rfl
  have hy0 : y = 0 := by rw [← hy.1, if_neg hi]
  subst hy0
  classical
  let b := Module.Free.chooseBasis ℂ V
  let co : Finset ι → Module.Free.ChooseBasisIndex ℂ V → S.InvariantForms := fun A k =>
    TensorProduct.equivFinsuppOfBasisRight b (coeffAt _ Φ A x) k
  have hco : ∀ A k T z, (co A k).coeff T z =
      b.coord k (tensorToForms (Root n ℓ) S.leftInvariants V (coeffAt _ Φ A x) T z) :=
    fun A k T z => coord_tensorToForms b _ k T z
  choose c hc using fun (k : Module.Free.ChooseBasisIndex ℂ V) (T : Finset (Root n ℓ)) =>
    show ∃ c : Finset ι → S.leftInvariants, ∀ A, (c A : S.Point → ℂ) = (co A k).coeff T from
    ⟨fun A => ⟨(co A k).coeff T, regularMaps_complex.1 ((co A k).coeff_mem T)⟩, fun A => rfl⟩
  have hsol : ∀ k T, ∃ v : Finset ι → S.leftInvariants, (∀ A, A.card ≠ j + 1 → v A = 0) ∧
      ∀ z A', A'.card = j → KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z) Finset.univ
        (fun A => (v A : S.Point → ℂ) z) A' = (c k T A' : S.Point → ℂ) z := fun k T => by
    refine exists_invariant_contraction hP (c k T) (fun A hA => Subtype.ext (funext fun z => ?_))
      (fun h0 z hz => ?_) fun _ z A' hA' => ?_
    · simp [hc, hco, hx A (by omega)]
    · subst h0
      have h := hcyc.1
      rw [if_pos (by simp), map_zero, zero_add, extend_augmentation,
        BorelSpace.toLocus_eq_zero_iff] at h
      rw [hc, hco, h T z hz, map_zero]
    · have h := congrArg (fun w => tensorToForms (Root n ℓ) S.leftInvariants V
        (coeffAt _ Φ A' w) T z) hcyc.2
      simp only [map_neg, map_zero, Pi.zero_apply, Pi.neg_apply, coeffAt_degreePart,
        if_pos (show (A'.card : ℤ) = (j : ℤ) + -1 by omega), neg_eq_zero,
        tensorToForms_leading hM hF hx (show (A'.card : ℤ) + 1 = j by omega),
        smul_eq_zero, pow_eq_zero_iff', neg_ne_zero.2 (one_ne_zero (α := ℂ)), false_and,
        false_or] at h
      have h' := congrArg (b.coord k) h
      rw [map_contraction, map_zero] at h'
      simpa only [hc, hco] using h'
  choose v hv hv' using hsol
  let K : Finset (Module.Free.ChooseBasisIndex ℂ V) := Finset.univ.biUnion fun A =>
    (TensorProduct.equivFinsuppOfBasisRight b (coeffAt _ Φ A x)).support
  let ω : Module.Free.ChooseBasisIndex ℂ V → Finset ι → S.InvariantForms := fun k A =>
    ScalarForms.mk (fun T => -((-1 : ℂ) ^ T.card • (v k T A : S.Point → ℂ)))
      fun T => Submodule.neg_mem _ (Submodule.smul_mem _ _ (regularMaps_complex.2 (v k T A).2))
  let u : Finset ι → S.InvariantForms ⊗[ℂ] V := fun A => ∑ k ∈ K, ω k A ⊗ₜ b k
  refine ⟨(0, toTwisted _ _ (∑ A, placeAt _ Φ A (u A))), ?_⟩
  rw [coneGrading_apply, coneOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg,
    coneGrading_apply]
  refine Prod.ext (by simp [hi]) ((toTwisted _ _).symm.injective (ext_coeffAt Φ fun A' => ?_))
  simp only [LinearEquiv.symm_apply_apply, coeffAt_degreePart, map_neg]
  by_cases hA' : (A'.card : ℤ) = j
  · rw [if_pos hA']
    refine tensorToForms_injective (funext fun T => funext fun z => b.ext_elem fun k => ?_)
    have hu : ∀ A, coeffAt _ Φ A ((degreePart Φ ((j : ℤ) - (-1))).baseChange S.InvariantForms
        (∑ B, placeAt _ Φ B (u B))) = if (A.card : ℤ) = j - -1 then u A else 0 := fun A => by
      rw [coeffAt_degreePart, map_sum, Finset.sum_eq_single A
        (fun B _ hB => coeffAt_placeAt_of_ne Φ hB.symm _) (by simp), coeffAt_placeAt_self]
    have hk : ∀ A, b.coord k (tensorToForms (Root n ℓ) S.leftInvariants V
        (coeffAt _ Φ A ((degreePart Φ ((j : ℤ) - (-1))).baseChange S.InvariantForms
          (∑ B, placeAt _ Φ B (u B)))) T z) =
        if k ∈ K then (ω k A).coeff T z else 0 := fun A => by
      rw [hu]
      split_ifs with hA hk
      · simp [u, Finsupp.single_apply, hk]
      · simp [u, Finsupp.single_apply, hk]
      · show b.coord k _ = -((-1 : ℂ) ^ T.card • (v k T A : S.Point → ℂ) z)
        rw [hv k T A (by omega)]
        simp
      · simp
    show b.coord k _ = b.coord k _
    simp only [map_neg, Pi.neg_apply]
    rw [tensorToForms_leading hM hF (i := (j : ℤ) - (-1)) (fun A hA => by
      rw [hu, if_neg hA]) (by omega), map_smul, map_contraction]
    simp only [hk, ← hco]
    by_cases hkK : k ∈ K
    · have hlin : KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z) Finset.univ
          (fun A => if k ∈ K then (ω k A).coeff T z else 0) A' =
          -((-1 : ℂ) ^ T.card * (c k T A' : S.Point → ℂ) z) := by
        have hfun : (fun A => if k ∈ K then (ω k A).coeff T z else 0) =
            (-(-1 : ℂ) ^ T.card) • fun A => (v k T A : S.Point → ℂ) z := funext fun A => by
          rw [if_pos hkK]
          show -((-1 : ℂ) ^ T.card • (v k T A : S.Point → ℂ) z) = _
          simp
        rw [← hv' k T z A' (by omega), hfun, map_smul]
        simp
      rw [hlin, hc]
      simp [← mul_assoc, ← mul_pow]
    · have h0 : co A' k = 0 := Finsupp.notMem_support_iff.1 fun h =>
        hkK (Finset.mem_biUnion.2 ⟨A', Finset.mem_univ _, h⟩)
      simp [hkK, h0, KoszulForms.contraction_apply]
  · rw [if_neg hA', neg_zero, hx A' hA']

variable {Φ' : Y.carrier ≃ₗ[ℂ] (Finset ι → V)} (hM' : Y.IsKoszulModel hY Φ' row)

include hM hP in
/-- The cone of the augmentation is acyclic from every factorisation with trivial `G`. -/
theorem isAcyclicFrom_augmentation {Q : MixedFactorization S F} (hQ : Q.LeftTrivial)
    (hF : F ∈ S.leftInvariants) :
    IsAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Q.generatorAction
      (coneAction ScalarForms.parity (degreeCharacter n ℓ 1)
        (S.locusAction Z (bottomAction hM)) X.freeAction)
      (freeTotal hQ)
      (coneOperator ScalarForms.parity (locusTotal hX Φ hF Z) (freeTotal hX)
        (augmentation Φ Z)) := by
  have hu := isEquivariantChainMap_augmentation hM hF hP.vanishes
  have hsum := iSup_weightVectors_tensorAction (BorelSpace.iSup_weightVectors_invariantAction (S := S))
    X.iSup_weightVectors_generatorAction
  exact isAcyclicFrom_of_leading
    (coneAction_smul (BorelSpace.locusAction_smul _)
      (tensorAction_smul BorelSpace.invariantAction_mul) BorelSpace.parity_invariantAction)
    BorelSpace.iSup_weightVectors_invariantAction BorelSpace.invariantAction_one
    Q.iSup_weightVectors_generatorAction
    (iSup_weightVectors_coneAction
      (BorelSpace.iSup_weightVectors_locusAction (iSup_weightVectors_bottomAction hM)) hsum)
    (intertwinesUpTo_coneOperator (intertwinesUpTo_locusTotal hM hF) (intertwinesUpTo_freeTotal hX)
      (intertwinesUpTo_extend (BorelSpace.locusAction_smul _) (fun _ _ => rfl) hu.1))
    (intertwinesUpTo_freeTotal hQ) ScalarForms.parity_parity BorelSpace.parity_invariantCe
    (parity_invariantPotential hF) BorelSpace.parity_invariantAction
    (isSemilinearFactor_coneOperator (isSemilinearFactor_locusTotal hM hF hP.vanishes)
      (isSemilinearFactor_freeTotal hX hF)
      ScalarForms.parity_parity BorelSpace.parity_invariantCe (parity_invariantPotential hF) hu.2)
    (isSemilinearFactor_freeTotal hQ hF) (coneGrading Φ Z) coneGrading_smul_const
    (coneAction_coneGrading hM _) (fun ω i j hij y => by
      rw [coneGrading_smul, (coneGrading Φ Z).π_of_ne hij.ne, smul_zero])
    (by norm_num) (coneOperator_low hM hF) (coneOperator_exact hM hP hF)

include hM hM' hP in
/-- Two Koszul models of the same equations with the same action on the coefficients of `θ^∅`
and the same induced operator are isomorphic up to homotopy. -/
theorem nonempty_iso (hF : F ∈ S.leftInvariants)
    (hb : bottomAction hM = bottomAction hM')
    (hD : ∀ v, block hX Φ ∅ ∅ ((1 : S.InvariantForms) ⊗ₜ v) -
      block hY Φ' ∅ ∅ ((1 : S.InvariantForms) ⊗ₜ v) ∈ S.vanishingForms Z V) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj X :
        LargeHomotopyCategory S F (split := false)) ≅
          (CategoryTheory.Quotient.functor homotopic).obj Y) := by
  have hT : locusTotal hX Φ hF Z = locusTotal hY Φ' hF Z := LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
    rw [locusTotal_toLocus, locusTotal_toLocus]
    refine (Submodule.Quotient.eq _).2 ?_
    induction x with
    | zero => simp
    | tmul ω v =>
      rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
        rw [smul_tmul', smul_eq_mul, mul_one], block_smul hF, block_smul hF, if_pos rfl,
        add_sub_add_left_eq_sub, ← smul_sub]
      exact Submodule.smul_mem _ _ (hD v)
    | add x y hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
  have hv := isEquivariantChainMap_augmentation hM' hF hP.vanishes (Z := Z)
  have hYY := isAcyclicFrom_augmentation hM' hP hY hF
  have hXY := isAcyclicFrom_augmentation hM' hP hX hF
  rw [← hb, ← hT] at hv hYY hXY
  exact nonempty_iso_of_cones (N := S.LocusForms Z V) hX hY hF
    (isSemilinearFactor_locusTotal hM hF hP.vanishes)
    (BorelSpace.locusAction_smul _) (isEquivariantChainMap_augmentation hM hF hP.vanishes) hv
    (isAcyclicFrom_augmentation hM hP hX hF) (isAcyclicFrom_augmentation hM hP hY hF) hXY hYY

end Augmentation

end KoszulAugmentation

end MatrixFactorization

