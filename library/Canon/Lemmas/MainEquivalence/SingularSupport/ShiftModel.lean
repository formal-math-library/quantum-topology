import Canon.Lemmas.DerivedGeometry.SingularityDeformation.ShiftMap
import Canon.Lemmas.LanglandsSpectral.LS.ShiftEvaluation
import Canon.Lemmas.MainEquivalence.SingularSupport.HomologyDerivations

/-!
# The connecting class of the model of `K ⊕ V[1]`

A map from a semifree algebra to the model of `K ⊕ V[1]` that comes from a class in degree two of
the singularities takes the derivation of this class to the coefficient of `V[1]`.  So over the
model there is one endomorphism of degree `-2` of a module with homology in degree zero alone that
gives, on maps from base changes, the actions of all these classes; it is not zero if the module is
not.

## Main definitions and results

* `SatakeTheory.MainEquivalence.shiftModel`: the model.
* `SatakeTheory.MainEquivalence.coefficientDerivation`: the coefficient of `V[1]` along a functional.
* `SatakeTheory.MainEquivalence.exists_connectingClass_shiftModel`: the endomorphism.
-/

universe u

open CategoryTheory CommDGAlgCat DerivedGeometry DerivedGeometry.DG DerivedGeometry.DGModule
  DerivedGeometry.FreeGenerators LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V]

variable (K V) in
/-- The model of `K ⊕ V[1]`. -/
abbrev shiftModel : CommDGAlgCat.{u} k := (resolvedAlgebra (squareZeroShift k K V 1)).1

variable (K V) in
/-- The projection of the model to `K ⊕ V[1]`, on elements. -/
def shiftComponents : (shiftModel K V).obj.carrier →ₐ[k] TrivSqZeroExt K V :=
  (resolutionProj (squareZeroShift k K V 1)).hom.toAlgHom

/-- The model is connective. -/
theorem shiftModel_deg_eq_bot (m : ℤ) (hm : m < 0) : (shiftModel (k := k) K V).obj.deg m = ⊥ :=
  (resolvedAlgebra (squareZeroShift k K V 1)).2.deg_eq_bot m hm

/-- The components of elements of the model of degree `m`. -/
theorem shiftComponents_mem {m : ℤ} {b : (shiftModel (k := k) K V).obj.carrier}
    (hb : b ∈ (shiftModel (k := k) K V).obj.deg m) :
    (m ≠ 0 → (shiftComponents K V b).fst = 0) ∧ (m ≠ 1 → (shiftComponents K V b).snd = 0) :=
  (resolutionProj (squareZeroShift k K V 1)).hom.map_mem hb

/-- The projection to `K` is the first component. -/
theorem shiftEvaluation_toZeroHomology (b : (shiftModel K V).obj.carrier) :
    shiftEvaluation K V (toZeroHomology shiftModel_deg_eq_bot b) = (shiftComponents K V b).fst := by
  induction b using DirectSum.Decomposition.inductionOn (shiftModel K V).obj.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, TrivSqZeroExt.fst_add]
  | @homogeneous m a =>
    rcases eq_or_ne m 0 with rfl | hm
    · have ha : (shiftModel K V).obj.d a.1 = 0 :=
        (Submodule.mem_bot k).1 (shiftModel_deg_eq_bot (K := K) (V := V) (0 - 1) (by norm_num) ▸
          (shiftModel K V).obj.d_mem a.2)
      refine (congrArg (shiftEvaluation K V)
        (toZeroHomology_coe shiftModel_deg_eq_bot ⟨a.1, a.2, ha⟩)).trans ?_
      exact (congrArg (zeroHomologyOfAlgebraEquiv k K) (zeroHomologyMap_toZeroHomology
        (resolutionProj _ ≫ splitAugment k K V 1) ⟨a.1, a.2, ha⟩)).trans rfl
    · rw [toZeroHomology_of_ne _ hm a.2, map_zero]
      exact ((shiftComponents_mem a.2).1 hm).symm

variable (k) in
/-- The projection of the model to `K` on homology in degree zero, as an isomorphism. -/
def shiftEvaluationEquiv : zeroHomology (shiftModel (k := k) K V) ≃ₐ[k] K :=
  AlgEquiv.ofBijective (shiftEvaluation K V) bijective_shiftEvaluation

/-- The class in homology of degree zero of the coefficient along `ℓ`. -/
def coefficientDerivation (ℓ : V →ₗ[K] K) :
    (shiftModel (k := k) K V).obj.carrier →+ zeroHomology (shiftModel (k := k) K V) :=
  AddMonoidHom.mk' (fun b => (shiftEvaluationEquiv k).symm (ℓ (shiftComponents K V b).snd))
    fun a b => by simp only [map_add, TrivSqZeroExt.snd_add]

/-- The coefficient along `ℓ`, in `K`. -/
theorem shiftEvaluationEquiv_coefficientDerivation (ℓ : V →ₗ[K] K)
    (b : (shiftModel (k := k) K V).obj.carrier) :
    shiftEvaluationEquiv k (coefficientDerivation ℓ b) = ℓ (shiftComponents K V b).snd :=
  (shiftEvaluationEquiv k).apply_symm_apply _

/-- The coefficient along `ℓ` is a derivation with values in homology. -/
theorem isHomologyDerivation_coefficientDerivation (ℓ : V →ₗ[K] K) :
    IsHomologyDerivation (shiftModel_deg_eq_bot (k := k)) (coefficientDerivation ℓ) where
  map_mul a b := by
    have hc (c : (shiftModel (k := k) K V).obj.carrier) :
        shiftEvaluationEquiv k (toZeroHomology shiftModel_deg_eq_bot c) =
          (shiftComponents K V c).fst := shiftEvaluation_toZeroHomology c
    refine (shiftEvaluationEquiv k).injective ?_
    rw [map_add, map_mul (shiftEvaluationEquiv k), map_mul (shiftEvaluationEquiv k), hc, hc,
      shiftEvaluationEquiv_coefficientDerivation, shiftEvaluationEquiv_coefficientDerivation,
      shiftEvaluationEquiv_coefficientDerivation, map_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm (shiftComponents K V b).fst]
  map_d a := by
    refine (shiftEvaluationEquiv k).injective ?_
    have h : shiftComponents K V ((shiftModel K V).obj.d a) = 0 :=
      (resolutionProj (squareZeroShift k K V 1)).hom.map_d a
    rw [shiftEvaluationEquiv_coefficientDerivation, h, TrivSqZeroExt.snd_zero, map_zero, map_zero]
  map_of_ne {m} hm {a} ha := by
    refine (shiftEvaluationEquiv k).injective ?_
    rw [shiftEvaluationEquiv_coefficientDerivation, (shiftComponents_mem ha).2 hm, map_zero,
      map_zero]

variable {R : CommDGAlgCat.{u} k} (G : FreeGenerators R) (θ : R.zeroHomology →ₐ[k] K)
  {g : homCycles (differentials R) (DGModule.self R.obj) (-1)} {v : V} {φ : R ⟶ shiftModel K V}

/-- The values of the derivation of a class, by the map to the model that the class gives. -/
theorem toZeroHomology_derivationOfCycle {ℓ : V →ₗ[K] K} (hv : ℓ v = 1)
    (hφ : φ ≫ resolutionProj _ = G.shiftMap θ (fun _ : Fin 1 => g) fun _ => v)
    (a : R.obj.carrier) :
    toZeroHomology shiftModel_deg_eq_bot (φ.hom.toAlgHom ((derivationOfCycle g).1 a)) =
      coefficientDerivation ℓ (φ.hom.toAlgHom a) := by
  have h (b : R.obj.carrier) : shiftComponents K V (φ.hom.toAlgHom b) =
      .inl (G.pointEval θ b) + .inr (G.pointValue θ g b • v) := by
    refine (congrArg (fun f : R ⟶ squareZeroShift k K V 1 => f.hom.toAlgHom b) hφ).trans
      ((G.shiftMap_apply ..).trans ?_)
    rw [Finset.univ_unique, Finset.sum_singleton]
  refine (shiftEvaluationEquiv k).injective ((shiftEvaluation_toZeroHomology _).trans ?_)
  rw [shiftEvaluationEquiv_coefficientDerivation, h, h]
  simp [hv, pointValue_apply]

/-- A cycle of degree one of the model with a given coefficient. -/
theorem exists_shiftComponents_eq (v : V) :
    ∃ e ∈ (shiftModel (k := k) K V).obj.deg 1, (shiftModel K V).obj.d e = 0 ∧
      shiftComponents K V e = .inr v := by
  obtain ⟨a, b, hda, hab⟩ := (isHomologyBijective_of_surjective _
    (surjective_resolutionProj (squareZeroShift k K V 1) eq_zero_of_neg_shift)
    (resolutionProj_exists_primitive _)).1 (.inr v : TrivSqZeroExt K V) rfl
  have hv : (.inr v : TrivSqZeroExt K V) ∈ (squareZeroShift k K V 1).obj.deg 1 :=
    ⟨fun _ => TrivSqZeroExt.fst_inr K v, fun h => absurd rfl h⟩
  have ha : shiftComponents K V a = .inr v := (add_zero _).symm.trans hab
  refine ⟨_, (DirectSum.decompose (shiftModel K V).obj.deg a 1).2, ?_, ?_⟩
  · rw [d_decompose, hda, DirectSum.decompose_zero]
    rfl
  · have key {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) {a y} (hy : y ∈ B.obj.deg 1)
        (h : f.hom.toAlgHom a = y) :
        f.hom.toAlgHom (DirectSum.decompose A.obj.deg a 1 : A.obj.carrier) = y := by
      rw [map_decompose, h, DirectSum.decompose_of_mem_same _ hy]
    exact key (resolutionProj (squareZeroShift k K V 1)) hv ha

/-- **The connecting class** of a module over the model with homology in degree zero alone: it gives
the actions of all classes whose maps to `K ⊕ V[1]` lift to the model. -/
theorem exists_connectingClass_shiftModel {ℓ : V →ₗ[K] K} {v₀ : V} (hv₀ : ℓ v₀ = 1)
    {N : SemifreeModule (shiftModel K V).obj} (hN : ∀ n ≠ 0, N.toDGModule.HomologyVanishes n) :
    ∃ ζ : homHomology N.toDGModule N.toDGModule (-2),
      (∀ {R : CommDGAlgCat.{u} k} (G : FreeGenerators R) (θ : R.zeroHomology →ₐ[k] K)
        {g : homCycles (differentials R) (DGModule.self R.obj) (-1)} {v : V}
        {φ : R ⟶ shiftModel K V} (_ : ℓ v = 1)
        (_ : φ ≫ resolutionProj _ = G.shiftMap θ (fun _ : Fin 1 => g) fun _ => v)
        (M : SemifreeModule R.obj) {n l : ℤ} (h : -2 + n = l) (h' : n + -2 = l)
        (c : homHomology (M.baseChange φ.hom).toDGModule N.toDGModule n),
          homComp h c (SemifreeModule.baseChangeHomHomology φ M M (-2)
            (contractAtiyah M (homClass g))) = homComp h' ζ c) ∧
      (ζ = 0 → N.toDGModule.HomologyVanishes 0) := by
  obtain ⟨ζ, h₁, h₂⟩ := SemifreeModule.exists_connectingClass
    (isHomologyDerivation_coefficientDerivation (k := k) ℓ) hN
  refine ⟨ζ, fun {R} G θ {g v φ} hv hφ M {n l} h h' c => ?_, fun hζ x hx => ?_⟩
  · rw [contractAtiyah_homClass]
    exact h₁ (toZeroHomology_derivationOfCycle G θ hv hφ) M h h' c
  · obtain ⟨e, he, hde, hev⟩ := exists_shiftComponents_eq (k := k) (K := K) v₀
    have he' : coefficientDerivation ℓ e = 1 := by
      refine (shiftEvaluationEquiv k).injective ?_
      rw [shiftEvaluationEquiv_coefficientDerivation, hev, TrivSqZeroExt.snd_inr, hv₀, map_one]
    have h := h₂ hζ e he hde (QuotientAddGroup.mk ⟨x, hx⟩)
    rw [he', one_smul] at h
    exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h)

end SatakeTheory.MainEquivalence

end
