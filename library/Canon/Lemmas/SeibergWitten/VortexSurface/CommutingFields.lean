/-
Products with fields of linear maps and the adjoint monopole equations over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commuting
import Canon.Lemmas.SeibergWitten.VortexSurface.AdjointPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyFields

/-!
# Fields of linear maps that commute with the symbol

Fields of linear maps on the variations of monopoles over a cylinder may commute with the symbol of
the linearised equations. Then they commute with the adjoint equations up to terms of order zero. If
the fields come to rest then these terms have limits, which belong to the limits of the fields.

## Main definition

* `SeibergWitten.VortexSurface.hessianCommutator`: the terms of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_commutesUpTo`: **the bounded terms and their
  limits.**
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten SeibergWitten.VortexLine UniformSpace
open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The terms of order zero that are left when the field of linear maps `K` is moved through the
adjoint of the linearised equations. -/
def hessianCommutator (K : ℝ → Y → SpinorPair →L[ℝ] SpinorPair) (t : ℝ) (y : Y) :
    SpinorPair →L[ℝ] SpinorPair :=
  ∑ k, symbolBilin (-1) (unit k) ∘L pathDeriv e K t y (unit k) +
    (sliceTerm u 0 he y ∘L K t y - K t y ∘L sliceTerm u 0 he y)

variable {he} {u} {K : ℝ → Y → SpinorPair →L[ℝ] SpinorPair} {V : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}

/-- **The adjoint equations and a field of linear maps** that commutes with the symbol. -/
theorem pathHessian_apply
    (hK : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair)
      (fun p : ℝ × Y => K p.1 p.2) (t, y))
    (hV : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) (fun p : ℝ × Y => V p.1 p.2)
      (t, y))
    (h : ∀ c W, K t y (pathSymbol (-1) c W) = pathSymbol (-1) c (K t y W)) :
    pathHessian he u (-1) 0 0 (fun t y => K t y (V t y)) t y =
      K t y (pathHessian he u (-1) 0 0 V t y) + hessianCommutator he u K t y (V t y) := by
  have h1 (k : Fin 4) : pathDeriv e (fun t y => K t y (V t y)) t y (unit k) =
      pathDeriv e K t y (unit k) (V t y) + K t y (pathDeriv e V t y (unit k)) :=
    pathDeriv_bilin (.id ℝ (SpinorPair →L[ℝ] SpinorPair)) hK hV (unit k)
  have h2 (n : Fin 3 → ℝ) (W : SpinorPair) : fieldTerm (-1) n 0 0 W = 0 := by
    rw [fieldTerm, zero_mul, map_zero, zero_apply, zero_add]
    exact (WithLp.ofLp_injective 2) (Prod.ext rfl (by simp))
  have h3 (c : ℍ[ℝ]) (V W : SpinorPair) :
      pathSymbol (-1) c (V + W) = pathSymbol (-1) c V + pathSymbol (-1) c W := by
    simp only [← symbolBilin_apply, map_add]
  simp only [pathHessian, h1, Pi.zero_apply, h2, h3, add_zero, map_add, map_sum, h,
    hessianCommutator, add_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
    symbolBilin_apply, Finset.sum_add_distrib]
  abel

/-- The terms of order zero of fields that come to rest. -/
theorem IsSteady.hessianCommutator [CompactSpace Y] [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hK : IsSteady e K) :
    IsSteady e (hessianCommutator he u K) := by
  have h1 : IsSteady e fun _ => sliceTerm u 0 he :=
    .const he (contMDiff_sliceTerm hu hu0 ⟨contMDiff_const, contMDiff_const⟩)
  have h2 (k : Fin 4) : IsSteady e fun t y =>
      symbolBilin (-1) (unit k) ∘L VortexSurface.pathDeriv e K t y (unit k) :=
    (hK.pathDeriv he k).clm he (.compL ℝ _ _ _ (symbolBilin (-1) (unit k)))
  exact (IsSteady.sum he Finset.univ h2).add he ((h1.bilin he hK (.compL ℝ _ _ _)).sub he
    (hK.bilin he h1 (.compL ℝ _ _ _)))

/-- These terms converge if the fields come to rest. -/
theorem IsSteady.tendsto_hessianCommutator [CompactSpace Y] [T2Space Y] (hK : IsSteady e K) {ς : ℤˣ}
    {K' : Y → SpinorPair →L[ℝ] SpinorPair}
    (h : ∀ y, Tendsto (fun t => K ((ς : ℤ) * t) y) atTop (𝓝 (K' y))) (y : Y) :
    Tendsto (fun t => VortexSurface.hessianCommutator he u K ((ς : ℤ) * t) y) atTop
      (𝓝 (VortexSurface.hessianCommutator he u (fun _ => K') 0 y)) := by
  have h0 : Tendsto (fun t : ℝ => (t, y)) atTop (atTop ×ˢ 𝓝 y) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h1 (k : Fin 4) : Tendsto (fun t => VortexSurface.pathDeriv e K ((ς : ℤ) * t) y (unit k))
      atTop (𝓝 (VortexSurface.pathDeriv e (fun _ => K') 0 y (unit k))) := by
    have h2 := (hK.tendsto_pathDeriv (he := he) (a := fun _ => unit k) (.of_forall h)
      tendsto_const_nhds).comp h0
    simpa only [Function.comp_def] using h2
  simp only [VortexSurface.hessianCommutator, ← ContinuousLinearMap.mul_def]
  exact (tendsto_finsetSum _ fun k _ => (h1 k).const_mul _).add
    (((h y).const_mul _).sub ((h y).mul_const _))

variable (he u) in
/-- The field of linear maps `K` commutes with the symbol and comes to rest, and `Z` are the terms
of order zero that are left. -/
private def IsCommuting (K Z : ℝ →ᵇ Y →ᵇ SpinorPair →L[ℝ] SpinorPair) : Prop :=
  IsSteady e (fun t y => K t y) ∧
    (∀ t y c V, K t y (pathSymbol (-1) c V) = pathSymbol (-1) c (K t y V)) ∧
    ∀ t y, Z t y = hessianCommutator he u (fun t y => K t y) t y

/-- The limits of these terms. -/
private theorem exists_isCommuting [CompactSpace Y] [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {K : ℝ →ᵇ Y →ᵇ SpinorPair →L[ℝ] SpinorPair} (hK : IsSteady e fun t y => K t y)
    (hs : ∀ t y c V, K t y (pathSymbol (-1) c V) = pathSymbol (-1) c (K t y V)) :
    ∃ Z, IsCommuting he u K Z ∧ ∀ {ς : ℤˣ} {K' : Y →ᵇ SpinorPair →L[ℝ] SpinorPair},
      (∀ y, Tendsto (fun t => K ((ς : ℤ) * t) y) atTop (𝓝 (K' y))) →
      Tendsto (fun t : ℝ => K ((ς : ℤ) * t)) atTop (𝓝 K') ∧
        ∃ Z', IsCommuting he u (.const ℝ K') (.const ℝ Z') ∧
          Tendsto (fun t : ℝ => Z ((ς : ℤ) * t)) atTop (𝓝 Z') := by
  have hZ : IsSteady e (hessianCommutator he u fun t y => K t y) := hK.hessianCommutator hu hu0
  obtain ⟨Z, hZK⟩ := hZ.exists_field
  refine ⟨Z, ⟨hK, hs, hZK⟩, fun {ς K'} h => ?_⟩
  obtain ⟨f, hf, h1⟩ := hK.exists_tendsto (he := he) ς
  have h2 : f = fun y => K' y := funext fun y => tendsto_nhds_unique (h1 y) (h y)
  rw [h2] at hf
  have hK' : IsSteady e fun _ y => K' y := .const he hf
  obtain ⟨Z', hZ'⟩ := (hK'.hessianCommutator (he := he) hu hu0).exists_field
  refine ⟨hK.tendsto_field he h, Z' 0, ⟨hK', fun _ y c V => ?_, fun t y => ?_⟩,
    IsSteady.tendsto_field he (f := fun t => Z t) (by simpa only [hZK] using hZ) fun y => ?_⟩
  · have h3 (W : SpinorPair) : Tendsto (fun t => K ((ς : ℤ) * t) y W) atTop (𝓝 (K' y W)) :=
      ((continuous_eval_const W).tendsto _).comp (h y)
    have h4 := ((symbolBilin (-1) c).continuous.tendsto _).comp (h3 V)
    simp only [Function.comp_def, symbolBilin_apply, ← hs] at h4
    exact tendsto_nhds_unique (h3 _) h4
  · refine (hZ' 0 y).trans ?_
    simp only [hessianCommutator, VortexSurface.pathDeriv, BoundedContinuousFunction.const_apply,
      deriv_const]
  · simpa only [hZK, hZ'] using hK.tendsto_hessianCommutator h y

end SeibergWitten.VortexSurface

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot SeibergWitten.VortexSurface

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}

section Limits

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : F →L[ℝ] H →L[ℝ] H}
  {b : H →L[ℝ] H} {Q : (ℝ →ᵇ F) → (ℝ →ᵇ F) → Prop} {K : ℝ →ᵇ F} {p : ℤˣ → F → Prop}

/-- The limits of commutators. -/
private theorem exists_commutesUpTo_of_forall
    (hb : ∀ K Z, Q K Z → CommutesUpTo R (P.compLeftContinuousBounded ℝ K)
      (P.compLeftContinuousBounded ℝ Z + (P.compLeftContinuousBounded ℝ K * .const ℝ b -
        .const ℝ b * P.compLeftContinuousBounded ℝ K)))
    (hK : ∃ Z, Q K Z ∧ ∀ {ς K'}, p ς K' → Tendsto (fun t : ℝ => K ((ς : ℤ) * t)) atTop (𝓝 K') ∧
      ∃ Z', Q (.const ℝ K') (.const ℝ Z') ∧
        Tendsto (fun t : ℝ => Z ((ς : ℤ) * t)) atTop (𝓝 Z')) :
    ∃ c, CommutesUpTo R (P.compLeftContinuousBounded ℝ K) c ∧ ∀ {ς K'}, p ς K' →
      Tendsto (fun t : ℝ => P.compLeftContinuousBounded ℝ K ((ς : ℤ) * t)) atTop (𝓝 (P K')) ∧
        ∃ c', CommutesUpTo R (.const ℝ (P K')) (.const ℝ c') ∧
          Tendsto (fun t : ℝ => c ((ς : ℤ) * t)) atTop (𝓝 c') := by
  obtain ⟨Z, hZ, h⟩ := hK
  refine ⟨_, hb K Z hZ, fun {ς K'} hK' => ?_⟩
  obtain ⟨h1, Z', hZ', h2⟩ := h hK'
  have h3 := (P.continuous.tendsto K').comp h1
  have h4 := hb _ _ hZ'
  have h5 (f : F) : P.compLeftContinuousBounded ℝ (.const ℝ f) = .const ℝ (P f) :=
    BoundedContinuousFunction.ext fun _ => rfl
  have h6 : .const ℝ (P Z') + (.const ℝ (P K') * .const ℝ b - .const ℝ b * .const ℝ (P K')) =
      BoundedContinuousFunction.const ℝ (P Z' + (P K' * b - b * P K')) :=
    BoundedContinuousFunction.ext fun _ => rfl
  rw [h5, h5, h6] at h4
  exact ⟨h3, _, h4, ((P.continuous.tendsto Z').comp h2).add ((h3.mul_const b).sub (h3.const_mul b))⟩

end Limits

variable [CompleteSpace H] {b₀ b₁ : H →L[ℝ] H} {ι : Type*} {x ℓ : ι → SquarePaths H}

/-- It is enough to know the commutator on test functions. -/
private theorem exists_commutesUpTo_of_test
    (h : IsKnownOn (adjoint R) (greenOperator (adjoint R) (adjointTerm (.const ℝ b₀ - .const ℝ b₁)))
      (2 * 0) x ℓ) :
    ∃ b : H →L[ℝ] H, ∀ k Z : ℝ →ᵇ H →L[ℝ] H, (∀ i, ∃ j, x j = fibreMul volume 2 k (x i) ∧
      ℓ j = fibreMul volume 2 k (ℓ i) + fibreMul volume 2 Z (x i)) →
        CommutesUpTo (adjoint R) k (Z + (k * .const ℝ b - .const ℝ b * k)) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨adjoint (b₀ - b₁), fun k Z hk => commutesUpTo_of_dense hg ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, h1, h2⟩ := hk i
  have h3 (i : ι) : ℓ i = g i + fibreMul volume 2 (.const ℝ (adjoint (b₀ - b₁))) (x i) := by
    have h4 := (h i).2
    rw [mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h4
    rw [← h4, ← (h i).1, ← adjointTerm_const]
    rfl
  have h4 : fibreMul volume 2 k (g i) + fibreMul volume 2 (Z + (k * .const ℝ (adjoint (b₀ - b₁)) -
      .const ℝ (adjoint (b₀ - b₁)) * k)) (x i) = g j := by
    rw [map_add, map_sub, add_apply, sub_apply, fibreMul_mul, fibreMul_mul, ← h1]
    rw [h3, h3, map_add (fibreMul volume 2 k)] at h2
    rw [← add_right_cancel_iff (a := fibreMul volume 2 (.const ℝ (adjoint (b₀ - b₁))) (x j)), h2]
    abel
  rw [(h i).1, h4, (h j).1, h1]

end Abstract

variable {D : SliceDatum} {K Z : ℝ →ᵇ D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair}

/-- Products of fields of linear maps and test fields. -/
private theorem isTestField_apply (hK : IsSteady D.frame fun t y => K t y)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    IsTestField univ fun t y => K t y (V t y) :=
  hV.of_eq_zero (hK.contMDiff.clm_apply hV.1) fun t y h => by rw [h, map_zero]

/-- The adjoint equations on products with fields of linear maps. -/
private theorem fieldPath_pathHessian {A φ : ℝ → D.Slice → ℍ[ℝ]} (hA : A = 0) (hφ : φ = 0)
    (h : IsCommuting D.isLocalFrameOn D.field K Z) {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) :
    D.fieldPath (pathHessian D.isLocalFrameOn D.field (-1) A φ fun t y => K t y (V t y)) =
      fibreMul volume 2 (D.fieldTerm K)
        (D.fieldPath (pathHessian D.isLocalFrameOn D.field (-1) A φ V)) +
      fibreMul volume 2 (D.fieldTerm Z) (D.fieldPath V) := by
  subst hA hφ
  obtain ⟨hK, hs, hZ⟩ := h
  have h1 : IsTestField univ (pathHessian D.isLocalFrameOn D.field (-1) 0 0 V) :=
    hV.pathHessian D.contMDiff_field D.field_ne_zero contMDiff_const contMDiff_const (-1)
  have h2 : IsSteady D.frame fun t y => Z t y := by
    simp only [hZ]
    exact hK.hessianCommutator D.contMDiff_field D.field_ne_zero
  have h3 := isTestField_apply hK h1
  have h4 := isTestField_apply h2 hV
  have h5 : (pathHessian D.isLocalFrameOn D.field (-1) 0 0 fun t y => K t y (V t y)) =
      (fun t y => K t y (pathHessian D.isLocalFrameOn D.field (-1) 0 0 V t y)) +
        fun t y => Z t y (V t y) := funext₂ fun t y => by
    rw [Pi.add_apply, Pi.add_apply, hZ]
    exact pathHessian_apply (hK.contMDiff.mdifferentiable (by simp) _)
      (hV.1.mdifferentiable (by simp) _) (hs t y)
  have h6 := (congrArg D.sectionPaths (quaternionLp_add h3.isCompactPath h4.isCompactPath)).trans
    (map_add D.sectionPaths _ _)
  exact (congrArg D.fieldPath h5).trans (h6.trans (congrArg₂ (· + ·) (fibreMul_fieldTerm h1 h3).symm
    (fibreMul_fieldTerm hV h4).symm))

variable {β : D.ZeroTerm} {a : MonopoleFloer.Field D.Slice}
  (ha : D.perturbation = fun _ => a) (hβ : (D.line (.const ℝ β)).IsInvertible)

include ha hβ

/-- Products with fields of linear maps that come to rest. -/
private theorem exists_commutesUpTo_of_isCommuting :
    ∃ b : D.ZeroTerm, ∀ K Z, IsCommuting D.isLocalFrameOn D.field K Z →
      CommutesUpTo (adjoint (D.fieldGreen β)) (D.fieldTerm K)
        (D.fieldTerm Z + (D.fieldTerm K * .const ℝ b - .const ℝ b * D.fieldTerm K)) := by
  have hz : IsSmoothFamily fun _ : ℝ => (0 : MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have h0 : (fun (t : ℝ) (y : D.Slice) => imQ ((0 : MonopoleFloer.Field D.Slice).1 y)) = 0 :=
    funext₂ fun t y => map_zero imQCLM
  refine (exists_commutesUpTo_of_test (isKnownOn_adjoint hz hβ (b := .const ℝ (D.limitTerm
    (isSmoothField_slice hz 0))) (fun _ => rfl) le_rfl (a := a) fun t h _ => ?_)).imp
      fun b hb K Z hK => hb _ _ fun V => ⟨⟨_, isTestField_apply hK.1 V.2⟩,
        (fibreMul_fieldTerm V.2 (isTestField_apply hK.1 V.2)).symm,
          fieldPath_pathHessian h0 rfl hK V.2⟩
  rw [ha, sub_self, zero_mul]
  exact (by simp [fieldNorm, derivNormSq, fieldDerivative] : _ = (0 : ℝ)).le

/-- **Products with fields of linear maps** that commute with the symbol and come to rest commute
with the adjoint equations up to bounded terms, which converge. -/
theorem exists_commutesUpTo {K : ℝ →ᵇ D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair}
    (hK : IsSteady D.frame fun t y => K t y)
    (hs : ∀ t y c V, K t y (pathSymbol (-1) c V) = pathSymbol (-1) c (K t y V)) :
    ∃ c, CommutesUpTo (adjoint (D.fieldGreen β)) (D.fieldTerm K) c ∧
      ∀ {ς : ℤˣ} {K' : D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair},
        (∀ y, Tendsto (fun t => K ((ς : ℤ) * t) y) atTop (𝓝 (K' y))) →
        Tendsto (fun t => D.fieldTerm K ((ς : ℤ) * t)) atTop (𝓝 (D.sliceProduct K')) ∧
        ∃ c', CommutesUpTo (adjoint (D.fieldGreen β)) (.const ℝ (D.sliceProduct K'))
          (.const ℝ c') ∧ Tendsto (fun t => c ((ς : ℤ) * t)) atTop (𝓝 c') :=
  (exists_commutesUpTo_of_isCommuting ha hβ).elim fun _ hb => exists_commutesUpTo_of_forall hb
    (exists_isCommuting D.contMDiff_field D.field_ne_zero hK hs)

/-- **Products with fields of linear maps** on the slice. -/
theorem exists_commutesUpTo_const {K : D.Slice →ᵇ SpinorPair →L[ℝ] SpinorPair}
    (hK : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ fun y => K y)
    (hs : ∀ y c V, K y (pathSymbol (-1) c V) = pathSymbol (-1) c (K y V)) :
    ∃ c, CommutesUpTo (adjoint (D.fieldGreen β)) (.const ℝ (D.sliceProduct K)) (.const ℝ c) :=
  (exists_commutesUpTo ha hβ (K := .const ℝ K) (.const D.isLocalFrameOn hK) fun _ => hs).elim
    fun _ hc => (hc.2 (ς := 1) fun _ => tendsto_const_nhds).2.imp fun _ => And.left

end FurtherProofs.MonopoleKnot.SliceDatum
