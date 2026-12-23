/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.CompactGroupSeparation
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Instances.Matrix

/-!
# Characters of compact groups with a central circle

A nontrivial central circle in a compact group is detected by a character of the group: there is
a continuous homomorphism to the complex numbers that is a nonzero power on the circle.  It is
the determinant of the part of a nonzero weight of a finite dimensional translation invariant
space of functions.

## Main results

* `CompactGroup.exists_fourierCoeff_ne_zero`: a nonconstant function on the circle has a nonzero
  Fourier coefficient of nonzero index.
* `CompactGroup.exists_character`: the character.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace CompactGroup

/-- A continuous function on the circle that is not constant has a nonzero Fourier coefficient of
nonzero index. -/
theorem exists_fourierCoeff_ne_zero {f : C(UnitAddCircle, ℂ)} {t : UnitAddCircle}
    (h : f t ≠ f 0) : ∃ n : ℤ, n ≠ 0 ∧ fourierCoeff f n ≠ 0 := by
  by_contra! H
  have hsupp : ∀ n, n ∉ ({0} : Finset ℤ) → fourierCoeff f n = 0 := fun n hn =>
    H n (by simpa using hn)
  have h₁ := hasSum_fourier_series_of_summable (f := f) (summable_of_ne_finset_zero hsupp)
  have h₂ : HasSum (fun n => fourierCoeff f n • (fourier n : C(UnitAddCircle, ℂ)))
      (fourierCoeff f 0 • (fourier 0 : C(UnitAddCircle, ℂ))) :=
    hasSum_single 0 fun n hn => by ext s; simp [H n hn]
  rw [h₁.unique h₂] at h
  simp at h

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- Left translation of complex functions. -/
def translateComplex (g : E) : C(E, ℂ) →L[ℂ] C(E, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun x => g⁻¹ * x, by fun_prop⟩

/-- The value of a translate. -/
@[simp]
theorem translateComplex_apply (g : E) (f : C(E, ℂ)) (x : E) :
    translateComplex g f x = f (g⁻¹ * x) :=
  rfl

/-- The translate by a product. -/
theorem translateComplex_mul (g h : E) (f : C(E, ℂ)) :
    translateComplex (g * h) f = translateComplex g (translateComplex h f) := by
  ext x
  simp [mul_assoc]

/-- Translation by the identity. -/
@[simp]
theorem translateComplex_one (f : C(E, ℂ)) : translateComplex 1 f = f := by
  ext x
  simp

/-- Translates depend continuously on the group element. -/
theorem continuous_translateComplex (f : C(E, ℂ)) : Continuous fun g => translateComplex g f :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun p : E × E => f (p.1⁻¹ * p.2) by fun_prop)

variable [CompactSpace E] [T2Space E]

/-- A nontrivial central circle has a finite dimensional invariant space of functions of nonzero
weight. -/
theorem exists_weight_submodule {c : UnitAddCircle → E} (hc : Continuous c) (h0 : c 0 = 1)
    (hadd : ∀ s t, c (s + t) = c s * c t) (hcomm : ∀ t g, c t * g = g * c t) {t₀ : UnitAddCircle}
    (ht₀ : c t₀ ≠ 1) :
    ∃ (n : ℤ) (W : Submodule ℂ C(E, ℂ)), n ≠ 0 ∧ W ≠ ⊥ ∧ FiniteDimensional ℂ W ∧
      (∀ g, ∀ f ∈ W, translateComplex g f ∈ W) ∧
      ∀ f ∈ W, ∀ t, translateComplex (c t) f = fourier n t • f := by
  obtain ⟨V, hV, hVinv, f, hf, hne⟩ := exists_submodule_translate_ne ht₀
  let e : C(E, ℝ) →L[ℝ] C(E, ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ E
  let V' : Submodule ℂ C(E, ℂ) := Submodule.span ℂ (e '' V)
  have hfin : FiniteDimensional ℂ V' := by
    obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional V).2 hV
    refine Module.Finite.iff_fg.2 ((Submodule.fg_span (s.finite_toSet.image e)).of_le ?_)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [SetLike.mem_coe, ← hs] at hφ
    refine Submodule.span_induction (p := fun φ _ => e φ ∈ Submodule.span ℂ (e '' ↑s))
      (fun φ h => Submodule.subset_span ⟨φ, h, rfl⟩) (by simp)
      (fun φ ψ _ _ hφ hψ => by simpa using add_mem hφ hψ)
      (fun r φ _ hφ => ?_) hφ
    have hr : e (r • φ) = (r : ℂ) • e φ := by
      ext x
      simp [e]
    rw [hr]
    exact Submodule.smul_mem _ _ hφ
  have heT : ∀ g φ, translateComplex g (e φ) = e (translate g φ) := fun g φ => by
    ext x
    simp [e]
  have hinv : ∀ g, ∀ φ ∈ V', translateComplex g φ ∈ V' := fun g φ hφ => by
    refine Submodule.span_induction (p := fun φ _ => translateComplex g φ ∈ V')
      ?_ (by simp) (fun φ ψ _ _ h h' => by simpa using add_mem h h')
      (fun r φ _ h => by simpa using Submodule.smul_mem _ r h) hφ
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [heT]
    exact Submodule.subset_span ⟨_, hVinv g ψ hψ, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, translate (c t₀) f x ≠ f x := by
    by_contra! h
    exact hne (ContinuousMap.ext h)
  let u : C(UnitAddCircle, ℂ) :=
    ⟨fun t => translateComplex (c t) (e f) x,
      (continuous_eval_const x).comp ((continuous_translateComplex (e f)).comp hc)⟩
  have hu : u t₀ ≠ u 0 := by simpa [u, e, h0] using hx
  obtain ⟨n, hn, hcoeff⟩ := exists_fourierCoeff_ne_zero hu
  let W : Submodule ℂ C(E, ℂ) := V' ⊓ ⨅ t,
    LinearMap.ker ((translateComplex (c t)).toLinearMap - fourier n t • LinearMap.id)
  have hW : ∀ φ, φ ∈ W ↔ φ ∈ V' ∧ ∀ t, translateComplex (c t) φ = fourier n t • φ := fun φ => by
    simp [W, sub_eq_zero]
  refine ⟨n, W, hn, ?_, Submodule.finiteDimensional_of_le inf_le_left,
    fun g φ hφ => (hW _).2 ⟨hinv g φ ((hW φ).1 hφ).1, fun t => ?_⟩, fun φ hφ => ((hW φ).1 hφ).2⟩
  swap
  · rw [← translateComplex_mul, hcomm, translateComplex_mul, ((hW φ).1 hφ).2 t, map_smul]
  let k : C(UnitAddCircle, V') :=
    ⟨fun t => fourier (-n) t • (⟨translateComplex (c t) (e f),
      hinv _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)⟩ : V'),
      ((fourier (-n)).continuous).smul
        (((continuous_translateComplex (e f)).comp hc).subtype_mk _)⟩
  let w : V' := ∫ t, k t ∂AddCircle.haarAddCircle
  have hk : Integrable k AddCircle.haarAddCircle :=
    k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∀ L : C(E, ℂ) →L[ℂ] C(E, ℂ),
      L w = ∫ t, L (k t) ∂AddCircle.haarAddCircle := fun L =>
    ((L.comp V'.subtypeL).integral_comp_comm hk).symm
  have hwW : (w : C(E, ℂ)) ∈ W := by
    refine (hW _).2 ⟨w.2, fun s => ?_⟩
    rw [hL]
    have h2 := hL (fourier n s • ContinuousLinearMap.id ℂ C(E, ℂ))
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] at h2
    rw [h2, ← integral_add_left_eq_self
      (fun t => fourier n s • (k t : C(E, ℂ))) s]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [k, ContinuousMap.coe_mk, Submodule.coe_smul, map_smul, smul_smul,
      ← translateComplex_mul, ← hadd]
    congr 1
    rw [fourier_apply, fourier_apply, fourier_apply, ← Circle.coe_mul,
      ← AddCircle.toCircle_add, smul_add, neg_smul, neg_smul, add_neg_cancel_left]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hwW
  apply hcoeff
  have h := ((ContinuousMap.evalCLM ℂ x).comp V'.subtypeL).integral_comp_comm hk
  change _ = (w : C(E, ℂ)) x at h
  rw [hwW, ContinuousMap.zero_apply] at h
  rw [← h, fourierCoeff]
  exact integral_congr_ae (.of_forall fun t => by simp [k, u])

/-- **A character that detects a central circle.** -/
theorem exists_character {c : UnitAddCircle → E} (hc : Continuous c) (h0 : c 0 = 1)
    (hadd : ∀ s t, c (s + t) = c s * c t) (hcomm : ∀ t g, c t * g = g * c t) {t₀ : UnitAddCircle}
    (ht₀ : c t₀ ≠ 1) :
    ∃ (N : ℤ) (χ : E →* ℂ), N ≠ 0 ∧ Continuous χ ∧ ∀ t, χ (c t) = fourier N t := by
  obtain ⟨n, W, hn, hW0, hfin, hinv, hwt⟩ := exists_weight_submodule hc h0 hadd hcomm ht₀
  let ρ : E →* Module.End ℂ W :=
    { toFun := fun g => (translateComplex g).toLinearMap.restrict (hinv g)
      map_one' := LinearMap.ext fun v => Subtype.ext (translateComplex_one _)
      map_mul' := fun g h => LinearMap.ext fun v => Subtype.ext (translateComplex_mul g h _) }
  let b := Module.finBasis ℂ W
  refine ⟨n * Module.finrank ℂ W, (LinearMap.det).comp ρ, mul_ne_zero hn ?_, ?_, fun t => ?_⟩
  · exact_mod_cast fun h => hW0 (Submodule.finrank_eq_zero.1 h)
  · have h : ((LinearMap.det).comp ρ : E → ℂ) =
        fun g => (LinearMap.toMatrix b b (ρ g)).det :=
      funext fun g => (LinearMap.det_toMatrix b (ρ g)).symm
    rw [h]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [LinearMap.toMatrix_apply]
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
      (((continuous_translateComplex (b j : C(E, ℂ))).subtype_mk
        fun g => hinv g _ (b j).2).congr fun g => rfl)
  · have h : ρ (c t) = fourier n t • LinearMap.id :=
      LinearMap.ext fun v => Subtype.ext (hwt _ v.2 t)
    simp only [MonoidHom.comp_apply, h, LinearMap.det_smul, LinearMap.det_id, mul_one]
    rw [fourier_apply, fourier_apply, ← Circle.coe_pow, ← AddCircle.toCircle_nsmul, mul_comm,
      mul_smul, natCast_zsmul]

end CompactGroup
