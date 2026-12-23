/-
Coordinates of the variations of trajectories between two eigenvectors of the Dirac operator.
-/
import Canon.Lemmas.Manifold.FrameHodge.ZeroMean
import Canon.Lemmas.MonopoleFloer.Reducible.LineVariation
import Canon.Lemmas.MonopoleFloer.Signs.PointLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LinePieces

/-!
# Coordinates of variations

The trajectories between two eigenvectors of the Dirac operator over one connection are given by a
complex number `z`.  Their derivatives in the direction `v` solve the linearised equation up to
gauge transformations.  Two linear forms on sections over the cylinder, which depend continuously
on `z`, give the real and the imaginary part of `v`.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_continuous_forms`: the linear forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
  ComplexConjugate
open Set Manifold MeasureTheory Filter UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

/-- A vector which is orthogonal to `unitPair z`. -/
private def normalPair (z c : ℂ) : ℂ × ℂ := √(1 + ‖z‖ ^ 2) • (c * -conj z, c)

private theorem re_conj_unitPair (z c : ℂ) : (conj (Complex.I • unitPair z).1 * (normalPair z c).1 +
    conj (Complex.I • unitPair z).2 * (normalPair z c).2).re = 0 := by
  rw [← Complex.zero_re]
  congr 1
  simp only [unitPair, normalPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul,
    map_mul, Complex.conj_ofReal, Complex.conj_I, map_one]
  ring

private theorem re_conj_unitDeriv (z c v : ℂ) : (conj (normalPair z c).1 * (unitDeriv z v).1 +
    conj (normalPair z c).2 * (unitDeriv z v).2).re = (conj c * v).re := by
  have h : (√(1 + ‖z‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  congr 1
  simp only [unitDeriv, unitPair, normalPair, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, Complex.real_smul, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_conj,
    Complex.ofReal_inv]
  generalize (√(1 + ‖z‖ ^ 2) : ℂ) = s at h
  generalize ((⟪z, v⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) = a
  field_simp
  ring

variable {D : SliceDatum}

variable (D) in
/-- A linear family of smooth triples as square integrable sections over the slice. -/
private def sectionFamily {V : Type*} [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] Extended D.Slice)
    (hA : ∀ v, IsSmoothExtended (A v)) : V →ₗ[ℝ] Completion (SmoothSection D.pairs) :=
  (Completion.toComplₗᵢ : SmoothSection D.pairs →ₗᵢ[ℝ] _).toLinearMap ∘ₗ
    D.sectionEquiv.toLinearEquiv.toLinearMap ∘ₗ
    { toFun v := FrameFields.mk D.isLocalFrameOn (extendedSection (A v))
        (contMDiff_extendedSection (hA v))
      map_add' v w := FrameFields.ext' (by simp)
      map_smul' c v := FrameFields.ext' (by simp) }

/-- The scalar product with the value of a decaying path. -/
private theorem inner_sectionFamily {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : V →ₗ[ℝ] Extended D.Slice} (hA : ∀ v, IsSmoothExtended (A v)) (v : V)
    {J : D.pairs.cylinder.jets} {w : decayingPaths D.Slice}
    (h : D.decayingSpaces.incl J = D.decayingSpaces.value w) :
    ⟪D.sectionFamily A hA v, D.pairs.slicePath J 0⟫ =
      ∫ y, ⟪extendedSection (A v) y, extendedSection (w.1 0) y⟫ ∂frameVolume D.frame := by
  have h1 := isSquareSpace_decayingPaths.slicePath_eq contDiff_const h 0
  rw [h1, Real.exp_zero, one_smul]
  refine (Completion.inner_coe _ _).trans ((D.sectionEquiv.inner_map_map _ _).trans ?_)
  rw [FrameFields.inner_def]
  rfl

variable {A : D.Slice → Fin 3 → ℝ} {φ ψ : D.Slice → ℍ[ℝ]}
  (hc : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)
  (hc' : IsCriticalPoint D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩)
  (hlt : rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, ψ⟩ <
    rate D.isLocalFrameOn D.field D.perturbation ⟨A, 0, φ⟩)

include hc hc' hlt

/-- Sections whose scalar products with the variations modulo gauge are the coordinates. -/
private theorem exists_continuous_sections (δ : ℝ) :
    ∃ X : Fin 2 → ℂ → Completion (SmoothSection D.pairs), (∀ i, Continuous (X i)) ∧ ∀ z J
      (w : decayingPaths D.Slice), D.decayingSpaces.incl J = D.decayingSpaces.value w →
      ∀ (v : ℂ) (f : D.Slice → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        toTangent D.frame (linePath D.isLocalFrameOn D.field A φ ψ δ z 0) (w.1 0).2 =
          lineVariation D.isLocalFrameOn D.field φ ψ δ z v 0 + gaugeDirection (e := D.frame)
            D.isLocalFrameOn D.field (linePath D.isLocalFrameOn D.field A φ ψ δ z 0) f →
        ∀ i, ⟪X i z, D.pairs.slicePath J 0⟫ = ![v.re, v.im] i := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  let S := spinorSum D.isLocalFrameOn D.field φ ψ
  have hS (w : ℂ × ℂ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (S w) :=
    contMDiff_spinorSum hn hc.1.1.2 hc'.1.1.2 w
  let G : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ →ₗ[ℝ] C^∞⟮𝓡 3, D.Slice; 𝓘(ℝ, ℝ), ℝ⟯ :=
    .mk₂ ℝ (fun w τ => ⟨fun y => ⟪S w y, S τ y⟫,
        contDiff_inner.contMDiff.comp ((hS w).prodMk_space (hS τ))⟩)
      (fun w w' τ => ContMDiffMap.ext fun y =>
        (congrArg (fun S' : D.Slice → ℍ[ℝ] => ⟪S' y, S τ y⟫) (map_add S w w')).trans
          (inner_add_left _ _ _))
      (fun c w τ => ContMDiffMap.ext fun y =>
        (congrArg (fun S' : D.Slice → ℍ[ℝ] => ⟪S' y, S τ y⟫) (map_smul S c w)).trans
          (real_inner_smul_left _ _ _))
      (fun w τ τ' => ContMDiffMap.ext fun y =>
        (congrArg (fun S' : D.Slice → ℍ[ℝ] => ⟪S w y, S' y⟫) (map_add S τ τ')).trans
          (inner_add_right _ _ _))
      fun c w τ => ContMDiffMap.ext fun y =>
        (congrArg (fun S' : D.Slice → ℍ[ℝ] => ⟪S w y, S' y⟫) (map_smul S c τ)).trans
          (real_inner_smul_right _ _ _)
  obtain ⟨R, hR⟩ := FrameHodge.exists_codifferential_eq D.isLocalFrameOn
  let B : C^∞⟮𝓡 3, D.Slice; 𝓘(ℝ, ℝ), ℝ⟯ × (ℂ × ℂ) →ₗ[ℝ] Extended D.Slice :=
    LinearMap.prod 0 (R.prodMap S)
  have hB (p) : IsSmoothExtended (B p) := ⟨contMDiff_const, (hR p.1).1, hS p.2⟩
  let L := D.sectionFamily B hB
  let τ (z : ℂ) (i : Fin 2) : ℂ × ℂ := normalPair z (![1, Complex.I] i)
  let X (z : ℂ) (i : Fin 2) := L ((2 : ℝ) • G (Complex.I • unitPair z) (τ z i), τ z i)
  have hX (i : Fin 2) : Continuous fun z => X z i := by
    have h1 : Continuous fun z => τ z i := by
      simp only [τ, normalPair]
      fun_prop
    have h2 : Continuous fun z => Complex.I • unitPair z := by
      have h := contDiff_unitPair.continuous
      fun_prop
    have h3 := (((G.compr₂ (L ∘ₗ .inl ℝ _ _)).toContinuousBilinearMap.continuous.comp
      h2).clm_apply h1).const_smul (2 : ℝ)
    have h4 := (L ∘ₗ .inr ℝ _ _).toContinuousLinearMap.continuous.comp h1
    refine (h3.add h4).congr fun z => ?_
    change (2 : ℝ) • L (_, 0) + L (0, _) = L _
    rw [← map_smul, ← map_add, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  refine ⟨fun i z => X z i, hX, fun z J w hJ v f hf h i => ?_⟩
  have hz (x : ℂ) : Real.exp (δ * 0) • x = x := by simp
  have h1 : (w.1 0).2 = (0, S (unitDeriv z v)) +
      orbitDirection D.isLocalFrameOn D.field (A, S (unitPair z)) f := by
    simp only [linePath, sumPoint, lineVariation, hz] at h
    have h2 : (toTangent D.frame ⟨A, 0, S (unitPair z)⟩ (w.1 0).2).2.1 = 0 :=
      (congrArg (fun x : Tangent D.Slice => x.2.1) h).trans (add_zero 0)
    have h4 := congrArg Prod.fst h
    refine Prod.ext h4 (funext fun y => ?_)
    have h3 := congrFun (congrArg (fun x : Tangent D.Slice => x.2.2) h) y
    refine Eq.trans ?_ h3
    change _ = (w.1 0).2.2 y - (toTangent D.frame ⟨A, 0, S (unitPair z)⟩ (w.1 0).2).2.1 • _
    rw [h2, zero_smul, sub_zero]
  have hd (y : D.Slice) := SeibergWitten.direction_sq_add_sq_add_sq D.isLocalFrameOn D.field
    (D.field_ne_zero y)
  set g : C^∞⟮𝓡 3, D.Slice; 𝓘(ℝ, ℝ), ℝ⟯ := (2 : ℝ) • G (Complex.I • unitPair z) (τ z i)
  have hg : ∫ y, g y ∂frameVolume D.frame = 0 := by
    refine (integral_const_mul _ _).trans (mul_eq_zero_of_right _ ?_)
    exact (integral_inner_spinorSum D.contMDiff_field D.field_ne_zero D.isTame hc hc' hlt _ _).trans
      (re_conj_unitPair z _)
  have h2 (y : D.Slice) : orbitAdjoint D.isLocalFrameOn D.field (A, S (unitPair z))
      (R g, S (τ z i)) y = 0 := by
    have h3 : -∑ k, _ = 2 * ⟪S (Complex.I • unitPair z) y, S (τ z i) y⟫ := (hR g).2 hg y
    have h4 : spinorSMul (direction D.isLocalFrameOn D.field y) Complex.I (S (unitPair z) y) =
        S (Complex.I • unitPair z) y := by
      simp only [S, spinorSum_apply, SeibergWitten.spinorSMul_add,
        SeibergWitten.spinorSMul_spinorSMul (hd y), Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_comm (unitPair z).1, mul_comm (unitPair z).2]
    rw [orbitAdjoint, h4]
    linarith
  have h3 : ∫ y, ⟪extendedSection (B (g, τ z i)) y, extendedSection (w.1 0) y⟫
      ∂frameVolume D.frame = fieldInner D.frame (R g, S (τ z i)) (w.1 0).2 :=
    integral_congr_ae (.of_forall fun y => (inner_extendedSection _ _ y).trans (by
      rw [show (B (g, τ z i)).1 y = 0 from rfl, zero_mul, zero_add]
      rfl))
  refine (inner_sectionFamily hB _ hJ).trans (h3.trans ?_)
  have hx : IsSmoothField (A, S (unitPair z)) := ⟨hc.1.1.1, hS _⟩
  have hh : IsSmoothField (R g, S (τ z i)) := ⟨(hR g).1, hS _⟩
  have h4 := fieldInner_orbitDirection hn hx hh hf
  rw [h1, fieldInner_add_right D.isLocalFrameOn hh ⟨contMDiff_const, hS _⟩
    (isSmoothField_orbitDirection hf hn hx), fieldInner_comm _ (orbitDirection _ _ _ _), h4]
  simp only [h2, mul_zero, integral_zero, add_zero]
  have h5 := integral_inner_spinorSum D.contMDiff_field D.field_ne_zero D.isTame hc hc' hlt (τ z i)
    (unitDeriv z v)
  rw [re_conj_unitDeriv] at h5
  refine Eq.trans ?_ (h5.trans ?_)
  · simp [fieldInner, S]
  · fin_cases i <;> simp

/-- **Coordinates of the variations of `linePath`**: linear forms on sections over the cylinder,
which depend continuously on the path, give the coordinates of variations up to gauge directions. -/
theorem exists_continuous_forms (δ : ℝ) :
    ∃ ℓ : ℂ → D.pairs.cylinder.jets →L[ℝ] Fin 2 → ℝ, Continuous ℓ ∧ ∀ z J
      (w : decayingPaths D.Slice), D.decayingSpaces.incl J = D.decayingSpaces.value w →
      ∀ (v : ℂ) (f : D.Slice → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
        toTangent D.frame (linePath D.isLocalFrameOn D.field A φ ψ δ z 0) (w.1 0).2 =
          lineVariation D.isLocalFrameOn D.field φ ψ δ z v 0 + gaugeDirection (e := D.frame)
            D.isLocalFrameOn D.field (linePath D.isLocalFrameOn D.field A φ ψ δ z 0) f →
        ℓ z J = ![v.re, v.im] := by
  obtain ⟨X, hX, h⟩ := exists_continuous_sections hc hc' hlt δ
  refine ⟨fun z => ∑ i, .single ℝ (fun _ => ℝ) i ∘L innerSL ℝ (X i z) ∘L
    BoundedContinuousFunction.evalCLM ℝ 0 ∘L D.pairs.slicePath,
    continuous_finsetSum _ fun i _ => continuous_const.clm_comp
      (((innerSL ℝ).continuous.comp (hX i)).clm_comp continuous_const),
    fun z J w hJ v f hf h' => funext fun j => ?_⟩
  rw [← h z J w hJ v f hf h' j]
  fin_cases j <;> simp

end FurtherProofs.MonopoleKnot.SliceDatum
