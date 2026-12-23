/-
Weighted forms on ℂ³, and tilted real spaces which are Lagrangian for them.
-/
import Canon.Lemmas.SkeinCount.FlatModel

/-!
# Tilted real spaces

The space `{y₁ = s x₂, y₂ = a s x₁, y₃ = 0}` in `ℂ³` is Lagrangian for the form
`a dx₁ ∧ dy₁ + dx₂ ∧ dy₂ + dx₃ ∧ dy₃`.

## Main definitions

* `SkeinsOnBranes.Flat.weighted`: the form.
* `SkeinsOnBranes.Flat.tilt`: the linear map from `ℝ³` to the space.
-/

noncomputable section

open Module Set
open Manifold.FlatKahlerPlane (area area_apply)
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Flat

/-- The form `a dx₁ ∧ dy₁ + dx₂ ∧ dy₂ + dx₃ ∧ dy₃`. -/
def weightedForm (a : ℝ) : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  form + (a - 1) • area.compContinuousLinearMap (ContinuousLinearMap.proj 0)

theorem weightedForm_apply (a : ℝ) (v w : Fin 3 → ℂ) : weightedForm a ![v, w] =
    a * ((v 0).re * (w 0).im - (w 0).re * (v 0).im) +
      ((v 1).re * (w 1).im - (w 1).re * (v 1).im) +
        ((v 2).re * (w 2).im - (w 2).re * (v 2).im) := by
  have h : area (fun i => ![v, w] i 0) = (v 0).re * (w 0).im - (v 0).im * (w 0).re :=
    (congrArg area (funext fun i => by fin_cases i <;> rfl)).trans (area_apply (v 0) (w 0))
  show form ![v, w] + (a - 1) * area (fun i => ![v, w] i 0) = _
  rw [h, form_apply, Fin.sum_univ_three]
  ring

theorem weightedForm_one : weightedForm 1 = form := by
  simp [weightedForm]

theorem weightedForm_nondegenerate {a : ℝ} (ha : a ≠ 0) (v : Fin 3 → ℂ)
    (h : ∀ w, weightedForm a ![v, w] = 0) : v = 0 := by
  simp only [weightedForm_apply] at h
  have hr (k : Fin 3) := h (Pi.single k Complex.I)
  have hi (k : Fin 3) := h (Pi.single k 1)
  funext k
  apply Complex.ext <;> fin_cases k
  · simpa [ha] using hr 0
  · simpa [ha] using hr 1
  · simpa [ha] using hr 2
  · simpa [ha] using hi 0
  · simpa [ha] using hi 1
  · simpa [ha] using hi 2

/-- A constant form in a chart. -/
theorem localTwoForm_const (τ : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x : Fin 3 → ℂ) :
    Manifold.localTwoForm 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ) (fun _ => τ) x = fun _ => τ := by
  funext y; ext v; simp [Manifold.localTwoForm, chartAt_self_eq]; rfl

/-- `ℂ³` with the weighted form. -/
def weighted {a : ℝ} (ha : 0 < a) : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) (Fin 3 → ℂ) where
  toFun _ := weightedForm a
  contDiffWithinAt x := by
    rw [localTwoForm_const]
    exact contDiffWithinAt_const
  closed x := by
    rw [localTwoForm_const]
    simp only [extDerivWithin, fderivWithin_const_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  nondegenerate _ v h := weightedForm_nondegenerate ha.ne' v h

theorem isTamed_weighted {a : ℝ} (ha : 0 < a) : (weighted ha).IsTamed complexStructure := by
  refine ⟨isAlmostComplexStructure, fun x v hv => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : Fin 3 → ℂ, u = v := ⟨v, rfl⟩
  show 0 < weightedForm a ![u, Complex.I • u]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  have h (k : Fin 3) : (u k).re * ((Complex.I • u) k).im - ((Complex.I • u) k).re * (u k).im =
      Complex.normSq (u k) := by
    simp [Complex.normSq_apply]
  rw [weightedForm_apply, h, h, h]
  have h0 := mul_nonneg ha.le (Complex.normSq_nonneg (u 0))
  have h1 := Complex.normSq_nonneg (u 1)
  have h2 := Complex.normSq_nonneg (u 2)
  have hk' := Complex.normSq_pos.2 hk
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · linarith [mul_pos ha hk']
  · linarith
  · linarith

/-- A basis of the orientation of the coordinates taken pair by pair, in which the weighted form has
the standard matrix. -/
theorem exists_frame_weighted {a : ℝ} (ha : 0 < a) :
    ∃ b : Basis (Fin (finrank ℝ (Fin 3 → ℂ))) ℝ (Fin 3 → ℂ),
      (∀ i j : Fin (finrank ℝ (Fin 3 → ℂ)), (i : ℕ) < j → weightedForm a ![b i, b j] =
        if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0) ∧ b.orientation = frame.orientation := by
  have hr : 0 < (Real.sqrt a)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ha)
  have har : a * ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt ha.le, mul_inv_cancel₀ ha.ne']
  let c (i : Fin (finrank ℝ (Fin 3 → ℂ))) : ℝˣ :=
    if (i : ℕ) < 2 then Units.mk0 _ hr.ne' else 1
  have hb (i) : frame.unitsSMul c i =
      ![(Real.sqrt a)⁻¹ • frame i 0, frame i 1, frame i 2] := by
    have hi (k : Fin 3) (hk : (i : ℕ) / 2 ≠ k) : frame i k = 0 := by
      rw [frame_apply, Pi.single_eq_of_ne fun h => hk (congrArg Fin.val h).symm]
    rw [Basis.unitsSMul_apply]
    funext k
    by_cases h : (i : ℕ) < 2
    · have h1 := hi 1 (by simp; omega)
      have h2 := hi 2 (by simp; omega)
      rw [show c i = Units.mk0 _ hr.ne' from if_pos h]
      fin_cases k <;> simp [h1, h2, Units.smul_def]
    · have h0 := hi 0 (by simp; omega)
      rw [show c i = 1 from if_neg h]
      fin_cases k <;> simp [h0]
  refine ⟨frame.unitsSMul c, fun i j hij => ?_, ?_⟩
  · refine Eq.trans (b := form ![frame i, frame j]) ?_ ?_
    · rw [hb, hb, weightedForm_apply, form_apply, Fin.sum_univ_three]
      simp
      linear_combination ((frame i 0).re * (frame j 0).im - (frame j 0).re * (frame i 0).im) * har
    · rw [frame_apply, frame_apply]
      exact form_frame (i.cast finrank_complex_three) (j.cast finrank_complex_three) hij
  · refine (Basis.orientation_unitsSMul _ _).trans (Module.Ray.units_smul_of_pos _ ?_ _)
    rw [Units.val_inv_eq_inv_val, inv_pos, Units.coe_prod]
    refine Finset.prod_pos fun i _ => ?_
    dsimp only [c]
    split_ifs
    exacts [hr, one_pos]

/-- The linear map `(z₁ + i s x₂, z₂ + i a s x₁, z₃)`. -/
def tilt (a s : ℝ) : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  let z (k : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj k
  ContinuousLinearMap.pi
    ![z 0 + (Complex.reCLM.comp (z 1)).smulRight (s * Complex.I),
      z 1 + (Complex.reCLM.comp (z 0)).smulRight (a * s * Complex.I), z 2]

theorem tilt_apply (a s : ℝ) (z : Fin 3 → ℂ) : tilt a s z =
    ![⟨(z 0).re, (z 0).im + s * (z 1).re⟩, ⟨(z 1).re, (z 1).im + a * s * (z 0).re⟩, z 2] := by
  funext k
  fin_cases k <;> apply Complex.ext <;> simp [tilt, mul_comm]

theorem tilt_neg_tilt (a s : ℝ) (z : Fin 3 → ℂ) : tilt a (-s) (tilt a s z) = z := by
  rw [tilt_apply, tilt_apply]
  funext k
  fin_cases k <;> apply Complex.ext <;> simp

theorem continuous_tilt {a s : ℝ → ℝ} (ha : Continuous a) (hs : Continuous s) :
    Continuous fun p : ℝ × (Fin 3 → ℂ) => tilt (a p.1) (s p.1) p.2 := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp [tilt] <;> fun_prop

theorem contDiff_tilt {a s : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin 3 → ℂ) => tilt (a p.1) (s p.1) p.2 := by
  have h : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  have h' : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  refine contDiff_pi.2 fun k => ?_
  fin_cases k <;> simp [tilt] <;> fun_prop

/-- The tilts that depend on a parameter. -/
def tiltHomeomorph {a s : ℝ → ℝ} (ha : Continuous a) (hs : Continuous s) :
    ℝ × (Fin 3 → ℂ) ≃ₜ ℝ × (Fin 3 → ℂ) where
  toFun p := (p.1, tilt (a p.1) (s p.1) p.2)
  invFun p := (p.1, tilt (a p.1) (-s p.1) p.2)
  left_inv p := Prod.ext rfl (tilt_neg_tilt _ _ _)
  right_inv p := Prod.ext rfl (by simpa using tilt_neg_tilt (a p.1) (-s p.1) p.2)
  continuous_toFun := continuous_fst.prodMk (continuous_tilt (a := a) (s := s) ha hs)
  continuous_invFun := continuous_fst.prodMk
    (continuous_tilt (a := a) (s := fun t => -s t) ha hs.neg)

theorem tilt_mulI_field (a s : ℝ) : tilt a s (mulI (real field)) = mulI (real field) := by
  rw [tilt_apply]
  funext k
  fin_cases k <;> simp [mulI_apply, real_apply, field, Complex.ext_iff]

theorem tilt_field (a s : ℝ) : tilt a s (real field) = real field := by
  rw [tilt_apply]
  funext k
  fin_cases k <;> simp [real_apply, field, Complex.ext_iff]

/-- Tilted vectors. -/
theorem mfderiv_tilt_real (a s : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x => tilt a s (real x)) x v = tilt a s (real v) := by
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun ((tilt a s).comp real).fderiv v

/-- The form vanishes on the tilted space. -/
theorem weightedForm_tilt (a s : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    weightedForm a ![tilt a s (real v), tilt a s (real w)] = 0 := by
  rw [weightedForm_apply, tilt_apply, tilt_apply]
  simp [real_apply]
  ring

theorem isLagrangian_tilt {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (weighted ha).IsLagrangianEmbedding (𝓡 3) fun x => tilt a s (real x) := by
  have hi : Function.Injective fun x => tilt a s (real x) :=
    (Function.LeftInverse.injective (tilt_neg_tilt a s)).comp real_injective
  refine ⟨⟨(((tilt a s).comp real).toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 hi)).isEmbedding, ((tilt a s).comp real).contMDiff,
        fun x v w h => hi ?_⟩, ?_, fun x v w => ?_⟩
  · exact (mfderiv_tilt_real a s x v).symm.trans (h.trans (mfderiv_tilt_real a s x w))
  · rw [finrank_real_of_complex, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  · exact (congrArg₂ (fun v w : Fin 3 → ℂ => weightedForm a ![v, w]) (mfderiv_tilt_real a s x v)
      (mfderiv_tilt_real a s x w)).trans (weightedForm_tilt a s v w)

/-- Against `J ξ` the weighted form is the inner product with `ξ`. -/
theorem weighted_dual {a : ℝ} (ha : 0 < a) (s : ℝ) (m : EuclideanSpace ℝ (Fin 3))
    (w : TangentSpace (𝓡 3) m) : (weighted ha).toFun (tilt a s (real m))
      ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x => tilt a s (real x)) m w,
        complexStructure (tilt a s (real m))
          (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (fun x => tilt a s (real x)) m field)] =
      metric.inner m field w := by
  refine (congrArg₂ (fun v w : Fin 3 → ℂ => weightedForm a ![v, mulI w]) (mfderiv_tilt_real a s m w)
    ((mfderiv_tilt_real a s m field).trans (tilt_field a s))).trans (Eq.trans ?_ (form_dual w))
  rw [form_mulI_field, weightedForm_apply, tilt_apply]
  simp [mulI_apply, real_apply, field]

end SkeinsOnBranes.Flat
