/-
The integrand of a triangulation near one that is glued from it.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Gluing
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Integrand
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.OscillatoryIntegral

/-!
# The integrand across the seams of a gluing

When `Y` is glued from `X`, the constrained face variables of `X` are those of `Y` and the
differences across the seams.  With one dual variable for each difference, so that the integral
over these variables is a delta function, the integrand of `X` is an oscillating function.

## Main definitions

* `StatementNotions.seamIntegrand`: the integrand with the characters of the dual variables.

## Main results

* `StatementNotions.isPhase_seam`
* `StatementNotions.isOscillating_seamIntegrand`
-/

noncomputable section

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped Real SchwartzMap

namespace StatementNotions

variable {X Y : OrderedTriangulation} {b : ℂ} {Q : ℝ} {α : X.Shape} {β : Y.Shape}
  {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e)

/-- The constrained face variables of a gluing, the differences across its seams, and variables
dual to these. -/
abbrev SeamSpace : Type :=
  (LinearMap.ker Y.faceForms × (h.Seam → ℝ)) × (h.Seam → ℝ)

/-- The face variables of what is glued. -/
def seamFaces : SeamSpace h →ₗ[ℝ] X.Face → ℝ :=
  h.seamChart ∘ₗ (LinearMap.ker Y.faceForms).subtype.prodMap LinearMap.id ∘ₗ LinearMap.fst ℝ _ _

/-- The phase of the integrand in these variables. -/
def seamPhase : SeamSpace h →ₗ[ℝ] SeamSpace h →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun k x => phaseForm X (seamFaces h k) (seamFaces h x) + ∑ d, k.2 d * x.1.2 d)
    (fun k k' x => by simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun c k x => by simp [mul_assoc, Finset.mul_sum, mul_add])
    (fun k x x' => by simp [mul_add, Finset.sum_add_distrib]; ring)
    (fun c k x => by simp [mul_left_comm, Finset.mul_sum, mul_add])

/-- The values with which the integrand decays. -/
def seamDecay : SeamSpace h →ₗ[ℝ] (X.Tet → ℝ) × (Y.BoundaryFace → ℝ) :=
  (LinearMap.prod
    (LinearMap.pi fun t => (LinearMap.proj (X.face t 3) : (X.Face → ℝ) →ₗ[ℝ] ℝ) -
      LinearMap.proj (X.face t 2))
    (LinearMap.pi fun s => LinearMap.proj (X.face (h.boundaryFace s).1.1 (h.boundaryFace s).1.2)))
    ∘ₗ seamFaces h

/-- The directions in which it does not decay: those of the gluing, and the dual variables. -/
def seamFlat : Submodule ℝ (SeamSpace h) :=
  (flatDirections Y).comap ((LinearMap.ker Y.faceForms).subtype ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
    LinearMap.fst ℝ _ _) ⊓ LinearMap.ker (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _)

/-- The face variables in terms of the chart across the seams. -/
theorem seamFaces_apply (y : LinearMap.ker Y.faceForms) (w p : h.Seam → ℝ) :
    seamFaces h ((y, w), p) = h.seamChart (y.1, w) :=
  rfl

/-- Without differences these are the face variables of the gluing. -/
theorem seamFaces_zero (y : LinearMap.ker Y.faceForms) (p : h.Seam → ℝ) :
    seamFaces h ((y, 0), p) = h.unglue (y.1, 0) := by
  rw [seamFaces_apply, h.seamChart_apply, map_zero, map_zero, sub_zero]

theorem seamPhase_apply (k x : SeamSpace h) :
    seamPhase h k x = phaseForm X (seamFaces h k) (seamFaces h x) + ∑ d, k.2 d * x.1.2 d :=
  rfl

theorem seamDecay_apply (x : SeamSpace h) :
    seamDecay h x = (X.shearVar (seamFaces h x),
      fun s => X.boundaryValues (seamFaces h x) (h.boundaryFace s)) :=
  rfl

theorem mem_seamFlat {x : SeamSpace h} :
    x ∈ seamFlat h ↔ x.1.1.1 ∈ flatDirections Y ∧ x.1.2 = 0 :=
  Iff.rfl

/-- There the arguments of the dilogarithms are those of the gluing. -/
theorem shearVar_unglue_zero (y : Y.Face → ℝ) (t : X.Tet) :
    X.shearVar (h.unglue (y, 0)) t = Y.shearVar y (e t) := by
  simp only [shearVar, h.unglue_zero_face]

/-- On the face variables of the gluing the phase is that of the gluing. -/
theorem phaseForm_unglue_zero (k y : Y.Face → ℝ) :
    phaseForm X (h.unglue (k, 0)) (h.unglue (y, 0)) = phaseForm Y k y := by
  rw [phaseForm_apply, phaseForm_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [h.unglue_zero_face, shearVar_unglue_zero, (h.1 t).1]

/-- The phase is nondegenerate where the gluing has no relative cocycles. -/
theorem isPhase_seam (hY : ∀ w : Y.Edge → ℤ, IsRelativeCocycle Y w → w = 0) :
    IsPhase (seamFlat h) (seamPhase h) (seamDecay h) where
  mem_iff := by
    rintro ⟨⟨y, w⟩, p⟩
    rw [mem_seamFlat]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, rfl : w = 0⟩
      refine ⟨?_, ?_⟩
      · rw [seamDecay_apply, seamFaces_zero]
        refine Prod.ext (funext fun t => ?_) (funext fun s => ?_)
        · exact (shearVar_unglue_zero h _ t).trans (congrFun h2 _)
        · exact (h.boundaryValues_unglue _ _ s).trans (congrFun h3 _)
      · rintro ⟨⟨k, v⟩, q⟩ ⟨-, rfl : v = 0⟩
        rw [seamPhase_apply, seamFaces_zero, seamFaces_zero, phaseForm_unglue_zero, phaseForm_apply]
        simp [h2]
    · rintro ⟨h1, h2⟩
      have hw : w = 0 := funext fun d => by
        classical
        have := h2 ((0, 0), Pi.single d 1) ((mem_seamFlat h).2 ⟨(flatDirections Y).zero_mem, rfl⟩)
        rw [seamPhase_apply, seamFaces_zero, show h.unglue (((0 : LinearMap.ker Y.faceForms) :
          Y.Face → ℝ), 0) = 0 from map_zero _] at this
        simpa [Pi.single_apply] using this
      subst hw
      rw [seamDecay_apply, seamFaces_zero] at h1
      refine ⟨⟨y.2, funext fun t => ?_, funext fun s => ?_⟩, rfl⟩
      · have : X.shearVar (h.unglue (y.1, 0)) (e.symm t) = 0 :=
          congrFun (congrArg Prod.fst h1) (e.symm t)
        rwa [shearVar_unglue_zero, Equiv.apply_symm_apply] at this
      · exact (h.boundaryValues_unglue _ _ s).symm.trans (congrFun (congrArg Prod.snd h1) s)
  eq_zero := by
    rintro ⟨⟨k, v⟩, p⟩ ⟨hk, rfl : v = 0⟩ h0
    have hk0 : k = 0 := Subtype.ext (eq_zero_of_phaseForm hY hk fun x hx => by
      have := h0 ((⟨x, hx⟩, 0), 0)
      rw [seamPhase_apply, seamFaces_zero, seamFaces_zero, phaseForm_unglue_zero] at this
      simpa using this)
    subst hk0
    have hp : p = 0 := funext fun d => by
      classical
      have := h0 ((0, Pi.single d 1), 0)
      rw [seamPhase_apply, seamFaces_zero, show h.unglue (((0 : LinearMap.ker Y.faceForms) :
        Y.Face → ℝ), 0) = 0 from map_zero _] at this
      simpa [Pi.single_apply] using this
    rw [hp]
    rfl

/-- The integrand of what is glued, with a test function of the boundary of the gluing and the
characters dual to the differences across the seams. -/
def seamIntegrand (b : ℂ) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (x : SeamSpace h) : ℂ :=
  α.integrand b (seamFaces h x) *
    φ (fun s => X.boundaryValues (seamFaces h x) (h.boundaryFace s)) *
      Complex.exp (2 * π * Complex.I * ((∑ d, x.2 d * x.1.2 d : ℝ) : ℂ))

/-- The characters do not change the modulus. -/
theorem norm_seamIntegrand (b : ℂ) (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (x : SeamSpace h) :
    ‖seamIntegrand h b φ x‖ = ‖α.integrand b (seamFaces h x) *
      φ (fun s => X.boundaryValues (seamFaces h x) (h.boundaryFace s))‖ := by
  rw [seamIntegrand, norm_mul _ (Complex.exp _), show 2 * π * Complex.I *
    ((∑ d, x.2 d * x.1.2 d : ℝ) : ℂ) = ((2 * π * ∑ d, x.2 d * x.1.2 d : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The integrand oscillates along the flat directions and decays fast otherwise. -/
theorem isOscillating_seamIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) :
    IsOscillating (seamFlat h) (seamPhase h) (seamDecay h) (seamIntegrand h b φ) where
  continuous := by
    have hc : Continuous (seamFaces h) := (seamFaces h).continuous_of_finiteDimensional
    have h1 : Continuous fun x =>
        φ (fun s => X.boundaryValues (seamFaces h x) (h.boundaryFace s)) :=
      φ.continuous.comp (continuous_pi fun s => (continuous_apply _).comp hc)
    refine (((α.continuous_integrand hQ hb).comp hc).mul h1).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))
    fun_prop
  apply_add := by
    rintro ⟨⟨k, v⟩, q⟩ ⟨⟨h1, h2, h3⟩, rfl : v = 0⟩ ⟨⟨y, w⟩, p⟩
    have hs : X.shearVar (seamFaces h ((k, 0), q)) = 0 := funext fun t => by
      rw [seamFaces_zero, shearVar_unglue_zero]
      exact congrFun h2 _
    have ho : ∀ s, X.boundaryValues (seamFaces h ((k, 0), q)) (h.boundaryFace s) = 0 := fun s => by
      rw [seamFaces_zero, h.boundaryValues_unglue]
      exact congrFun h3 s
    simp only [seamIntegrand]
    rw [map_add, integrand_add α hs, seamPhase_apply]
    have e1 : (fun s => X.boundaryValues (seamFaces h ((y, w), p) + seamFaces h ((k, 0), q))
        (h.boundaryFace s)) = fun s => X.boundaryValues (seamFaces h ((y, w), p))
          (h.boundaryFace s) := funext fun s => by
      have := ho s
      simp only [boundaryValues, Pi.add_apply] at this ⊢
      rw [this, add_zero]
    have e2 : ∑ d, (((y, w), p) + ((k, 0), q) : SeamSpace h).2 d *
        (((y, w), p) + ((k, 0), q) : SeamSpace h).1.2 d = ∑ d, p d * w d + ∑ d, q d * w d := by
      simp [add_mul, Finset.sum_add_distrib]
    rw [e1, e2, Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add, Complex.exp_add,
      Complex.exp_add]
    ring
  decay n := by
    obtain ⟨C, hC⟩ := exists_norm_integrand_mul_le hQ hb α φ n
    refine ⟨|C|, fun x => ?_⟩
    rw [norm_seamIntegrand, seamDecay_apply]
    refine (hC _ _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by simp)
    rw [Prod.norm_mk, add_assoc]
    exact add_le_add le_rfl (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

end StatementNotions
end
