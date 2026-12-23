/-
The complex tangencies of a pseudoconvex hypersurface of a complex surface.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Links3.Complex.SmoothDdc
import Canon.Lemmas.RefinedNotions.SteinSurface.Basic
import Canon.Lemmas.RefinedNotions.SteinSurface.Frames

/-!
# Contact levels

The field of complex tangencies of a level of a function on a complex surface is a positive contact
structure exactly if the Levi form of the function is positive on it.

## Main definitions and results

* `RefinedNotions.exists_contMDiff_smul_eq`: one-forms with the same kernels are proportional.
* `RefinedNotions.tangencyForm f j`: the form `-df ∘ i` on a manifold mapped to the surface.
* `RefinedNotions.IsRegularLevel.isContactForm_iff`: this form is a contact form on a level exactly if
  the level is strictly pseudoconvex.
* `RefinedNotions.IsRegularLevel.exists_isContactForm_iff`: the same for the field of its kernels.
-/

open scoped Manifold ContDiff Topology
open Set Module Manifold3 Filter

noncomputable section

namespace RefinedNotions

section Proportional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {α β : (y : N) → TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ}

/-- If the kernel of a linear form is contained in that of another, the second is a multiple. -/
theorem apply_eq_div_mul {a b : E [⋀^Fin 1]→L[ℝ] ℝ}
    (h : ∀ v, a (fun _ => v) = 0 → b (fun _ => v) = 0) {w : E} (hw : a (fun _ => w) ≠ 0) (v : E) :
    b (fun _ => v) = b (fun _ => w) / a (fun _ => w) * a (fun _ => v) := by
  let L : (E [⋀^Fin 1]→L[ℝ] ℝ) → E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm
  have hL : ∀ c u, L c u = c fun _ => u := fun c u => rfl
  have h1 := h (v - (a (fun _ => v) / a (fun _ => w)) • w) (by
    rw [← hL, map_sub, map_smul, smul_eq_mul, hL, hL, div_mul_cancel₀ _ hw, sub_self])
  rw [← hL, map_sub, map_smul, smul_eq_mul, hL, hL, sub_eq_zero] at h1
  rw [h1]
  ring

/-- Two smooth one-forms with the same kernel at every point, without zeros, differ by a smooth
function without zeros. -/
theorem exists_contMDiff_smul_eq (hα : Manifold.IsSmoothForm I α) (hβ : Manifold.IsSmoothForm I β)
    (h0 : ∀ y, ∃ v : TangentSpace I y, α y (fun _ => v) ≠ 0)
    (h : ∀ y (v : TangentSpace I y), β y (fun _ => v) = 0 ↔ α y (fun _ => v) = 0) :
    ∃ g : N → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y, g y ≠ 0) ∧ β = fun y => g y • α y := by
  choose v hv using h0
  have key : ∀ y (w w' : TangentSpace I y), α y (fun _ => w) ≠ 0 →
      β y (fun _ => w') = β y (fun _ => w) / α y (fun _ => w) * α y (fun _ => w') :=
    fun y w w' hw => apply_eq_div_mul (E := E) (fun u => (h y u).2) hw w'
  refine ⟨fun y => β y (fun _ => v y) / α y (fun _ => v y), fun x => ?_, fun y => ?_, ?_⟩
  · let e : E := v x
    let F : ((y : N) → TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ) → N → ℝ := fun η y =>
      Manifold.formInChartB I x η (extChartAt I x y) fun _ => e
    have hF : ∀ η, Manifold.IsSmoothForm I η → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (F η) x := fun η hη => by
      have h1 : ContDiffAt ℝ ∞ (fun z => Manifold.formInChartB I x η z fun _ => e)
          (extChartAt I x x) :=
        (ContinuousAlternatingMap.apply ℝ E ℝ fun _ : Fin 1 => e).contDiff.contDiffAt.comp _
          ((hη x).contDiffAt (extChartAt_target_mem_nhds x))
      exact h1.contMDiffAt.comp x contMDiffAt_extChartAt
    have hFx : ∀ η, F η x = η x fun _ => v x := fun η => Manifold.formInChart_self x η _
    have hne : F α x ≠ 0 := (hFx α).trans_ne (hv x)
    refine ((hF β hβ).div₀ (hF α hα) hne).congr_of_eventuallyEq ?_
    filter_upwards [(hF α hα).continuousAt.eventually_ne hne,
      extChartAt_source_mem_nhds (I := I) x] with y hy hys
    have hFy : ∀ η, F η y = η y fun _ => tangentCoordChange I x y y e := fun η => by
      have h1 : ∀ z : N, z = y → (η z fun _ => tangentCoordChange I x z z e) =
          η y fun _ => tangentCoordChange I x y y e := by
        rintro z rfl
        rfl
      exact h1 _ ((extChartAt I x).left_inv hys)
    rw [Pi.div_apply, hFy, hFy]
    rw [hFy] at hy
    rw [key y _ (v y) hy, mul_div_assoc, div_self (hv y), mul_one]
  · exact div_ne_zero (fun h1 => hv y ((h y _).1 h1)) (hv y)
  · funext y
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw : w = fun _ => w 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [hw]
    exact key y (v y) (w 0) (hv y)

end Proportional

section Contact

open Published3 Published3.ComplexForm GaugeAnalysis.ContactExistence

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {f : V → ℝ} {t : ℝ} {o : Manifold.Orientation (𝓡 3) N} {j : N → V}

/-- The two-form `dd^c f` on a vector and its multiple by `i` is the Levi form in the chart. -/
theorem ddc_apply_smul {x : V} (hf : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f x) (v : ℂ × ℂ) :
    ddc (ℂ × ℂ) f x ![v, Complex.I • v] =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) v v +
        fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x)
          (Complex.I • v) (Complex.I • v) := by
  have hf2 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) 2 f x := hf.of_le (by norm_cast)
  have h1 : ContDiffAt ℝ 2 (f ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) :=
    contDiffAt_chart hf2
  have h2 : ddc (ℂ × ℂ) f x = ddc (X := ℂ × ℂ) (ℂ × ℂ) (f ∘ (chartAt (ℂ × ℂ) x).symm)
      (chartAt (ℂ × ℂ) x x) := extDeriv_dc_eq_chart (eventually_mdifferentiableAt hf2)
  refine (congrArg (fun η : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ => η ![v, Complex.I • v]) h2).trans ?_
  refine (extDeriv_dc_apply h1 v (Complex.I • v)).trans ?_
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, sub_neg_eq_add, add_comm]

/-- The one-form `-df ∘ i` of a function on a complex surface, restricted to a manifold that is
mapped to it. -/
def tangencyForm (f : V → ℝ) (j : N → V) : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j (dc (ofFunction f))

omit [IsManifold (𝓡 3) ∞ N] in
/-- The value of the form `-df ∘ i`. -/
theorem tangencyForm_apply (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) (y : N)
    (v : TangentSpace (𝓡 3) y) : tangencyForm f j y ![v] =
      -(show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (j y)
        (Complex.I • (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y v))) := by
  refine Eq.trans ?_ (dc_apply (hf.mdifferentiableAt (by simp)) _)
  refine congrArg (dc (ofFunction f) (j y)) (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  rfl

/-- The form `-df ∘ i` on a manifold mapped to the surface is smooth. -/
theorem isSmoothForm_tangencyForm (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hj : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ j) :
    Manifold.IsSmoothForm (𝓡 3) (tangencyForm f j) :=
  (Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => contDiffWithinAt_dc (hf x)).pullback hj

/-- The differential of the form `-df ∘ i` is the restriction of `dd^c f`. -/
theorem extDeriv_tangencyForm (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hj : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ j) (y : N) (v w : TangentSpace (𝓡 3) y) :
    Manifold.extDeriv (𝓡 3) (tangencyForm f j) y ![v, w] =
      ddc (ℂ × ℂ) f (j y) ![(mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y v : ℂ × ℂ),
        (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y w : ℂ × ℂ)] := by
  rw [tangencyForm, Manifold.extDeriv_pullback_apply (Eventually.of_forall fun x => hj x)
    ((differentiableAt_formInChart_dc ((hf (j y)).of_le (by norm_cast)))
      |>.differentiableWithinAt)]
  refine congrArg (ddc (ℂ × ℂ) f (j y)) (funext fun i => ?_)
  fin_cases i <;> rfl

omit [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- The Levi form is Hermitian: on a complex multiple it is multiplied by the square of the norm. -/
theorem levi_apply_smul {A : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ} (hA : ∀ v w, A v w = A w v) (μ : ℂ)
    (u : ℂ × ℂ) : A (μ • u) (μ • u) + A (Complex.I • μ • u) (Complex.I • μ • u) =
      Complex.normSq μ * (A u u + A (Complex.I • u) (Complex.I • u)) := by
  have h1 : μ • u = μ.re • u + μ.im • Complex.I • u := by
    conv_lhs => rw [← Complex.re_add_im μ, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : Complex.I • μ • u = μ.re • Complex.I • u - μ.im • u := by
    rw [h1, smul_add, smul_comm Complex.I, smul_comm Complex.I, smul_smul Complex.I Complex.I,
      Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
  rw [h2, h1]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [hA (Complex.I • u) u, Complex.normSq_apply]
  ring

/-- **Contact levels are the pseudoconvex ones.**  On the level of a function, with the orientation
of the boundary, the form `-df ∘ i` is a positive contact form exactly if the level is strictly
pseudoconvex at every point. -/
theorem IsRegularLevel.isContactForm_iff (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hj : IsRegularLevel f t o j) :
    IsContactForm o (tangencyForm f j) ↔ ∀ y, IsPseudoconvexAt f (j y) := by
  rw [GaugeAnalysis.ContactExistence.isContactForm_iff,
    and_iff_right (isSmoothForm_tangencyForm hf hj.contMDiff)]
  refine forall_congr' fun y => ?_
  have hy : f (j y) = t ∧ mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (j y) ≠ 0 :=
    hj.range_eq.le (mem_range_self y)
  let φ : ℂ × ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (j y)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y
  have hφD : ∀ v, φ (D v) = 0 := fun v => by
    have h1 := mfderiv_comp y (hf.mdifferentiableAt (by simp))
      (hj.contMDiff.mdifferentiableAt (by simp))
    rw [show f ∘ j = fun _ => t from
      funext fun z => (hj.range_eq.le (mem_range_self z)).1, mfderiv_const] at h1
    exact (DFunLike.congr_fun h1 v).symm
  obtain ⟨n, u, b, hn, hin, hu0, hu, hiu, hnu, hspan, hb⟩ :=
    exists_complexFrame (φ := φ) hy.2 (D := D) (hj.injective_mfderiv y) hφD
  have hbo : b.orientation = o.toFun y := by
    refine orientation_eq_of_isPositiveFrame (φ := φ) (D := D)
      (fun b' hb' => hj.isBoundaryFrame y b' hb') (n := n) (hn ▸ one_pos) ?_
    rw [hb]
    exact isPositiveFrame_complex hnu
  have hvol : contactVolume (tangencyForm f j) y (frame b) =
      ddc (ℂ × ℂ) f (j y) ![u, Complex.I • u] := by
    let e : Fin 3 → TangentSpace (𝓡 3) y := frame b
    have he : frame b = ![e 0, e 1, e 2] := by funext i; fin_cases i <;> rfl
    have h0 : D (e 0) = Complex.I • n := congrFun hb 0
    have h1 : D (e 1) = u := congrFun hb 1
    have h2 : D (e 2) = Complex.I • u := congrFun hb 2
    have hval : ∀ v, tangencyForm f j y ![v] = -φ (Complex.I • D v) := fun v =>
      tangencyForm_apply hf y v
    have hi : ∀ w : ℂ × ℂ, φ (Complex.I • Complex.I • w) = -φ w := fun w => by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    have hv0 : tangencyForm f j y ![e 0] = 1 := by rw [hval, h0, hi, hn, neg_neg]
    have hv1 : tangencyForm f j y ![e 1] = 0 := by rw [hval, h1, hiu, neg_zero]
    have hv2 : tangencyForm f j y ![e 2] = 0 := by rw [hval, h2, hi, hu, neg_zero, neg_zero]
    have hd : Manifold.extDeriv (𝓡 3) (tangencyForm f j) y ![e 1, e 2] =
        ddc (ℂ × ℂ) f (j y) ![u, Complex.I • u] :=
      (extDeriv_tangencyForm hf hj.contMDiff y (e 1) (e 2)).trans
        (congrArg₂ (fun v w : ℂ × ℂ => ddc (ℂ × ℂ) f (j y) ![v, w]) h1 h2)
    rw [he, contactVolume, Manifold.wedgeOne_apply_two, hv0, hv1, hv2, hd]
    simp
  rw [isPositiveAt_iff _ hbo, hvol, ddc_apply_smul (hf (j y))]
  refine ⟨fun h v hv hφ hφ' => ?_, fun h => h u hu0 hu hiu⟩
  obtain ⟨μ, rfl⟩ := hspan v hφ hφ'
  have h2 : ContDiffAt ℝ 2 (f ∘ (chartAt (ℂ × ℂ) (j y)).symm) (chartAt (ℂ × ℂ) (j y) (j y)) :=
    contDiffAt_chart ((hf (j y)).of_le (by norm_cast))
  rw [levi_apply_smul fun v w => (h2.isSymmSndFDerivAt (by simp)) v w]
  exact mul_pos (Complex.normSq_pos.2 fun h0 => hv (by rw [h0, zero_smul])) h

omit [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- A multiple of a positive contact form by a function without zeros is a positive contact form. -/
theorem isContactForm_smul {β : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : IsContactForm o β) {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (h0 : ∀ y, g y ≠ 0) :
    IsContactForm o fun y => g y • β y := by
  refine ⟨hβ.1.fun_smul hg, fun x b hb => ?_⟩
  have hp := hβ.2 x b hb
  let e := fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
  rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0, e 1, e 2] by
    funext i; fin_cases i <;> rfl, Manifold.wedgeOne_apply_two] at hp ⊢
  rw [Manifold.extDeriv_fun_smul hg hβ.1]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_one,
    ContinuousLinearMap.mul_apply', smul_eq_mul] at hp ⊢
  exact lt_of_lt_of_eq (mul_pos (mul_self_pos.2 (h0 x)) hp) (by ring)

/-- **The field of complex tangencies of a level is a positive contact structure**, for the
orientation of the boundary, exactly if the level is strictly pseudoconvex at every point. -/
theorem IsRegularLevel.exists_isContactForm_iff (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hj : IsRegularLevel f t o j) :
    (∃ β : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ, IsContactForm o β ∧
      ∀ y (v : TangentSpace (𝓡 3) y), β y (fun _ => v) = 0 ↔
        (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (j y)
          (Complex.I • (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y v))) = 0) ↔
      ∀ y, IsPseudoconvexAt f (j y) := by
  have hval : ∀ y (v : TangentSpace (𝓡 3) y), tangencyForm f j y (fun _ => v) =
      -(show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (j y)
        (Complex.I • (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) j y v))) := fun y v =>
    (congrArg (tangencyForm f j y) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)).trans
      (tangencyForm_apply hf y v)
  rw [← hj.isContactForm_iff hf]
  refine ⟨fun ⟨β, hβ, h⟩ => ?_, fun h => ⟨_, h, fun y v => by rw [hval, neg_eq_zero]⟩⟩
  have hne : ∀ y, ∃ v : TangentSpace (𝓡 3) y, β y (fun _ => v) ≠ 0 := fun y => by
    by_contra! h0
    obtain ⟨b, hb⟩ := exists_positive_basis o y
    have h1 := hβ.2 y b hb
    let e := fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
    have h2 : ∀ v, β y ![v] = 0 := fun v =>
      (congrArg (β y) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)).trans (h0 v)
    rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0, e 1, e 2] by
      funext i; fin_cases i <;> rfl, Manifold.wedgeOne_apply_two, h2, h2, h2] at h1
    simp at h1
  obtain ⟨g, hg, hg0, he⟩ := exists_contMDiff_smul_eq hβ.1
    (isSmoothForm_tangencyForm hf hj.contMDiff) hne fun y v => by rw [hval, neg_eq_zero, h]
  rw [he]
  exact isContactForm_smul hβ hg hg0

end Contact

end RefinedNotions
