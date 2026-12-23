/-
The explicit field along a curve and the half turn about a line of zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatCalculus
import Canon.Lemmas.SeibergWitten.ZeroLine.FlatLine
import Canon.Lemmas.SeibergWitten.ZeroLine.HarmonicPair

/-!
# The explicit field and the half turn

Near a line of zeros the perturbation has the symmetry of the half turn about the line, in flat
coordinates. Where it has no zeros, the explicit field along a curve that is defined by a constant
spinor has the same symmetry, and so has its curvature.

## Main result

* `SeibergWitten.ZeroLine.halfTurn_start`: the half turn of the explicit field.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The profile at the distance from the zeros of a section is smooth, and its derivative. -/
private theorem contDiffAt_profile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ ρ : ℝ}
    {g : ℂ → ℝ} (hg : IsProfile κ g) (hρ : 0 < ρ) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {V : E → Fin 3 → ℝ} {σ : E → ℍ[ℝ]} {p : E} (hV : ContDiffAt ℝ ∞ V p)
    (hσ : ContDiffAt ℝ ∞ σ p)
    (h : ∀ᶠ q in 𝓝 p, V q ⬝ᵥ V q = 1 ∧ imQ (V q) * σ q = σ q * imQ n) :
    ContDiffAt ℝ ∞ (fun q => g (ρ * ‖σ q‖ : ℝ)) p ∧
      ContDiffAt ℝ ∞ (fun q => VortexSurface.slope g (ρ * ‖σ q‖) • σ q) p := by
  obtain ⟨x, hx⟩ := exists_alphaPart_ne_zero (V p) n
  have hV' : ContDiffAt ℝ ∞ (fun q => imQ (V q)) p := imQCLM.contDiff.contDiffAt.comp p hV
  have hα : ContDiffAt ℝ ∞ (fun q => alphaPart (V q) n x) p := by
    unfold alphaPart
    fun_prop
  have hτ : ContDiffAt ℝ ∞ (fun q => ‖alphaPart (V q) n x‖⁻¹ • alphaPart (V q) n x) p :=
    ((hα.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul hα
  set τ : E → ℍ[ℝ] := fun q => ‖alphaPart (V q) n x‖⁻¹ • alphaPart (V q) n x with hτ'
  have hz1 : ContDiffAt ℝ ∞ (fun q => σ q * star (τ q)) p :=
    hσ.mul (starQuaternionCLM.contDiff.contDiffAt.comp p hτ)
  have hz2 : ContDiffAt ℝ ∞ (fun q => (σ q * star (τ q)).re) p := by
    have h2 (q : ℍ[ℝ]) : q.re = innerSL ℝ (1 : ℍ[ℝ]) q := by simp [Quaternion.inner_def]
    simp only [h2]
    exact (innerSL ℝ (1 : ℍ[ℝ])).contDiff.contDiffAt.comp p hz1
  have hz3 : ContDiffAt ℝ ∞ (fun q => ⟪σ q * star (τ q), imQ (V q)⟫) p := hz1.inner ℝ hV'
  set ζ : E → ℂ := fun q => ⟨(σ q * star (τ q)).re, ⟪σ q * star (τ q), imQ (V q)⟫⟩ with hζ'
  have hζ : ContDiffAt ℝ ∞ ζ p :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.contDiffAt.comp p
      (hz2.prodMk hz3)
  have h1 : ∀ᶠ q in 𝓝 p, σ q = (ζ q).re • τ q + (ζ q).im • (τ q * imQ n) ∧ ‖ζ q‖ = ‖σ q‖ := by
    filter_upwards [h, hα.continuousAt.eventually_ne hx] with q hq hq'
    have h2 : ‖τ q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hq'
    have h3 : imQ (V q) * τ q = τ q * imQ n := by
      rw [hτ', mul_smul_comm, imQ_mul_alphaPart hq.1 hn, smul_mul_assoc]
    obtain ⟨h4, h5⟩ := norm_sq_smul_eq hq.1 h3 hq.2
    rw [h2, one_pow, one_smul] at h4
    refine ⟨h4, ?_⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    rw [h2, mul_one] at h5
    linarith
  have h2 : ContDiff ℝ ∞ fun z : ℂ => g (ρ • z) := hg.contDiff.comp (by fun_prop)
  constructor
  · refine (h2.contDiffAt.comp p hζ).congr_of_eventuallyEq ?_
    filter_upwards [h1] with q hq
    refine hg.eq_of_norm_eq _ _ ?_
    simp [hq.2]
  · have h3 (w : ℂ) : ContDiffAt ℝ ∞ (fun q => ρ⁻¹ * fderiv ℝ g (ρ • ζ q) w) p := by
      have h2 : ContDiff ℝ ∞ fun z : ℂ => ρ⁻¹ * fderiv ℝ g (ρ • z) w :=
        contDiff_const.mul (((hg.contDiff.fderiv_right (m := ∞) (by simp)).comp
          (contDiff_const_smul ρ)).clm_apply contDiff_const)
      exact h2.contDiffAt.comp p hζ
    refine (((h3 1).smul hτ).add ((h3 I).smul (hτ.mul (contDiffAt_const (c := imQ n))))
      ).congr_of_eventuallyEq ?_
    filter_upwards [h1] with q hq
    have h4 (w : ℂ) : ρ⁻¹ * fderiv ℝ g (ρ • ζ q) w =
        VortexSurface.slope g (ρ * ‖σ q‖) * ⟪ζ q, w⟫ := by
      rw [hg.fderiv_eq, norm_smul, Real.norm_of_nonneg hρ.le, hq.2, real_inner_smul_left]
      field_simp
    simp only [Pi.smul_apply', h4]
    nth_rw 2 [hq.1]
    simp [Complex.inner, smul_smul]

/-- Derivatives and the half turn. -/
private theorem fderiv_turn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : ℝ × ℂ → W}
    (M : W →L[ℝ] W) {p : ℝ × ℂ} (hG : DifferentiableAt ℝ G p)
    (h : ∀ᶠ q : ℝ × ℂ in 𝓝 p, G (q.1, -q.2) = M (G q)) :
    fderiv ℝ G (p.1, -p.2) (1, 0) = M (fderiv ℝ G p (1, 0)) ∧
      ∀ z, fderiv ℝ G (p.1, -p.2) (0, z) = -M (fderiv ℝ G p (0, z)) := by
  let T : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have h1 : fderiv ℝ (G ∘ T) p = (fderiv ℝ G (T p)).comp (T : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) :=
    T.comp_right_fderiv
  have h2 : fderiv ℝ (G ∘ T) p = M.comp (fderiv ℝ G p) := by
    rw [← M.fderiv (x := G p), ← fderiv_comp p M.differentiableAt hG]
    exact EventuallyEq.fderiv_eq h
  have h3 (w : ℝ × ℂ) : fderiv ℝ G (p.1, -p.2) (w.1, -w.2) = M (fderiv ℝ G p w) :=
    congrArg (fun L : ℝ × ℂ →L[ℝ] W => L w) (h1.symm.trans h2)
  refine ⟨by simpa using h3 (1, 0), fun z => ?_⟩
  rw [← map_neg, ← map_neg, ← h3]
  simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The connection of a vortex that does not depend on the time, and the half turn. -/
private theorem turn_vortexForm {κ ρ : ℝ} {g : ℂ → ℝ} (hg : IsProfile κ g) (hρ : 0 < ρ)
    {v m n : Fin 3 → ℝ} {D S : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f)
    (hn : ∀ q ∈ D, direction he u (f q) = n) (hn1 : n ⬝ᵥ n = 1) (hS : IsOpen S) (hSD : S ⊆ D)
    (hSt : ∀ q ∈ S, (q.1, -q.2) ∈ S) {V : ℝ × ℂ → Fin 3 → ℝ} {N : ℝ × ℂ → ℝ} {X : ℝ × ℂ → ℍ[ℝ]}
    (hV : ContDiffOn ℝ ∞ V S) (hN : ContDiffOn ℝ ∞ N S) (hX : ContDiffOn ℝ ∞ X S)
    (hVS : ∀ q ∈ S, V q ⬝ᵥ V q = 1 ∧ imQ (V q) * X q = X q * imQ n ∧
      imQ (V (q.1, -q.2)) = -(imQ v * imQ (V q) * imQ v))
    (hNS : ∀ q ∈ S, 0 < N q ∧ N (q.1, -q.2) = N q)
    (hXS : ∀ q ∈ S, X (q.1, -q.2) = imQ v * X q * imQ n)
    {v' : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ} {σ P : ℝ → Y → ℍ[ℝ]}
    (h : ∀ s, ∀ q ∈ S, v' s (f q) = V q ∧ l s (f q) = N q ∧ σ s (f q) = X q ∧ P s (f q) = 0)
    {A : ℝ → Y → ℍ[ℝ]}
    (hA : A = fun s y => vortexForm he u v' g ρ P σ s y + strengthForm e v' l s y) (s : ℝ)
    {p : ℝ × ℂ} (hp : p ∈ S) : A s (f (p.1, -p.2)) = -(imQ v * A s (f p) * imQ v) ∧
      pathCurvature he u A s (f (p.1, -p.2)) = -(imQ v * pathCurvature he u A s (f p) * imQ v) := by
  have hvv : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self hf.dotProduct_line
  have hnn : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn1
  have hvm : imQ m * imQ v = -(imQ v * imQ m) := by
    rw [hf.imQ_mul_imQ, imQ_mul_imQ_eq, dotProduct_comm, hf.dotProduct_eq_zero,
      ← cross_anticomm v m]
    ext <;> simp [-cross_anticomm, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  let G (q : ℝ × ℂ) : ℝ := g (ρ * ‖X q‖ : ℝ)
  let R (q : ℝ × ℂ) : ℝ := Real.log (N q)
  -- everything is smooth
  have hS' {q : ℝ × ℂ} (hq : q ∈ S) : S ∈ 𝓝 q := hS.mem_nhds hq
  have hprof {q : ℝ × ℂ} (hq : q ∈ S) := contDiffAt_profile hg hρ hn1 (hV.contDiffAt (hS' hq))
    (hX.contDiffAt (hS' hq)) (eventually_of_mem (hS' hq) fun r hr => ⟨(hVS r hr).1, (hVS r hr).2.1⟩)
  have hR : ContDiffOn ℝ ∞ R S := hN.log fun q hq => (hNS q hq).1.ne'
  -- the connection in the coordinates
  let grad (H : ℝ × ℂ → ℝ) (q : ℝ × ℂ) : ℍ[ℝ] := fderiv ℝ H q (1, 0) • imQ v +
    fderiv ℝ H q (0, 1) • imQ m + fderiv ℝ H q (0, I) • (imQ v * imQ m)
  let d (q : ℝ × ℂ) : ℍ[ℝ] := -(imQ v * fderiv ℝ X q (1, 0) + imQ m * fderiv ℝ X q (0, 1) +
    imQ v * imQ m * fderiv ℝ X q (0, I))
  let a (q : ℝ × ℂ) : ℍ[ℝ] := 2 * (imQ (V q) * grad G q) - (2 * ρ ^ 2) •
    (VortexSurface.slope g (ρ * ‖X q‖) • X q * imQ n * star (d q)) + imQ (V q) * grad R q
  have hgrad {H : ℝ × ℂ → ℝ} {k : ℝ → Y → ℝ} (hk : ∀ s, ∀ q ∈ S, k s (f q) = H q) (s : ℝ)
      {q : ℝ × ℂ} (hq : q ∈ S) (hH : ContDiffAt ℝ ∞ H q) : pathGradient e k s (f q) = grad H q := by
    have h1 : (fun q => k s (f q)) =ᶠ[𝓝 q] H := eventually_of_mem (hS' hq) (hk s)
    have h2 := hf.pathGradient_apply (g := k) (t := s) (hSD hq) (hf.mdifferentiableAt (he := he)
      (hSD hq) ((hH.differentiableAt (by simp)).congr_of_eventuallyEq h1))
    rw [h2, h1.fderiv_eq]
    simp [hk _ q hq, grad]
  have hdirac (s : ℝ) {q : ℝ × ℂ} (hq : q ∈ S) : pathDirac he u P σ s (f q) = d q := by
    have h1 : (fun q => σ s (f q)) =ᶠ[𝓝 q] X :=
      eventually_of_mem (hS' hq) fun r hr => (h s r hr).2.2.1
    have h2 := hf.pathDirac_apply (φ := σ) (t := s) (hSD hq) hn (hf.mdifferentiableAt (he := he)
      (hSD hq) (((hX.contDiffAt (hS' hq)).differentiableAt (by simp)).congr_of_eventuallyEq h1))
    have h3 : pathDirac he u P σ s (f q) = pathDirac he u 0 σ s (f q) := by
      simp [pathDirac, (h s q hq).2.2.2]
    rw [h3, h2, h1.fderiv_eq]
    simp [(h _ q hq).2.2.1, d]
  have hAa (s : ℝ) {q : ℝ × ℂ} (hq : q ∈ S) : A s (f q) = a q := by
    obtain ⟨h1, h2, h3, h4⟩ := h s q hq
    rw [hA]
    simp only [vortexForm, strengthForm, h1, h3, h4, zero_add, hn q (hSD hq), hdirac s hq]
    rw [hgrad (H := G) (fun s r hr => by simp [G, (h s r hr).2.2.1]) s hq (hprof hq).1,
      hgrad (H := R) (fun s r hr => by simp [R, (h s r hr).2.1]) s hq (hR.contDiffAt (hS' hq))]
    simp only [a, smul_mul_assoc, smul_smul]
  have ha {q : ℝ × ℂ} (hq : q ∈ S) : DifferentiableAt ℝ a q := by
    have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {H : ℝ × ℂ → W}
        (hH : ContDiffAt ℝ ∞ H q) (w : ℝ × ℂ) : DifferentiableAt ℝ (fun q => fderiv ℝ H q w) q :=
      ((hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have h2 {H : ℝ × ℂ → ℝ} (hH : ContDiffAt ℝ ∞ H q) : DifferentiableAt ℝ (grad H) q := by
      exact (((h1 hH _).smul_const _).add ((h1 hH _).smul_const _)).add ((h1 hH _).smul_const _)
    have h3 := h1 (hX.contDiffAt (hS' hq))
    have h4 : DifferentiableAt ℝ d q :=
      ((((h3 _).const_mul _).add ((h3 _).const_mul _)).add ((h3 _).const_mul _)).neg
    have h5 : DifferentiableAt ℝ (fun q => imQ (V q)) q :=
      imQCLM.differentiableAt.comp q ((hV.contDiffAt (hS' hq)).differentiableAt (by simp))
    have h6 := (hprof hq).2.differentiableAt (by simp)
    exact (((h5.mul (h2 (hprof hq).1)).const_mul 2).sub (((h6.mul_const (imQ n)).mul
      (starQuaternionCLM.differentiableAt.comp q h4)).const_smul (2 * ρ ^ 2))).add
        (h5.mul (h2 (hR.contDiffAt (hS' hq))))
  have e1 (x : ℍ[ℝ]) : imQ v * (imQ v * x) = -x := by rw [← mul_assoc, hvv, neg_one_mul]
  have e2 (x : ℍ[ℝ]) : imQ n * (imQ n * x) = -x := by rw [← mul_assoc, hnn, neg_one_mul]
  have e3 (x : ℍ[ℝ]) : imQ m * (imQ v * x) = -(imQ v * (imQ m * x)) := by
    rw [← mul_assoc, hvm, neg_mul, mul_assoc]
  have hat {q : ℝ × ℂ} (hq : q ∈ S) : a (q.1, -q.2) = -(imQ v * a q * imQ v) := by
    have h1 {H : ℝ × ℂ → ℝ} (hH : ContDiffAt ℝ ∞ H q) (h : ∀ r ∈ S, H (r.1, -r.2) = H r) :
        grad H (q.1, -q.2) = -(imQ v * grad H q * imQ v) := by
      obtain ⟨h2, h3⟩ := fderiv_turn (ContinuousLinearMap.id ℝ ℝ) (hH.differentiableAt (by simp))
        (eventually_of_mem (hS' hq) h)
      simp only [grad, h2, h3, ContinuousLinearMap.id_apply, mul_add, add_mul, mul_smul_comm,
        smul_mul_assoc, mul_assoc, e1, hvv, hvm, mul_neg, neg_mul, one_mul, neg_neg]
      module
    have h2 : d (q.1, -q.2) = imQ v * d q * imQ n := by
      obtain ⟨h2, h3⟩ := fderiv_turn (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (imQ v) (imQ n))
        ((hX.contDiffAt (hS' hq)).differentiableAt (by simp)) (eventually_of_mem (hS' hq) hXS)
      simp only [d, h2, h3, ContinuousLinearMap.mulLeftRight_apply, mul_add, add_mul, mul_neg,
        neg_mul, mul_assoc, e1, e3]
      abel
    have h4 : grad G (q.1, -q.2) = -(imQ v * grad G q * imQ v) := h1 (hprof hq).1 fun r hr => by
      simp only [G, hXS r hr, norm_mul, norm_imQ hf.dotProduct_line, norm_imQ hn1, one_mul, mul_one]
    have h5 : grad R (q.1, -q.2) = -(imQ v * grad R q * imQ v) :=
      h1 (hR.contDiffAt (hS' hq)) fun r hr => by simp only [R, (hNS r hr).2]
    simp only [a, h2, h4, h5, (hVS q hq).2.2, hXS q hq, norm_mul, norm_imQ hf.dotProduct_line,
      norm_imQ hn1, one_mul, mul_one, star_mul, star_imQ, mul_assoc, mul_neg, neg_mul, neg_neg, e1,
      e2, two_mul, mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  have hp' := hSt p hp
  refine ⟨by rw [hAa s hp', hAa s hp, hat hp], ?_⟩
  have hcurv {q : ℝ × ℂ} (hq : q ∈ S) : pathCurvature he u A s (f q) =
      -(imQ v * star (fderiv ℝ a q (1, 0)) + imQ m * star (fderiv ℝ a q (0, 1)) +
        imQ v * imQ m * star (fderiv ℝ a q (0, I))).im := by
    have h1 : (fun q => A s (f q)) =ᶠ[𝓝 q] a := eventually_of_mem (hS' hq) fun r hr => hAa s hr
    rw [hf.pathCurvature_apply (hSD hq) hn (hf.mdifferentiableAt_of_steady (he := he) (hSD hq)
      (eventually_of_mem (hS' hq) fun r hr s => hAa s hr) (ha hq) s), h1.fderiv_eq]
    simp [hAa _ hq]
  obtain ⟨h2, h3⟩ := fderiv_turn (-ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (imQ v) (imQ v))
    (ha hp) (eventually_of_mem (hS' hp) fun r hr => hat hr)
  have him (x : ℍ[ℝ]) : (-(imQ v * x * imQ v)).im = -(imQ v * x.im * imQ v) := by
    have h4 : (-(imQ v * x.im * imQ v)).re = 0 := by
      simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    have h5 : -(imQ v * x * imQ v) = (x.re : ℍ[ℝ]) + -(imQ v * x.im * imQ v) := by
      nth_rw 1 [← Quaternion.re_add_im x]
      rw [mul_add, add_mul, neg_add, ← Quaternion.coe_commutes, mul_assoc, hvv, mul_neg_one,
        neg_neg]
    rw [h5, Quaternion.im_add, Quaternion.im_coe, zero_add, ← Quaternion.re_add_im (-(_ * _)), h4]
    simp
  rw [hcurv hp, hcurv hp', h2, h3, h3, mul_neg, neg_mul, neg_inj, ← neg_inj, ← him]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, star_neg, star_mul, star_imQ,
    mul_neg, neg_mul, neg_neg, mul_assoc, mul_add, add_mul, e1, e3, neg_add]

/-- The perturbation is smooth in the coordinates. -/
theorem contDiff_field {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (v m : Fin 3 → ℝ) (μ : ℂ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => c q.1 • v + (2 * I * acrossField c μ q).re • m +
      (2 * I * acrossField c μ q).im • (v ⨯₃ m) := by
  have h1 : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have h2 : ContDiff ℝ ∞ fun q => 2 * I * acrossField c μ q :=
    contDiff_const.mul ((contDiff_const.mul (conjCLE.contDiff.comp contDiff_snd)).add
      (contDiff_const.mul (ofRealCLM.contDiff.comp
        ((h1.comp contDiff_fst).mul (reCLM.contDiff.comp contDiff_snd)))))
  exact (((hc.comp contDiff_fst).smul contDiff_const).add
    ((reCLM.contDiff.comp h2).smul contDiff_const)).add
      ((imCLM.contDiff.comp h2).smul contDiff_const)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The half turn of the perturbation. -/
theorem _root_.SeibergWitten.VortexSurface.IsFlatRegion.imQ_field_neg {v m : Fin 3 → ℝ}
    {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} (hf : IsFlatRegion e v m D f) (c : ℝ → ℝ) (μ : ℂ)
    (q : ℝ × ℂ) :
    let K (q : ℝ × ℂ) : Fin 3 → ℝ := c q.1 • v + (2 * I * acrossField c μ q).re • m +
      (2 * I * acrossField c μ q).im • (v ⨯₃ m)
    imQ (K (q.1, -q.2)) = -(imQ v * imQ (K q) * imQ v) := by
  have hvv : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self hf.dotProduct_line
  have e1 (x : ℍ[ℝ]) : imQ v * (imQ v * x) = -x := by rw [← mul_assoc, hvv, neg_one_mul]
  have h1 (a b c : ℝ) : imQ (a • v + b • m + c • (v ⨯₃ m)) =
      a • imQ v + b • imQ m + c • (imQ v * imQ m) := by
    rw [hf.imQ_mul_imQ]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h2 : acrossField c μ (q.1, -q.2) = -acrossField c μ q := by
    simp [acrossField]
    ring
  have h3 : imQ m * imQ v = -(imQ v * imQ m) := by
    rw [hf.imQ_mul_imQ, imQ_mul_imQ_eq, dotProduct_comm, hf.dotProduct_eq_zero,
      ← cross_anticomm v m]
    ext <;> simp [-cross_anticomm, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  simp only [h1, h2, mul_neg, neg_re, neg_im, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc, e1, hvv, h3, neg_mul, one_mul, neg_neg]
  module

/-- **The half turn of the explicit field** for a perturbation near a line of zeros: the connection,
the spinor and the curvature do not change, up to the action of the half turn on their values. -/
theorem halfTurn_start {g₀ : ℂ → ℝ} (hg₀ : IsProfile (1 / 2) g₀) {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]}
    {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ}
    (hF : IsFlatLine he u v m n w D f μ c F) {S : Set (ℝ × ℂ)} (hS : IsOpen S) (hSD : S ⊆ D)
    (hSt : ∀ t z, (t, z) ∈ S → (t, -z) ∈ S) {v' d : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ}
    {σ P B : ℝ → Y → ℍ[ℝ]} (hv' : ∀ t, ∀ p ∈ S, 0 < l t (f p) ∧ F (f p) = l t (f p) • v' t (f p) ∧
      v' t (f p) ⬝ᵥ v' t (f p) = 1 ∧ P t (f p) = 0 ∧
      σ t (f p) = ‖μ‖⁻¹ • alphaPart (v' t (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖))) ∧
      B t (f p) = (2 * ‖μ‖) • betaPart (v' t (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖))))
    (hd : ∀ s t z, (t, z) ∈ S →
      imQ (d s (f (t, -z))) = -(imQ v * imQ (d s (f (t, z))) * imQ v)) {ρ : ℝ} (hρ : 0 < ρ) :
    let A (s : ℝ) (y : Y) := vortexForm he u v' g₀ ρ P σ s y + strengthForm e v' l s y
    let φ (s : ℝ) (y : Y) :=
      √(l s y) • correctedSpinor (1 / 2) ρ v' d (vortexSpinor (1 / 2) g₀ ρ σ B) s y
    ∀ s t z, (t, z) ∈ S → A s (f (t, -z)) = -(imQ v * A s (f (t, z)) * imQ v) ∧
      φ s (f (t, -z)) = imQ v * φ s (f (t, z)) * imQ n ∧
      pathCurvature he u A s (f (t, -z)) =
        -(imQ v * pathCurvature he u A s (f (t, z)) * imQ v) := by
  intro A φ s t z hz
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, w₁ = -(imQ m * w * lineValue n (μ / ‖μ‖)) := ⟨_, rfl⟩
  rw [← hw₁] at hv'
  have hf := hF.isFlatRegion
  have hn1 := hF.isFlatFrame.spinorDirection
  have hvv : imQ v * imQ v = -1 := imQ_mul_self_of_dotProduct_self hf.dotProduct_line
  have hnn : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn1
  have hvm : imQ v * imQ m = -(imQ m * imQ v) := by
    simpa using hF.isFlatFrame.imQ_mul_unit
  have e1 (x : ℍ[ℝ]) : imQ v * (imQ v * x) = -x := by rw [← mul_assoc, hvv, neg_one_mul]
  have e2 (x : ℍ[ℝ]) : imQ n * (imQ n * x) = -x := by rw [← mul_assoc, hnn, neg_one_mul]
  have hw : imQ v * w₁ * imQ n = w₁ := by
    have h1 (x : ℍ[ℝ]) : imQ v * (imQ m * x) = -(imQ m * (imQ v * x)) := by
      rw [← mul_assoc, hvm, neg_mul, mul_assoc]
    have h2 (x : ℍ[ℝ]) : imQ v * (w * x) = w * (imQ n * x) := by
      rw [← mul_assoc, hF.isFlatFrame.imQ_mul, mul_assoc]
    simp only [hw₁, mul_neg, mul_assoc, h1, h2, lineValue_mul_imQ, e2, neg_neg]
  -- the field in the coordinates
  let K (q : ℝ × ℂ) : Fin 3 → ℝ := c q.1 • v + (2 * I * acrossField c μ q).re • m +
    (2 * I * acrossField c μ q).im • (v ⨯₃ m)
  have hK : ContDiff ℝ ∞ K := contDiff_field hF.contDiff v m μ
  have hKt (q : ℝ × ℂ) : imQ (K (q.1, -q.2)) = -(imQ v * imQ (K q) * imQ v) :=
    hf.imQ_field_neg c μ q
  -- the length and the direction of the field
  let N (q : ℝ × ℂ) : ℝ := ‖imQ (K q)‖
  let V (q : ℝ × ℂ) : Fin 3 → ℝ := (N q)⁻¹ • K q
  let X (q : ℝ × ℂ) : ℍ[ℝ] := ‖μ‖⁻¹ • alphaPart (V q) n w₁
  have h (s : ℝ) {q : ℝ × ℂ} (hq : q ∈ S) : 0 < N q ∧ v' s (f q) = V q ∧ l s (f q) = N q ∧
      σ s (f q) = X q ∧ P s (f q) = 0 ∧ V q ⬝ᵥ V q = 1 := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv' s q hq
    have h7 : K q = l s (f q) • v' s (f q) := (hF.field_apply q (hSD hq)).symm.trans h2
    have h8 : l s (f q) = N q := by
      have h9 : imQ (l s (f q) • v' s (f q)) = l s (f q) • imQ (v' s (f q)) := map_smul imQCLM _ _
      simp only [N, h7, h9, norm_smul, norm_imQ h3, mul_one, Real.norm_of_nonneg h1.le]
    have h9 : v' s (f q) = V q := by
      simp only [V, ← h8, h7, inv_smul_smul₀ h1.ne']
    exact ⟨h8 ▸ h1, h9, h8, by rw [h5, h9], h4, h9 ▸ h3⟩
  have hNt (q : ℝ × ℂ) : N (q.1, -q.2) = N q := by
    simp only [N, hKt, norm_neg, norm_mul, norm_imQ hf.dotProduct_line, one_mul, mul_one]
  have hVt (q : ℝ × ℂ) : imQ (V (q.1, -q.2)) = -(imQ v * imQ (V q) * imQ v) := by
    have h1 (a : ℝ) (x : Fin 3 → ℝ) : imQ (a • x) = a • imQ x := map_smul imQCLM _ _
    simp only [V, h1, hNt, hKt, mul_smul_comm, smul_mul_assoc, smul_neg]
  have hpart (q : ℝ × ℂ) : imQ (V (q.1, -q.2)) * w₁ * imQ n =
      imQ v * (imQ (V q) * w₁ * imQ n) * imQ n := by
    have h1 : imQ v * (w₁ * imQ n) = w₁ := by rw [← mul_assoc, hw]
    simp only [hVt, neg_mul, mul_assoc, h1, hnn, mul_neg, mul_one]
  have hXt (q : ℝ × ℂ) : X (q.1, -q.2) = imQ v * X q * imQ n := by
    simp only [X, alphaPart, hpart, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hw]
  have hN : ContDiffOn ℝ ∞ N S := fun q hq => (((imQCLM.contDiff.comp hK).contDiffAt).norm ℝ
    (norm_pos_iff.1 (h s hq).1)).contDiffWithinAt
  have hV : ContDiffOn ℝ ∞ V S := (hN.inv fun q hq => (h s hq).1.ne').smul hK.contDiffOn
  have hX : ContDiffOn ℝ ∞ X S := by
    have h1 : ContDiffOn ℝ ∞ (fun q => imQ (V q)) S := imQCLM.contDiff.comp_contDiffOn hV
    simp only [X, alphaPart]
    fun_prop
  obtain ⟨h1, h2⟩ := turn_vortexForm (he := he) (u := u) hg₀ hρ hf hF.direction_eq hn1 hS hSD
    (fun q hq => hSt q.1 q.2 hq) hV hN hX (fun q hq => ⟨(h s hq).2.2.2.2.2, by
      rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (h s hq).2.2.2.2.2 hn1], hVt q⟩)
    (fun q hq => ⟨(h s hq).1, hNt q⟩) (fun q _ => hXt q)
    (fun s q hq => ⟨(h s hq).2.1, (h s hq).2.2.1, (h s hq).2.2.2.1, (h s hq).2.2.2.2.1⟩)
    (A := A) rfl s hz
  refine ⟨h1, ?_, h2⟩
  have hz' := hSt t z hz
  have hBt : B s (f (t, -z)) = imQ v * B s (f (t, z)) * imQ n := by
    rw [(hv' s _ hz').2.2.2.2.2, (hv' s _ hz).2.2.2.2.2, (h s hz').2.1, (h s hz).2.1]
    simp only [betaPart, hpart (t, z), mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hw]
  have hσt : σ s (f (t, -z)) = imQ v * σ s (f (t, z)) * imQ n := by
    rw [(h s hz').2.2.2.1, (h s hz).2.2.2.1, hXt (t, z)]
  have hψ : vortexSpinor (1 / 2) g₀ ρ σ B s (f (t, -z)) =
      imQ v * vortexSpinor (1 / 2) g₀ ρ σ B s (f (t, z)) * imQ n := by
    simp only [vortexSpinor, hBt, hσt, norm_mul, norm_imQ hf.dotProduct_line, norm_imQ hn1,
      one_mul, mul_one, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  simp only [φ, correctedSpinor, hψ, hd s t z hz, (h s hz').2.1, (h s hz).2.1, hVt (t, z),
    (h s hz').2.2.1, (h s hz).2.2.1, hNt (t, z), mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    mul_neg, neg_mul, neg_neg, mul_assoc, e1]

end SeibergWitten.ZeroLine
