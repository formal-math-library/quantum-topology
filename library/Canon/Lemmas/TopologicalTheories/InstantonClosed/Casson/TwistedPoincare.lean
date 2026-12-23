/-
The lemma of Poincaré twisted by a flat connection.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatLocal
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatGluing
import Canon.Lemmas.InstantonFloer.Closed.ClosedForms
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The twisted lemma of Poincaré

Where a connection is flat, a form killed by its covariant curl is near every point the covariant
derivative of a function, with any value at the point; on a preconnected open set two such
functions agree as soon as they agree at one point.  The gauge `g` with `A = g⁻¹ dg` takes the
covariant derivatives to ordinary ones, and a closed real form is the logarithmic derivative of
a gauge for a connection with values in one line.

## Main results

* `FarTopology.InstantonClosed.Casson.eqOn_of_covDeriv_eq`: uniqueness.
* `FarTopology.InstantonClosed.Casson.exists_frameDeriv_eq_nhds`: closed real forms.
* `FarTopology.InstantonClosed.Casson.exists_covDeriv_eq_nhds`: existence near a point.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A b : Form M} {U : Set M}

omit [T2Space M] in
/-- A function which is parallel on a preconnected open set and vanishes at one point vanishes on
the set. -/
theorem eqOn_zero_of_covDeriv_eq_zero (hA : IsConnection A) (hU : IsOpen U)
    (hc : IsPreconnected U) {γ : M → ℍ[ℝ]}
    (hγ : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) γ x)
    (hpar : ∀ x ∈ U, ∀ a, covDeriv e A γ a x = 0) {x₀ : M} (hx₀ : x₀ ∈ U) (h0 : γ x₀ = 0) :
    EqOn γ 0 U := by
  let N : M → ℝ := fun y => ‖γ y‖ ^ 2
  have hN : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ) N x := fun x hx =>
    ((hasStrictFDerivAt_norm_sq (γ x)).hasFDerivAt.differentiableAt.mdifferentiableAt).comp x
      (hγ x hx)
  have hNd : ∀ x ∈ U, mfderiv (𝓡 3) 𝓘(ℝ) N x = 0 := fun x hx => by
    ext1 v
    rw [show v = ∑ a, e.isFrame.coeff a x v • e.toFun a x from
      (Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ x)) v).symm.trans
        (Finset.sum_congr rfl fun a _ => by
          rw [e.isFrame.toBasisAt_coe]
          exact congrArg (· • e.toFun a x)
            (e.isFrame.coeff_apply_of_mem (mem_univ x) (fun _ => v) a).symm), map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul]
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ) N x (e.toFun a x) = 0 := by
      change mfderiv (𝓡 3) 𝓘(ℝ) ((fun q : ℍ[ℝ] => ‖q‖ ^ 2) ∘ γ) x _ = _
      have hq := (hasStrictFDerivAt_norm_sq (γ x)).hasFDerivAt
      rw [mfderiv_comp x hq.differentiableAt.mdifferentiableAt (hγ x hx), mfderiv_eq_fderiv,
        hq.fderiv]
      have hd : e.deriv a γ x = -⁅A a x, γ x⁆ := eq_neg_of_add_eq_zero_left (hpar x hx a)
      show (2 • (innerSL ℝ) (γ x)) (e.deriv a γ x) = 0
      rw [hd]
      simp [Quaternion.inner_def, Ring.lie_def, (hA a).2 x]
      ring
    rw [h1, smul_zero]
  intro x hx
  have h := Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected hU hc hN hNd hx hx₀
  simpa [N, h0] using h

omit [T2Space M] in
/-- **Uniqueness.**  Two functions with one covariant derivative on a preconnected open set, equal
at one point, are equal on the set. -/
theorem eqOn_of_covDeriv_eq (hA : IsConnection A) (hU : IsOpen U) (hc : IsPreconnected U)
    {γ γ' : M → ℍ[ℝ]} (hγ : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) γ x)
    (hγ' : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) γ' x)
    (he : ∀ x ∈ U, ∀ a, covDeriv e A γ a x = covDeriv e A γ' a x) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h0 : γ x₀ = γ' x₀) : EqOn γ γ' U := by
  have h := eqOn_zero_of_covDeriv_eq_zero (e := e) (γ := fun y => γ y - γ' y) hA hU hc
    (fun x hx => (hγ x hx).sub (hγ' x hx)) (fun x hx a => ?_) hx₀ (sub_eq_zero.2 h0)
  · exact fun x hx => sub_eq_zero.1 (h hx)
  · have hd : e.deriv a (fun y => γ y - γ' y) x = e.deriv a γ x - e.deriv a γ' x := by
      rw [show (fun y => γ y - γ' y) = fun y => γ y + ((-1 : ℝ) • γ') y from
        funext fun y => by simp [sub_eq_add_neg],
        e.deriv_fun_add a (q := (-1 : ℝ) • γ') (hγ x hx) ((hγ' x hx).const_smul (-1 : ℝ)),
        e.deriv_const_smul a (-1) (hγ' x hx)]
      simp [sub_eq_add_neg]
    have := he x hx a
    simp only [covDeriv, hd, Ring.lie_def, mul_sub, sub_mul] at this ⊢
    linear_combination (norm := module) this

omit [T2Space M] in
/-- **Closed real forms.**  A smooth one-form with vanishing curl on an open set is near each of
its points the derivative of a function vanishing there. -/
theorem exists_frameDeriv_eq_nhds {c : Fin 3 → M → ℝ}
    (hc : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c k)) (hU : IsOpen U)
    (hcl : ∀ x ∈ U, ∀ k, Manifold.frameCurl e.isFrame c k x = 0) {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set M) (θ : M → ℝ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ θ x₀ = 0 ∧
      (∀ x ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ θ x) ∧
      ∀ x ∈ V, ∀ k, Manifold.frameDeriv e.toFun k θ x = c k x := by
  obtain ⟨u, hu⟩ : ∃ q : ℍ[ℝ], q.re = 0 ∧ q.imI = 1 ∧ q.imJ = 0 ∧ q.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  let L : ℝ →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let B : Form M := fun k x => c k x • u
  have hB : IsConnection B := fun k =>
    ⟨(L.contDiff.comp_contMDiff (hc k) : _), fun x => by simp [B, hu.1]⟩
  have hd : ∀ i k x, e.deriv i (B k) x = Manifold.frameDeriv e.toFun i (c k) x • u :=
    fun i k x => Manifold.frameDeriv_clm_apply e.toFun i L ((hc k x).mdifferentiableAt (by simp))
  have hflat : ∀ x ∈ U, ∀ k, starCurvature e B k x = 0 := by
    intro x hx k
    have h := congrArg (· • u) (hcl x hx k)
    simp only [Manifold.frameCurl, sub_smul, Finset.sum_smul, zero_smul] at h
    simp only [starCurvature, hd, B, smul_smul, Ring.lie_def, smul_mul_assoc, mul_smul_comm]
    rw [mul_comm (c (k + 1) x), sub_self, add_zero]
    simpa only [smul_smul] using h
  obtain ⟨V, g, hV, hxV, hVU, hgn, hgs, hgd⟩ := exists_pureGauge_nhds hB hU hflat hx₀
  -- normalised at the point, the complex part of the gauge has a logarithm
  let R : ℍ[ℝ] →L[ℝ] ℂ := complexPart.comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (g x₀)))
  let z : M → ℂ := fun y => R (g y)
  have hz0 : z x₀ = 1 := by
    show complexPart (star (g x₀) * g x₀) = 1
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hgn]
    apply Complex.ext <;> simp [complexPart]
  have hzs : ∀ y ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ z y := fun y hy =>
    R.contDiff.contDiffAt.comp_contMDiffAt (hgs y hy)
  have hW : IsOpen (V ∩ z ⁻¹' Complex.slitPlane) :=
    ContinuousOn.isOpen_inter_preimage
      (fun y hy => (hzs y hy).continuousAt.continuousWithinAt) hV Complex.isOpen_slitPlane
  have hlog : ∀ w ∈ Complex.slitPlane, HasFDerivAt (fun q => (Complex.log q).im)
      (Complex.imCLM.comp (w⁻¹ • (1 : ℂ →L[ℝ] ℂ))) w := fun w hw =>
    Complex.imCLM.hasFDerivAt.comp w
      ((Complex.hasStrictDerivAt_log hw).hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.congr_fderiv
        (by ext q; simp [mul_comm]))
  refine ⟨V ∩ z ⁻¹' Complex.slitPlane, fun y => (Complex.log (z y)).im, hW,
    ⟨hxV, by simp [hz0, Complex.mem_slitPlane_iff]⟩, inter_subset_left.trans hVU, by simp [hz0],
    fun y hy => ?_, fun y hy k => ?_⟩
  · exact ((Complex.imCLM.contDiff.contDiffAt.comp (z y)
      ((Complex.contDiffAt_log hy.2).restrict_scalars ℝ))).comp_contMDiffAt (hzs y hy.1)
  · have h1 : Manifold.frameDeriv e.toFun k z y = c k y • (Complex.I * z y) := by
      have hgm := (hgs y hy.1).mdifferentiableAt (by simp)
      have he' : e.deriv k g y = g y * (c k y • u) := by
        rw [show c k y • u = star (g y) * e.deriv k g y from hgd y hy.1 k, ← mul_assoc,
          Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hgn]
        simp
      refine (deriv_clm_comp e R hgm k).trans ?_
      rw [he']
      show complexPart (star (g x₀) * (g y * (c k y • u))) = _
      rw [← mul_assoc]
      exact (complexPart_mul_i _ (c k y) (c k y • u) (by simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2])).1
    have hzd := (hzs y hy.1).mdifferentiableAt (by simp)
    change mfderiv (𝓡 3) 𝓘(ℝ) ((fun q => (Complex.log q).im) ∘ z) y (e.toFun k y) = _
    rw [mfderiv_comp y (hlog _ hy.2).differentiableAt.mdifferentiableAt hzd, mfderiv_eq_fderiv,
      (hlog _ hy.2).fderiv]
    show ((z y)⁻¹ • Manifold.frameDeriv e.toFun k z y : ℂ).im = _
    have hz : z y ≠ 0 := Complex.slitPlane_ne_zero hy.2
    rw [h1, smul_eq_mul, mul_smul_comm, ← mul_assoc, mul_comm (z y)⁻¹, mul_assoc,
      inv_mul_cancel₀ hz]
    simp

omit [T2Space M] in
/-- Conjugation by a gauge transformation whose logarithmic derivative is the connection turns
the covariant derivative of a conjugate into the ordinary one. -/
theorem covDeriv_star_mul_mul {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M) {f : M → ℍ[ℝ]} {x : M}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x)
    (hA : ∀ a, e.deriv a k x = k x * A a x) (a : Fin 3) :
    covDeriv e A (fun y => star (k y) * f y * k y) a x = star (k x) * e.deriv a f x * k x := by
  have hks := mdifferentiableAt_of_mem_gaugeGroup hk x
  have hks' := mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hk) x
  have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (k y) * f y) x := hks'.mul hf
  simp only [covDeriv, e.deriv_fun_mul a (p := fun y => star (k y) * f y) (q := k) hp hks,
    e.deriv_fun_mul a (p := fun y => star (k y)) (q := f) hks' hf,
    deriv_star_of_mem_gaugeGroup e hk, hA, Ring.lie_def]
  have h1 : star (k x) * (k x * A a x) * star (k x) = A a x * star (k x) := by
    rw [← mul_assoc, star_mul_of_mem_gaugeGroup hk, one_mul]
  rw [h1]
  simp only [mul_assoc, add_mul, neg_mul]
  abel

/-- **Existence near a point.**  Where the connection is flat, a smooth form with values in the
Lie algebra killed by the covariant curl is near every point the covariant derivative of a
function with any value there. -/
theorem exists_covDeriv_eq_nhds (hA : IsConnection A) (hb : IsConnection b) (hU : IsOpen U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0)
    (hcl : ∀ x ∈ U, ∀ a, starCovCurl e A b a x = 0) {x₀ : M} (hx₀ : x₀ ∈ U) {η₀ : ℍ[ℝ]}
    (hη₀ : η₀.re = 0) :
    ∃ (V : Set M) (γ : M → ℍ[ℝ]), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ IsPreconnected V ∧ γ x₀ = η₀ ∧
      (∀ x ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ x ∧ (γ x).re = 0) ∧
      ∀ x ∈ V, ∀ a, covDeriv e A γ a x = b a x := by
  obtain ⟨V₁, g, hV₁, hxV₁, hV₁U, hgn, hgs, hgd⟩ := exists_pureGauge_nhds hA hU hflat hx₀
  obtain ⟨k, hk, hkg⟩ := exists_gaugeGroup_eventuallyEq hV₁
    (fun y hy => (hgs y hy).contMDiffWithinAt) (fun y _ => hgn y) hxV₁
  obtain ⟨W, hWs, hW, hxW⟩ := mem_nhds_iff.1
    (hkg.eventuallyEq_nhds.and (hV₁.mem_nhds hxV₁))
  have hkA : ∀ x ∈ W, ∀ a, e.deriv a k x = k x * A a x := fun x hx a => by
    rw [deriv_congr_germ e a (hWs hx).1, (hWs hx).1.eq_of_nhds, hgd x (hWs hx).2 a, ← mul_assoc,
      Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hgn]
    simp
  -- the conjugated form is closed in every component
  let β : Form M := fun a x => k x * b a x * star (k x)
  have hks := fun x => mdifferentiableAt_of_mem_gaugeGroup hk x
  have hks' := fun x => mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hk) x
  have hβd : ∀ x ∈ W, ∀ i a, e.deriv i (β a) x =
      k x * (e.deriv i (b a) x + (A i x * b a x - b a x * A i x)) * star (k x) := fun x hx i a => by
    have hba := ((hb a).1 x).mdifferentiableAt (by simp)
    have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => k y * b a y) x := (hks x).mul hba
    simp only [β, e.deriv_fun_mul i (p := fun y => k y * b a y) (q := fun y => star (k y)) hp
        (hks' x), e.deriv_fun_mul i (p := k) (q := b a) (hks x) hba,
      deriv_star_of_mem_gaugeGroup e hk, hkA x hx]
    have h1 : star (k x) * (k x * A i x) * star (k x) = A i x * star (k x) := by
      rw [← mul_assoc, star_mul_of_mem_gaugeGroup hk, one_mul]
    rw [h1]
    simp only [mul_assoc, mul_add, add_mul, sub_mul, mul_sub, mul_neg]
    abel
  have hβs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β a) := fun a =>
    contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
      (hk.1.prodMk_space (hb a).1)).prodMk_space (star_mem_gaugeGroup hk).1)
  have hβ : ∀ x ∈ W, ∀ a, e.deriv (a + 1) (β (a + 2)) x - e.deriv (a + 2) (β (a + 1)) x -
      ∑ l, Manifold.structureFunction e.isFrame (a + 1) (a + 2) l x • β l x = 0 := fun x hx a => by
    have h := congrArg (fun q => k x * q * star (k x)) (hcl x (hV₁U (hWs hx).2) a)
    simp only [starCovCurl, Ring.lie_def, mul_zero, zero_mul] at h
    simp only [hβd x hx, β]
    simp only [mul_sub, sub_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc] at h ⊢
    linear_combination (norm := abel_nf) h
  -- a primitive of each component
  have hcomp : ∀ L : ℍ[ℝ] →L[ℝ] ℝ, ∃ (V : Set M) (θ : M → ℝ), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ W ∧
      θ x₀ = 0 ∧ (∀ x ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ θ x) ∧
      ∀ x ∈ V, ∀ a, Manifold.frameDeriv e.toFun a θ x = L (β a x) := fun L => by
    refine exists_frameDeriv_eq_nhds (fun a => L.contDiff.comp_contMDiff (hβs a)) hW
      (fun x hx a => ?_) hxW
    have h := congrArg L (hβ x hx a)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, map_zero] at h
    simp only [Manifold.frameCurl, deriv_clm_comp e L ((hβs _ x).mdifferentiableAt (by simp)),
      Function.comp_def]
    exact h
  obtain ⟨J, hJ⟩ : ∃ J : Fin 3 → ℍ[ℝ], ∀ j, (J j).re = 0 ∧ (J j).imI = ![1, 0, 0] j ∧
      (J j).imJ = ![0, 1, 0] j ∧ (J j).imK = ![0, 0, 1] j :=
    ⟨![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩], fun j => by
      fin_cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩⟩
  let L : Fin 3 → ℍ[ℝ] →L[ℝ] ℝ := fun j => LinearMap.toContinuousLinearMap
    { toFun := fun q => ![q.imI, q.imJ, q.imK] j
      map_add' := fun p q => by fin_cases j <;> simp
      map_smul' := fun r q => by fin_cases j <;> simp }
  choose V θ hV hxV hVW hθ0 hθs hθd using fun j => hcomp (L j)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨N, hN, hxN, hNsub, hNc⟩ := PathTransport.exists_isOpen_isPathConnected
    ((isOpen_iInter_of_finite hV).mem_nhds (mem_iInter.2 hxV))
  have hNV : ∀ x ∈ N, ∀ j, x ∈ V j := fun x hx => mem_iInter.1 (hNsub hx)
  let f : M → ℍ[ℝ] := fun y => k x₀ * η₀ * star (k x₀) +
    (θ 0 y • J 0 + θ 1 y • J 1 + θ 2 y • J 2)
  have hfs : ∀ x ∈ N, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f x := fun x hx => by
    have h : ∀ j, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => θ j y • J j) x := fun j =>
      (hθs j x (hNV x hx j)).smul contMDiffAt_const
    exact contMDiffAt_const.add (((h 0).add (h 1)).add (h 2))
  refine ⟨N, fun y => star (k y) * f y * k y, hN, hxN,
    fun x hx => hV₁U (hWs (hVW 0 (hNV x hx 0))).2, hNc.isConnected.isPreconnected, ?_,
    fun x hx => ⟨?_, ?_⟩, fun x hx a => ?_⟩
  · simp only [f, hθ0, zero_smul, add_zero, ← mul_assoc, star_mul_of_mem_gaugeGroup hk, one_mul]
    rw [mul_assoc, star_mul_of_mem_gaugeGroup hk, mul_one]
  · exact contDiff_mul.comp_contMDiffAt ((contDiff_mul.comp_contMDiffAt
      (((star_mem_gaugeGroup hk).1 x).prodMk_space (hfs x hx))).prodMk_space (hk.1 x))
  · rw [re_star_mul_mul (star_mul_of_mem_gaugeGroup hk x)]
    have h0 := re_star_mul_mul (p := star (k x₀))
      (by simpa using mul_star_of_mem_gaugeGroup hk x₀) η₀
    rw [star_star] at h0
    simp [f, h0, hη₀, (hJ _).1]
  · have hxW' := hVW 0 (hNV x hx 0)
    rw [covDeriv_star_mul_mul hk ((hfs x hx).mdifferentiableAt (by simp)) (hkA x hxW')]
    have hf' : e.deriv a f x = β a x := by
      have hθm : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (θ j) x := fun j =>
        (hθs j x (hNV x hx j)).mdifferentiableAt (by simp)
      have hT : ∀ j, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => θ j y • J j) x := fun j =>
        (hθm j).smul mdifferentiableAt_const
      have hd : ∀ j, e.deriv a (fun y => θ j y • J j) x = L j (β a x) • J j := fun j => by
        rw [← hθd j x (hNV x hx j) a]
        exact Manifold.frameDeriv_clm_apply e.toFun a
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (J j)) (hθm j)
      have h01 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => θ 0 y • J 0 + θ 1 y • J 1) x :=
        (hT 0).add (hT 1)
      have h012 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
          (fun y => θ 0 y • J 0 + θ 1 y • J 1 + θ 2 y • J 2) x := h01.add (hT 2)
      rw [show f = fun y => k x₀ * η₀ * star (k x₀) +
          (θ 0 y • J 0 + θ 1 y • J 1 + θ 2 y • J 2) from rfl,
        e.deriv_fun_add a (p := fun _ => k x₀ * η₀ * star (k x₀))
          (q := fun y => θ 0 y • J 0 + θ 1 y • J 1 + θ 2 y • J 2) mdifferentiableAt_const h012,
        e.deriv_fun_add a (p := fun y => θ 0 y • J 0 + θ 1 y • J 1) (q := fun y => θ 2 y • J 2)
          h01 (hT 2),
        e.deriv_fun_add a (p := fun y => θ 0 y • J 0) (q := fun y => θ 1 y • J 1) (hT 0) (hT 1),
        hd, hd, hd]
      have hre : (β a x).re = 0 := by
        have h0 := re_star_mul_mul (p := star (k x))
          (by simpa using mul_star_of_mem_gaugeGroup hk x) (b a x)
        rw [star_star] at h0
        rw [show (β a x).re = (b a x).re from h0, (hb a).2 x]
      have hc : e.deriv a (fun _ => k x₀ * η₀ * star (k x₀)) x = 0 := by
        simp only [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const, zero_apply]
        rfl
      rw [hc, zero_add]
      ext <;> simp [L, hre, (hJ _).1, (hJ _).2.1, (hJ _).2.2.1, (hJ _).2.2.2]
    rw [hf']
    simp only [β, ← mul_assoc, star_mul_of_mem_gaugeGroup hk, one_mul]
    rw [mul_assoc, star_mul_of_mem_gaugeGroup hk, mul_one]

end FarTopology.InstantonClosed.Casson

end
