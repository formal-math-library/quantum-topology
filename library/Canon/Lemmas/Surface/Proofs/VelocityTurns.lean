/-
Homotopic circles of a surface with trivial tangent bundle turn equally often.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.IsotopyHomotopic
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Turns of the velocities of circles

Let the tangent bundle of a Riemann surface be mapped to the plane, continuously, linearly and
without kernel on each tangent plane.  Then the velocity of an immersed loop has a number of
turns.  It changes its sign with the direction of the loop and is constant along isotopies.  So
two smooth embedded circles that are freely homotopic, one of which some function without zeros
winds along, turn equally often: homotopic circles are isotopic, and the function fixes the
direction.

## Main results

* `Surface.exists_deriv_reparametrisation`: a continuous reparametrisation of an immersed curve
  is differentiable.
* `Surface.winds_velocityReading_of_homotopic`: equal turns of homotopic circles.
-/

noncomputable section

open Set Filter Function Topology PoleDegree
open scoped Manifold ContDiff ComplexConjugate Real

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {τ : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℂ}

/-- The velocity of a curve, read in the plane. -/
def velocityReading (τ : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℂ) (l : ℝ → S) (θ : ℝ) : ℂ :=
  τ (l θ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l θ (1 : ℝ))

omit [RiemannSurface S] in
theorem mfderiv_one_ne_zero {l : ℝ → S} {θ : ℝ} (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l θ ≠ 0) :
    (show ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l θ (1 : ℝ)) ≠ 0 := fun h0 => h <|
  ContinuousLinearMap.ext_ring (R₁ := ℝ) h0

omit [RiemannSurface S] in
theorem velocityReading_ne_zero (hτ : ∀ p, Injective (τ p)) {l : ℝ → S} {θ : ℝ}
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l θ ≠ 0) : velocityReading τ l θ ≠ 0 := fun h0 =>
  mfderiv_one_ne_zero h ((injective_iff_map_eq_zero _).1 (hτ _) _ h0)

omit [RiemannSurface S] in
theorem mfderiv_comp_real_one {l : ℝ → S} {g : ℝ → ℝ} {a θ : ℝ}
    (hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l (g θ)) (hg : HasDerivAt g a θ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (l ∘ g) θ (1 : ℝ)) =
      a • (show ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l (g θ) (1 : ℝ)) := by
  have h := (hl.hasMFDerivAt.comp θ hg.hasFDerivAt.hasMFDerivAt).mfderiv
  let A : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l (g θ)
  refine (congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h).trans ?_
  show A ((1 : ℝ) • a) = a • A 1
  rw [one_smul, ← A.map_smul, smul_eq_mul, mul_one]

/-- A continuous reparametrisation of an immersed curve is differentiable, and scales the
velocity by its derivative. -/
theorem exists_deriv_reparametrisation {c l : ℝ → S} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ c)
    (hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ l) {g : ℝ → ℝ} (hg : Continuous g) (h : c ∘ g = l)
    {θ : ℝ} (hcd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c (g θ) ≠ 0)
    (hld : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l θ ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt g a θ ∧
      ∀ τ : ∀ p : S, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] ℂ,
        velocityReading τ l θ = a * velocityReading τ c (g θ) := by
  set φ := chartAt ℂ (c (g θ))
  have hφ : c (g θ) ∈ φ.source := mem_chart_source ℂ _
  have hφc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (c (g θ)) :=
    contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds hφ)
  have hFs : ContDiffAt ℝ ∞ (φ ∘ c) (g θ) :=
    contMDiffAt_iff_contDiffAt.1 (hφc.comp _ (hc _))
  have hlθ : l θ = c (g θ) := (congrFun h θ).symm
  have hLs : ContDiffAt ℝ ∞ (φ ∘ l) θ :=
    contMDiffAt_iff_contDiffAt.1 ((hlθ ▸ hφc : ContMDiffAt _ _ _ φ (l θ)).comp _ (hl _))
  set w := deriv (φ ∘ c) (g θ) with hw
  have hw0 : w ≠ 0 := by
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (φ ∘ c) (g θ) (1 : ℝ) =
        (show ℂ from w) := by rw [mfderiv_eq_fderiv]; rfl
    rw [mfderiv_comp (g θ) (hφc.mdifferentiableAt (by simp))
      ((hc _).mdifferentiableAt (by simp))] at hd
    intro h0
    rw [h0] at hd
    exact mfderiv_one_ne_zero hcd
      ((injective_iff_map_eq_zero _).1 ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) (c (g θ))).mfderiv_injective
        hφ) _ hd)
  -- a real coordinate along the curve
  set P : ℂ →L[ℝ] ℝ := (Complex.normSq w)⁻¹ • Complex.reCLM.comp
    ((ContinuousLinearMap.mul ℝ ℂ) (conj w)) with hP
  have hPw : P w = 1 := by
    have : (conj w * w).re = Complex.normSq w := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    simp [hP, this, inv_mul_cancel₀ ((Complex.normSq_pos.2 hw0).ne')]
  have hk : HasStrictDerivAt (P ∘ φ ∘ c) 1 (g θ) := by
    have h1 := P.hasStrictFDerivAt.comp_hasStrictDerivAt (g θ)
      (hFs.hasStrictDerivAt (by simp) : HasStrictDerivAt (φ ∘ c) w (g θ))
    rwa [hPw] at h1
  set k' := hk.localInverse (P ∘ φ ∘ c) 1 (g θ) one_ne_zero
  have hk' : HasStrictDerivAt k' (1 : ℝ) ((P ∘ φ ∘ c) (g θ)) := by
    simpa using hk.to_localInverse one_ne_zero
  have hev : g =ᶠ[𝓝 θ] k' ∘ (P ∘ φ ∘ l) := by
    have hmem := hg.continuousAt.eventually
      (hk.hasStrictFDerivAt_equiv one_ne_zero).eventually_left_inverse
    filter_upwards [hmem] with t ht
    rw [comp_apply, ← h]
    exact ht.symm
  have hPl : HasDerivAt (P ∘ φ ∘ l) (P (deriv (φ ∘ l) θ)) θ :=
    P.hasFDerivAt.comp_hasDerivAt θ ((hLs.differentiableAt (by simp)).hasDerivAt)
  have hk'' : HasDerivAt k' (1 : ℝ) ((P ∘ φ ∘ l) θ) := by
    rw [show (P ∘ φ ∘ l) θ = (P ∘ φ ∘ c) (g θ) by rw [← h]; rfl]
    exact hk'.hasDerivAt
  have hga := (hk''.comp θ hPl).congr_of_eventuallyEq hev
  rw [one_mul] at hga
  set a := P (deriv (φ ∘ l) θ)
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l θ (1 : ℝ) =
      a • (show ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c (g θ) (1 : ℝ)) := by
    rw [← h]
    exact mfderiv_comp_real_one ((hc _).mdifferentiableAt (by simp)) hga
  refine ⟨a, fun ha => mfderiv_one_ne_zero hld ?_, hga, fun τ => ?_⟩
  · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l θ (1 : ℝ) = 0
    exact hvel.trans (by rw [ha]; exact zero_smul ℝ _)
  · rw [velocityReading, velocityReading, hvel]
    refine ((τ (l θ)).map_smul a _).trans ?_
    rw [Complex.real_smul, hlθ]

omit [RiemannSurface S] in
theorem periodic_velocityReading {l : ℝ → S} (hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ l)
    (hp : Periodic l (2 * π)) : Periodic (velocityReading τ l) (2 * π) := fun θ => by
  have hsh : HasDerivAt (fun x : ℝ => x + 2 * π) 1 θ := (hasDerivAt_id θ).add_const _
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l θ (1 : ℝ) =
      (show ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) l (θ + 2 * π) (1 : ℝ)) := by
    conv_lhs => rw [show l = l ∘ fun x : ℝ => x + 2 * π from funext fun x => (hp x).symm]
    exact (mfderiv_comp_real_one ((hl _).mdifferentiableAt (by simp)) hsh).trans (one_smul ℝ _)
  show τ _ _ = τ _ _
  rw [hd, hp θ]

/-- A loop reparametrised with the degree `ε` turns `ε` times as often. -/
theorem winds_comp_degree {G : ℝ → ℂ} {n : ℤ} (hp : Periodic G (2 * π)) (hw : Winds G n)
    {g : ℝ → ℝ} (hg : Continuous g) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hgp : g (2 * π) = g 0 + ε * (2 * π)) : Winds (G ∘ g) (ε * n) := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := hw
  have hs : ∀ x, ℓ (x + 2 * π) - ℓ x = n * (2 * π * Complex.I) := fun x => by
    have h := log_sub_eq (ℓ := fun x => ℓ (x + 2 * π)) (hℓ.comp (by fun_prop)) hℓ
      (fun x => by rw [he, he, hp]) x
    simp only [zero_add] at h
    linear_combination h + hn
  refine ⟨ℓ ∘ g, hℓ.comp hg, fun θ => he _, ?_⟩
  rcases hε with rfl | rfl <;> simp only [comp_apply, hgp, Int.cast_one, Int.cast_neg, one_mul,
    neg_one_mul]
  · exact hs _
  · have := hs (g 0 + -(2 * π))
    rw [neg_add_cancel_right] at this
    linear_combination -this

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
theorem periodic_comp_circleExp (c : Circle → S) :
    Periodic (fun θ => c (Circle.exp θ)) (2 * π) := fun θ => congrArg c (Circle.periodic_exp θ)

/-- Two parametrisations of one embedded circle differ by a reparametrisation of degree one or
minus one, which multiplies the turns of the velocities by its degree. -/
theorem exists_degree (hτ : ∀ p, Injective (τ p))
    (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) S => τ v.1 v.2) {c d : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hd : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ d) (hr : range d = range c) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∀ {f : S → ℂ} {m : ℤ}, Winds (fun θ => f (c (Circle.exp θ))) m →
        Winds (fun θ => f (d (Circle.exp θ))) (ε * m)) ∧
      ∀ {n : ℤ}, Winds (velocityReading τ (c ∘ Circle.exp)) n →
        Winds (velocityReading τ (d ∘ Circle.exp)) (ε * n) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hcs, -, hcd, -⟩ := hc.comp_circleExp hn
  obtain ⟨hds, -, hdd, -⟩ := hd.comp_circleExp hn
  obtain ⟨g₁, ε₁, hg₁, hε₁, hstep, hg⟩ := exists_lift_of_range_subset_range
    (FloerAnalysis.MOV.continuous_unitLoop hd.contMDiff.continuous)
    (FloerAnalysis.MOV.periodic_unitLoop d)
    (fun _ _ => FloerAnalysis.MOV.exists_eq_add_of_unitLoop_eq hd.isEmbedding.injective)
    (FloerAnalysis.MOV.continuous_unitLoop hc.contMDiff.continuous)
    (FloerAnalysis.MOV.periodic_unitLoop c)
    (fun _ _ => FloerAnalysis.MOV.exists_eq_add_of_unitLoop_eq hc.isEmbedding.injective)
    (by rw [FloerAnalysis.MOV.range_unitLoop, FloerAnalysis.MOV.range_unitLoop, hr])
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (ε : ℝ) = ε₁ := by
    rcases hε₁ with rfl | rfl
    exacts [⟨1, Or.inl rfl, by simp⟩, ⟨-1, Or.inr rfl, by simp⟩]
  set g : ℝ → ℝ := fun θ => 2 * π * g₁ (θ / (2 * π)) with hgdef
  have hgc : Continuous g := by fun_prop
  have hgl : (c ∘ Circle.exp) ∘ g = d ∘ Circle.exp := funext fun θ => by
    have := hg (θ / (2 * π))
    simp only [FloerAnalysis.MOV.unitLoop] at this
    simp only [comp_apply, hgdef, this]
    congr 2
    field_simp
  have hgp : g (2 * π) = g 0 + ε * (2 * π) := by
    have h1 := hstep 0
    rw [zero_add] at h1
    simp only [hgdef, zero_div]
    rw [div_self (by positivity), h1]
    ring
  refine ⟨ε, hε, fun {f m} hm => ?_, fun {n} hw => ?_⟩
  · have h := winds_comp_degree (G := fun θ => f (c (Circle.exp θ)))
      ((periodic_comp_circleExp c).comp f) hm hgc hε hgp
    convert h using 1
    funext θ
    exact congrArg f (congrFun hgl θ).symm
  choose a ha hga hav using fun θ =>
    exists_deriv_reparametrisation hcs hds hgc hgl (θ := θ) (hcd _) (hdd _)
  have hvc : ∀ (l : Circle → S), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ l →
      Continuous (velocityReading τ (l ∘ Circle.exp)) := fun l hl =>
    hτc.comp (((hl.comp_circleExp hn).1.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))))
  have hac : Continuous a := by
    have : a = fun θ => (velocityReading τ (d ∘ Circle.exp) θ /
        velocityReading τ (c ∘ Circle.exp) (g θ)).re := funext fun θ => by
      rw [hav θ τ, mul_div_assoc, div_self (velocityReading_ne_zero hτ (hcd _)), mul_one,
        Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp ((hvc d hd).div ((hvc c hc).comp hgc) fun θ =>
      velocityReading_ne_zero hτ (hcd _))
  have hper := periodic_velocityReading (τ := τ) hcs (Circle.periodic_exp.comp c)
  have h1 := winds_comp_degree hper hw hgc hε hgp
  -- the scalar has one sign, so turns zero times
  have ha2 : a (2 * π) = a 0 := by
    have e := periodic_velocityReading (τ := τ) hds (Circle.periodic_exp.comp d) 0
    rw [zero_add, hav, hav, hgp] at e
    have hG : velocityReading τ (c ∘ Circle.exp) (g 0 + ε * (2 * π)) =
        velocityReading τ (c ∘ Circle.exp) (g 0) := hper.int_mul ε (g 0)
    rw [hG] at e
    exact_mod_cast mul_right_cancel₀ (velocityReading_ne_zero hτ (hcd _)) e
  have h2 : Winds (fun θ => (a θ : ℂ)) 0 := by
    have hlog : ∀ s : ℝ, (∀ θ, 0 < s * a θ) → Winds (fun θ => (a θ : ℂ)) 0 := fun s hs =>
      ⟨fun θ => (Real.log (s * a θ) : ℂ) - Complex.log s,
        (Complex.continuous_ofReal.comp ((continuous_const.mul hac).log fun θ => (hs θ).ne')).sub
          continuous_const, fun θ => by
          have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hs θ).ne')
          rw [Complex.exp_sub, Complex.exp_log hs0, ← Complex.ofReal_exp, Real.exp_log (hs θ)]
          push_cast
          field_simp, by simp [ha2]⟩
    by_cases h0 : 0 < a 0
    · refine hlog 1 fun θ => ?_
      by_contra hneg
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := θ) (b := 0) hac.continuousOn
        (mem_uIcc_of_le (by linarith) h0.le)
      exact ha t ht
    · refine hlog (-1) fun θ => ?_
      by_contra hneg
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := θ) (b := 0) hac.continuousOn
        (mem_uIcc_of_ge (le_of_not_gt h0) (by linarith))
      exact ha t ht
  have h3 := h2.mul h1
  rw [zero_add] at h3
  convert h3 using 1
  funext θ
  exact hav θ τ

/-- **Homotopic circles turn equally often**, if some function without zeros winds along one. -/
theorem winds_velocityReading_of_homotopic (hτ : ∀ p, Injective (τ p))
    (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) S => τ v.1 v.2) {c c' : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hc' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c') {H : unitInterval × Circle → S}
    (hH : Continuous H) (hH0 : ∀ z, H (0, z) = c z) (hH1 : ∀ z, H (1, z) = c' z) {f : S → ℂ}
    (hf : Continuous f) (hf0 : ∀ p, f p ≠ 0) {m : ℤ}
    (hm : Winds (fun θ => f (c (Circle.exp θ))) m) (hm0 : m ≠ 0) {n : ℤ}
    (hn : Winds (velocityReading τ (c ∘ Circle.exp)) n) :
    Winds (velocityReading τ (c' ∘ Circle.exp)) n := by
  set P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  have hm' : Winds (fun θ => f (c' (Circle.exp θ))) m := by
    have h := FloerAnalysis.SpinClass.winds_of_homotopy
      (G := fun t θ => f (H (P t, Circle.exp θ)))
      (hf.comp (hH.comp (by fun_prop))).continuousOn
      (fun t _ θ => hf0 _) (fun t _ θ => by simp only [Circle.periodic_exp θ]) (n := m)
      (by simpa [P, hH0] using hm)
    simpa [P, hH1] using h
  have hnull : ∀ x, ¬ LoopHomotopic (FloerAnalysis.MOV.unitLoop c) fun _ => x := by
    rintro x ⟨K, hK, hK0, hK1, hKp⟩
    obtain ⟨l, hl, hle, hln⟩ := hm
    have h := FloerAnalysis.SpinClass.winds_of_homotopy
      (G := fun t θ => f (K (t, θ / (2 * π))))
      (hf.comp (hK.comp (by fun_prop))).continuousOn
      (fun t _ θ => hf0 _) (fun t _ θ => by
        simp only
        rw [add_div, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
        exact congrArg f (hKp t _)) (n := m) ⟨l, hl, fun θ => by
        simp only
        rw [hle, hK0, FloerAnalysis.MOV.unitLoop]
        congr 3
        field_simp, hln⟩
    simp only [hK1] at h
    exact hm0 (h.unique ⟨fun _ => Complex.log (f x), continuous_const,
      fun θ => Complex.exp_log (hf0 x), by simp⟩)
  obtain ⟨F, hF, hF0, hF1, hFt⟩ := FloerAnalysis.MOV.isSmoothCircleIsotopy_of_homotopy
    (γ := fun _ : Fin 1 => c) (γ' := fun _ : Fin 1 => c') (fun _ => hc)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => hc')
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => hnull) fun _ =>
      ⟨H, hH, by simpa only [hH0] using hc.isEmbedding.injective,
        by simpa only [hH1] using hc'.isEmbedding.injective, by simp only [hH0],
        by simp only [hH1]⟩
  set d : ℝ → Circle → S := fun t u => F 0 (t, u)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (d t) :=
    fun t ht => ((hFt t ht).1 0).1
  have hr0 : range (d 0) = range c := by
    simp only [Function.comp_def, range_unique, singleton_eq_singleton_iff] at hF0
    exact hF0
  have hr1 : range (d 1) = range c' := by
    simp only [Function.comp_def, range_unique, singleton_eq_singleton_iff] at hF1
    exact hF1
  obtain ⟨ε, hε, hεf, hεv⟩ := exists_degree hτ hτc hc (hd 0 (left_mem_Icc.2 zero_le_one)) hr0
  obtain ⟨ε', hε', hεf', hεv'⟩ := exists_degree hτ hτc (hd 1 (right_mem_Icc.2 zero_le_one)) hc'
    hr1.symm
  have hFc : Continuous (F 0) := (hF 0).continuous
  have hmd := FloerAnalysis.SpinClass.winds_of_homotopy
    (G := fun t θ => f (d t (Circle.exp θ))) (hf.comp (hFc.comp (by fun_prop))).continuousOn
    (fun t _ θ => hf0 _) (fun t _ θ => by simp only [Circle.periodic_exp θ]) (hεf hm)
  have hee : ε' * ε = 1 := by
    have e := (hεf' hmd).unique hm'
    rw [← mul_assoc] at e
    exact mul_right_cancel₀ hm0 (e.trans (one_mul m).symm)
  have hcd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, velocityReading τ (d t ∘ Circle.exp) θ ≠ 0 :=
    fun t ht θ => velocityReading_ne_zero hτ (((hd t ht).comp_circleExp (by simp)).2.2.1 θ)
  have hjoint : Continuous fun p : ℝ × ℝ => velocityReading τ (d p.1 ∘ Circle.exp) p.2 := by
    set G : ℝ × ℝ → S := fun p => F 0 (p.1, Circle.exp p.2)
    have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G := by
      refine (hF 0).comp ((ContDiff.contMDiff contDiff_fst).prodMk
        (contMDiff_circleExp.comp (ContDiff.contMDiff contDiff_snd)))
    have heq : ∀ p : ℝ × ℝ, velocityReading τ (d p.1 ∘ Circle.exp) p.2 =
        τ (G p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((0 : ℝ), (1 : ℝ))) := fun p => by
      have hi : HasFDerivAt (fun θ : ℝ => (p.1, θ))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have h := ((hG.mdifferentiableAt (by simp)).hasMFDerivAt.comp p.2
        hi.hasMFDerivAt).mfderiv
      exact congrArg (τ (G p)) (congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h)
    simp only [heq]
    exact hτc.comp ((hG.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), (1 : ℝ)))))))
  have hv := hεv' (FloerAnalysis.SpinClass.winds_of_homotopy
    (G := fun t θ => velocityReading τ (d t ∘ Circle.exp) θ) hjoint.continuousOn hcd
    (fun t ht => periodic_velocityReading (((hd t ht).comp_circleExp (by simp)).1)
      (Circle.periodic_exp.comp (d t))) (hεv hn))
  rwa [← mul_assoc, hee, one_mul] at hv

end Surface
