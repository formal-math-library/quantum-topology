import Canon.Lemmas.Analysis.UnitaryGroup.Smearing
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.EntireVectors

/-!
# Orbits that extend to a tube

For operators `W v` with the Weyl relations the orbit `v ↦ W v x` of some vectors extends
holomorphically to complex `v` with small imaginary parts.  Bounded functions of a generator that
extend to a strip preserve these vectors.

## Main definitions

* `Published5.SchwartzAction.tube ι r`: the complex vectors with imaginary parts smaller than `r`.
* `Published5.SchwartzAction.IsTubeOrbit W r x F`: the function `F` extends the orbit of `x`.

## Main results

* `Published5.SchwartzAction.IsTubeOrbit.apply`: the values of an extended orbit.
* `Published5.SchwartzAction.IsTubeOrbit.calculus`: functions of a generator.
-/

open Complex Filter Topology FurtherTheory.WeylOrbit
open scoped BoundedContinuousFunction

noncomputable section

namespace Published5.SchwartzAction

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The tube of the complex vectors whose imaginary parts are smaller than `r`. -/
def tube (ι : Type*) (r : ℝ) : Set (ι → ℂ) := {v | ∀ i, |(v i).im| < r}

/-- Tubes are open. -/
theorem isOpen_tube (r : ℝ) : IsOpen (tube ι r) := by
  simp only [tube, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (by fun_prop) continuous_const

omit [Fintype ι] in
/-- A larger tube contains a smaller one. -/
theorem tube_mono {r s : ℝ} (h : r ≤ s) : tube ι r ⊆ tube ι s :=
  fun _ hv i => (hv i).trans_le h

/-- The values of a line in a tube. -/
def tubeLine (r : ℝ) (a b : ι → ℝ) : Set ℂ := {z | (fun i => (a i + z * b i : ℂ)) ∈ tube ι r}

/-- Holomorphic functions on a line in a tube that agree at the real points are equal. -/
theorem eqOn_tubeLine [CompleteSpace H] {r : ℝ} (hr : 0 < r) (a b : ι → ℝ) {f g : ℂ → H}
    (hf : DifferentiableOn ℂ f (tubeLine r a b)) (hg : DifferentiableOn ℂ g (tubeLine r a b))
    (h : ∀ t : ℝ, f t = g t) : Set.EqOn f g (tubeLine r a b) := by
  have him : ∀ (z : ℂ) i, (a i + z * b i : ℂ).im = z.im * b i := fun z i => by simp
  have hconv : Convex ℝ (tubeLine r a b) := by
    intro z hz w hw s t hs ht hst i
    have hz := hz i
    have hw := hw i
    simp only [him] at hz hw ⊢
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    calc |(s * z.im + t * w.im) * b i| = |s * (z.im * b i) + t * (w.im * b i)| := by ring_nf
      _ ≤ s * |z.im * b i| + t * |w.im * b i| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul s, abs_mul t, abs_of_nonneg hs, abs_of_nonneg ht]
      _ < r := by
          rcases hs.eq_or_lt with rfl | hs'
          · rw [zero_add] at hst
            rw [hst]; linarith
          · calc _ < s * r + t * r := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz hs')
                  (mul_le_mul_of_nonneg_left hw.le ht)
              _ = r := by rw [← add_mul, hst, one_mul]
  have hU : IsOpen (tubeLine r a b) := (isOpen_tube r).preimage (by fun_prop)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 0) (hf.analyticOnNhd hU)
    (hg.analyticOnNhd hU) hconv.isPreconnected (fun i => by simpa using hr) ?_
  have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht => ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · simpa using ht
  exact h2.frequently (Eventually.of_forall h).frequently

/-- Holomorphic functions on a tube that agree at the real points are equal. -/
theorem eqOn_tube [CompleteSpace H] {F G : (ι → ℂ) → H} {r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (tube ι r)) (hG : DifferentiableOn ℂ G (tube ι r))
    (h : ∀ v : ι → ℝ, F (fun i => v i) = G fun i => v i) : Set.EqOn F G (tube ι r) := by
  intro u hu
  set c : ℂ → ι → ℂ := fun z i => (u i).re + z * (u i).im with hc
  have hI : c I = u := funext fun i => by simp [hc, mul_comm I, re_add_im]
  have hcd : Differentiable ℂ c := by fun_prop
  have key := eqOn_tubeLine hr (fun i => (u i).re) (fun i => (u i).im) (f := F ∘ c) (g := G ∘ c)
    (hF.comp hcd.differentiableOn fun z hz => hz) (hG.comp hcd.differentiableOn fun z hz => hz)
    (fun t => by simpa [hc] using h fun i => (u i).re + t * (u i).im)
    (x := I) (by show c I ∈ tube ι r; rwa [hI])
  rwa [Function.comp_apply, Function.comp_apply, hI] at key

/-- The function `F` extends the orbit of `x` to a tube. -/
structure IsTubeOrbit (W : (ι → ℝ) → H →L[ℂ] H) (r : ℝ) (x : H) (F : (ι → ℂ) → H) : Prop where
  /-- The extension is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ F (tube ι r)
  /-- At the real points it is the orbit. -/
  apply_real : ∀ v : ι → ℝ, F (fun i => v i) = W v x

namespace IsTubeOrbit

variable {W : (ι → ℝ) → H →L[ℂ] H} {r s : ℝ} {x y : H} {F G : (ι → ℂ) → H}

omit [Fintype ι] in
/-- A smaller tube. -/
theorem mono (h : IsTubeOrbit W s x F) (hr : r ≤ s) : IsTubeOrbit W r x F :=
  ⟨h.1.mono (tube_mono hr), h.2⟩

/-- The extension is unique. -/
theorem eqOn [CompleteSpace H] (hr : 0 < r) (hF : IsTubeOrbit W r x F)
    (hG : IsTubeOrbit W r x G) : Set.EqOn F G (tube ι r) :=
  eqOn_tube hr hF.1 hG.1 fun v => by rw [hF.2, hG.2]

omit [Fintype ι] in
/-- The value at zero is the vector. -/
theorem apply_zero (hF : IsTubeOrbit W r x F) (h0 : W 0 = 1) : F 0 = x := by
  have h := hF.2 0
  rwa [h0, show (fun i => (((0 : ι → ℝ) i : ℝ) : ℂ)) = 0 from funext fun i => ofReal_zero] at h

/-- The extended orbit of a sum of two vectors. -/
theorem add (hF : IsTubeOrbit W r x F) (hG : IsTubeOrbit W r y G) :
    IsTubeOrbit W r (x + y) (F + G) :=
  ⟨hF.1.add hG.1, fun v => by simp [hF.2, hG.2]⟩

/-- The extended orbit of a multiple. -/
theorem smul (c : ℂ) (hF : IsTubeOrbit W r x F) : IsTubeOrbit W r (c • x) (c • F) :=
  ⟨hF.1.const_smul c, fun v => by simp [hF.2]⟩

/-- The extended orbit of a finite sum. -/
theorem sum {κ : Type*} (s : Finset κ) {x : κ → H} {F : κ → (ι → ℂ) → H}
    (h : ∀ j ∈ s, IsTubeOrbit W r (x j) (F j)) :
    IsTubeOrbit W r (∑ j ∈ s, x j) fun v => ∑ j ∈ s, F j v :=
  ⟨DifferentiableOn.fun_sum fun j hj => (h j hj).1, fun v => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j hj => (h j hj).2 v⟩

variable [CompleteSpace H] {M : ι → ι → ℝ}

/-- The orbit of a point of the extended orbit. -/
theorem apply (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hr : 0 ≤ r) (hs : 0 < s) (hF : IsTubeOrbit W (r + s) x F) {u : ι → ℂ} (hu : u ∈ tube ι s) :
    IsTubeOrbit W r (F u) fun w => cexp (-complexForm M w u * I) • F (w + u) := by
  have hmem : ∀ w : ι → ℂ, w ∈ tube ι r → ∀ v ∈ tube ι s, w + v ∈ tube ι (r + s) :=
    fun w hw v hv i => by
      rw [Pi.add_apply, add_im]
      exact (abs_add_le _ _).trans_lt (add_lt_add (hw i) (hv i))
  refine ⟨DifferentiableOn.smul ?_ (hF.1.comp (by fun_prop) fun w hw => hmem w hw u hu),
    fun w => Eq.symm ?_⟩
  · simp only [complexForm]
    fun_prop
  · refine eqOn_tube hs (F := fun u => W w (F u))
      (G := fun u => cexp (-complexForm M (fun i => w i) u * I) • F ((fun i => (w i : ℂ)) + u))
      ((W w).differentiable.comp_differentiableOn (hF.1.mono (tube_mono (by linarith))))
      (DifferentiableOn.smul ?_ (hF.1.comp (by fun_prop) fun v hv i => ?_)) (fun v => ?_) hu
    · simp only [complexForm]
      fun_prop
    · rw [Pi.add_apply, add_im, ofReal_im, zero_add]
      exact (hv i).trans_le (by linarith)
    · have h1 := DFunLike.congr_fun (hW w v) x
      have h2 := hF.2 (w + v)
      simp only [Pi.add_apply, ofReal_add] at h2
      simp only [hF.2 v, complexForm]
      refine h1.trans ?_
      rw [smul_apply, ← h2]
      congr 2
      push_cast
      ring

end IsTubeOrbit

section Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {W : (ι → ℝ) → H →L[ℂ] H} {M : ι → ι → ℝ} {k : ι → ℝ} {r Y : ℝ} {x : H} {F : (ι → ℂ) → H}

/-- The functional calculus of a unitary group as a continuous linear map. -/
def calculusCLM {U : ℝ → H →L[ℂ] H} (hU : UnitaryGroup U) : (ℝ →ᵇ ℂ) →L[ℂ] H →L[ℂ] H :=
  hU.calculus.toAlgHom.toLinearMap.mkContinuous 1 fun f => by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (hU.norm_calculus_apply_le f)

/-- The form of a multiple on the left. -/
theorem complexForm_mul_left (M : ι → ι → ℝ) (c : ℂ) (a b : ι → ℂ) :
    complexForm M (fun i => c * a i) b = c * complexForm M a b := by
  simp only [complexForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

/-- The form of a multiple on the right. -/
theorem complexForm_mul_right (M : ι → ι → ℝ) (c : ℂ) (a b : ι → ℂ) :
    complexForm M a (fun i => c * b i) = c * complexForm M a b := by
  simp only [complexForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

/-- The commutator of a generator with the exponentials. -/
def commutatorForm (M : ι → ι → ℝ) (k : ι → ℝ) (v : ι → ℂ) : ℂ :=
  complexForm M (fun i => k i) v - complexForm M v fun i => k i

/-- A bounded function of a generator, holomorphic in a strip, maps vectors whose orbit extends to
a tube to such vectors. -/
theorem IsTubeOrbit.calculus
    (hW : ∀ u v, W u * W v = cexp ((-∑ e, ∑ f, u e * v f * M e f : ℝ) * I) • W (u + v))
    (hU : UnitaryGroup fun t : ℝ => W (t • k)) {f : ℂ → ℝ →ᵇ ℂ}
    (hf : DifferentiableOn ℂ f {w | |w.im| < Y}) (hf0 : ∀ (c y : ℝ), f c y = f 0 (y + c))
    (hF : IsTubeOrbit W r x F) (hY : ∀ v ∈ tube ι r, |(commutatorForm M k v).im| < Y) :
    IsTubeOrbit W r (hU.calculus (f 0) x)
      fun v => hU.calculus (f (commutatorForm M k v)) (F v) := by
  refine ⟨?_, fun v => ?_⟩
  · have h1 : DifferentiableOn ℂ (fun v => calculusCLM hU (f (commutatorForm M k v)))
        (tube ι r) := by
      refine (calculusCLM hU).differentiable.comp_differentiableOn
        (hf.comp (Differentiable.differentiableOn ?_) hY)
      unfold commutatorForm complexForm
      fun_prop
    exact h1.clm_apply hF.1
  · set c : ℝ := ∑ e, ∑ f, k e * v f * M e f - ∑ e, ∑ f, v e * k f * M e f with hc
    have hform : commutatorForm M k (fun i => (v i : ℂ)) = c := by
      simp only [commutatorForm, complexForm, hc]
      push_cast
      rfl
    have hfc : f (c : ℂ) = (f 0).compContinuous ⟨fun y => y + c, by fun_prop⟩ :=
      BoundedContinuousFunction.ext fun y => hf0 c y
    rw [hform, hfc, hF.2]
    refine (hU.weyl_calculus c (W v) (fun t y => ?_) (f 0) x).symm
    have h1 := DFunLike.congr_fun (hW v (t • k)) y
    have h2 := DFunLike.congr_fun (hW (t • k) v) y
    simp only [mul_apply_eq_comp, smul_apply] at h1 h2
    rw [h1, h2, smul_smul, ← Complex.exp_add, add_comm v]
    congr 2
    have e1 : ∑ e, ∑ f, v e * (t • k) f * M e f = t * ∑ e, ∑ f, v e * k f * M e f := by
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    have e2 : ∑ e, ∑ f, (t • k) e * v f * M e f = t * ∑ e, ∑ f, k e * v f * M e f := by
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
    rw [e1, e2, hc]
    push_cast
    ring

end Calculus

end Published5.SchwartzAction
