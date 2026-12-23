/-
Limits of sections that are given by polynomials at an end.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionNormalForm
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeDecay

/-!
# Limits at polynomial ends

At an end let a section be constant in time off the tubes about some closed orbits, and given in the
tubes by polynomials with coefficients that decay exponentially. Then the section converges
exponentially with all derivatives.

## Main result

* `SeibergWitten.VortexSurface.HasPolynomialEnd.exists_hasEnd`
-/

open Complex EmbeddedContact.Ends Filter Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

/-- The spinors in a tube depend linearly on the values. -/
private def spinorCLM : ℂ →L[ℝ] ℍ[ℝ] :=
  reCLM.smulRight (orbitSpinor 1) + imCLM.smulRight (orbitSpinor I)

private theorem spinorCLM_apply (z : ℂ) : spinorCLM z = orbitSpinor z := by
  have h (w : ℂ) : (orbitSpinor w).re = 0 ∧ (orbitSpinor w).imI = 0 ∧ (orbitSpinor w).imJ = w.re ∧
      (orbitSpinor w).imK = -w.im := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [spinorCLM, h]

/-- Families of coefficients. -/
private theorem hasDecay_pi {m : ℕ} {δ : ℝ} {c : Fin m → ℝ × ℝ → ℂ} (hc : ∀ j, HasDecay δ (c j)) :
    HasDecay δ fun x j => c j x := by
  have h (s : Finset (Fin m)) : HasDecay δ fun x => ∑ j ∈ s,
      ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ) j (c j x) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (hasDecay_exp (-δ)).clm (0 : ℝ →L[ℝ] Fin m → ℂ)
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hc i).clm _).add ih
  simpa [Finset.univ_sum_single] using h Finset.univ

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*}
  {T : ι → LinearTube e} [T2Space Y] [CompactSpace Y] [Finite ι] {m : ι → ℕ}
  {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ} {d : ι → ℤ} {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]}

/-- **Sections converge at polynomial ends**, with all derivatives. -/
theorem HasPolynomialEnd.exists_hasEnd
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hc : ∀ i j, ∃ δ > 0, HasDecay δ (c i j)) (hx : HasPolynomialEnd T c d x σ) :
    ∃ w, HasEnd e w σ := by
  have hr (i : ι) := (T i).radius_pos
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ > 0, ∀ i j, HasDecay δ (c i j) := by
    have h1 (a : Σ i, Fin (m i)) : ∃ δ : Ioi (0 : ℝ), HasDecay δ (c a.1 a.2) := by
      obtain ⟨δ, hδ, h⟩ := hc a.1 a.2
      exact ⟨⟨δ, hδ⟩, h⟩
    choose δ hδ using h1
    obtain ⟨δ₀, h⟩ := Finite.exists_ge δ
    exact ⟨δ₀, δ₀.2, fun i j => (hδ ⟨i, j⟩).mono (h ⟨i, j⟩)⟩
  refine VortexSurface.exists_hasEnd he hσ hδ fun l => ?_
  simp only [pathDerivs_append]
  set f := pathDerivs e σ [0] with hf
  have h0 (s : ℝ) (y : Y) : f s y = deriv (fun s => σ s y) s := pathDeriv_unit_zero _ _ _
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1
    (hx.eventually_eq.and (eventually_all.2 hx.eventually_eq_tube))
  -- off smaller tubes the section does not move
  have h1 (s : ℝ) (hs : s₀ < s) (y : Y) (hy : ∀ i, y ∉ T i '' {p | ‖p.2‖ ≤ (T i).radius / 3}) :
      f s y = 0 := by
    rw [h0]
    by_cases h : ∃ i, y ∈ (T i).image ((T i).radius / 2)
    · obtain ⟨i, p, hp, rfl⟩ := h
      have hp' : (T i).radius / 3 ≤ ‖p.2‖ := le_of_not_ge fun h => hy i ⟨p, h, rfl⟩
      refine (Filter.EventuallyEq.deriv_eq (f := fun _ => orbitSpinor
        (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ m i)) ?_).trans (deriv_const _ _)
      filter_upwards [lt_mem_nhds hs] with s' hs'
      rw [(hs₀ s' hs'.le).2 i p hp, endPolynomial_eq_pow _ _ _ hp']
    · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => x y) ?_).trans (deriv_const _ _)
      filter_upwards [lt_mem_nhds hs] with s' hs' using (hs₀ s' hs'.le).1 y (not_exists.1 h)
  -- the velocity in the tubes
  have h2 (i : ι) : ∃ C, ∀ᶠ s in atTop, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ (T i).radius / 3 →
      ‖pathDerivs e f l s (T i p)‖ ≤ C * Real.exp (-(δ * s)) := by
    let A (p : ℝ × ℂ) : (Fin (m i) → ℂ) →L[ℝ] ℍ[ℝ] := spinorCLM ∘L ∑ j : Fin (m i),
      (ContinuousLinearMap.mul ℝ ℂ (exp (2 * Real.pi * I * d i * p.1 / (T i).period) *
        ((T i).cutoff (2 * p.2) • p.2 ^ (j : ℕ)))) ∘L ContinuousLinearMap.proj j
    have hA' (p : ℝ × ℂ) (b : Fin (m i) → ℂ) : A p b =
        spinorCLM (exp (2 * Real.pi * I * d i * p.1 / (T i).period) *
          (T i).cutoff (2 * p.2) • ∑ j, b j * p.2 ^ (j : ℕ)) := by
      simp only [A, ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.proj_apply, Finset.smul_sum, Finset.mul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [real_smul, real_smul]
      ring
    have hA : ContDiff ℝ ∞ A := by
      refine contDiff_const.clm_comp (.sum fun j _ => .clm_comp
        ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp (.mul ?_ (.fun_smul ?_ ?_))) contDiff_const)
      · exact (contDiff_phase _ _).comp contDiff_fst
      · exact (T i).contDiff_cutoff.comp (contDiff_const.mul contDiff_snd)
      · exact contDiff_snd.pow _
    refine exists_norm_pathDerivs_tube_le he (T := T i) hA
      ((hasDecay_pi (hδc i)).fderiv.clm (.apply ℝ (Fin (m i) → ℂ) ((1, 0) : ℝ × ℝ))) (f := f) ?_ l
      (by linarith [hr i])
    filter_upwards [eventually_gt_atTop s₀,
      eventually_comap.1 (hasDecay_pi (hδc i)).eventually_contDiffAt] with s hs hs' p hp
    by_cases hp' : ‖p.2‖ < (T i).radius / 2
    · have h3 : HasDerivAt (fun s' => fun j => c i j (s', p.1))
          (fderiv ℝ (fun x j => c i j x) (s, p.1) (1, 0)) s :=
        HasFDerivAt.comp_hasDerivAt (l := fun x j => c i j x) (f := fun s' => (s', p.1)) s
          ((hs' (s, p.1) rfl).differentiableAt (by simp)).hasFDerivAt
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s p.1))
      have h4 := ((A p).hasFDerivAt.comp_hasDerivAt s h3).const_add
        (orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ m i))
      refine (h0 _ _).trans (h4.congr_of_eventuallyEq ?_).deriv
      filter_upwards [lt_mem_nhds hs] with s' hs'
      rw [(hs₀ s' hs'.le).2 i p hp', endPolynomial, ← spinorCLM_apply, ← spinorCLM_apply, mul_add,
        map_add]
      exact congrArg _ (hA' p _).symm
    · rw [h1 s hs]
      · have h3 : (T i).cutoff (2 * p.2) = 0 := (T i).cutoff_eq_zero (by
          rw [norm_mul, Complex.norm_two]
          linarith [hr i])
        rw [hA', h3, zero_smul, mul_zero, map_zero]
      · rintro j ⟨q, hq, h⟩
        refine notMem_image hd hp (s := fun j => (T j).radius / 2) (fun j => by linarith [hr j])
          (not_lt.1 hp') j ⟨q, lt_of_le_of_lt (show ‖q.2‖ ≤ (T j).radius / 3 from hq) ?_, h⟩
        linarith [hr j]
  choose C hC using h2
  obtain ⟨C₀, hC₀⟩ := Finite.exists_le C
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ((eventually_all.2 hC).and (eventually_gt_atTop s₀))
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := s₁)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn (contMDiff_pathDerivs he
      (f := f) (contMDiff_pathDerivs he hσ [0]) l).continuous.continuousOn
  refine ⟨|C₀| + |M| * Real.exp (δ * s₁), fun t ht y => ?_⟩
  have h3 := Real.exp_pos (-(δ * t))
  rw [add_mul]
  rcases le_or_gt t s₁ with hts | hts
  · refine ((hM (t, y) ⟨⟨ht, hts⟩, trivial⟩).trans ?_).trans (le_add_of_nonneg_left (by positivity))
    rw [mul_assoc, ← Real.exp_add]
    refine (le_abs_self M).trans (le_mul_of_one_le_right (abs_nonneg M) (Real.one_le_exp ?_))
    nlinarith
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    by_cases h : ∃ i, y ∈ T i '' {p | ‖p.2‖ ≤ (T i).radius / 3}
    · obtain ⟨i, p, hp, rfl⟩ := h
      exact ((hs₁ t hts.le).1 i p hp).trans (mul_le_mul_of_nonneg_right
        ((hC₀ i).trans (le_abs_self C₀)) h3.le)
    · have h4 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), f q.1 q.2 = 0 := by
        filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ((hs₁ s₁ le_rfl).2.trans hts)),
          continuousAt_snd.eventually (eventually_all.2 fun i => ((T i).isClosed_image_le
            (by linarith [hr i])).isOpen_compl.mem_nhds (not_exists.1 h i))] with q hq hq'
          using h1 q.1 hq q.2 hq'
      rw [(pathDerivs_congr (e := e) (f := f) (g := fun _ _ => 0) h4 l).self_of_nhds,
        pathDerivs_zero, norm_zero]
      positivity

end SeibergWitten.VortexSurface
