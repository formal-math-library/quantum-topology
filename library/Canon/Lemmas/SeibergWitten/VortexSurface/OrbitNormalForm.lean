/-
The normal form of sections with zeros along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionNormalForm

/-!
# The normal form of orbit sections

Near the cores a section with zeros along closed orbits is a power of the coordinate of the tube, up
to a phase. It can be changed such that this holds in the tubes of half the radius.

## Main result

* `SeibergWitten.VortexSurface.IsOrbitSection.exists_hasPolynomialEnd`
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {m : ι → ℕ} {x₀ : Y → ℍ[ℝ]}

/-- **The normal form of orbit sections** in the tubes of half the radius. -/
theorem IsOrbitSection.exists_hasPolynomialEnd [Finite ι] (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hx₀ : IsOrbitSection he u v T m x₀) : ∃ (x : Y → ℍ[ℝ]) (d : ι → ℤ),
      IsOrbitSection he u v T m x ∧ HasPolynomialEnd T (m := m) 0 d x fun _ => x := by
  have hT' (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) :
      v (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0] :=
    ⟨(hT i).field_eq p hp, (hT i).direction_eq p hp⟩
  choose r k hr hk using hx₀.eventually_eq
  -- the quotients
  let G (i : ι) (p : ℝ × ℂ) : ℂ := if p.2 = 0 then exp (2 * Real.pi * I * k i * p.1 / (T i).period)
    else firstValue ((T i).pull x₀ p) / p.2 ^ m i
  have hG (i : ι) {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (hp' : p.2 ≠ 0) :
      x₀ (T i p) = orbitSpinor (G i p * p.2 ^ m i) := by
    have h1 := hx₀.imQ_mul (T i p)
    rw [(hT' i p hp).1, (hT' i p hp).2] at h1
    simp only [G, if_neg hp', (T i).pull_apply hp]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hp'), orbitSpinor_firstValue h1]
  have hG0 (i : ι) {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) (hp' : ‖p.2‖ < r i) :
      G i p = exp (2 * Real.pi * I * k i * p.1 / (T i).period) := by
    by_cases h : p.2 = 0
    · exact if_pos h
    · have h1 (w : ℂ) : firstValue (orbitSpinor w) = w := Complex.ext rfl (neg_neg _)
      simp only [G, if_neg h, (T i).pull_apply hp]
      rw [hk i p hp', h1, mul_div_cancel_right₀ _ (pow_ne_zero _ h)]
  have hGl (i : ι) (t : ℝ) (z : ℂ) : G i (t + (T i).period, z) = G i (t, z) := by
    simp only [G, (T i).pull_add_period]
    rw [phase_add _ _ (T i).period_pos.ne']
  obtain ⟨x, d, ℓ, -, hx, -, hxT⟩ := exists_isOrbitSection_of_quotient (he := he) (u := u) (m := m)
    (g := fun i => (T i).extend (G i)) hd hT' hx₀.contMDiff hx₀.imQ_mul (fun y hy h0 => by
      obtain ⟨i, t, -, rfl⟩ := hx₀.exists_eq y h0
      exact hy i ⟨(t, 0), by simpa using (T i).radius_pos, rfl⟩) (fun i y hy => by
      obtain ⟨p, hp, rfl⟩ := hy
      refine ⟨(LinearTube.contMDiffAt_of_comp he hp ?_).continuousAt, ?_⟩
      · have h1 : (T i).extend (G i) ∘ T i =ᶠ[𝓝 p] G i :=
          (LinearTube.eventually_lt hp).mono fun q hq => (T i).extend_apply (hGl i) hq
        refine ContDiffAt.congr_of_eventuallyEq ?_ h1
        by_cases h : p.2 = 0
        · refine (((contDiff_phase (k i) (T i).period).comp
            contDiff_fst).contDiffAt (x := p)).congr_of_eventuallyEq ?_
          filter_upwards [LinearTube.eventually_lt hp, continuousAt_snd.norm.eventually_lt_const
            (by simpa [h] using hr i : ‖p.2‖ < r i)] with q hq hq' using hG0 i hq hq'
        · refine (((firstValue.contDiff.contDiffAt.comp p (contMDiffAt_iff_contDiffAt.1
            (hx₀.contMDiff.contMDiffAt.comp p (LinearTube.contMDiffAt hp)))).mul
              ((contDiff_snd.pow (m i)).contDiffAt.inv (pow_ne_zero _ h)))).congr_of_eventuallyEq ?_
          filter_upwards [LinearTube.eventually_lt hp,
            continuousAt_snd.eventually_ne h] with q hq hq'
          simp only [G, if_neg hq', (T i).pull_apply hq]
          exact div_eq_mul_inv _ _
      · rw [(T i).extend_apply (hGl i) hp]
        by_cases h : p.2 = 0
        · simp only [G, if_pos h]
          exact exp_ne_zero _
        · intro h1
          have h2 := congrArg norm (hG i hp h)
          rw [h1, zero_mul, norm_orbitSpinor, norm_zero, norm_eq_zero] at h2
          obtain ⟨j, t, -, h3⟩ := hx₀.exists_eq _ h2
          have h4 : ‖((t, 0) : ℝ × ℂ).2‖ < (T j).radius := by simpa using (T j).radius_pos
          obtain rfl : i = j := by
            by_contra hij
            exact disjoint_left.1 (hd hij) ⟨p, hp, rfl⟩ ⟨_, h4, h3.symm⟩
          exact h (((T i).eq_iff _ _ hp h4).1 h3).1) fun i p hp hp' => by
      rw [(T i).extend_apply (hGl i) hp']
      exact hG i hp' (norm_pos_iff.1 (lt_of_lt_of_le (by linarith [(T i).radius_pos]) hp))
  refine ⟨x, d, hx, .of_forall fun s y _ => rfl, fun i => .of_forall fun s p hp => ?_⟩
  have hp' : ‖p.2‖ < (T i).radius := hp.trans (by linarith [(T i).radius_pos])
  rw [(hxT i p hp').1, (hxT i p hp').2 hp]
  simp [endPolynomial]

end SeibergWitten.VortexSurface
