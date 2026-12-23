/-
Sectors of a fan in polar coordinates and the ends of arcs at its centre.
-/
import Canon.Lemmas.Surface.GraphFaces
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Corners of a fan

The sector after a root of unity `u` consists of the points `r exp(iθ) u` with `0 < r` and
`0 < θ < 2π/k`, so two sectors are disjoint and a ray is in the closure of the two beside it only.
An arc of a graph that ends at the centre of a fan arrives along one ray and takes there all small
distances from the centre; so two different ends arrive along different rays.

## Main results

* `Surface.exists_polar_of_mem_sector`, `Surface.polar_mem_sector`
* `Surface.eq_of_mem_sector`: the sectors are disjoint.
* `Surface.eq_or_eq_of_mem_closure_sector`: the rays beside a sector.
* `Surface.IsArcGraph.exists_ray_germ`: the ray of an end of an arc.
* `Surface.IsArcGraph.ray_germ_injective`: distinct ends, distinct rays.
-/

open Set Function Topology Filter Metric
open scoped unitInterval Real

noncomputable section

namespace Surface

variable {k : ℕ} {u v z : ℂ}

theorem exp_mul_I_div_rayStep (k : ℕ) (θ : ℝ) :
    Complex.exp (θ * Complex.I) / rayStep k =
      Complex.exp (((θ - 2 * π / k : ℝ) : ℂ) * Complex.I) := by
  rw [rayStep, ← Complex.exp_sub]
  push_cast
  ring_nf

theorem step_le_pi (hk : 2 ≤ k) : 2 * π / k ≤ π := by
  rw [div_le_iff₀ (Nat.cast_pos.2 (by omega))]
  nlinarith [show (2 : ℝ) ≤ k by exact_mod_cast hk, Real.pi_pos]

/-- Points at angles between `0` and the step are in the sector. -/
theorem polar_mem_sector (hk : 2 ≤ k) (hu : u ^ k = 1) {r θ : ℝ} (hr : 0 < r) (h0 : 0 < θ)
    (h1 : θ < 2 * π / k) : (r : ℂ) * Complex.exp (θ * Complex.I) * u ∈ sector k u := by
  have hu0 := ne_zero_of_pow_eq_one (by omega : k ≠ 0) hu
  have hs := step_le_pi hk
  refine ⟨?_, ?_⟩
  · rw [mul_div_cancel_right₀ _ hu0, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h0 (h1.trans_le hs))
  · rw [← div_div, mul_div_cancel_right₀ _ hu0, mul_div_assoc, exp_mul_I_div_rayStep,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_neg_of_pos_of_neg hr
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

/-- The points of a sector in polar coordinates. -/
theorem exists_polar_of_mem_sector (hk : 2 ≤ k) (hu : u ^ k = 1) (hz : z ∈ sector k u) :
    ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧ θ < 2 * π / k ∧
      z = (r : ℂ) * Complex.exp (θ * Complex.I) * u := by
  have hu0 := ne_zero_of_pow_eq_one (by omega : k ≠ 0) hu
  set r := ‖z / u‖
  set θ := Complex.arg (z / u)
  have hzu : z / u = (r : ℂ) * Complex.exp (θ * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I _).symm
  obtain ⟨h1, h2⟩ := hz
  rw [← div_div, hzu, mul_div_assoc, exp_mul_I_div_rayStep, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im] at h2
  rw [hzu, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  have hr : 0 < r := (norm_nonneg (z / u)).lt_of_ne fun h => by
    rw [show r = 0 from h.symm, zero_mul] at h1
    exact h1.false
  have hθ : 0 < θ := by
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hr.le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le)]
  have hstep : θ < 2 * π / k := by
    by_contra hle
    push Not at hle
    linarith [mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hle)
      (by linarith [Complex.arg_le_pi (z / u), show (0 : ℝ) ≤ 2 * π / k by positivity]))]
  exact ⟨r, θ, hr, hθ, hstep, by rw [← hzu, div_mul_cancel₀ _ hu0]⟩

/-- **The sectors are disjoint.** -/
theorem eq_of_mem_sector (hk : 2 ≤ k) (hu : u ^ k = 1) (hv : v ^ k = 1) (hzu : z ∈ sector k u)
    (hzv : z ∈ sector k v) : u = v := by
  have hk0 : k ≠ 0 := by omega
  have hu0 := ne_zero_of_pow_eq_one hk0 hu
  obtain ⟨r, θ, hr, hθ0, hθ1, hz1⟩ := exists_polar_of_mem_sector hk hu hzu
  obtain ⟨r', φ, hr', hφ0, hφ1, hz2⟩ := exists_polar_of_mem_sector hk hv hzv
  obtain ⟨j, hj, hjv⟩ := exists_eq_rayStep_pow hk0 (show (v / u) ^ k = 1 by
    rw [div_pow, hv, hu, div_one])
  rw [div_eq_iff hu0] at hjv
  rw [hjv, hz1, show (r' : ℂ) * Complex.exp (φ * Complex.I) *
      (Complex.exp (((2 * π * j / k : ℝ) : ℂ) * Complex.I) * u) =
      (r' : ℂ) * Complex.exp (((φ + 2 * π * j / k : ℝ) : ℂ) * Complex.I) * u by
    push_cast
    rw [add_mul, Complex.exp_add]
    ring] at hz2
  have hz3 := mul_right_cancel₀ hu0 hz2
  have hrr : r = r' := by
    have := congrArg norm hz3
    rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
      mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hr'.le] at this
  subst hrr
  obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') hz3)
  have him : θ = φ + 2 * π * j / k + i * (2 * π) := by
    have := congrArg Complex.im hi
    simpa using this
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  rw [lt_div_iff₀ hkR] at hθ1 hφ1
  have him' : θ * k = φ * k + 2 * π * j + i * (2 * π) * k := by
    rw [him]
    field_simp
  have hlo : (-1 : ℝ) < j + i * k := by nlinarith [Real.pi_pos, mul_pos hθ0 hkR]
  have hhi : (j : ℝ) + i * k < 1 := by nlinarith [Real.pi_pos, mul_pos hφ0 hkR]
  have hlo' : (-1 : ℤ) < j + i * k := by exact_mod_cast hlo
  have hhi' : (j : ℤ) + i * k < 1 := by exact_mod_cast hhi
  have hj0 : j = 0 := by
    rcases lt_trichotomy i 0 with hi0 | hi0 | hi0
    · nlinarith [(show (j : ℤ) < k by exact_mod_cast hj)]
    · subst hi0
      omega
    · nlinarith [(show (0 : ℤ) < k by exact_mod_cast (show 0 < k by omega))]
  simp [hjv, hj0]

/-- A ray is in the closure of the sectors beside it only. -/
theorem eq_or_eq_of_mem_closure_sector (hk : 2 ≤ k) (hu : u ^ k = 1) (hv : v ^ k = 1) {x : ℝ}
    (hx : 0 < x) (h : (x : ℂ) * v ∈ closure (sector k u)) : v = u ∨ v = u * rayStep k := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨z, hz, hzu⟩ := mem_closure_iff_nhds.1 h _ (eventually_mem_sector hk hv hx)
  rcases lt_trichotomy (z / v).im 0 with hs | hs | hs
  · right
    rw [eq_of_mem_sector hk hu (by rw [div_pow, hv, rayStep_pow hk0, div_one]) hzu (hz.2.1 hs),
      div_mul_cancel₀ _ (rayStep_ne_zero k)]
  · exact absurd (hz.2.2 hs) (notMem_star_of_mem_sector hk hu hzu)
  · exact Or.inl (eq_of_mem_sector hk hu hv hzu (hz.1 hs)).symm

variable {S : Type} [TopologicalSpace S] {ι : Type*} {P : Finset S} {c : ι → C(I, S)}
  {e : ℂ → S}

/-- **The ray of an end of an arc.** Near an end at the centre the arc runs on one ray, and any
neighbourhood of the end takes all small distances from the centre there. -/
theorem IsArcGraph.exists_ray_germ (hP : IsArcGraph P c) (he : IsFan (graph P c) e k)
    (heP : e 0 ∈ P) {l : ι} {ε₀ : I} (hl : c l ε₀ = e 0) :
    ∃ v : ℂ, v ^ k = 1 ∧
      (∀ᶠ s in 𝓝 ε₀, 0 < s → s < 1 → ∃ x : ℝ, 0 < x ∧ c l s = e ((x : ℂ) * v)) ∧
      ∀ N ∈ 𝓝 ε₀, ∃ ρ > 0, ∀ x ∈ Ioc (0 : ℝ) ρ,
        ∃ s ∈ N, 0 < s ∧ s < 1 ∧ c l s = e ((x : ℂ) * v) := by
  have hk := he.two_le
  have hk0 : k ≠ 0 := by omega
  -- the pieces of the arc near the end
  have hpiece : ∀ N ∈ 𝓝 ε₀, ∃ T : Set I, T ⊆ N ∧ IsPreconnected T ∧ ε₀ ∈ closure T ∧
      T ⊆ Ioo 0 1 ∧ c l '' T ⊆ range e ∧ ∀ᶠ s in 𝓝 ε₀, 0 < s → s < 1 → s ∈ T := by
    intro N hN
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hN
      ((c l).continuous.continuousAt.preimage_mem_nhds
        (he.isOpenEmbedding.isOpen_range.mem_nhds (hl ▸ mem_range_self 0))))
    refine ⟨ball ε₀ η ∩ Ioo 0 1, fun s hs => (hball hs.1).1, ?_, ?_, inter_subset_right, ?_, ?_⟩
    · have himg : Subtype.val '' (ball ε₀ η ∩ Ioo 0 1 : Set I) = ball (ε₀ : ℝ) η ∩ Ioo 0 1 := by
        ext x
        constructor
        · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨x, h2.1.le, h2.2.le⟩, ⟨h1, h2⟩, rfl⟩
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [himg]
      exact ((convex_ball _ _).inter (convex_Ioo _ _)).isPreconnected
    · have hcl : ε₀ ∈ closure (Ioo 0 1 : Set I) := by
        rw [closure_Ioo zero_ne_one]
        exact ⟨ε₀.2.1, ε₀.2.2⟩
      exact mem_closure_iff_nhds.2 fun O hO => by
        obtain ⟨s, hs, hs'⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem hO (ball_mem_nhds ε₀ hη))
        exact ⟨s, hs.1, hs.2, hs'⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact (hball hs.1).2
    · filter_upwards [ball_mem_nhds ε₀ hη] with s hs h0 h1 using ⟨hs, h0, h1⟩
  -- each lies on a ray and takes all small distances
  have hray : ∀ T : Set I, IsPreconnected T → ε₀ ∈ closure T → T ⊆ Ioo 0 1 →
      c l '' T ⊆ range e → ∃ v : ℂ, v ^ k = 1 ∧ (∀ s ∈ T, ∃ x : ℝ, 0 < x ∧
        c l s = e ((x : ℂ) * v)) ∧ ∃ ρ > 0, ∀ x ∈ Ioc (0 : ℝ) ρ, ∃ s ∈ T,
        c l s = e ((x : ℂ) * v) := by
    intro T hT hcl hIoo hsub
    set J : Set ℂ := e ⁻¹' (c l '' T)
    have hJim : e '' J = c l '' T := image_preimage_eq_of_subset hsub
    have hJc : IsPreconnected J := he.isOpenEmbedding.isInducing.isPreconnected_image.1
      (hJim ▸ hT.image _ (c l).continuous.continuousOn)
    have hTne : T.Nonempty := closure_nonempty_iff.1 ⟨_, hcl⟩
    have hJne : J.Nonempty := image_nonempty.1 (hJim ▸ hTne.image _)
    have hJ0 : (0 : ℂ) ∉ J := by
      rintro ⟨s, hs, hs'⟩
      exact hP.interior_notMem _ s (hIoo hs).1 (hIoo hs).2 (hs' ▸ heP)
    have hJs : J ⊆ star k := by
      rintro z ⟨s, _, hz⟩
      exact (he.mem_iff z).1 (hz ▸ Or.inr (mem_iUnion.2 ⟨_, mem_range_self s⟩))
    obtain ⟨v, hv, hv1, hJv⟩ := exists_ray_of_isPreconnected hJc hJne (Nat.pos_of_ne_zero hk0)
      hJs hJ0
    have hon : ∀ s ∈ T, ∃ x : ℝ, 0 < x ∧ (x : ℂ) * v ∈ J ∧ c l s = e ((x : ℂ) * v) := fun s hs => by
      obtain ⟨z, hz⟩ := hsub (mem_image_of_mem _ hs)
      have hzJ : z ∈ J := show e z ∈ c l '' T from hz ▸ mem_image_of_mem _ hs
      obtain ⟨x, hx, rfl⟩ := hJv z hzJ
      exact ⟨x, hx, hzJ, hz.symm⟩
    refine ⟨v, hv, fun s hs => (hon s hs).imp fun x hx => ⟨hx.1, hx.2.2⟩, ?_⟩
    obtain ⟨s₁, hs₁⟩ := hTne
    obtain ⟨ρ, hρ, hρJ, -⟩ := hon s₁ hs₁
    refine ⟨ρ, hρ, fun x hx => ?_⟩
    -- a point of the piece nearer to the centre
    obtain ⟨s₂, ⟨z, hz, hzs⟩, hs₂⟩ := mem_closure_iff_nhds.1 hcl _
      ((c l).continuous.continuousAt.preimage_mem_nhds (hl.symm ▸
        he.isOpenEmbedding.isOpenMap.image_mem_nhds (ball_mem_nhds (0 : ℂ) hx.1)))
    obtain ⟨x₂, hx₂, hx₂J, hs₂'⟩ := hon s₂ hs₂
    have hzv := he.isOpenEmbedding.injective (hzs.trans hs₂')
    rw [hzv, mem_ball_zero_iff, norm_mul, hv1, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx₂] at hz
    have hnorm : ∀ y : ℝ, 0 < y → ‖(y : ℂ) * v‖ = y := fun y hy => by
      rw [norm_mul, hv1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
    obtain ⟨w, hw, hwx⟩ := (hJc.image _ continuous_norm.continuousOn).Icc_subset
      (mem_image_of_mem _ hx₂J) (mem_image_of_mem _ hρJ)
      (show x ∈ Icc ‖(x₂ : ℂ) * v‖ ‖(ρ : ℂ) * v‖ by
        rw [hnorm _ hx₂, hnorm _ hρ]
        exact ⟨hz.le, hx.2⟩)
    obtain ⟨y, hy, rfl⟩ := hJv w hw
    replace hwx : ‖(y : ℂ) * v‖ = x := hwx
    rw [hnorm _ hy] at hwx
    subst hwx
    exact hw
  obtain ⟨T₀, -, hT₀, hcl₀, hI₀, hr₀, hev₀⟩ := hpiece univ univ_mem
  obtain ⟨v, hv, hon₀, -⟩ := hray T₀ hT₀ hcl₀ hI₀ hr₀
  refine ⟨v, hv, hev₀.mono fun s hs h0 h1 => hon₀ s (hs h0 h1), fun N hN => ?_⟩
  obtain ⟨T, hTN, hT, hcl, hI, hr, hev⟩ := hpiece N hN
  obtain ⟨v', hv', hon, ρ, hρ, hsur⟩ := hray T hT hcl hI hr
  obtain ⟨s, ⟨hs0, hs1⟩, hsI⟩ := mem_closure_iff_nhds.1 hcl _ (hev₀.and hev)
  obtain ⟨x, hx, hsx⟩ := hon₀ s (hs0 (hI hsI).1 (hI hsI).2)
  obtain ⟨x', hx', hsx'⟩ := hon s hsI
  have hh := he.isOpenEmbedding.injective (hsx.symm.trans hsx')
  have hxx : x = x' := by
    simpa [Complex.norm_eq_one_of_pow_eq_one hv hk0, Complex.norm_eq_one_of_pow_eq_one hv' hk0,
      abs_of_pos hx, abs_of_pos hx'] using congrArg norm hh
  rw [hxx] at hh
  obtain rfl := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hx'.ne') hh
  exact ⟨ρ, hρ, fun y hy => (hsur y hy).imp fun s hs => ⟨hTN hs.1, (hI hs.1).1, (hI hs.1).2, hs.2⟩⟩

/-- **Different ends arrive along different rays.** -/
theorem IsArcGraph.ray_germ_injective (hP : IsArcGraph P c) {l l' : ι} {ε₀ ε₁ : I}
    (hne : l ≠ l' ∨ ε₀ ≠ ε₁)
    (h₀ : ∀ N ∈ 𝓝 ε₀, ∃ ρ > 0, ∀ x ∈ Ioc (0 : ℝ) ρ,
      ∃ s ∈ N, 0 < s ∧ s < 1 ∧ c l s = e ((x : ℂ) * v))
    (h₁ : ∀ N ∈ 𝓝 ε₁, ∃ ρ > 0, ∀ x ∈ Ioc (0 : ℝ) ρ,
      ∃ s ∈ N, 0 < s ∧ s < 1 ∧ c l' s = e ((x : ℂ) * v)) : False := by
  obtain ⟨N₀, N₁, hN₀, hN₁, hd⟩ : ∃ N₀ N₁ : Set I, N₀ ∈ 𝓝 ε₀ ∧ N₁ ∈ 𝓝 ε₁ ∧
      (ε₀ ≠ ε₁ → Disjoint N₀ N₁) := by
    by_cases h : ε₀ = ε₁
    · exact ⟨univ, univ, univ_mem, univ_mem, fun hh => absurd h hh⟩
    · obtain ⟨A, B, hA, hB, ha, hb, hAB⟩ := t2_separation h
      exact ⟨A, B, hA.mem_nhds ha, hB.mem_nhds hb, fun _ => hAB⟩
  obtain ⟨ρ₀, hρ₀, hs₀⟩ := h₀ N₀ hN₀
  obtain ⟨ρ₁, hρ₁, hs₁⟩ := h₁ N₁ hN₁
  obtain ⟨s, hs, h0, h1, hse⟩ := hs₀ _ ⟨lt_min hρ₀ hρ₁, min_le_left ρ₀ ρ₁⟩
  obtain ⟨s', hs', -, -, hse'⟩ := hs₁ _ ⟨lt_min hρ₀ hρ₁, min_le_right ρ₀ ρ₁⟩
  obtain ⟨rfl, rfl⟩ := hP.interior_injective l l' s s' h0 h1 (hse.trans hse'.symm)
  rcases hne with h | h
  · exact h rfl
  · exact disjoint_left.1 (hd h) hs hs'

end Surface

end
