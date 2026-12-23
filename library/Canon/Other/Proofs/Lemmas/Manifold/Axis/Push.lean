import Canon.Other.Proofs.Lemmas.Manifold.Axis.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops

/-!
# A closed curve pushed across an axis

In a copy of space that meets a closed set in its axis, a regular closed curve off the set has a
point nearest to the origin, and the segment from there to the origin meets it nowhere else. A
translation supported near the segment pushes the curve across the axis, which changes its class
off the set by the circle round the axis.

## Main results

* `Canon.exists_axisPush`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Real Manifold ContDiff RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A diffeotopy supported near the segment from `(-1/2, 0, 0)` to `(1, 0, 0)` that keeps the last
two coordinates and moves the second end of the segment to the first. -/
private lemma exists_segmentShift {W : Set E3} (hW : IsOpen W)
    (hseg : ∀ s ∈ Icc (-(1 / 2) : ℝ) 1, !₂[s, 0, 0] ∈ W) :
    ∃ G : E3 → E3, IsSupportedDiffeotopic G ∧ (∀ q ∉ W, G q = q) ∧
      (∀ q, G q 1 = q 1 ∧ G q 2 = q 2) ∧ G !₂[1, 0, 0] = !₂[-(1 / 2), 0, 0] := by
  let seg : ℝ → E3 := fun s => !₂[s, 0, 0]
  have hsc : Continuous seg := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_Icc.image hsc).exists_thickening_subset_open hW
    (image_subset_iff.2 hseg)
  set ρ := δ / 3 with hρdef
  have hρ : 0 < ρ := by positivity
  let χ₁ : ContDiffBump (1 / 4 : ℝ) := ⟨3 / 4, 3 / 4 + ρ, by norm_num, by linarith⟩
  let χ₂ : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let f : E3 → ℝ := fun q => χ₁ (q 0) * χ₂ (q 1) * χ₂ (q 2)
  have hproj : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hf : ContDiff ℝ ∞ f :=
    ((χ₁.contDiff.comp (hproj 0)).mul (χ₂.contDiff.comp (hproj 1))).mul
      (χ₂.contDiff.comp (hproj 2))
  have hbox : ∀ q, f q ≠ 0 → q ∈ thickening δ (seg '' Icc (-(1 / 2)) 1) := fun q hq => by
    have h0 : |q 0 - 1 / 4| < 3 / 4 + ρ := by
      by_contra h
      exact hq (by simp [f, χ₁.zero_of_le_dist (not_lt.1 h)])
    have h1 : |q 1| < ρ := by
      by_contra h
      exact hq (by simp [f, χ₂.zero_of_le_dist (x := q 1) (by simpa using not_lt.1 h)])
    have h2 : |q 2| < ρ := by
      by_contra h
      exact hq (by simp [f, χ₂.zero_of_le_dist (x := q 2) (by simpa using not_lt.1 h)])
    refine mem_thickening_iff.2 ⟨seg (max (-(1 / 2)) (min (q 0) 1)),
      mem_image_of_mem _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩, ?_⟩
    have hd : |q 0 - max (-(1 / 2)) (min (q 0) 1)| ≤ ρ := by
      rw [abs_lt] at h0
      rw [abs_le]
      rcases le_total (q 0) 1 with h | h <;> rcases le_total (-(1 / 2)) (q 0) with h' | h' <;>
        simp [h, max_def] <;> constructor <;> split_ifs <;> linarith
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, seg, Real.norm_eq_abs, sq_abs]
    simp
    rw [Real.sqrt_lt' hδ]
    nlinarith [sq_abs (q 0 - max (-(1 / 2)) (min (q 0) 1)), sq_abs (q 1), sq_abs (q 2),
      abs_nonneg (q 1), abs_nonneg (q 2), abs_nonneg (q 0 - max (-(1 / 2)) (min (q 0) 1))]
  have hfs : HasCompactSupport f := by
    refine HasCompactSupport.intro
      (((isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1)).image hsc).cthickening (r := δ)) fun q hq => ?_
    by_contra h
    exact hq (thickening_subset_cthickening _ _ (hbox q h))
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hfs.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * (C + 1))
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  set ε : ℝ := 3 / 2 / m with hεdef
  have hε : 0 < ε := by positivity
  let ex : E3 := EuclideanSpace.single 0 1
  have hX : ContDiff ℝ ∞ fun q => (-ε * f q) • ex := (hf.const_smul (-ε)).smul contDiff_const
  have hsmall : ∀ q, ‖fderiv ℝ (fun q => (-ε * f q) • ex) q‖₊ ≤ 1 / 2 := fun q => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const
      ((hf.differentiable (by simp) q).const_mul _),
      ContinuousLinearMap.norm_smulRight_apply, fderiv_const_mul (hf.differentiable (by simp) q),
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε]
    have hex : ‖ex‖ = 1 := by simp [ex]
    rw [hex, mul_one]
    refine (mul_le_mul_of_nonneg_left (hC q) hε.le).trans ?_
    push_cast
    rw [hεdef, div_mul_eq_mul_div, div_le_iff₀ hm0]
    linarith
  let X : E3 → E3 := fun q => q + (-ε * f q) • ex
  have hG : IsSupportedDiffeotopic X :=
    isSupportedDiffeotopic_add hX hsmall ((hfs.mul_left (f := fun _ => -ε)).smul_right)
  have hiter : ∀ n, IsSupportedDiffeotopic X^[n] := fun n => by
    induction n with
    | zero => exact isSupportedDiffeotopic_id
    | succ n ih => rw [iterate_succ']; exact hG.comp ih
  refine ⟨X^[m], hiter m, fun q hq => ?_, fun q => ?_, ?_⟩
  · refine IsFixedPt.iterate ?_ m
    have : f q = 0 := by
      by_contra h
      exact hq (hδW (hbox q h))
    simp [IsFixedPt, X, this]
  · suffices ∀ k, X^[k] q 1 = q 1 ∧ X^[k] q 2 = q 2 from this m
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ← ih.1, ← ih.2]
      constructor <;> simp [X, ex]
  · suffices ∀ k ≤ m, X^[k] !₂[1, 0, 0] = !₂[1 - k * ε, 0, 0] by
      rw [this m le_rfl, hεdef, mul_div_cancel₀ _ hm0.ne']
      norm_num
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : (k : ℝ) * ε ≤ 3 / 2 := by
        rw [hεdef, mul_div_assoc', div_le_iff₀ hm0]
        nlinarith [show (k : ℝ) ≤ m by exact_mod_cast (Nat.le_of_succ_le hk)]
      have h1 : f !₂[1 - k * ε, 0, 0] = 1 := by
        have a : χ₁ (1 - k * ε) = 1 := χ₁.one_of_mem_closedBall (by
          simp [χ₁, Real.dist_eq, abs_le]
          constructor <;> nlinarith [show (0 : ℝ) ≤ k * ε by positivity])
        simp [f, a, χ₂.one_of_mem_closedBall (mem_closedBall_self χ₂.rIn_pos.le)]
      rw [iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
      show _ + (-ε * f _) • ex = _
      rw [h1]
      ext i
      fin_cases i <;> simp [ex]; ring

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A regular simple closed curve off a closed set that enters a copy of space which meets the set
in its axis is pushed across the axis by an isotopy inside the copy, so that off the set its class
changes by a loop of which the circle round the axis is a multiple. -/
theorem exists_axisPush {Z : Set N} {φ : EuclideanSpace ℝ (Fin 3) → N}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hZ : ∀ x, φ x ∈ Z ↔ x 0 = 0 ∧ x 1 = 0) {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c)
    (hper : Periodic c 1) (hsimple : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k)
    (hreg : ∀ t, curveVelocity (𝓡 3) c t ≠ 0) (hcZ : ∀ t, c t ∉ Z) (hmeet : ∃ t, c t ∈ range φ)
    {γ : C(Circle, ↥Zᶜ)} (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : N) = c t)
    {μ : C(Circle, ↥Zᶜ)}
    (hμ : ∀ w : Circle, (μ w : N) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0]) :
    ∃ Φ, IsIsotopicToIdIn (𝓡 3) (range φ) Φ ∧ ∃ γ' : C(Circle, ↥Zᶜ),
      (∀ t : ℝ, (γ' (Circle.exp (2 * π * t)) : N) = Φ (c t)) ∧
      ∀ {A : Type} [AddCommGroup A] (θ : singularHomology 1 ↥Zᶜ →+ A) (S : AddSubgroup A),
        θ (loopHomologyClass γ) ∈ S → θ (loopHomologyClass μ) ∉ S →
          θ (loopHomologyClass γ') ∉ S := by
  set g : N → E3 := invFun φ
  have hgφ : ∀ y, g (φ y) = y := leftInverse_invFun hinj
  have hrange : IsOpen (range φ) := hφ.isLocalHomeomorph.isOpenMap.isOpen_range
  have hgs : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (φ y) := fun y => by
    have hl := hφ y
    have hN : hl.localInverse.source ∈ 𝓝 (φ y) :=
      hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source
    refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq
      (eventually_of_mem hN fun p hp => ?_)
    conv_lhs => rw [← hl.localInverse_right_inv hp, hgφ]
  -- the point of the curve nearest to the origin
  obtain ⟨t₁, q₁, hq₁⟩ := hmeet
  set R := ‖q₁‖
  have hKR : IsCompact (φ '' closedBall 0 R) :=
    (isCompact_closedBall _ _).image hφ.contMDiff.continuous
  set S := Icc (0 : ℝ) 1 ∩ c ⁻¹' (φ '' closedBall 0 R)
  have hSc : IsCompact S := isCompact_Icc.inter_right (hKR.isClosed.preimage hc.continuous)
  have hfract : ∀ t, c (Int.fract t) = c t := fun t => by
    rw [Int.fract]
    simpa using hper.sub_int_mul_eq ⌊t⌋ (x := t)
  have hSne : S.Nonempty := ⟨Int.fract t₁, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
    rw [mem_preimage, hfract, ← hq₁]
    exact ⟨q₁, mem_closedBall_zero_iff.2 le_rfl, rfl⟩⟩
  have hbc : ∀ t, c t ∈ range φ → ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (g ∘ c) t := fun t ht => by
    obtain ⟨y, hy⟩ := ht
    exact (hy ▸ hgs y).comp t (hc t)
  obtain ⟨t₀, ht₀, hmin⟩ := hSc.exists_isMinOn (f := fun t => ‖g (c t)‖) hSne fun t ht => by
    obtain ⟨y, -, hy⟩ := ht.2
    exact (hbc t ⟨y, hy⟩).continuousAt.norm.continuousWithinAt
  obtain ⟨p, hpR, hp⟩ := ht₀.2
  have hgp : g (c t₀) = p := by rw [← hp, hgφ]
  have hnear : ∀ t q, c t = φ q → ‖p‖ ≤ ‖q‖ := fun t q hq => by
    by_cases hqR : ‖q‖ ≤ R
    · have := isMinOn_iff.1 hmin (Int.fract t) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
        rw [mem_preimage, hfract, hq]
        exact ⟨q, mem_closedBall_zero_iff.2 hqR, rfl⟩⟩
      rwa [hfract, hq, hgφ, hgp] at this
    · exact (mem_closedBall_zero_iff.1 hpR).trans (not_le.1 hqR).le
  have hpA : p ∈ axisCompl := fun h => hcZ t₀ (hp ▸ (hZ p).2 h)
  have hev : ∀ᶠ t in 𝓝 t₀, c t ∈ range φ :=
    hc.continuous.continuousAt.preimage_mem_nhds (hrange.mem_nhds ⟨p, hp⟩)
  have hbs : ContDiffAt ℝ ∞ (g ∘ c) t₀ :=
    contMDiffAt_iff_contDiffAt.1 (hbc t₀ ⟨p, hp⟩)
  have hbd : HasDerivAt (g ∘ c) (deriv (g ∘ c) t₀) t₀ :=
    (hbs.differentiableAt (by simp)).hasDerivAt
  set v := deriv (g ∘ c) t₀
  have hperp : ⟪p, v⟫ = 0 := by
    have hloc : IsLocalMin (fun t => ‖g (c t)‖ ^ 2) t₀ := hev.mono fun t ⟨q, hq⟩ => by
      show ‖g (c t₀)‖ ^ 2 ≤ ‖g (c t)‖ ^ 2
      rw [hgp, ← hq, hgφ]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnear t q hq.symm) 2
    have := hloc.hasDerivAt_eq_zero hbd.norm_sq
    simpa [hgp] using this
  have hv : v ≠ 0 := fun h0 => hreg t₀ (by
    have hcomp : c =ᶠ[𝓝 t₀] φ ∘ (g ∘ c) := hev.mono fun t ⟨q, hq⟩ => by
      show c t = φ (g (c t))
      rw [← hq, hgφ]
    rw [curveVelocity, hcomp.mfderiv_eq, mfderiv_comp t₀ ((hφ _).mdifferentiableAt (by simp))
      ((hbc t₀ ⟨p, hp⟩).mdifferentiableAt (by simp)), mfderiv_eq_fderiv (f := g ∘ c)]
    show mfderiv (𝓡 3) (𝓡 3) φ ((g ∘ c) t₀) (fderiv ℝ (g ∘ c) t₀ (1 : ℝ)) = 0
    rw [fderiv_apply_one_eq_deriv, show deriv (g ∘ c) t₀ = 0 from h0]
    exact map_zero _)
  obtain ⟨D, hD, hD1, hDn, hDd⟩ := exists_axisCoordinates hbd hv
    (by rw [show (g ∘ c) t₀ = p from hgp]; exact hperp)
    (by rw [show (g ∘ c) t₀ = p from hgp]; exact hpA)
  have hD1' : D !₂[1, 0, 0] = p := hD1.trans hgp
  have hDn' : ∀ s : ℝ, ‖D !₂[s, 0, 0]‖ = |s| * ‖p‖ := fun s => by
    rw [hDn, show (g ∘ c) t₀ = p from hgp]
  -- an interval about the nearest parameter
  set u : ℝ → E3 := fun t => D.symm (g (c t))
  have hu0 : u t₀ = !₂[1, 0, 0] := by
    simp only [u, hgp, ← hD1']
    exact D.symm_apply_apply _
  have hus : ContDiffAt ℝ ∞ u t₀ := D.symm.contDiff.contDiffAt.comp t₀ hbs
  have hu1 : ContDiffAt ℝ ∞ (fun t => u t 1) t₀ :=
    ((EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).contDiff.contDiffAt).comp t₀ hus
  have hu1d : deriv (fun t => u t 1) t₀ = 1 := by
    have h : HasDerivAt (fun t => u t 1) ((!₂[0, 1, 0] : E3) 1) t₀ :=
      (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivAt t₀ hDd
    simpa using h.deriv
  obtain ⟨η, hη, hη'⟩ : ∃ η, (0 < η ∧ η < 1 / 2) ∧ ∀ t ∈ Icc (t₀ - η) (t₀ + η),
      c t ∈ range φ ∧ 0 < u t 0 ∧ ContDiffAt ℝ 1 (fun t => u t 1) t ∧
        0 < deriv (fun t => u t 1) t := by
    have h0 : ∀ᶠ t in 𝓝 t₀, 0 < u t 0 := by
      refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt).comp
        hus.continuousAt).eventually (Ioi_mem_nhds ?_)
      simp [hu0]
    have h1 := (hu1.of_le (m := 1) (by simp)).eventually (by simp)
    have h2 : ∀ᶠ t in 𝓝 t₀, 0 < deriv (fun t => u t 1) t := by
      have hcont : ContinuousAt (fun t => fderiv ℝ (fun t => u t 1) t (1 : ℝ)) t₀ :=
        (hu1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
      exact (hcont.congr (.of_forall fun t => fderiv_apply_one_eq_deriv)).eventually
        (Ioi_mem_nhds (by rw [hu1d]; exact one_pos))
    obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hev.and h0).and (h1.and h2))
    refine ⟨min (η / 2) (1 / 3), ⟨lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ht => ?_⟩
    have := min_le_left (η / 2) (1 / 3 : ℝ)
    obtain ⟨⟨a, b⟩, d, e⟩ := hb t (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact ⟨a, b, d, e⟩
  have ht₀I : t₀ ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  have hmono : StrictMonoOn (fun t => u t 1) (Icc (t₀ - η) (t₀ + η)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hη' t ht).2.2.1.continuousAt.continuousWithinAt)
      fun t ht => (hη' t (interior_subset ht)).2.2.2
  have hzero : ∀ t ∈ Icc (t₀ - η) (t₀ + η), u t 1 = 0 → t = t₀ := fun t ht h =>
    hmono.injOn ht ht₀I (h.trans (by rw [hu0]; simp))
  -- the rest of the curve misses the segment
  set χ : E3 → N := φ ∘ D
  have hχ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ :=
    fun x => (D.isLocalDiffeomorph x).comp (hg := hφ (D x))
  have hχi : Injective χ := hinj.comp D.injective
  have hχZ : ∀ x, χ x ∈ Z ↔ x ∉ axisCompl := fun x => by
    rw [show χ x = φ (D x) from rfl, hZ, ← hD x]
    exact not_not.symm
  have hχu : ∀ t, c t ∈ range φ → χ (u t) = c t := fun t ⟨q, hq⟩ => by
    show φ (D (D.symm (g (c t)))) = c t
    rw [D.apply_symm_apply, ← hq, hgφ]
  set K := c '' Icc (t₀ + η) (t₀ + 1 - η)
  have hK : IsCompact K := isCompact_Icc.image hc.continuous
  have hseg : ∀ s ∈ Icc (-(1 / 2) : ℝ) 1, !₂[s, 0, 0] ∈ (χ ⁻¹' K)ᶜ := by
    rintro s hs ⟨t, ht, hts⟩
    have h := hnear t _ hts
    rw [hDn'] at h
    have hpos : 0 < ‖p‖ := norm_pos_iff.2 fun h0 => hpA ⟨by simp [h0], by simp [h0]⟩
    have habs : 1 ≤ |s| := le_of_mul_le_mul_right (by linarith) hpos
    obtain rfl : s = 1 := by
      rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [hs.1, hs.2]
    rw [show χ !₂[1, 0, 0] = c t₀ by show φ (D _) = _; rw [hD1', hp]] at hts
    obtain ⟨k, hk⟩ := hsimple _ _ hts.symm
    have hk0 : (0 : ℝ) < k := by linarith [ht.1]
    have hk1 : (k : ℝ) < 1 := by linarith [ht.2]
    norm_cast at hk0 hk1
    omega
  obtain ⟨G, hG, hGfix, hGkeep, hG1⟩ :=
    exists_segmentShift (hK.isClosed.preimage hχ.contMDiff.continuous).isOpen_compl hseg
  have hrχ : range χ = range φ := by
    show range (φ ∘ D) = _
    exact D.surjective.range_comp φ
  have hiso : IsIsotopicToIdIn (𝓡 3) (range φ) (extendById χ G) :=
    isIsotopicToIdIn_extendById_of_supported hχ hχi hrχ.subset hG
  set Φ := extendById χ G
  have hΦK : ∀ x ∈ K, Φ x = x := fun x hx => by
    by_cases hr : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hr
      exact (extendById_apply hχi G q).trans (congrArg χ (hGfix q fun h => h hx))
    · exact Function.extend_apply' _ _ _ hr
  have hrest : ∀ t ∈ Icc (t₀ + η) (t₀ - η + 1), Φ (c t) = c t := fun t ht =>
    hΦK _ ⟨t, ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
  -- on the interval the new curve passes the other side
  have hloc : ∀ t ∈ Icc (t₀ - η) (t₀ + η), Φ (c t) = χ (G (u t)) ∧ G (u t) ∈ axisSlit (-1) ∧
      u t ∈ axisSlit 1 := fun t ht => by
    obtain ⟨hr, hx, -⟩ := hη' t ht
    refine ⟨(congrArg Φ (hχu t hr).symm).trans (extendById_apply hχi G (u t)), ?_,
      .inr (by simpa using hx)⟩
    by_cases h : u t 1 = 0
    · right
      rw [hzero t ht h, hu0, hG1]
      simp
    · left
      rwa [(hGkeep _).1]
  have hPhiZ : ∀ t, Φ (c t) ∉ Z := fun t => by
    obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico one_pos t (t₀ - η)
    rw [he]
    by_cases h : t' ≤ t₀ + η
    · obtain ⟨e, hs, -⟩ := hloc t' ⟨ht'.1, h⟩
      rw [e, hχZ, not_not]
      exact axisSlit_subset_axisCompl _ hs
    · rw [hrest t' ⟨(not_le.1 h).le, ht'.2.le⟩]
      exact hcZ _
  obtain ⟨γ', hγ'⟩ := exists_circleLoop (S := Zᶜ) (f := fun t => Φ (c t))
    (hiso.contMDiff.continuous.comp hc.continuous) (fun t => congrArg Φ (hper t)) hPhiZ
  refine ⟨Φ, hiso, γ', hγ', fun θ S hS hμS hS' => hμS ?_⟩
  let ι : C(↥axisCompl, ↥Zᶜ) := ⟨fun x => ⟨χ x, fun h => (hχZ _).1 h x.2⟩,
    (hχ.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ι₀ : C(↥axisCompl, ↥Zᶜ) := ⟨fun x => ⟨φ x, fun h => x.2 ((hZ _).1 h)⟩,
    (hφ.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcirc : ∀ w : Circle, (!₂[(w : ℂ).re, (w : ℂ).im, 0] : E3) ∈ axisCompl := fun w h => by
    simp at h
    exact Circle.coe_ne_zero w (Complex.ext h.1 h.2)
  let c₀ : C(Circle, ↥axisCompl) := ⟨fun w => ⟨_, hcirc w⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)) hcirc⟩
  let c₁ : C(Circle, ↥axisCompl) := ⟨fun w => ⟨D (c₀ w), (hD _).2 (c₀ w).2⟩,
    (D.continuous.comp (continuous_subtype_val.comp c₀.continuous)).subtype_mk _⟩
  obtain ⟨n, hn⟩ := exists_zsmul_loopHomologyClass_axis D hD (c := c₀) (c' := c₁)
    (fun w => rfl) fun w => rfl
  have hμn : loopHomologyClass μ = n • loopHomologyClass (ι.comp c₀) := by
    have := congrArg (singularHomologyMap 1 ι₀) hn
    rw [map_zsmul, singularHomologyMap_loopHomologyClass, singularHomologyMap_loopHomologyClass]
      at this
    rw [show μ = ι₀.comp c₀ from ContinuousMap.ext fun w => Subtype.ext (hμ w), this]
    rfl
  suffices h : θ (loopHomologyClass (ι.comp c₀)) ∈ S by
    rw [hμn, map_zsmul]
    exact S.zsmul_mem h n
  have hle : t₀ - η < t₀ + η := by linarith
  have huc : ContinuousOn u (Icc (t₀ - η) (t₀ + η)) := fun t ht =>
    (D.symm.continuous.continuousAt.comp (hbc t (hη' t ht).1).continuousAt).continuousWithinAt
  let a : C(Icc (t₀ - η) (t₀ + η), ↥axisCompl) :=
    ⟨fun t => ⟨u t, axisSlit_subset_axisCompl 1 (hloc t t.2).2.2⟩, huc.domRestrict.subtype_mk _⟩
  have hGc : Continuous G := by
    obtain ⟨f, C, -, hf, -, -, rfl, -⟩ := hG
    exact (hf.comp (contDiff_const.prodMk contDiff_id)).continuous
  let a' : C(Icc (t₀ - η) (t₀ + η), ↥axisCompl) :=
    ⟨fun t => ⟨G (u t), axisSlit_subset_axisCompl _ (hloc t t.2).2.1⟩,
      (hGc.comp huc.domRestrict).subtype_mk _⟩
  have hends : ∀ t (ht : t ∈ Icc (t₀ - η) (t₀ + η)), c t ∈ K → a ⟨t, ht⟩ = a' ⟨t, ht⟩ :=
    fun t ht hk => Subtype.ext (hGfix _ fun h => h (by
      show χ (u t) ∈ K
      rwa [hχu t (hη' t ht).1])).symm
  have hside : u (t₀ - η) 1 * u (t₀ + η) 1 < 0 := by
    have h0 : u t₀ 1 = 0 := by rw [hu0]; simp
    have h1 := hmono (left_mem_Icc.2 hle.le) ht₀I (by linarith)
    have h2 := hmono ht₀I (right_mem_Icc.2 hle.le) (by linarith)
    simp only [h0] at h1 h2
    exact mul_neg_of_neg_of_pos h1 h2
  rcases loopHomologyClass_crossing ι (γ := γ) (γ' := γ') (a := a) (a' := a') hle (by linarith)
    (fun t => ⟨Subtype.ext ((hγ t).trans (hχu t (hη' t t.2).1).symm), (hloc t t.2).2.2⟩)
    (fun t => ⟨Subtype.ext ((hγ' t).trans (hloc t t.2).1), (hloc t t.2).2.1⟩)
    (hends _ _ ⟨t₀ + 1 - η, ⟨by linarith, le_rfl⟩, by
      rw [show t₀ + 1 - η = t₀ - η + 1 by ring, hper]⟩)
    (hends _ _ ⟨t₀ + η, ⟨le_rfl, by linarith⟩, rfl⟩) hside
    (fun t ht => Subtype.ext ((hγ' t).trans ((hrest t ht).trans (hγ t).symm)))
    (μ := ι.comp c₀) (fun t h => congrArg ι (Subtype.ext (by
      show (!₂[_, _, _] : E3) = !₂[_, _, _]
      simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im]))) with e | e <;>
    rw [e] at hS'
  · simpa using S.sub_mem hS' hS
  · simpa using S.sub_mem hS hS'

end Canon

end
