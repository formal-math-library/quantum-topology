/-
The direction of a field off a connected open set that contains its zeros.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.FrameCoeffContinuous
import Canon.Lemmas.FloerAnalysis.SpinClass.ConnectedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Rotations

/-!
# The direction of a field with zeros

The zeros of a field on a three-manifold come in pairs of opposite signs. If they lie in a connected
open set, then they cancel there: off this set the direction of the field is that of a global unit
field.

## Main results

* `SeibergWitten.HeegaardPlug.exists_unit_field`: the unit field.
-/

open Filter FloerAnalysis.SpinClass Function Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **A unit field** equal to the direction of a given field off a compact set, if the given field
agrees there with one without zeros. -/
theorem exists_unit_field_of_ne_zero [SigmaCompactSpace M]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : M → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) {C V : Set M} (hC : IsCompact C)
    (hV : IsOpen V) (hCV : C ⊆ V) (huv : ∀ x ∉ C, u x = ∑ k, v x k • e k x) :
    ∃ n : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧ (∀ x, n x ⬝ᵥ n x = 1) ∧
      ∀ x ∉ V, ∀ᶠ y in 𝓝 x, v y = √(v y ⬝ᵥ v y) • n y := by
  have hM : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨W, hW, hCW, hWV⟩ := exists_compact_between hC hV hCV
  set c : M → Fin 3 → ℝ := fun x k => he.coeff k x (u x)
  have hc : Continuous c := continuous_pi fun j =>
    FloerAnalysis.SpinAdmissible.continuous_frame_coeff he hu.1 j
  have hcv (x : M) (hx : x ∉ C) : c x = v x := funext fun k => by
    simp only [c]
    rw [huv x hx]
    exact he.coeff_sum_smul (mem_univ x) _ k
  have hc0 (x : M) : c x ≠ 0 := fun h => hu.2.1 x <| by
    rw [he.coeff_sum_eq u (mem_univ x)]
    exact Finset.sum_eq_zero fun k _ => by rw [show he.coeff k x (u x) = 0 from congrFun h k,
      zero_smul]
  obtain ⟨d, hd, hdS, -⟩ := hc.exists_contMDiff_approx_and_eqOn (𝓡 3) ⊤ (ε := fun x => ‖c x‖)
    hc.norm (fun x => norm_pos_iff.2 (hc0 x)) (S := (interior W)ᶜ) (U := Cᶜ)
    isOpen_interior.isClosed_compl (hC.isClosed.isOpen_compl.mem_nhdsSet.2
      (compl_subset_compl.2 hCW)) (hv.contMDiffOn.congr fun x hx => hcv x hx)
  have hd0 (x : M) : ∑ j, d x j ^ 2 ≠ 0 := fun h => by
    have h1 : d x = 0 := funext fun j => pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (d x j)).1 h j (Finset.mem_univ j))
    have h2 := hd x
    rw [h1, dist_zero_left] at h2
    exact h2.false
  have hdd (x : M) : d x ⬝ᵥ d x = ∑ j, d x j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
  refine ⟨fun x => (√(∑ j, d x j ^ 2))⁻¹ • d x, fun x =>
    (contDiffAt_inv_sqrt_smul (hd0 x)).comp_contMDiffAt (d.contMDiff x), fun x => ?_,
    fun x hx => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, hdd, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _), inv_mul_cancel₀ (hd0 x)]
  · filter_upwards [hW.isClosed.isOpen_compl.mem_nhds fun h => hx (hWV h)] with y hy
    have h1 : d y = v y := (hdS fun h => hy (interior_subset h)).trans
      (hcv y fun h => hy (interior_subset (hCW h)))
    rw [← hdd, h1, smul_inv_smul₀]
    rw [← h1, hdd]
    exact (Real.sqrt_pos.2 ((Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne (hd0 y).symm)).ne'

/-- **The direction of a field with zeros.** The zeros lie in a connected open set, and each has
flat coordinates in which the field is nowhere opposite to `±(x, y, -z)`. Each sign belongs to half
of the zeros. Then off this set the direction of the field is that of a global unit field. -/
theorem exists_unit_field [SigmaCompactSpace M] {ι : Type*} [Finite ι]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : M → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    {φ : ι ⊕ ι → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (hφ : ∀ j, IsSmoothChart (𝓡 3) (𝓡 3) (φ j)) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hφr : ∀ j, ball 0 r ⊆ (φ j).source) (hφe : ∀ j, ∀ p ∈ ball 0 r, ∀ k,
      mfderiv (𝓡 3) (𝓡 3) (φ j) p (EuclideanSpace.single k (1 : ℝ)) = ρ • e k (φ j p))
    {σ : ι ⊕ ι → ℝ} (hσ : ∀ i, σ (.inl i) * σ (.inr i) < 0)
    (hs : ∀ j, ∀ p ∈ ball 0 r, 0 ≤ σ j * (v (φ j p) ⬝ᵥ ![p 0, p 1, -p 2]))
    (h0 : ∀ x, v x = 0 → ∃ j, x = φ j 0) (hφi : Injective fun j => φ j 0) {V : Set M}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hφV : ∀ j, φ j 0 ∈ V) :
    ∃ n : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧ (∀ x, n x ⬝ᵥ n x = 1) ∧
      ∀ x ∉ V, ∀ᶠ y in 𝓝 x, v y = √(v y ⬝ᵥ v y) • n y := by
  classical
  have := Fintype.ofFinite ι
  have hσ0 (j : ι ⊕ ι) : σ j ≠ 0 := by
    obtain i | i := j
    exacts [left_ne_zero_of_mul (hσ i).ne, right_ne_zero_of_mul (hσ i).ne]
  have h0r : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 r := mem_ball_self hr
  -- small balls
  obtain ⟨U, hU, hUd⟩ := (finite_range fun j => φ j 0).t2_separation
  have hball (j : ι ⊕ ι) : ∃ s > 0, closedBall 0 s ⊆ ball 0 r ∩ φ j ⁻¹' (U (φ j 0) ∩ V) :=
    nhds_basis_closedBall.mem_iff.1 <| inter_mem (isOpen_ball.mem_nhds h0r) <|
      ((φ j).continuousAt (hφr j h0r)).preimage_mem_nhds
        (((hU _).2.inter hV).mem_nhds ⟨(hU _).1, hφV j⟩)
  choose s hs0 hsr using hball
  have hss (j : ι ⊕ ι) : closedBall 0 (s j) ⊆ (φ j).source := fun p hp => hφr j (hsr j hp).1
  have hUj {i j : ι ⊕ ι} {x : M} (hi : x ∈ φ i '' closedBall 0 (s i))
      (hj : x ∈ φ j '' closedBall 0 (s j)) : i = j := by
    obtain ⟨p, hp, rfl⟩ := hi
    obtain ⟨q, hq, hpq⟩ := hj
    by_contra hij
    exact disjoint_left.1 (hUd ⟨i, rfl⟩ ⟨j, rfl⟩ (hφi.ne hij)) (hsr i hp).2.1
      (hpq ▸ (hsr j hq).2.1)
  -- the field with linear zeros
  let b (j : ι ⊕ ι) : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨s j / 2, s j, by linarith [hs0 j], by linarith [hs0 j]⟩
  let l (p : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := ![p 0, p 1, -p 2]
  have hl : ContDiff ℝ ∞ l := contDiff_pi.2 fun k => by fin_cases k <;> simp [l] <;> fun_prop
  have hσl (j : ι ⊕ ι) : ContDiff ℝ ∞ fun p => σ j • l p := hl.const_smul (σ j)
  have hb0 (j : ι ⊕ ι) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ closedBall 0 (s j)) : b j p = 0 :=
    (b j).zero_of_le_dist (not_le.1 hp).le
  choose G hG hGφ hG0 using fun j => (hφ j).exists_contMDiff (K := closedBall 0 (s j))
    (g := fun p => b j p • (σ j • l p - v (φ j p)))
    ((b j).contDiff.contMDiff.contMDiffOn.smul ((hσl j).contMDiff.contMDiffOn.sub
      (hv.comp_contMDiffOn (hφ j).contMDiffOn))) (isCompact_closedBall _ _) (hss j)
    fun p hp => by rw [hb0 j hp.2, zero_smul]
  set v' : M → Fin 3 → ℝ := fun x => v x + ∑ j, G j x
  have hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' :=
    hv.add (contMDiff_finsetSum fun j _ => hG j)
  have hv'0 (x : M) (hx : ∀ j, x ∉ φ j '' closedBall 0 (s j)) : v' x = v x := by
    simp only [v', Finset.sum_eq_zero fun j _ => hG0 j x (hx j), add_zero]
  have hv'φ (j : ι ⊕ ι) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedBall 0 (s j)) :
      v' (φ j p) = (1 - b j p) • v (φ j p) + (b j p * σ j) • l p := by
    simp only [v']
    rw [Finset.sum_eq_single j (fun i _ hij => hG0 i _ fun h => hij (hUj h ⟨p, hp, rfl⟩))
      fun h => absurd (Finset.mem_univ j) h, hGφ j p (hss j hp), sub_smul, one_smul, smul_sub,
      smul_smul]
    abel
  have hll (p : EuclideanSpace ℝ (Fin 3)) : l p ⬝ᵥ ![p 0, p 1, -p 2] = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [l, sq, add_assoc]
  -- its zeros
  have hz (x : M) (hx : v' x = 0) : ∃ j, x = φ j 0 := by
    by_cases hxb : ∃ j, x ∈ φ j '' closedBall 0 (s j)
    · obtain ⟨j, p, hp, rfl⟩ := hxb
      have h1 := congrArg (fun c : Fin 3 → ℝ => σ j * (c ⬝ᵥ ![p 0, p 1, -p 2])) hx
      simp only [hv'φ j hp, add_dotProduct, smul_dotProduct, hll, zero_dotProduct, mul_zero,
        smul_eq_mul] at h1
      have h2 := hs j p (hsr j hp).1
      have h3 : (b j p) * (σ j ^ 2 * ‖p‖ ^ 2) = 0 := by
        have h4 := mul_nonneg (sub_nonneg.2 ((b j).le_one (x := p))) h2
        have h5 : 0 ≤ b j p * (σ j ^ 2 * ‖p‖ ^ 2) := mul_nonneg (b j).nonneg (by positivity)
        nlinarith
      obtain h4 | h4 := mul_eq_zero.1 h3
      · rw [hv'φ j hp, h4, zero_mul, zero_smul, add_zero, sub_zero, one_smul] at hx
        exact h0 _ hx
      · have h5 : ‖p‖ ^ 2 = 0 := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero 2 (hσ0 j))
        exact ⟨j, by rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)]⟩
    · push Not at hxb
      exact h0 x (hv'0 x hxb ▸ hx)
  -- linear charts
  set w : (x : M) → TangentSpace (𝓡 3) x := fun x => ∑ k, v' x k • e k x
  have hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M) :=
    ContMDiff.sum_section fun j _ => (contMDiff_pi_space.1 hv' j).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn he j)
  let f (j : ι ⊕ ι) := ((φ j).restrOpen (ball 0 (s j / 2)) isOpen_ball).symm
  let ε (j : ι ⊕ ι) : Fin 3 → ℝ := fun k => σ j / ρ * ![1, 1, -1] k
  have hfφ (j : ι ⊕ ι) (x : M) (hx : x ∈ (f j).source) : ∃ p ∈ ball 0 (s j / 2), x = φ j p ∧
      f j x = p := by
    obtain ⟨h1, h2⟩ := hx
    exact ⟨_, h2, ((φ j).right_inv h1).symm, rfl⟩
  have hsb (j : ι ⊕ ι) : ball (0 : EuclideanSpace ℝ (Fin 3)) (s j / 2) ⊆ closedBall 0 (s j) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hs0 j]))
  have hf (j : ι ⊕ ι) : IsLinearIn w (f j) (ε j) := by
    refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      ((hφ j).contMDiffOn_symm.mono fun x hx => hx.1) ((hφ j).contMDiffOn.mono fun p hp => hp.1),
      fun x hx => ?_⟩
    obtain ⟨p, hp, rfl, hpf⟩ := hfφ j x hx
    have hps := hss j (hsb j hp)
    have hpx := (φ j).map_source hps
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) (φ j p) :=
      mfderiv (𝓡 3) (𝓡 3) (φ j) p
    have h1 : w (φ j p) = D ((σ j / ρ) • WithLp.toLp 2 (l p)) := by
      have h3 : v' (φ j p) = σ j • l p := by
        rw [hv'φ j (hsb j hp), (b j).one_of_mem_closedBall (ball_subset_closedBall hp), sub_self,
          zero_smul, zero_add, one_mul]
      have h4 : (σ j / ρ) • WithLp.toLp 2 (l p) =
          ∑ k, (σ j / ρ * l p k) • EuclideanSpace.single k (1 : ℝ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [h4, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h3, map_smul, show D (EuclideanSpace.single k 1) = _ from hφe j p (hsr j (hsb j hp)).1 k,
        smul_smul, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hρ.ne']
    rw [h1, hpf]
    have hmd : (φ j).MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(hφ j).contMDiffOn.mdifferentiableOn (by simp),
        (hφ j).contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    refine (congrArg (fun A => A ((σ j / ρ) • WithLp.toLp 2 (l p)))
      (hmd.symm_comp_deriv hps)).trans ?_
    refine PiLp.ext fun k => ?_
    change ((σ j / ρ) • WithLp.toLp 2 (l p) : EuclideanSpace ℝ (Fin 3)) k = ε j k * p k
    fin_cases k <;> simp [ε, l]
  have hf0 (j : ι ⊕ ι) : φ j 0 ∈ (f j).source ∧ f j (φ j 0) = 0 := by
    have h1 := hφr j h0r
    have h2 : (φ j).symm (φ j 0) = 0 := (φ j).left_inv h1
    refine ⟨⟨(φ j).map_source h1, ?_⟩, h2⟩
    rw [mem_preimage, h2]
    exact mem_ball_self (half_pos (hs0 j))
  obtain ⟨u, hu, C, hCV, hC, huw⟩ := exists_ne_zero_off_compact hw.continuous hV hVc
    (p := fun i => φ (.inl i) 0) (q := fun i => φ (.inr i) 0) (by
      convert hφi using 1
      ext (i | i) <;> rfl) (fun i => hφV _) (fun i => hφV _)
    (fun x hx => by
      obtain ⟨i | i, hi⟩ := hz x (funext fun k => by
        rw [← he.coeff_sum_smul (mem_univ x) (v' x) k, show ∑ k, v' x k • e k x = 0 from hx,
          map_zero, Pi.zero_apply])
      exacts [⟨i, .inl hi⟩, ⟨i, .inr hi⟩])
    (fun i => hf (.inl i)) (fun i => (hf0 (.inl i)).1) (fun i => (hf0 (.inl i)).2)
    (fun i => hf (.inr i)) (fun i => (hf0 (.inr i)).1) (fun i => (hf0 (.inr i)).2)
    fun i => by
      have h1 : (∏ k, ε (.inl i) k) * ∏ k, ε (.inr i) k =
          (σ (.inl i) * σ (.inr i)) ^ 3 * (ρ ^ 6)⁻¹ := by
        simp only [ε, Fin.prod_univ_three]
        simp
        ring
      rw [h1]
      exact mul_neg_of_neg_of_pos (Odd.pow_neg (by decide) (hσ i)) (by positivity)
  refine exists_unit_field_of_ne_zero he hv hu (C := C ∪ ⋃ j, φ j '' closedBall 0 (s j))
    (hC.union (isCompact_iUnion fun j => (isCompact_closedBall _ _).image_of_continuousOn
      ((φ j).continuousOn.mono (hss j)))) hV (union_subset hCV (iUnion_subset fun j => ?_))
    fun x hx => ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (hsr j hp).2.2
  · rw [mem_union, mem_iUnion, not_or, not_exists] at hx
    rw [huw x hx.1]
    simp only [w, hv'0 x hx.2]

end SeibergWitten.HeegaardPlug
