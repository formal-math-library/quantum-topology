import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingTime

/-!
# Functions that grow along a field and are constant near its zeros

A function grows along a field, except at the zeros. We change it, so that it becomes constant near
the zeros, and still grows elsewhere.

## Main results

* `SeibergWitten.HeegaardPlug.GrowsAt.add`: sums of functions that grow.
* `SeibergWitten.HeegaardPlug.growsAt_comp`: composites with increasing functions.
* `SeibergWitten.HeegaardPlug.ExactField.exists_growsAt`: functions constant near the zeros.
-/

open Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ℝ → ExactField o}
  {N : ExactField o} {Z Z' : Set M} {f f' : M → ℝ} {x : M}

theorem GrowsAt.mono (h : GrowsAt G Z f x) (hZ : Z ⊆ Z') : GrowsAt G Z' f x := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.mono fun y hy s => ⟨(hy s).1, fun h1 => (hy s).2 fun h2 => h1 (hZ h2)⟩⟩

theorem GrowsAt.congr (h : GrowsAt G Z f x) (hf : f' =ᶠ[𝓝 x] f) : GrowsAt G Z f' x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, hf.eventuallyEq_nhds] with y hy hfy s
  have h1 : (G s).gradient f' y = (G s).gradient f y := funext fun k =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L ((G s).frame k y)) hfy.mfderiv_eq
  simpa only [h1] using hy s

/-- The components of the differential of a sum. -/
theorem ExactField.gradient_add (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hf' : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f')
    (x : M) : N.gradient (fun y => f y + f' y) x = N.gradient f x + N.gradient f' x :=
  funext fun k => frameDeriv_fun_add N.frame k (hf.mdifferentiableAt (by simp))
    (hf'.mdifferentiableAt (by simp))

/-- The components of the differential of a multiple. -/
theorem ExactField.gradient_const_mul (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (c : ℝ) (x : M) :
    N.gradient (fun y => c * f y) x = c • N.gradient f x :=
  funext fun k => (FrameHodge.frameDeriv_comp_fderiv (g := fun v : ℝ => c * v)
    (hf.mdifferentiableAt (by simp)) (by fun_prop) k).trans (by simp [gradient, mul_comm])

/-- Where a function is constant, its differential is zero. -/
theorem ExactField.gradient_eq_zero {c : ℝ} (h : ∀ᶠ y in 𝓝 x, f y = c) : N.gradient f x = 0 := by
  have h1 : f =ᶠ[𝓝 x] fun _ => c := h
  refine funext fun k => ?_
  rw [ExactField.gradient, frameDeriv, h1.mfderiv_eq.trans mfderiv_const]
  rfl

/-- **The sum** of two functions that grow. -/
theorem GrowsAt.add (h : GrowsAt G Z f x) (h' : GrowsAt G Z' f' x)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hf' : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f') :
    GrowsAt G (Z ∩ Z') (fun y => f y + f' y) x := by
  obtain ⟨c, hc, h1⟩ := h
  obtain ⟨c', hc', h2⟩ := h'
  refine ⟨min c c' / 2, by positivity, ?_⟩
  filter_upwards [h1, h2] with y h1 h2 s
  obtain ⟨h3, h4⟩ := h1 s
  obtain ⟨h5, h6⟩ := h2 s
  rw [ExactField.gradient_add hf hf']
  set a := (G s).gradient f y
  set b := (G s).gradient f' y
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h7 := h0 (a - b)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_comm b a] at h7 ⊢
  have h8 : min c c' * (a ⬝ᵥ a) ≤ c * (a ⬝ᵥ a) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (h0 a)
  have h9 : min c c' * (b ⬝ᵥ b) ≤ c' * (b ⬝ᵥ b) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (h0 b)
  have h10 : 0 < min c c' := lt_min hc hc'
  refine ⟨?_, fun h11 => ?_⟩
  · nlinarith
  · have h12 : 0 ≤ a ⬝ᵥ (G s).field y := (mul_nonneg hc.le (h0 a)).trans h3
    have h13 : 0 ≤ b ⬝ᵥ (G s).field y := (mul_nonneg hc'.le (h0 b)).trans h5
    by_cases h14 : y ∈ Z
    · linarith [h6 fun h15 => h11 ⟨h14, h15⟩, min_le_right c c']
    · linarith [h4 h14, min_le_left c c']

/-- **Multiples** of functions that grow. -/
theorem GrowsAt.const_mul (h : GrowsAt G Z f x) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {r : ℝ}
    (hr : 0 < r) : GrowsAt G Z (fun y => r * f y) x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨min (c / r) (r * c), by positivity, h.mono fun y hy s => ?_⟩
  obtain ⟨h1, h2⟩ := hy s
  rw [ExactField.gradient_const_mul hf]
  set a := (G s).gradient f y
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  refine ⟨?_, fun h3 => (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (h2 h3) hr.le)⟩
  have h0 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  calc _ ≤ c / r * (r * (r * (a ⬝ᵥ a))) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    _ = r * (c * (a ⬝ᵥ a)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hr.le

/-- The derivative of a function along a field is continuous. -/
theorem ExactField.continuous_gradient_dotProduct (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
    Continuous fun x => N.gradient f x ⬝ᵥ N.field x :=
  (N.continuous_mfderiv_vector hf).congr fun x => (N.gradient_dotProduct f x _).symm

/-- Where a function grows along a field, so do its composites with increasing functions. -/
theorem growsAt_comp {u : M → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ v, 0 ≤ deriv ψ v) (hx : 0 < N.gradient u x ⬝ᵥ N.field x) :
    GrowsAt (fun _ => N) {y | deriv ψ (u y) < 1} (fun y => ψ (u y)) x := by
  have h1 : Continuous fun y => N.gradient u y ⬝ᵥ N.gradient u y :=
    continuous_finsetSum _ fun k _ => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn N.isFrame k) hu).continuous.mul (contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn N.isFrame k) hu).continuous
  have h0 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h2 : Continuous fun y => deriv ψ (u y) := (hψ.continuous_deriv (by simp)).comp hu.continuous
  set a := N.gradient u x ⬝ᵥ N.field x
  set D := N.gradient u x ⬝ᵥ N.gradient u x + 1
  set E := deriv ψ (u x) + 1
  have hD : 0 < D := by linarith [h0 (N.gradient u x)]
  have hE : 0 < E := by linarith [hψ0 (u x)]
  refine ⟨min (a / 2 / (E * D)) (a / 2), by positivity, ?_⟩
  filter_upwards [h1.continuousAt.eventually (gt_mem_nhds (lt_add_one _)),
    h2.continuousAt.eventually (gt_mem_nhds (lt_add_one _)),
    (N.continuous_gradient_dotProduct hu).continuousAt.eventually
      (lt_mem_nhds (half_lt_self hx))] with y h3 h4 h5 s
  have h6 : N.gradient (fun y => ψ (u y)) y = deriv ψ (u y) • N.gradient u y := funext fun k => by
    refine (FrameHodge.frameDeriv_comp_fderiv (hu.mdifferentiableAt (by simp))
      (hψ.differentiable (by simp) _) k).trans ?_
    rw [← mul_one (frameDeriv _ _ _ _), ← smul_eq_mul, map_smul, fderiv_apply_one_eq_deriv]
    exact mul_comm _ _
  rw [h6, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h7 := hψ0 (u y)
  refine ⟨?_, fun h8 => ?_⟩
  · calc _ ≤ a / 2 / (E * D) * (deriv ψ (u y) * (E * D)) := by
          refine mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left (mul_le_mul h4.le h3.le
            (h0 _) hE.le) h7) (mul_nonneg h7 (mul_nonneg h7 (h0 _))) (by positivity)
      _ = deriv ψ (u y) * (a / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5.le h7
  · have h9 : 1 ≤ deriv ψ (u y) := not_lt.1 h8
    refine (min_le_right _ _).trans ?_
    nlinarith

/-- An increasing function that is constant near the points of a closed set. -/
private theorem exists_flat {V : Set ℝ} (hV : IsClosed V) {r : ℝ} (hr : 0 < r) : ∃ ψ : ℝ → ℝ,
    ContDiff ℝ ∞ ψ ∧ (∀ u, 0 ≤ deriv ψ u) ∧ (∀ v ∈ V, ∀ᶠ u in 𝓝 v, ψ u = ψ v) ∧
      ∀ u, deriv ψ u < 1 → ∃ v ∈ V, |u - v| < r := by
  have h1 : IsClosed (⋂ v ∈ V, {u : ℝ | r ≤ |u - v|}) := isClosed_biInter fun v _ =>
    isClosed_le continuous_const (by fun_prop)
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := ⊤) hV h1
    (disjoint_left.2 fun v hv h => by
      have h2 := mem_iInter₂.1 h v hv
      rw [mem_ofPred_eq, sub_self, abs_zero] at h2
      exact h2.not_gt hr)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ∀ u, HasDerivAt ψ (φ u) u :=
    ⟨_, fun u => (φ.contMDiff.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt⟩
  have h2 : deriv ψ = φ := funext fun u => (hψ u).deriv
  refine ⟨ψ, contDiff_infty_iff_deriv.2 ⟨fun u => (hψ u).differentiableAt,
    h2 ▸ φ.contMDiff.contDiff⟩, fun u => h2 ▸ (hφ u).1, fun v hv => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs, h3⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_nhdsSet_iff_forall.1 hφ0 v hv)
    filter_upwards [ball_mem_nhds v hs] with u hu
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball v s).isPreconnected
      (fun u _ => (hψ u).differentiableAt.differentiableWithinAt) (fun u hu => h2 ▸ h3 u hu) hu
        (mem_ball_self hs)
  · by_contra! h3
    rw [h2, hφ1.self_of_nhdsSet u (mem_iInter₂.2 h3)] at hu
    exact hu.false

/-- **A function that grows** along a field off its zeros is changed, so that it is constant near
the zeros. -/
theorem ExactField.exists_growsAt [CompactSpace M] [T2Space M] (N : ExactField o) {R O : Set M}
    (hR : IsClosed R) (hZ : Z.Finite) (hO : IsOpen O) (hZO : Z ⊆ O) {τ : M → ℝ}
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ) (hτN : ∀ x ∈ R, x ∉ Z → 0 < N.gradient τ x ⬝ᵥ N.field x) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ (∀ z ∈ Z, ∀ᶠ y in 𝓝 z, f y = f z) ∧
      ∀ x ∈ R, GrowsAt (fun _ => N) O f x := by
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hZ.isClosed hO.isClosed_compl (disjoint_compl_right_iff_subset.2 hZO)
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ := χ.contMDiff
  rw [eventually_nhdsSet_iff_forall] at hχ0
  have h1 (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => s * χ y := contMDiff_const.mul hχ
  have h2 (s : ℝ) (x : M) : N.gradient (fun y => τ y + s * χ y) x ⬝ᵥ N.field x =
      N.gradient τ x ⬝ᵥ N.field x + s * (N.gradient χ x ⬝ᵥ N.field x) := by
    rw [N.gradient_add hτ (h1 s), N.gradient_const_mul hχ, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
  -- a small number `s`
  have h3 : IsCompact (R \ {x | ∀ᶠ y in 𝓝 x, χ y = 0}) :=
    (hR.sdiff isOpen_setOfPred_eventually_nhds).isCompact
  have h4 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ R \ {x | ∀ᶠ y in 𝓝 x, χ y = 0},
      0 < N.gradient (fun y => τ y + s * χ y) x ⬝ᵥ N.field x := by
    refine h3.eventually_forall_of_forall_eventually fun x hx => ?_
    have h4 : Continuous fun p : ℝ × M => N.gradient τ p.2 ⬝ᵥ N.field p.2 +
        p.1 * (N.gradient χ p.2 ⬝ᵥ N.field p.2) :=
      ((N.continuous_gradient_dotProduct hτ).comp continuous_snd).add
        (continuous_fst.mul ((N.continuous_gradient_dotProduct hχ).comp continuous_snd))
    simp only [h2]
    refine h4.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using hτN x hx.1 fun h5 => hx.2 (hχ0 x h5)
  have hV := hZ.image τ
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∉ image2 (fun v v' => v' - v) (τ '' Z) (τ '' Z) \ {0} :=
    ((hV.image2 _ hV).subset sdiff_subset).isClosed.isOpen_compl.eventually_mem (by simp)
  obtain ⟨s, ⟨hs, hs'⟩, hs0 : 0 < s⟩ := (((h4.and h5).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨r, hr, h6⟩ : ∃ r > 0, ∀ v ∈ τ '' Z, ∀ v' ∈ τ '' Z, r ≤ |v + s - v'| := by
    have h6 : (image2 (fun v v' => v + s - v') (τ '' Z) (τ '' Z))ᶜ ∈ 𝓝 (0 : ℝ) :=
      (hV.image2 _ hV).isClosed.isOpen_compl.mem_nhds fun ⟨v, hv, v', hv', h⟩ => hs'
        ⟨⟨v, hv, v', hv', by linarith⟩, hs0.ne'⟩
    obtain ⟨r, hr, h7⟩ := Metric.mem_nhds_iff.1 h6
    exact ⟨r, hr, fun v hv v' hv' => not_lt.1 fun h8 =>
      h7 (by simpa using h8) ⟨v, hv, v', hv', rfl⟩⟩
  obtain ⟨ψ, hψ, hψ0, hψV, hψ1⟩ := exists_flat hV.isClosed (half_pos hr)
  have h7 : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => τ y + s * χ y := hτ.add (h1 s)
  have h8 := hψ.contMDiff.comp hτ
  have h9 := hψ.contMDiff.comp h7
  have h10 (z : M) (hz : z ∈ Z) : ∀ᶠ y in 𝓝 z, ψ (τ y) + ψ (τ y + s * χ y) =
      ψ (τ z) + ψ (τ z + s * χ z) := by
    filter_upwards [hχ0 z hz, hτ.continuous.continuousAt.eventually
      (hψV _ (mem_image_of_mem τ hz))] with y hy hy'
    rw [hy, (hχ0 z hz).self_of_nhds, mul_zero, add_zero, add_zero, hy']
  refine ⟨fun y => ψ (τ y) + ψ (τ y + s * χ y), h8.add h9, h10, fun x hx => ?_⟩
  by_cases hxZ : x ∈ Z
  · exact growsAt_of_const (h10 x hxZ) (hO.mem_nhds (hZO hxZ))
  refine ((growsAt_comp hτ hψ hψ0 (hτN x hx hxZ)).add (growsAt_comp h7 hψ hψ0 ?_) h8 h9).mono
    fun y hy => by_contra fun hyO => ?_
  · by_cases h11 : ∀ᶠ y in 𝓝 x, χ y = 0
    · rw [h2, ExactField.gradient_eq_zero h11, zero_dotProduct, mul_zero, add_zero]
      exact hτN x hx hxZ
    · exact hs x ⟨hx, h11⟩
  · obtain ⟨v, hv, h12⟩ := hψ1 _ hy.1
    obtain ⟨v', hv', h13⟩ := hψ1 _ hy.2
    rw [hχ1.self_of_nhdsSet y hyO, mul_one] at h13
    have h14 := h6 v hv v' hv'
    have h15 := abs_sub_le (v + s) (τ y + s) v'
    rw [add_sub_add_right_eq_sub, abs_sub_comm v] at h15
    linarith

end SeibergWitten.HeegaardPlug
