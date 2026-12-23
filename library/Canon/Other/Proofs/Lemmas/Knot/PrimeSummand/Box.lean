import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Recombine
import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Cap
import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Coordinates
import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Cylinder

/-!
# A box about an innermost disc

Let a disc of the unit sphere meet a second sphere in its rim only, transversally, and a knot in
one transversal point at most, inside the disc. A diffeomorphism of space makes the disc flat, the
second sphere the vertical cylinder and the knot the vertical axis, all within a box about the
disc, in which the unit sphere is the horizontal plane and the ball the space below it.

## Main results

* `Canon.Alexander.exists_diffeomorph_box`: the straightening for a flat disc;
* `Canon.Knot.exists_box`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology ComplexConjugate RealInnerProductSpace

namespace Canon.Alexander

/-- A periodic injective curve that crosses the horizontal plane at the origin is near it the
graph of a smooth function of the height. -/
lemma exists_graph_of_curve {k : ℝ → ℂ × ℝ} (hk : ContDiff ℝ ∞ k) (hper : Periodic k 1)
    (hinj : ∀ a b, k a = k b → ∃ n : ℤ, b = a + n)
    (hd : ∀ t, k t = 0 → deriv (fun s => (k s).2) t ≠ 0) :
    ∃ (c : ℝ → ℂ) (W : Set (ℂ × ℝ)), ContDiff ℝ ∞ c ∧ c 0 = 0 ∧ IsOpen W ∧ 0 ∈ W ∧
      (∀ t, k t ∈ W → 0 ∈ range k ∧ (k t).1 = c (k t).2 ∧ deriv (fun s => (k s).2) t ≠ 0) ∧
      (0 ∈ range k → ∀ᶠ s in 𝓝 0, (c s, s) ∈ range k) := by
  by_cases h0 : 0 ∈ range k
  swap
  · exact ⟨fun _ => 0, (range k)ᶜ, contDiff_const, rfl,
      (hper.compact_of_continuous one_ne_zero hk.continuous).isClosed.isOpen_compl, h0,
      fun t ht => (ht (mem_range_self t)).elim, fun h => (h0 h).elim⟩
  obtain ⟨t₀, ht₀⟩ := h0
  set g : ℝ → ℝ := fun s => (k s).2
  have hg : ContDiff ℝ ∞ g := contDiff_snd.comp hk
  set e := hg.contDiffAt.toOpenPartialHomeomorph g
    ((hg.differentiable (by simp) t₀).hasDerivAt.hasFDerivAt_equiv (hd t₀ ht₀)) (by simp)
  have he : ⇑e = g := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have ht₀e : t₀ ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hg0 : g t₀ = 0 := by simp [g, ht₀]
  -- the heights at which the inverse of the height is smooth
  set J : Set ℝ := e.source ∩ {t | deriv g t ≠ 0}
  have hJ : IsOpen J := e.open_source.inter (isOpen_ne_fun (hg.continuous_deriv (by simp))
    continuous_const)
  set O : Set ℝ := e.target ∩ e.symm ⁻¹' J
  have hO : IsOpen O := e.isOpen_inter_preimage_symm hJ
  have h0O : (0 : ℝ) ∈ O := by
    have h := e.map_source ht₀e
    rw [he, hg0] at h
    have hs := e.left_inv ht₀e
    rw [he, hg0] at hs
    exact ⟨h, by rw [mem_preimage, hs]; exact ⟨ht₀e, hd t₀ ht₀⟩⟩
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ := exists_contDiff_bump isCompact_singleton hO
    (singleton_subset_iff.2 h0O)
  obtain ⟨O₁, hO₁, h0O₁, hχO₁⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have hsub : O₁ ⊆ O := fun s hs => hχO (subset_tsupport _ (by
    rw [mem_support, hχO₁ s hs]; exact one_ne_zero))
  set c : ℝ → ℂ := fun s => χ s • (k (e.symm s)).1
  have hc : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : s ∈ tsupport χ
    · obtain ⟨hst, hsJ⟩ := hχO hs
      have hes : ContDiffAt ℝ ∞ e.symm s := e.contDiffAt_symm_deriv hsJ.2 hst
        (by rw [he]; exact (hg.differentiable (by simp) _).hasDerivAt)
        (by rw [he]; exact hg.contDiffAt)
      exact hχ.contDiffAt.smul (ContDiffAt.comp (g := fun t => (k t).1) s
        (contDiff_fst.comp hk).contDiffAt hes)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hs) fun x hx => by
          simp [c, image_eq_zero_of_notMem_tsupport hx])
  have hO₁0 : (0 : ℝ) ∈ O₁ := h0O₁ rfl
  have hgraph : ∀ t ∈ e.source, g t ∈ O₁ → (k t).1 = c (g t) := fun t ht htO => by
    have h := e.left_inv ht
    rw [he] at h
    simp [c, hχO₁ _ htO, h]
  have hc0 : c 0 = 0 := by
    rw [← hg0, ← hgraph t₀ ht₀e (hg0.symm ▸ hO₁0), ht₀]
    rfl
  set A : Set ℝ := Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ J
  have hA : IsClosed (k '' A) := ((isCompact_Icc.diff hJ).image hk.continuous).isClosed
  refine ⟨c, (k '' A)ᶜ ∩ Prod.snd ⁻¹' O₁, hc, hc0,
    hA.isOpen_compl.inter (hO₁.preimage continuous_snd), ⟨?_, hO₁0⟩, fun t ht => ?_, fun _ => ?_⟩
  · rintro ⟨t, ⟨hti, htJ⟩, htk⟩
    obtain ⟨n, hn⟩ := hinj t₀ t (ht₀.trans htk.symm)
    have hn0 : n = 0 := by
      have h1 : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hti.1], by linarith [hti.2]⟩
      rw [← Int.cast_abs] at h1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hn0, Int.cast_zero, add_zero] at hn
    exact htJ (hn ▸ ⟨ht₀e, hd t₀ ht₀⟩)
  · set n : ℤ := round (t - t₀)
    have hk' : ∀ s, k (s - n) = k s := fun s => by simpa using hper.sub_int_mul_eq n (x := s)
    have hJt : t - n ∈ J := by
      by_contra h
      refine ht.1 ⟨t - n, ⟨?_, h⟩, hk' t⟩
      obtain ⟨h1, h2⟩ := abs_le.1 (abs_sub_round (t - t₀))
      constructor <;> linarith
    have hgn : g (t - n) = g t := congrArg Prod.snd (hk' t)
    refine ⟨⟨t₀, ht₀⟩, ?_, ?_⟩
    · rw [← hk' t]
      exact hgraph _ hJt.1 (hgn.symm ▸ ht.2)
    · show deriv g t ≠ 0
      rw [show g = fun s => g (s - n) from funext fun s => (congrArg Prod.snd (hk' s)).symm,
        deriv_comp_sub_const]
      exact hJt.2
  · filter_upwards [hO₁.mem_nhds hO₁0] with s hs
    have h := e.right_inv (hsub hs).1
    rw [he] at h
    exact ⟨e.symm s, Prod.ext (by simp [c, hχO₁ s hs]) h⟩

/-- An equation with non-zero horizontal differential along the unit circle is equivalent near it
to one that differs from the distance from the axis, less one, by a function vanishing along the
circle to first order in the horizontal directions. -/
lemma exists_equation {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ w : ℂ, ‖w‖ = 1 → F (w, 0) = 0)
    (hne : ∀ w : ℂ, ‖w‖ = 1 → ∃ v, fderiv ℝ F (w, 0) (v, 0) ≠ 0) :
    ∃ E : ℂ × ℝ → ℝ, ContDiff ℝ ∞ E ∧ (∀ w : ℂ, ‖w‖ = 1 → E (w, 0) = 0) ∧
      (∀ w v : ℂ, ‖w‖ = 1 → fderiv ℝ E (w, 0) (v, 0) = 0) ∧
      ∀ (w : ℂ) (s : ℝ), 3 / 4 ≤ ‖w‖ → (‖w‖ - 1 + E (w, s) = 0 ↔ F (w, s) = 0) := by
  have htan : ∀ u : ℂ, ‖u‖ = 1 → fderiv ℝ F (u, 0) (Complex.I * u, 0) = 0 := fun u hu => by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I) * u) (Complex.I * u) 0 := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        Complex.I).cexp).mul_const u
    have h2 : HasFDerivAt F (fderiv ℝ F (u, 0))
        ((fun θ : ℝ => ((Complex.exp (θ * Complex.I) * u, (0 : ℝ)) : ℂ × ℝ)) 0) := by
      simpa using (hF.differentiable (by simp) (u, 0)).hasFDerivAt
    refine (HasFDerivAt.comp_hasDerivAt
      (f := fun θ : ℝ => ((Complex.exp (θ * Complex.I) * u, (0 : ℝ)) : ℂ × ℝ)) 0 h2
      (h1.prodMk (hasDerivAt_const 0 (0 : ℝ)))).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_))
    exact h0 _ (by simp [hu, Complex.norm_exp_ofReal_mul_I])
  have hrad : ∀ u v : ℂ, ‖u‖ = 1 →
      fderiv ℝ F (u, 0) (v, 0) = ⟪u, v⟫ * fderiv ℝ F (u, 0) (u, 0) := fun u v hu => by
    have hv : ((v, 0) : ℂ × ℝ) =
        (v * conj u).re • ((u, 0) : ℂ × ℝ) + (v * conj u).im • (Complex.I * u, (0 : ℝ)) := by
      refine Prod.ext ?_ (by simp)
      simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, ← mul_assoc, ← add_mul,
        Complex.re_add_im]
      rw [mul_assoc, Complex.conj_mul', hu]
      simp
    rw [hv, map_add, map_smul, map_smul, htan u hu, smul_zero, add_zero, smul_eq_mul,
      Complex.inner]
  obtain ⟨ν, hν, -, hνeq⟩ := exists_radial_field
  set a : ℂ → ℝ := fun w => fderiv ℝ F (ν w, 0) (ν w, 0)
  have ha : ContDiff ℝ ∞ a :=
    ((hF.fderiv_right (m := ∞) (by simp)).comp (hν.prodMk contDiff_const)).clm_apply
      (hν.prodMk contDiff_const)
  have hν1 : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖ν w‖ = 1 := fun w hw => by
    rw [hνeq w hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]
  have ha0 : ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → a w ≠ 0 := fun w hw h => by
    obtain ⟨v, hv⟩ := hne _ (hν1 w hw)
    exact hv (by rw [hrad _ v (hν1 w hw), show fderiv ℝ F (ν w, 0) (ν w, 0) = 0 from h, mul_zero])
  set σ : ℂ → ℝ := fun w => Real.smoothTransition (4 * ‖w‖ - 2)
  set E : ℂ × ℝ → ℝ := fun p => σ p.1 * ((a p.1)⁻¹ * F p - (‖p.1‖ - 1))
  have hσ1 : ∀ w : ℂ, 3 / 4 ≤ ‖w‖ → σ w = 1 := fun w hw =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hE : ContDiff ℝ ∞ E := contDiff_iff_contDiffAt.2 fun p => by
    rcases lt_or_ge ‖p.1‖ (1 / 2) with hp | hp
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with q hq
      have : σ q.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [mem_ofPred.1 hq])
      simp [E, this]
    · have hn : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => ‖q.1‖) p :=
        contDiffAt_fst.norm ℝ (norm_pos_iff.1 (by linarith : (0 : ℝ) < ‖p.1‖))
      exact (Real.smoothTransition.contDiff.contDiffAt.comp p
        ((contDiffAt_const.mul hn).sub contDiffAt_const)).mul
        ((((ha.comp contDiff_fst).contDiffAt.inv (ha0 _ hp)).mul hF.contDiffAt).sub
          (hn.sub contDiffAt_const))
  refine ⟨E, hE, fun w hw => by simp [E, h0 w hw, hw], fun w v hw => ?_, fun w s hw => ?_⟩
  · have hG : DifferentiableAt ℝ (fun q : ℂ × ℝ => (a q.1)⁻¹) (w, 0) :=
      ((ha.comp contDiff_fst).contDiffAt.inv
        (show (a ∘ Prod.fst) ((w, 0) : ℂ × ℝ) ≠ 0 from ha0 w (by linarith))).differentiableAt
        (by simp)
    have hN : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖)
        ((innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (w, 0) := by
      have h := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := (w, 0))).norm_sq).sqrt
        (by simp [hw])
      simpa [Real.sqrt_sq (norm_nonneg _), hw, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] using h
    have hev : E =ᶠ[𝓝 (w, 0)] fun q => (a q.1)⁻¹ * F q - (‖q.1‖ - 1) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show 3 / 4 < ‖((w, 0) : ℂ × ℝ).1‖ by simp only [hw]; norm_num)] with q hq
      simp [E, hσ1 q.1 (le_of_lt hq)]
    rw [hev.fderiv_eq, ((hG.hasFDerivAt.fun_mul (hF.differentiable (by simp) _).hasFDerivAt).fun_sub
      (hN.sub_const 1)).fderiv]
    have hνw : ν w = w := by rw [hνeq w (by linarith), hw, inv_one, one_smul]
    have ha1 : fderiv ℝ F (w, 0) (w, 0) ≠ 0 := by
      have h := ha0 w (by linarith)
      simpa [a, hνw] using h
    simp [h0 w hw, a, hνw, hrad w v hw, ha1, mul_comm]
  · have e : ‖w‖ - 1 + E (w, s) = (a w)⁻¹ * F (w, s) := by simp [E, hσ1 w hw]
    rw [e, mul_eq_zero_iff_left (inv_ne_zero (ha0 w (by linarith)))]

/-- Where the plane is all that goes into the sphere, a curve that crosses the sphere comes from
one that crosses the plane. -/
lemma snd_deriv_ne_zero {Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hS : ∀ p ∈ U, sqNorm (Φ p) = 1 ↔ p.2 = 0) {β : ℝ → ℂ × ℝ} {t : ℝ}
    (hβ : DifferentiableAt ℝ β t) (hmem : β t ∈ U) (hz : (β t).2 = 0)
    (hd : deriv (fun s => sqNorm (Φ (β s))) t ≠ 0) : (deriv β t).2 ≠ 0 := fun h => by
  set G : ℂ × ℝ → ℝ := fun p => sqNorm (Φ p)
  have hG : HasFDerivAt G (fderiv ℝ G (β t)) (β t) :=
    ((contDiff_sqNorm.comp Φ.contDiff).differentiable (by simp) _).hasFDerivAt
  refine hd ((hG.comp_hasDerivAt t hβ.hasDerivAt).deriv.trans ?_)
  have hβt : β t = ((β t).1, 0) := Prod.ext rfl hz
  have h1 : (fderiv ℝ G (β t)).comp (.inl ℝ ℂ ℝ) = 0 := by
    have h2 : HasFDerivAt (fun u => G (u, 0)) ((fderiv ℝ G (β t)).comp (.inl ℝ ℂ ℝ)) (β t).1 := by
      refine HasFDerivAt.comp (g := G) (β t).1 ?_
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) (β t).1 (0 : ℝ))
      rwa [← hβt]
    refine h2.unique ((hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq ?_)
    filter_upwards [(hU.preimage (by fun_prop : Continuous fun u : ℂ => ((u, 0) : ℂ × ℝ))).mem_nhds
      (show ((β t).1, 0) ∈ U from hβt ▸ hmem)] with u hu
    exact (hS _ hu).2 rfl
  have h3 : deriv β t = ContinuousLinearMap.inl ℝ ℂ ℝ (deriv β t).1 := Prod.ext rfl h
  rw [h3, ← ContinuousLinearMap.comp_apply, h1, zero_apply]

/-- A property that holds near height zero holds at the heights up to seven scaled down enough. -/
lemma eventually_forall_scaled {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℝ), P s) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u, |u| ≤ 7 → P (t * u) := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [ball_mem_nhds (0 : ℝ) (show 0 < r / 7 by positivity)] with t ht u hu
  refine hP ?_
  rw [Real.dist_eq, sub_zero, abs_mul]
  rw [mem_ball, Real.dist_eq, sub_zero] at ht
  nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg t)]

/-- With the height scaled down enough, a diffeomorphism that keeps heights and moves only points
near the axis carries a graph over the height through the origin to the axis, for `|h| ≤ 6`. -/
lemma exists_diffeomorph_axis {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hc0 : c 0 = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ y, (H y).2 = y.2) ∧
      (∀ y, 1 / 2 ≤ ‖y.1‖ → H y = y) ∧ (∀ w, H (w, 0) = (w, 0)) ∧
      ∀ y, |y.2| ≤ 6 → ‖c (t * y.2)‖ < 1 / 4 ∧ ((H y).1 = 0 ↔ y.1 = c (t * y.2)) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ξ : ContDiffBump (0 : ℝ) := ⟨6, 7, by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((χ.contDiff (n := ⊤)).continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hsmall : ∀ {r : ℝ}, 0 < r → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u, |u| ≤ 7 → ‖c (t * u)‖ < r :=
    fun hr => eventually_forall_scaled
      ((hc.continuous.norm.tendsto' 0 0 (by simp [hc0])).eventually_lt_const hr)
  filter_upwards [hsmall (show (0 : ℝ) < 1 / 4 by norm_num),
    hsmall (show 0 < 1 / (2 * (C + 1)) by positivity)] with t h₁ h₂
  set v : ℝ × ℂ → ℂ := fun q => -((χ q.2 * ξ q.1) • c (t * q.1))
  have hv : ContDiff ℝ ∞ v :=
    (((χ.contDiff.comp contDiff_snd).mul (ξ.contDiff.comp contDiff_fst)).smul
      (hc.comp (contDiff_const.mul contDiff_fst))).neg
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_fibre hv fun q u => by
    have d1 : HasFDerivAt (fun w => v (q.1, w)) ((fderiv ℝ v q).comp (.inr ℝ ℝ ℂ)) q.2 :=
      (hv.differentiable (by simp) (q.1, q.2)).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right q.1 q.2)
    have d2 := ((((χ.contDiff (n := ⊤)).differentiable (by simp) q.2).hasFDerivAt.mul_const
      (ξ q.1)).smul_const (c (t * q.1))).neg
    have h := DFunLike.congr_fun (d1.unique d2) u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      neg_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul] at h
    rw [h, norm_neg, norm_smul, norm_mul, Real.norm_of_nonneg ξ.nonneg]
    rcases lt_or_ge |q.1| 7 with hq | hq
    · have h3 : ‖fderiv ℝ χ q.2 u‖ ≤ (C + 1) * ‖u‖ :=
        ((fderiv ℝ χ q.2).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right ((hC _).trans (by linarith)) (norm_nonneg _))
      calc ξ q.1 * ‖fderiv ℝ χ q.2 u‖ * ‖c (t * q.1)‖
          ≤ 1 * ((C + 1) * ‖u‖) * (1 / (2 * (C + 1))) := mul_le_mul
            (mul_le_mul ξ.le_one h3 (norm_nonneg _) zero_le_one) (h₂ _ hq.le).le (norm_nonneg _)
            (by positivity)
        _ = 1 / 2 * ‖u‖ := by field_simp
    · rw [ξ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), zero_mul, zero_mul]
      positivity
  let e : (ℂ × ℝ) ≃L[ℝ] (ℝ × ℂ) := ContinuousLinearEquiv.prodComm ℝ ℂ ℝ
  refine ⟨(e.toDiffeomorph.trans Φ).trans e.symm.toDiffeomorph, ?_⟩
  set H := (e.toDiffeomorph.trans Φ).trans e.symm.toDiffeomorph
  have hH : ∀ y, H y = (y.1 - (χ y.1 * ξ y.2) • c (t * y.2), y.2) := fun y => by
    show e.symm (Φ (e y)) = _
    rw [hΦ, sub_eq_add_neg]
    rfl
  refine ⟨fun y => by rw [hH], fun y hy => ?_, fun w => ?_, fun y hy => ⟨h₁ _ (by linarith), ?_⟩⟩
  · rw [hH, χ.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul, zero_smul, sub_zero]
  · rw [hH, mul_zero, hc0, smul_zero, sub_zero]
  · have h0 : (H (c (t * y.2), y.2)).1 = 0 := by
      rw [hH, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (h₁ _ (by linarith)).le),
        ξ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)]
      simp
    refine ⟨fun h => congrArg Prod.fst (H.injective (a₁ := y) (a₂ := (c (t * y.2), y.2))
      (Prod.ext (h.trans h0.symm)
        ((congrArg Prod.snd (hH y)).trans (congrArg Prod.snd (hH (c (t * y.2), y.2))).symm))),
      fun h => ?_⟩
    rwa [show y = (c (t * y.2), y.2) from Prod.ext h rfl]

/-- A diffeomorphism that keeps heights and fixes the unit circle of the plane and its centre
takes the flat unit disc onto itself. -/
lemma image_planeDisc {H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h2 : ∀ y, (H y).2 = y.2)
    (hc : ∀ w : ℂ, ‖w‖ = 1 → H (w, 0) = (w, 0)) (h0 : H (0, 0) = (0, 0)) :
    H '' planeDisc 1 = planeDisc 1 := by
  have key : ∀ F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ y, (F y).2 = y.2) →
      (∀ w : ℂ, ‖w‖ = 1 → F (w, 0) = (w, 0)) → F (0, 0) = (0, 0) →
      F '' planeDisc 1 ⊆ planeDisc 1 := by
    intro F h2 hc h0
    set f : ℂ → ℂ := fun w => (F (w, 0)).1
    have hf : ∀ w, F (w, 0) = (f w, 0) := fun w => Prod.ext rfl (h2 _)
    have hin : f '' ball 0 1 ⊆ ball 0 1 := by
      refine ((convex_ball (0 : ℂ) 1).isPreconnected.image f
        (continuous_fst.comp (F.continuous.comp
          (by fun_prop))).continuousOn).subset_left_of_subset_union
        (v := {w | 1 < ‖w‖}) isOpen_ball (isOpen_lt continuous_const continuous_norm)
        (disjoint_left.2 fun w hw hw' => lt_asymm hw' (mem_ball_zero_iff.1 hw)) ?_
        ⟨f 0, mem_image_of_mem f (mem_ball_self one_pos), by simp [f, h0]⟩
      rintro _ ⟨w, hw, rfl⟩
      rcases lt_trichotomy ‖f w‖ 1 with h | h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · have e := F.injective ((hc _ h).trans (hf w).symm)
        have e' : f w = w := congrArg Prod.fst e
        rw [mem_ball_zero_iff, ← e', h] at hw
        exact absurd hw (lt_irrefl _)
      · exact Or.inr h
    rintro _ ⟨⟨w, s⟩, ⟨hw, rfl : s = 0⟩, rfl⟩
    refine ⟨?_, h2 _⟩
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact ball_subset_closedBall (hin (mem_image_of_mem f (mem_ball_zero_iff.2 h)))
    · rw [hc w h]; exact hw
  refine (key H h2 hc h0).antisymm fun p hp => ?_
  have h2' : ∀ y, (H.symm y).2 = y.2 := fun y => by
    rw [← h2 (H.symm y), H.apply_symm_apply]
  refine ⟨H.symm p, key H.symm h2' (fun w hw => ?_) ?_ (mem_image_of_mem _ hp),
    H.apply_symm_apply p⟩
  · conv_lhs => rw [← hc w hw]
    exact H.symm_apply_apply _
  · conv_lhs => rw [← h0]
    exact H.symm_apply_apply _

/-- A flat disc whose rim a surface crosses, and which meets the surface nowhere else and a closed
curve at its centre at most, transversally, has about it a box in the coordinates of which the
surface is the vertical cylinder and the curve the axis. -/
theorem exists_diffeomorph_box {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hDU : planeDisc 1 ⊆ U)
    {F : ℂ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h0 : ∀ w : ℂ, ‖w‖ = 1 → F (w, 0) = 0)
    (hin : ∀ w : ℂ, ‖w‖ < 1 → F (w, 0) ≠ 0)
    (hne : ∀ w : ℂ, ‖w‖ = 1 → ∃ v, fderiv ℝ F (w, 0) (v, 0) ≠ 0)
    {k : ℝ → ℂ × ℝ} (hk : ContDiff ℝ ∞ k) (hper : Periodic k 1)
    (hinj : ∀ a b, k a = k b → ∃ n : ℤ, b = a + n)
    (hd : ∀ t, k t = 0 → deriv (fun s => (k s).2) t ≠ 0)
    (hdisc : range k ∩ planeDisc 1 ⊆ {0}) :
    ∃ (S : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (κ : ℝ), 0 < κ ∧ S '' planeDisc 1 = planeDisc 1 ∧
      (∀ p ∈ cutBox κ, S p ∈ U ∧ ((S p).2 = 0 ↔ p.2 = 0) ∧ ((S p).2 < 0 ↔ p.2 < 0) ∧
        (F (S p) = 0 ↔ ‖p.1‖ = 1) ∧ (S p ∈ range k ↔ p.1 = 0 ∧ 0 ∈ range k)) ∧
      ∀ t, S.symm (k t) ∈ cutBox κ → deriv (fun s => (S.symm (k s)).2) t ≠ 0 := by
  obtain ⟨c, W, hc, hc0, hW, h0W, hgraph, hrev⟩ := exists_graph_of_curve hk hper hinj hd
  obtain ⟨E, hE, hE0, hEd, hEF⟩ := exists_equation hF h0 hne
  set O : Set (ℂ × ℝ) := U ∩ ((range k)ᶜ ∪ W)
  have hO : IsOpen O := hU.inter
    ((hper.compact_of_continuous one_ne_zero hk.continuous).isClosed.isOpen_compl.union hW)
  have hDO : planeDisc 1 ⊆ O := fun p hp => ⟨hDU hp, (em (p ∈ range k)).elim
    (fun h => Or.inr (by rw [hdisc ⟨h, hp⟩]; exact h0W)) Or.inl⟩
  obtain ⟨ε, hε, hεO⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    isCompact_singleton).exists_thickening_subset_open hO hDO
  obtain ⟨δ, hδ, hδε, hδ4, hT⟩ := exists_diffeomorph_cylinder hE hE0 hEd hε
  have hwide : ∀ w ∈ closedBall (0 : ℂ) (1 + δ), ((w, 0) : ℂ × ℝ) ∈ O := fun w hw => by
    rcases le_or_gt ‖w‖ 1 with h | h
    · exact hDO ⟨mem_closedBall_zero_iff.2 h, rfl⟩
    · refine hεO (mem_thickening_iff.2 ⟨(‖w‖⁻¹ • w, 0), ⟨?_, rfl⟩, ?_⟩)
      · simp [norm_ne_zero_iff.1 (by linarith : ‖w‖ ≠ 0)]
      · have e : w - ‖w‖⁻¹ • w = (1 - ‖w‖⁻¹) • w := by rw [sub_smul, one_smul]
        rw [Prod.dist_eq, dist_self, max_lt_iff, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg
          (sub_nonneg.2 (inv_le_one_of_one_le₀ h.le)), sub_mul, one_mul,
          inv_mul_cancel₀ (by linarith)]
        exact ⟨by linarith [mem_closedBall_zero_iff.1 hw], hε⟩
  have hO' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w ∈ closedBall (0 : ℂ) (1 + δ), ((w, s) : ℂ × ℝ) ∈ O :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w hw =>
      ((continuous_snd.prodMk continuous_fst).tendsto ((0 : ℝ), w)).eventually_mem
        (hO.mem_nhds (hwide w hw))
  have hF' : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w ∈ closedBall (0 : ℂ) (1 - δ), F (w, s) ≠ 0 :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w hw =>
      ((hF.continuous.comp (continuous_snd.prodMk continuous_fst)).tendsto
        ((0 : ℝ), w)).eventually_ne (hin w (by linarith [mem_closedBall_zero_iff.1 hw]))
  have hrev' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ∈ range k → ((c s, s) : ℂ × ℝ) ∈ range k := by
    by_cases h : 0 ∈ range k
    · exact (hrev h).mono fun s hs _ => hs
    · exact Eventually.of_forall fun s hs => absurd hs h
  obtain ⟨t, ⟨HT, hT2, hTfix, hTc, hTband⟩, ⟨hall, ⟨HK, hK2, hKfix, hK0, hKax⟩⟩, ht⟩ :=
    (hT.and ((((eventually_forall_scaled (hO'.and (hF'.and hrev'))).and
      (exists_diffeomorph_axis hc hc0)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
  have ht0 : (0 : ℝ) < t := ht
  let Z : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 t ht0.ne'))
  set H := HK.trans HT
  have hH2 : ∀ y, (H y).2 = y.2 := fun y => (hT2 _).trans (hK2 _)
  have hSZ : ∀ y, Z y = (y.1, t * y.2) := fun y => by simp [Z, mul_comm]
  refine ⟨H.symm.trans Z.toDiffeomorph, δ / 4, by positivity, ?_, ?_⟩
  · have hdiscH : H '' planeDisc 1 = planeDisc 1 := image_planeDisc hH2
      (fun w hw => by show HT (HK (w, 0)) = _; rw [hK0, hTc w hw])
      (show HT (HK (0, 0)) = _ by rw [hK0, hTfix _ (by simp; linarith)])
    have hs : H.symm '' planeDisc 1 = planeDisc 1 := by
      conv_lhs => rw [← hdiscH]
      simp [← image_comp]
    rw [Diffeomorph.coe_trans, image_comp, hs]
    refine (image_congr fun p hp => ?_).trans (image_id _)
    show Z p = p
    rw [hSZ]
    exact Prod.ext rfl (by simp [show p.2 = 0 from hp.2])
  -- the point of the original space over a point of the box
  have hbox : ∀ y : ℂ × ℝ, H y ∈ cutBox (δ / 4) → ‖y.1‖ < 1 + δ ∧ |y.2| ≤ 5 := fun y hy => by
    obtain ⟨hy1, hy2⟩ := hy
    rw [hH2] at hy2
    refine ⟨not_le.1 fun h => ?_, abs_le.2 hy2⟩
    have e : H y = y := by
      show HT (HK y) = y
      rw [hKfix y (by linarith), hTfix y (le_abs.2 (Or.inl (by linarith)))]
    rw [e, mem_closedBall_zero_iff] at hy1
    linarith
  have hmem : ∀ y : ℂ × ℝ, H y ∈ cutBox (δ / 4) → Z y ∈ O := fun y hy => by
    rw [hSZ]
    exact (hall y.2 (by linarith [(hbox y hy).2])).1 y.1
      (mem_closedBall_zero_iff.2 (hbox y hy).1.le)
  refine ⟨fun p hp => ?_, fun s hs => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y, H y = p := ⟨H.symm p, H.apply_symm_apply p⟩
    rw [show (H.symm.trans Z.toDiffeomorph) (H y) = Z y from congrArg Z (H.symm_apply_apply y)]
    obtain ⟨hy1, hy2⟩ := hbox y hp
    obtain ⟨-, hF'', hrev''⟩ := hall y.2 (by linarith)
    refine ⟨(hmem y hp).1, ?_, ?_, ?_, ?_⟩
    · rw [hSZ, hH2]; simp [ht0.ne']
    · rw [hSZ, hH2]; exact smul_neg_iff_of_pos_left ht0 (b := y.2)
    · rw [hSZ]
      rcases lt_or_ge |‖y.1‖ - 1| δ with h | h
      · have hy' : HK y = y := hKfix y (by linarith [(abs_lt.1 h).1])
        rw [show H y = HT y from congrArg HT hy', hTband y h (by linarith),
          hEF _ _ (by linarith [(abs_lt.1 h).1])]
      · have hle : ‖y.1‖ ≤ 1 - δ := by
          rcases le_abs.1 h with h | h <;> linarith
        have hz : ‖(HK y).1‖ ≤ 1 - δ := by
          rcases lt_or_ge ‖(HK y).1‖ (1 / 2) with h' | h'
          · linarith
          · have e' : HK y = y := HK.injective (hKfix (HK y) h')
            rwa [e']
        have e : H y = HK y := hTfix (HK y) (le_abs.2 (Or.inr (by linarith)))
        rw [e]
        exact iff_of_false (hF'' _ (mem_closedBall_zero_iff.2 hle)) (by linarith)
    · rw [hSZ]
      obtain ⟨hcs, hax⟩ := hKax y (by linarith)
      constructor
      · rintro ⟨s, hs⟩
        have hh := hmem y hp
        rw [hSZ, ← hs] at hh
        have hW' : k s ∈ W := hh.2.resolve_left fun h => h (mem_range_self s)
        obtain ⟨hr, hy, -⟩ := hgraph s hW'
        rw [hs] at hy
        refine ⟨?_, hr⟩
        have h1 : (HK y).1 = 0 := hax.2 hy
        rw [show H y = HK y from hTfix (HK y) (by rw [h1, norm_zero]; simp; linarith)]
        exact h1
      · rintro ⟨h, hr⟩
        have e : HK y = H y := HT.injective
          (hTfix (H y) (by rw [h, norm_zero]; simp; linarith)).symm
        rw [hax.1 (by rw [e]; exact h)]
        exact hrev'' hr
  · have hW' : k s ∈ W := by
      have h := hmem (Z.symm (k s)) hs
      rw [Z.apply_symm_apply] at h
      exact h.2.resolve_left fun h => h (mem_range_self s)
    rw [show (fun s => ((H.symm.trans Z.toDiffeomorph).symm (k s)).2) =
      fun s => t⁻¹ * (k s).2 from funext fun s => by
        show (H (Z.symm (k s))).2 = _
        rw [hH2]; simp [Z, mul_comm], deriv_const_mul_field]
    exact mul_ne_zero (inv_ne_zero ht0.ne') (hgraph s hW').2.2

end Canon.Alexander

namespace Canon.Knot

open Alexander

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A disc of the unit sphere, given by a parametrised plane covering the sphere less a point,
that meets a second sphere in its rim only, transversally there, and the knot in one transversal
point at most, has a box about it in which the unit sphere is the horizontal plane, the ball the
space below it, the second sphere the vertical cylinder and the knot the axis. -/
theorem exists_box {K : Knot} {χ : AmbientIsotopy} {D : ℂ → E} {q : E} (hD : ContDiff ℝ ∞ D)
    (hDi : Injective D) (hDd : ∀ z, Injective (fderiv ℝ D z)) (hq : q ∈ sphere (0 : E) 1)
    (hDr : range D = sphere 0 1 \ {q}) (hrim : D '' sphere 0 1 ⊆ χ.toFun 1 '' sphere 0 1)
    (hin : ∀ z ∈ ball (0 : ℂ) 1, D z ∉ χ.toFun 1 '' sphere 0 1)
    (htr : ∀ z ∈ sphere (0 : ℂ) 1, ∃ γ : ℝ → E, γ 0 = D z ∧
      (∀ᶠ s in 𝓝 0, γ s ∈ χ.toFun 1 '' sphere 0 1) ∧ DifferentiableAt ℝ γ 0 ∧
      ⟪D z, deriv γ 0⟫ ≠ 0)
    (hKrim : ∀ z ∈ sphere (0 : ℂ) 1, D z ∉ range K.curve)
    (hsub : (range K.curve ∩ D '' ball 0 1).Subsingleton)
    (hKd : ∀ t, K.curve t ∈ D '' ball 0 1 → ⟪K.curve t, deriv K.curve t⟫ ≠ 0) :
    ∃ (Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (κ : ℝ), 0 < κ ∧
      Φ '' planeDisc 1 = cylCoord '' (D '' closedBall 0 1) ∧
      (∀ p ∈ cutBox κ, (Φ p ∈ roundSphere ↔ p.2 = 0) ∧ (Φ p ∈ roundBall ↔ p.2 < 0) ∧
        (Φ p ∈ cylCoord '' (χ.toFun 1 '' sphere 0 1) ↔ ‖p.1‖ = 1) ∧
        (Φ p ∈ range (cylCoord ∘ K.curve) ↔
          p.1 = 0 ∧ (range K.curve ∩ D '' ball 0 1).Nonempty)) ∧
      ∀ t, Φ.symm (cylCoord (K.curve t)) ∈ cutBox κ →
        deriv (fun s => (Φ.symm (cylCoord (K.curve s))).2) t ≠ 0 := by
  -- put the puncture, if there is one, at the centre
  obtain ⟨z₀, hz₀, hz₀K⟩ : ∃ z₀ ∈ ball (0 : ℂ) 1,
      (range K.curve ∩ D '' ball 0 1).Nonempty → D z₀ ∈ range K.curve := by
    by_cases h : (range K.curve ∩ D '' ball 0 1).Nonempty
    · obtain ⟨_, hxK, z, hz, rfl⟩ := h
      exact ⟨z, hz, fun _ => hxK⟩
    · exact ⟨0, mem_ball_self one_pos, fun h' => absurd h' h⟩
  obtain ⟨M, hM0, hMfix⟩ := exists_diffeomorph_recentre (mem_ball_zero_iff.1 hz₀)
  have hMb : ∀ w, ‖w‖ < 1 → ‖M w‖ < 1 := fun w hw => not_le.1 fun h =>
    not_le.2 hw (M.injective (hMfix _ h) ▸ h)
  have hMd : ∀ w, Injective (fderiv ℝ M w) := fun w => by
    have e : (fderiv ℝ M.symm (M w)).comp (fderiv ℝ M w) = ContinuousLinearMap.id ℝ ℂ :=
      ((M.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp w
        (M.contDiff.differentiable (by simp) w).hasFDerivAt).unique
        ((hasFDerivAt_id w).congr_of_eventuallyEq (Eventually.of_forall M.symm_apply_apply))
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  set c : ℂ → ℂ × ℝ := fun w => cylCoord (D (M w))
  have hc : ContDiff ℝ ∞ c := cylCoord.contDiff.comp (hD.comp M.contDiff)
  have hcd : ∀ w, Injective (fderiv ℝ c w) := fun w => by
    have h : HasFDerivAt c ((cylCoord : E →L[ℝ] ℂ × ℝ).comp
        ((fderiv ℝ D (M w)).comp (fderiv ℝ M w))) w :=
      (cylCoord : E →L[ℝ] ℂ × ℝ).hasFDerivAt.comp w
        ((hD.differentiable (by simp) _).hasFDerivAt.comp w
          (M.contDiff.differentiable (by simp) w).hasFDerivAt)
    rw [h.fderiv]
    exact cylCoord.injective.comp ((hDd _).comp (hMd w))
  have hcr : range c = roundSphere \ {cylCoord q} := by
    rw [show c = cylCoord ∘ (D ∘ M) from rfl, range_comp,
      (show Surjective (M : ℂ → ℂ) from M.surjective).range_comp D, hDr,
      image_sdiff cylCoord.injective, image_singleton, image_cylCoord_sphere]
  obtain ⟨Φ₀, U, hU, hDU, hS, hB, hΦc⟩ := exists_diffeomorph_cap hc
    (cylCoord.injective.comp (hDi.comp M.injective)) hcd
    (show cylCoord q ∈ roundSphere from image_cylCoord_sphere ▸ mem_image_of_mem _ hq) hcr
  -- the second sphere and the knot in the coordinates of the cap
  set ψ : ℂ × ℝ → E := fun p => χ.invFun 1 (cylCoord.symm (Φ₀ p))
  set F : ℂ × ℝ → ℝ := fun p => ‖ψ p‖ ^ 2 - 1
  have hψ : ContDiff ℝ ∞ ψ :=
    (χ.smooth_inv_at 1).comp (cylCoord.symm.contDiff.comp Φ₀.contDiff)
  have hF : ContDiff ℝ ∞ F := ((contDiff_norm_sq ℝ).comp hψ).sub contDiff_const
  have hFT : ∀ p, F p = 0 ↔ cylCoord.symm (Φ₀ p) ∈ χ.toFun 1 '' sphere 0 1 := fun p => by
    rw [sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← mem_sphere_zero_iff_norm]
    exact ⟨fun h => ⟨_, h, χ.right_inv 1 _⟩, fun ⟨y, hy, e⟩ => by
      simp only [ψ, ← e, χ.left_inv]; exact hy⟩
  have hcD : ∀ w, ‖w‖ ≤ 1 → cylCoord.symm (Φ₀ (w, 0)) = D (M w) := fun w hw => by
    rw [hΦc w hw]; exact cylCoord.symm_apply_apply _
  set k : ℝ → ℂ × ℝ := fun s => Φ₀.symm (cylCoord (K.curve s))
  have hk : ContDiff ℝ ∞ k := Φ₀.symm.contDiff.comp (cylCoord.contDiff.comp K.contDiff_curve)
  have hΦk : ∀ s, Φ₀ (k s) = cylCoord (K.curve s) := fun s => Φ₀.apply_symm_apply _
  have hpunct : ∀ s w, k s = (w, 0) → ‖w‖ ≤ 1 → K.curve s = D (M w) ∧ w = 0 := by
    intro s w hs hw
    have e : K.curve s = D (M w) := by
      rw [← hcD w hw, ← hs, hΦk]; exact (cylCoord.symm_apply_apply _).symm
    refine ⟨e, ?_⟩
    have hlt : ‖w‖ < 1 := hw.lt_of_ne fun h => hKrim w (mem_sphere_zero_iff_norm.2 h)
      ⟨s, by rw [e, hMfix w h.ge]⟩
    have hm : D (M w) ∈ range K.curve ∩ D '' ball 0 1 :=
      ⟨⟨s, e⟩, mem_image_of_mem _ (mem_ball_zero_iff.2 (hMb w hlt))⟩
    exact M.injective ((hDi (hsub hm ⟨hz₀K ⟨_, hm⟩, mem_image_of_mem _ hz₀⟩)).trans hM0.symm)
  obtain ⟨S, κ, hκ, hSdisc, hbox, hdir⟩ := exists_diffeomorph_box hU hDU hF
    (fun w hw => (hFT _).2 (by
      rw [hcD w hw.le, hMfix w hw.ge]
      exact hrim (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw))))
    (fun w hw h => hin _ (mem_ball_zero_iff.2 (hMb w hw)) (hcD w hw.le ▸ (hFT _).1 h))
    (fun w hw => by
      obtain ⟨γ, hγ0, hγT, hγd, hγ⟩ := htr w (mem_sphere_zero_iff_norm.2 hw)
      set β : ℝ → ℂ × ℝ := fun s => Φ₀.symm (cylCoord (γ s))
      have hβd : DifferentiableAt ℝ β 0 := (Φ₀.symm.contDiff.differentiable (by simp) _).comp 0
        (cylCoord.differentiableAt.comp 0 hγd)
      have hwU : ((w, 0) : ℂ × ℝ) ∈ U := hDU ⟨mem_closedBall_zero_iff.2 hw.le, rfl⟩
      have hβ0 : β 0 = (w, 0) := by
        rw [show β 0 = Φ₀.symm (cylCoord (γ 0)) from rfl, hγ0]
        conv_lhs => rw [← hMfix w hw.ge, ← show Φ₀ (w, 0) = cylCoord (D (M w)) from hΦc w hw.le]
        exact Φ₀.symm_apply_apply _
      have hs : (deriv β 0).2 ≠ 0 := by
        refine snd_deriv_ne_zero hU hS hβd (hβ0.symm ▸ hwU) (by rw [hβ0]) ?_
        simp only [β, Φ₀.apply_symm_apply, sqNorm_cylCoord, hγd.hasDerivAt.norm_sq.deriv, hγ0]
        exact mul_ne_zero two_ne_zero hγ
      have hFβ : fderiv ℝ F (w, 0) (deriv β 0) = 0 := by
        have hd := (hF.differentiable (by simp) (β 0)).hasFDerivAt.comp_hasDerivAt 0
          hβd.hasDerivAt
        rw [hβ0] at hd
        refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [hγT] with s hs
        exact (hFT _).2 (by simpa [β] using hs)
      by_contra hall
      push Not at hall
      have hdec : ∀ u : ℂ × ℝ, fderiv ℝ F (w, 0) u = u.2 * fderiv ℝ F (w, 0) (0, 1) := fun u => by
        conv_lhs => rw [show u = (u.1, 0) + u.2 • ((0 : ℂ), (1 : ℝ)) by simp]
        rw [map_add, hall, map_smul, zero_add, smul_eq_mul]
      have hzero : fderiv ℝ F (w, 0) (0, 1) = 0 := by
        rw [hdec] at hFβ
        exact (mul_eq_zero.1 hFβ).resolve_left hs
      -- the squared norm read back has no critical point on the sphere
      set y : E := ψ (w, 0)
      have hy : ‖y‖ = 1 := by
        have h : F (w, 0) = 0 := (hFT _).2 (by
          rw [hcD w hw.le, hMfix w hw.ge]
          exact hrim (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw)))
        rwa [sub_eq_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
      set ι : E → ℂ × ℝ := fun z => Φ₀.symm (cylCoord (χ.toFun 1 z))
      have hι : ι y = (w, 0) := by
        simp only [ι, y, ψ, χ.right_inv, ContinuousLinearEquiv.apply_symm_apply]
        exact Φ₀.symm_apply_apply _
      have hd : HasFDerivAt (F ∘ ι) ((fderiv ℝ F (w, 0)).comp (fderiv ℝ ι y)) y :=
        HasFDerivAt.comp y (hι.symm ▸ (hF.differentiable (by simp) _).hasFDerivAt)
          ((Φ₀.symm.contDiff.comp (cylCoord.contDiff.comp (χ.smooth_at 1))).differentiable
            (by simp) y).hasFDerivAt
      have hFι : F ∘ ι = fun z => ‖z‖ ^ 2 - 1 := funext fun z => by
        show ‖χ.invFun 1 (cylCoord.symm (Φ₀ (Φ₀.symm (cylCoord (χ.toFun 1 z)))))‖ ^ 2 - 1 = _
        rw [Φ₀.apply_symm_apply, cylCoord.symm_apply_apply, χ.left_inv]
      rw [hFι] at hd
      have := DFunLike.congr_fun (hd.unique ((hasFDerivAt_id y).norm_sq.sub_const 1)) y
      rw [ContinuousLinearMap.comp_apply, hdec, hzero, mul_zero] at this
      simp [hy] at this)
    hk (fun s => by simp [k, K.periodic_curve s])
    (fun a b h => (K.1.eq_imp _ _ a b (cylCoord.injective (Φ₀.symm.injective h))).2)
    (fun s hs => by
      have hsU : k s ∈ U := hs.symm ▸ hDU ⟨mem_closedBall_self zero_le_one, rfl⟩
      have e := hpunct s 0 hs (by simp)
      have hd := snd_deriv_ne_zero hU hS (hk.differentiable (by simp) s) hsU (by rw [hs]; rfl) (by
        simp only [hΦk, sqNorm_cylCoord,
          ((K.contDiff_curve.differentiable (by simp) s).hasDerivAt.norm_sq).deriv]
        exact mul_ne_zero two_ne_zero
          (hKd s ⟨M 0, mem_ball_zero_iff.2 (hMb 0 (by simp)), e.1.symm⟩))
      rwa [show deriv (fun u => (k u).2) s = (deriv k s).2 from
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hk.differentiable (by simp) s).hasDerivAt).deriv])
    (by
      rintro _ ⟨⟨s, rfl⟩, hw, hs⟩
      have e : k s = ((k s).1, 0) := Prod.ext rfl hs
      rw [mem_singleton_iff, e, (hpunct s _ e (mem_closedBall_zero_iff.1 hw)).2]
      rfl)
  have hrange : ∀ p, Φ₀ p ∈ range (cylCoord ∘ K.curve) ↔ p ∈ range k := fun p =>
    ⟨fun ⟨s, hs⟩ => ⟨s, (congrArg Φ₀.symm hs).trans (Φ₀.symm_apply_apply p)⟩,
      fun ⟨s, hs⟩ => ⟨s, (hΦk s).symm.trans (congrArg Φ₀ hs)⟩⟩
  have hzero : 0 ∈ range k ↔ (range K.curve ∩ D '' ball 0 1).Nonempty := by
    refine ⟨fun ⟨s, hs⟩ => ⟨_, ⟨s, rfl⟩, M 0, mem_ball_zero_iff.2 (hMb 0 (by simp)),
      (hpunct s 0 hs (by simp)).1.symm⟩, fun h => (hrange _).1 ?_⟩
    obtain ⟨s, hs⟩ := hz₀K h
    exact ⟨s, by rw [← Prod.mk_zero_zero, hΦc 0 (by simp)]; simp [c, hM0, hs]⟩
  refine ⟨S.trans Φ₀, κ, hκ, ?_, fun p hp => ?_, fun s hs => hdir s hs⟩
  · rw [Diffeomorph.coe_trans, image_comp, hSdisc]
    ext x
    constructor
    · rintro ⟨⟨w, _⟩, ⟨hw, rfl⟩, rfl⟩
      refine ⟨D (M w), mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_),
        (hΦc w (mem_closedBall_zero_iff.1 hw)).symm⟩
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
      · exact (hMb w h).le
      · rw [hMfix w h.ge, h]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hz
      have hw : ‖M.symm z‖ ≤ 1 := not_lt.1 fun h => by
        have e := hMfix _ h.le
        rw [M.apply_symm_apply] at e
        rw [← e] at h
        linarith
      refine ⟨(M.symm z, 0), ⟨mem_closedBall_zero_iff.2 hw, rfl⟩, ?_⟩
      rw [hΦc _ hw]
      simp [c]
  · obtain ⟨hpU, hz, hneg, hcyl, hknot⟩ := hbox p hp
    refine ⟨(hS _ hpU).trans hz, (hB _ hpU).trans hneg, ?_, ?_⟩
    · rw [← hcyl, hFT]
      exact ⟨fun ⟨x, hx, e⟩ => by
          rw [show Φ₀ (S p) = cylCoord x from e.symm, cylCoord.symm_apply_apply]; exact hx,
        fun h => ⟨_, h, cylCoord.apply_symm_apply _⟩⟩
    · exact (hrange _).trans (hknot.trans (and_congr_right fun _ => hzero))

end Canon.Knot

end
