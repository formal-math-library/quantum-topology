/-
A time along a page outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# A time along pages outside the plug

Near the surface of a holomorphic disc there are functions that increase along the field. Outside
the plug the angle about the short orbit increases. We add them. So there are such functions near
the surface and a page outside the plug.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.hasTimes_union_slice`
-/

open Complex RibbonGraphB Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {G : ℝ → ExactField o} {Z : Set M} {f : M → ℝ} {x : M}

/-- A function that increases with the angle about the short orbit, near the closed page at the time
`t`. Near the orbit it is constant. -/
private def angle (F : PlugField o ι a b c thin T L) (r t : ℝ) (x : M) : ℝ :=
  smoothStep (r ^ 2 / 4) (r ^ 2) (‖F.winding x‖ ^ 2) ^ 2 *
    (exp (-(2 * π / T * (t * I))) * F.winding x).im

private theorem angle_eq_zero {r t : ℝ} (hr : 0 < r) (hx : ‖F.winding x‖ ≤ r / 2) :
    angle F r t x = 0 := by
  rw [angle, smoothStep_of_le (by linarith [pow_pos hr 2]), zero_pow two_ne_zero, zero_mul]
  nlinarith [norm_nonneg (F.winding x)]

private theorem contMDiff_angle (F : PlugField o ι a b c thin T L) (r t : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (angle F r t) :=
  ((((contDiff_smoothStep _ _).comp (contDiff_norm_sq ℝ)).pow 2).mul (imCLM.contDiff.comp
    (contDiff_const.mul contDiff_id))).contMDiff.comp F.contMDiff_winding

/-- The derivative of the angle along the field. -/
private theorem mfderiv_angle (F : PlugField o ι a b c thin T L) (r t : ℝ) {x : M}
    (hx : x ∉ F.handles) : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) (angle F r t) x
      (F.vector (F.field x) x)) = smoothStep (r ^ 2 / 4) (r ^ 2) (‖F.winding x‖ ^ 2) ^ 2 *
        (2 * π / T * (exp (-(2 * π / T * (t * I))) * F.winding x).re) := by
  set c : ℂ := exp (-(2 * π / T * (t * I)))
  set z : ℂ := F.winding x
  let Φ (z : ℂ) : ℝ := smoothStep (r ^ 2 / 4) (r ^ 2) (‖z‖ ^ 2) ^ 2 * (c * z).im
  have hΦ : ContDiff ℝ ∞ Φ := (((contDiff_smoothStep _ _).comp (contDiff_norm_sq ℝ)).pow 2).mul
    (imCLM.contDiff.comp (contDiff_const.mul contDiff_id))
  have h1 := ((hΦ.differentiable (by simp) z).hasFDerivAt.hasMFDerivAt).comp x
    (F.contMDiff_winding.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
  have h2 : HasDerivAt (fun θ : ℝ => exp (θ * (2 * π / T * I)) * z) (2 * π / T * I * z) 0 := by
    have h2 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (2 * π / T * I)).cexp).mul_const z
    simpa using h2
  have h3 : (fderiv ℝ Φ z) (2 * π / T * I * z) = smoothStep (r ^ 2 / 4) (r ^ 2) (‖z‖ ^ 2) ^ 2 *
      (2 * π / T * (c * z).re) := by
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun θ : ℝ => exp (θ * (2 * π / T * I)) * z)
      (by simpa using (hΦ.differentiable (by simp) z).hasFDerivAt) h2
    refine h3.unique ?_
    have h4 : (Φ ∘ fun θ : ℝ => exp (θ * (2 * π / T * I)) * z) =
        fun θ : ℝ => smoothStep (r ^ 2 / 4) (r ^ 2) (‖z‖ ^ 2) ^ 2 *
          (c * (exp (θ * (2 * π / T * I)) * z)).im := by
      funext θ
      have h4 : ‖exp (θ * (2 * π / T * I) : ℂ)‖ = 1 := by
        rw [show (θ * (2 * π / T * I) : ℂ) = ((θ * (2 * π / T) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I]
      simp only [Φ, Function.comp_apply, norm_mul, h4, one_mul]
    rw [h4]
    refine ((imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.const_mul c)).const_mul _).congr_deriv ?_
    congr 1
    have h5 : c * (2 * π / T * I * z) = ((2 * π / T : ℝ) : ℂ) * (c * z) * I := by
      push_cast
      ring
    rw [imCLM_apply, h5, mul_I_im, re_ofReal_mul]
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (F.vector (F.field x) x))
    h1.mfderiv).trans ?_
  rw [← h3]
  exact congrArg (fderiv ℝ Φ z) (F.mfderiv_winding_vector hx)

variable {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- The angle about the short orbit grows near closed pages where the field does not move. -/
private theorem growsAt_angle [T2Space M] (h : N.IsGuided K κ ℓ η q G ξ V) (hT : 0 < T)
    (hA : IsClosed A) (hμ : 0 < μ) (hB : H.radius 0 < B) {r t : ℝ} (hr : 0 < r)
    (hx : x ∈ F.slice t) (hxA : x ∉ A) (hxF : x ∉ F.handles) (hfx : f =ᶠ[𝓝 x] angle F r t) :
    GrowsAt G {y | ‖F.winding y‖ < r} f x := by
  have hr2 : r ^ 2 / 4 < r ^ 2 := by linarith [pow_pos hr 2]
  have hw := F.contMDiff_winding.continuous
  by_cases h0 : F.winding x = 0
  · have h1 := hw.norm.tendsto' x 0 (by simp [h0])
    exact growsAt_of_const (hfx.trans ((h1.eventually (gt_mem_nhds (half_pos hr))).mono
      fun y hy => angle_eq_zero hr hy.le)) (h1.eventually (gt_mem_nhds hr))
  set z : ℂ := exp (-(2 * π / T * (t * I)))
  have hm : 0 < (z * F.winding x).re := by
    rw [F.mem_slice_iff.1 hx, mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one,
      ofReal_re]
    exact norm_pos_iff.2 h0
  set m := 2 * π / T * ((z * F.winding x).re / 2)
  have hm0 : 0 < m := by positivity
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => smoothStep (r ^ 2 / 4) (r ^ 2) (‖F.winding y‖ ^ 2) :=
    ((contDiff_smoothStep _ _).comp (contDiff_norm_sq ℝ)).contMDiff.comp F.contMDiff_winding
  have hτ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => (z * F.winding y).im :=
    (imCLM.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp F.contMDiff_winding
  obtain ⟨C, hC, h1⟩ := exists_gradient_sq_mul_le N.toExactField hs (.of_forall hτ) hfx
  refine ⟨min (C⁻¹ * m) m, by positivity, ?_⟩
  filter_upwards [h1, hfx.eventuallyEq_nhds, hA.isOpen_compl.mem_nhds hxA,
    F.isClosed_handles.isOpen_compl.mem_nhds hxF, ((continuous_re.comp (continuous_const.mul
      hw)).tendsto x).eventually (lt_mem_nhds (half_lt_self hm))] with y h2 hfy hyA hyF h3 s
  have h4 : (G s).vector ((G s).field y) y = F.vector (F.field y) y := by
    rw [(h.eventually_field_eq_of_notMem hμ hyA).self_of_nhds s,
      (N.field_eq_of_notMem hA hB hyA).1, ExactField.vector, ExactField.vector, h.frame_eq]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (N.frame_eq _ hyA k)
  have h5 : (G s).gradient f y = N.gradient f y := funext fun k => by
    rw [ExactField.gradient, ExactField.gradient, h.frame_eq]
  set k := smoothStep (r ^ 2 / 4) (r ^ 2) (‖F.winding y‖ ^ 2) with hk
  intro l
  have h6 : l = k ^ 2 * (2 * π / T * (z * F.winding y).re) := by
    refine (ExactField.gradient_dotProduct _ _ _ _).trans ?_
    rw [h4]
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (F.vector (F.field y) y))
      hfy.mfderiv_eq).trans (mfderiv_angle F r t hyF)
  have h7 : k ^ 2 * m ≤ l := by
    rw [h6]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3.le (by positivity)) (sq_nonneg k)
  rw [h5]
  constructor
  · calc _ ≤ C⁻¹ * m * (C * k ^ 2) := mul_le_mul (min_le_left _ _) h2 (Finset.sum_nonneg fun k _ =>
          mul_self_nonneg _) (by positivity)
      _ = k ^ 2 * m := by field_simp
      _ ≤ l := h7
  · intro h8
    refine (min_le_right _ _).trans (le_trans (le_of_eq ?_) h7)
    rw [hk, smoothStep_of_ge hr2 (pow_le_pow_left₀ hr.le (not_lt.1 h8) 2), one_pow, one_mul]

/-- The zeros of the field lie in the plug. -/
private theorem mem_slab_of_mem_handles (hx : x ∈ F.handles) : x ∈ F.slab (1 / 2) (5 / 2) := by
  obtain ⟨t, ht, h⟩ := F.winding_handles x hx
  exact F.mem_slab (h := 0) (t' := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by simpa using h)

/-- The surface of a disc lies in the plug. -/
private theorem mem_slab_of_mem_surface [CompactSpace M] (h : N.IsGuided K κ ℓ η q G ξ V)
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hκ : 0 < κ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2))
    (hB : H.radius 1 < B) {p : ℝ × M} (hp : p ∈ N.surface q ξ) : p.2 ∈ F.slab (1 / 2) (5 / 2) := by
  have hpage {s : S × ℝ} (hs : s ∈ F.page.source) : F.page s ∈ F.slab (1 / 2) (5 / 2) := by
    have h1 := F.page_source ▸ hs
    exact F.mem_slab ⟨by linarith [h1.2.1.1], by linarith [h1.2.1.2]⟩ (F.winding_page _ hs)
  obtain ⟨ρ, hρ, hD, hS⟩ := h.exists_mem_of_mem_surface hμ hℓ hκ hd hε hB
  obtain h1 | ⟨j, p', hp', h1⟩ | ⟨j, r, hr, h1⟩ := hS p hp
  · exact biUnion_subset_biUnion_left (Icc_subset_Icc (by linarith [hε.1]) (by linarith [hε.1])) h1
  · obtain ⟨t, ht, h2⟩ := N.exists_page_eq_line j p' (hD j p' hp').1
    exact h1 ▸ h2 ▸ hpage ht
  · obtain rfl | hr0 := hr.1.eq_or_lt
    · rw [← h1, spacePoint_zero]
      exact mem_slab_of_mem_handles (N.handle_zero_mem_handles j)
    · obtain ⟨t, ht, h2⟩ := N.exists_page_eq_axis j r
        ⟨hr0, hr.2.trans_lt ((H.strictMono_radius (by norm_num)).trans hB)⟩
      exact h1 ▸ h2 ▸ hpage ht

/-- If there are functions that increase along the field near a set in the plug, then also near its
union with a page outside the plug. -/
private theorem hasTimes_union [CompactSpace M] [T2Space M] (hZ : N.HasTimes G Z)
    (h : N.IsGuided K κ ℓ η q G ξ V) (hT : 0 < T) (hA : IsClosed A) (hμ : 0 < μ)
    (hB : H.radius 0 < B) (hZT : Z ⊆ F.slab (1 / 2) (5 / 2)) {t : ℝ}
    (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) (htA : Disjoint A (F.slice t)) :
    N.HasTimes G (Z ∪ F.slice t) := by
  intro O hO r hr
  obtain ⟨f, C, hf, hf0, hC, hZC, hwC, h1⟩ := hZ O hO r hr
  obtain ⟨W, c₁, hW, hCW, hc₁, h2⟩ := exists_isOpen_growsAt hC h1
  have hw := F.contMDiff_winding.continuous.norm
  have ht0 : IsCompact (F.slice t) := by
    have h3 := F.isCompact_slab t t
    rwa [PlugField.slab, Icc_self, biUnion_singleton] at h3
  have hD₀ := F.isCompact_slab (1 / 2) (5 / 2)
  have hdisj (x : M) (hx : x ∈ F.slice t) (hx' : x ∈ F.slab (1 / 2) (5 / 2)) : F.winding x = 0 := by
    by_contra h0
    obtain ⟨h', t', ht', h3⟩ := F.exists_winding_eq hT hx' h0
    obtain ⟨h'', t'', ht'', h4⟩ := F.exists_winding_eq hT (s := t) (t := t)
      (mem_biUnion (left_mem_Icc.2 le_rfl) hx) h0
    obtain rfl := le_antisymm ht''.2 ht''.1
    have h5 : t' = t'' := eq_of_exp_eq hT (abs_lt.2 ⟨by linarith [ht'.1, ht.2],
      by linarith [ht'.2, ht.1]⟩) (h3.symm.trans h4)
    linarith [ht'.2, ht.1]
  -- the function that grows on the page
  obtain ⟨ρ₀, hρ₀, h3⟩ := (ht0.diff hW).exists_forall_le' hw.continuousOn (a := 0)
    fun x hx => norm_pos_iff.2 fun h0 => hx.2 (hCW (hwC x h0))
  set ρ := min r ρ₀
  have hρ : 0 < ρ := lt_min hr hρ₀
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hD₀.isClosed (ht0.isClosed.inter (isClosed_le continuous_const hw : IsClosed {x | ρ / 4 ≤ _}))
    (disjoint_left.2 fun x hx hx' => by
      have h4 := hx'.2
      rw [mem_ofPred_eq, hdisj x hx'.1 hx, norm_zero] at h4
      linarith)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  set k : M → ℝ := fun x => χ x * angle F ρ t x
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ k := χ.contMDiff.mul (contMDiff_angle F ρ t)
  have hk0 (x : M) (hx : x ∈ F.slab (1 / 2) (5 / 2)) : k =ᶠ[𝓝 x] fun _ => 0 :=
    (hχ0 x hx).mono fun y hy => mul_eq_zero_of_left hy _
  have hk1 (x : M) (hx : x ∈ F.slice t) : k =ᶠ[𝓝 x] angle F ρ t := by
    obtain h4 | h4 := lt_or_ge ‖F.winding x‖ (ρ / 2)
    · filter_upwards [(isOpen_lt hw continuous_const).mem_nhds h4] with y hy
      exact (mul_eq_zero_of_right _ (angle_eq_zero hρ (le_of_lt hy))).trans
        (angle_eq_zero hρ (le_of_lt hy)).symm
    · filter_upwards [hχ1 x ⟨hx, by simpa using (by linarith : ρ / 4 ≤ _)⟩] with y hy
      simp [k, hy]
  have h4 (x : M) (hx : x ∈ F.slice t) : GrowsAt G {y | ‖F.winding y‖ < ρ} k x :=
    growsAt_angle h hT hA hμ hB hρ hx (disjoint_right.1 htA hx) (fun h5 => by
      obtain ⟨t', -, h6⟩ := F.winding_handles x h5
      exact exp_ne_zero _ (h6.symm.trans (hdisj x hx (mem_slab_of_mem_handles h5)))) (hk1 x hx)
  -- a large multiple of it grows faster than the given function falls
  have hGN (x : M) (hx : x ∈ F.slice t) :=
    h.eventually_field_eq_of_notMem hμ (disjoint_right.1 htA hx)
  have h5 (x : M) (hx : x ∈ F.slice t \ W) : 0 < N.gradient k x ⬝ᵥ N.field x := by
    obtain ⟨c₂, hc₂, h5⟩ := h4 x hx.1
    have h6 := (h5.self_of_nhds 0).2 (not_lt.2 ((min_le_right _ _).trans (h3 x hx)))
    have h7 : (G 0).gradient k x = N.gradient k x := funext fun i => by
      rw [ExactField.gradient, ExactField.gradient, h.frame_eq]
    rw [(hGN x hx.1).self_of_nhds 0, h7] at h6
    exact hc₂.trans_le h6
  obtain ⟨m, hm, h6⟩ := (ht0.diff hW).exists_forall_le'
    (N.continuous_gradient_dotProduct hk).continuousOn h5
  obtain ⟨R, hR⟩ := (ht0.diff hW).exists_bound_of_continuousOn
    (N.continuous_gradient_dotProduct hf).continuousOn
  have hR' : 0 < (|R| + 1) / m := by positivity
  have hRk : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (|R| + 1) / m * k x := contMDiff_const.mul hk
  have hfk (x : M) (hx : x ∈ F.slab (1 / 2) (5 / 2)) :
      (fun x => f x + (|R| + 1) / m * k x) =ᶠ[𝓝 x] f :=
    (hk0 x hx).mono fun y hy => by simp [hy]
  refine ⟨fun x => f x + (|R| + 1) / m * k x, C ∩ F.slab (1 / 2) (5 / 2) ∪ F.slice t, hf.add hRk,
    fun j => ?_, (hC.inter hD₀).union ht0, union_subset_union_left _ (subset_inter hZC hZT),
    fun y hy => .inl ⟨hwC y hy, ?_⟩, ?_⟩
  · have h7 := hfk _ (mem_slab_of_mem_handles (N.handle_zero_mem_handles j))
    filter_upwards [h7, hf0 j] with y hy hy'
    exact hy.trans (hy'.trans h7.self_of_nhds.symm)
  · exact mem_biUnion (left_mem_Icc.2 (by norm_num)) ⟨0, le_rfl, by simp [hy]⟩
  rintro x (hx | hx)
  · exact (h1 x hx.1).congr (hfk x hx.2)
  by_cases hxW : x ∈ W
  · refine (GrowsAt.add ⟨c₁, hc₁, (hW.eventually_mem hxW).mono fun y hy s => h2 s y hy⟩
      ((h4 x hx).const_mul hk hR') hf hRk).mono inter_subset_left
  · refine growsAt_of_still (hf.add hRk) (hGN x hx) h.frame_eq ?_
    have h7 := (abs_le.1 ((hR x ⟨hx, hxW⟩).trans (le_abs_self R))).1
    have h8 := mul_le_mul_of_nonneg_left (h6 x ⟨hx, hxW⟩) hR'.le
    rw [div_mul_cancel₀ _ hm.ne'] at h8
    rw [← N.gradient_dotProduct, N.gradient_add hf hRk, N.gradient_const_mul hk, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    linarith

/-- **A time along the surface of a disc and a page outside the plug.** -/
theorem AlignedField.IsGuided.hasTimes_union_slice [CompactSpace M] [T2Space M]
    (h : N.IsGuided K κ ℓ η q G ξ V) (hT : 6 < T) (hA : IsClosed A) (hAF : Disjoint A F.middle)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hκ : 0 < κ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius (d + 1) + 1 ≤ B) {t : ℝ}
    (ht : t ∈ Ioo (5 / 2) (T + 1 / 2)) :
    N.HasTimes G ({y | ∃ s, (s, y) ∈ N.surface q ξ} ∪ F.slice t) := by
  have hB1 : H.radius 1 < B := by
    linarith [H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  refine hasTimes_union (h.hasTimes hT hA hF hℓ hμ hκ hd hε hB) h (by linarith) hA hμ
    ((H.strictMono_radius one_pos).trans hB1)
    (fun y ⟨s, hy⟩ => mem_slab_of_mem_surface h hℓ hμ hκ hd hε hB1 hy) ht
    (hAF.mono_right fun y hy => ?_)
  by_cases h0 : F.winding y = 0
  · obtain ⟨s, rfl⟩ := (F.winding_eq_zero_iff y).1 h0
    exact .inr ⟨(s, 0), by simpa using (half_pos F.short.radius_pos).le, rfl⟩
  · obtain ⟨p, hp, hp2, rfl⟩ := F.exists_back_eq hT ht.1 ht.2 (s := t) (t := t)
      (mem_biUnion (left_mem_Icc.2 le_rfl) hy) h0
    exact .inl (.inr ⟨p, ⟨trivial, ht.1.trans_le hp2.1, hp2.2.trans_lt ht.2⟩, rfl⟩)

end SeibergWitten.HeegaardPlug
