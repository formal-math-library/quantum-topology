/-
The place of a small handle in a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandlePlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineDomain
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ProductLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedCollar

/-!
# Places for small handles

The pages of a field of the plug end inside the flat ball about a zero. Behind them the lines have a
new time, and with it they arrive in a small handle at the zero.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.HasCollar.isHandlePlace`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The lines behind the pages form closed sets. -/
theorem isClosed_image_of_periodic {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℂ × ℝ → M}
    {w δ s s' : ℝ} (hw : 0 < w) {E : Set (ℂ × ℝ)} (hE : IsClosed E)
    (hEδ : ∀ p ∈ E, |p.1.im| ≤ δ ∧ p.2 ∈ Icc s s') (hEw : ∀ p ∈ E, ∀ m : ℤ, (p.1 + m * w, p.2) ∈ E)
    (hn : ∀ p ∈ E, ContinuousAt n p ∧ ∀ m : ℤ, n (p.1 + m * w, p.2) = n p) :
    IsClosed (n '' E) := by
  set K : Set (ℂ × ℝ) := E ∩ {p | p.1.re ∈ Icc 0 w}
  have h1 : IsClosed K :=
    hE.inter (isClosed_Icc.preimage (f := fun p : ℂ × ℝ => p.1.re) (by fun_prop))
  have h2 : IsCompact K := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := w)).reProdIm (isCompact_Icc (a := -δ) (b := δ))
      |>.prod (isCompact_Icc (a := s) (b := s'))).of_isClosed_subset h1 fun p hp => ?_
    exact ⟨⟨hp.2, abs_le.1 (hEδ p hp.1).1⟩, (hEδ p hp.1).2⟩
  have h3 : n '' E = n '' K := by
    refine Subset.antisymm ?_ (image_mono inter_subset_left)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hw p.1.re 0
    refine ⟨(p.1 + m * w, p.2), ⟨hEw p hp m, ?_⟩, (hn p hp).2 m⟩
    have h6 : (p.1 + m * w : ℂ).re = p.1.re + m • w := by simp
    change (p.1 + m * w : ℂ).re ∈ Icc 0 w
    rw [mem_Icc, h6]
    exact ⟨hm.1, by linarith [hm.2]⟩
  rw [h3]
  exact (h2.image_of_continuousOn fun p hp => (hn p hp.1).1.continuousWithinAt).isClosed

/-- The closed set that belongs to `wideDomain`. -/
private def closedDomain (δ μ r s s' : ℝ) : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Icc s s' ∧ (p.2 ≤ r ∧ |p.1.im| ≤ δ ∨ |p.1.im| ≤ δ * Real.exp (-2 * max p.2 0 / μ))}

private theorem isClosed_closedDomain (δ μ r s s' : ℝ) : IsClosed (closedDomain δ μ r s s') :=
  (isClosed_Icc.preimage continuous_snd).inter
    (((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) continuous_const)).union
        (isClosed_le (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) (by fun_prop)))

private theorem wideDomain_subset_closedDomain {δ μ r s s' : ℝ} :
    wideDomain δ μ r s s' ⊆ closedDomain δ μ r s s' := fun _ hp =>
  ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.imp (fun h => ⟨h.1.le, h.2.le⟩) le_of_lt⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {C : Set S} {σ w d δ : ℝ}
  {P : ℂ → S}

/-- **The place of a small handle.** -/
theorem PlugField.isHandlePlace [T2Space M] (F : PlugField o ι a b c thin T L)
    (hP : IsCollar C w δ P)
    (hE : ∀ (z : ℂ) (t : ℝ), |z.im| < δ → (P z, t) ∈ F.page.source →
      let v (u : ℂ) : TangentSpace (𝓡 3) (F.page (P z, t)) :=
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P z, t)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z u, (0 : ℝ))
      extDeriv (𝓡 3) F.form (F.page (P z, t)) ![v 1, v I] = 1)
    (hσ : σ = 1 ∨ σ = -1) (hw : 0 < w) (hd : 0 < d) (H : Handle w d) {A₀ A : Set M}
    {ε δ₁ μ κ₀ K s₀ B D : ℝ} (hδ₁ : 0 < δ₁) (hδ : 4 * δ₁ < δ) (hμ : 0 < μ) (hμδ : μ < δ₁)
    (hprod : ∀ (z : ℂ) (t : ℝ), |z.im| < 4 * δ₁ → |t| < 4 * δ₁ →
      F.IsProductAt F.height F.page (P z, 3 / 2 - σ * (1 / 2 - ε) - σ * t) ∧
        F.page (P z, 3 / 2 - σ * (1 / 2 - ε) - σ * t) ∉ F.handles ∧
          ∀ᶠ p in 𝓝 (P z), F.height p = 0)
    {ν : ℂ × ℝ → ℂ} (hν : IsSqueeze w (2 * δ₁) P ν)
    (hνκ : ∀ z t, |z.im| < 2 * δ₁ → 1 ≤ t → ν (z, t) = κ₀ * Real.exp (-2 * t) * I)
    (hκ₀ : 2 * δ₁ ≤ κ₀)
    (hδκ : ∀ s ∈ Icc 0 (d + 1), δ₁ * H.stretch (d + 1) ^ 2 ≤ κ₀ * H.stretch s ^ 2)
    (hD : κ₀ * Real.exp (-2 * (D / μ)) = (μ * (H.stretch (d + 1) * Real.exp (-(d + 1)))) ^ 2)
    (hs₀ : d + 1 < s₀) (hμs : μ * (s₀ + 1) ≤ D) (hB : B + 1 < H.radius s₀)
    (hBd : ∀ z : ℂ, |z.im| ≤ H.stretch (d + 1) ^ 2 →
      neckPoint w H.radius (z, d + 1) ∈ ball 0 (B + 1))
    (hK : ∀ s ∈ Icc 0 s₀, H.stretch s ^ 2 < K) {θ : ℂ × ℝ → ℝ}
    (hθw : ∀ z t, θ (z + w, t) = θ (z, t))
    (hθ0 : ∀ z, ∀ t ≤ μ / 4, θ (z, t) = 3 / 2 - σ * (1 / 2 - ε) - σ * t)
    (hθ : ∀ p ∈ wideDomain (4 * δ₁) μ (D - μ * (s₀ + 1)) (-(4 * δ₁)) D,
      ContDiffAt ℝ ∞ θ p ∧ 0 < -σ * deriv (fun t => θ (p.1, t)) p.2 ∧
        (P p.1, θ p) ∈ F.page.source ∧ (0 < p.2 → F.page (P p.1, θ p) ∈ interior A))
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ)
    (hφB : φ.source = ball 0 (B + 1)) (hφA : φ.target ⊆ A₀)
    (hφH : ∀ x ∈ φ.target, 0 < (frameMatrix F.isFrame
      (pushedFrame (𝓡 3) (𝓡 3) φ H.frame) x).det)
    (hφP : ∀ r ∈ Ioo 0 B, ∃ t, (P 0, t) ∈ F.page.source ∧ F.page (P 0, t) = φ (spacePoint (r, 0)))
    (hR : ∀ p ∈ wideDomain (4 * δ₁) μ (D - μ * (s₀ + 1)) (-(4 * δ₁)) D, ∀ q ∈ ball 0 (B + 1),
      F.page (P p.1, θ p) = φ q → ∀ s ∈ Icc 0 s₀, p.2 ≤ D - μ * s → H.radius s ≤ ‖q‖)
    (hn : ∀ z : ℂ, ∀ s ∈ Ioc 0 s₀, |z.im| < K →
      F.page (P (z.re + σ * μ ^ 2 * z.im * I), θ (z.re + σ * μ ^ 2 * z.im * I, D - μ * s)) =
        φ (neckPoint w H.radius (z, s)))
    (hφp : ∀ z : ℂ, ∀ s ∈ Icc 0 s₀, |z.im| < K → φ (neckPoint w H.radius (z, s)) ∈ φ.target →
      neckPoint w H.radius (z, s) ∈ φ.source) :
    F.IsHandlePlace A₀ A H σ P ν ε δ₁ μ B (s₀ + 2) D φ fun p => F.page (P p.1, θ p) := by
  have hr := H.strictMono_radius
  have hD0 : μ * (d + 1) + μ ≤ D := by
    have h1 := mul_le_mul_of_nonneg_left hs₀.le hμ.le
    linarith
  have hdD : D - μ * (d + 1) ≤ D := by
    have h1 : 0 ≤ μ * (d + 1) := by positivity
    linarith
  -- points of the strip
  have hsub {s : ℝ} {p : ℂ × ℝ} (hs : -2 * δ₁ ≤ s)
      (hp : p ∈ closedDomain (2 * δ₁) μ (D - μ * (s₀ + 2)) s (D - μ * (d + 1))) :
      p ∈ wideDomain (4 * δ₁) μ (D - μ * (s₀ + 1)) (-(4 * δ₁)) D := by
    refine ⟨⟨by linarith [hp.1.1], hp.1.2.trans_lt ?_⟩, hp.2.imp (fun h => ⟨?_, ?_⟩)
      fun h => h.trans_lt (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _))⟩
    · have h1 : 0 < μ * (d + 1) := by positivity
      linarith
    · linarith [h.1]
    · linarith [h.2]
  have hsub' {p : ℂ × ℝ} (hp : p ∈ wideDomain (2 * δ₁) μ (D - μ * (s₀ + 2)) (-2 * δ₁) D) :
      p ∈ wideDomain (4 * δ₁) μ (D - μ * (s₀ + 1)) (-(4 * δ₁)) D :=
    wideDomain_subset (by linarith) (by linarith) (by linarith) le_rfl hp
  have him {p : ℂ × ℝ} (hp : p ∈ wideDomain (2 * δ₁) μ (D - μ * (s₀ + 2)) (-2 * δ₁) D) :
      |p.1.im| < 2 * δ₁ := abs_im_lt_of_mem_wideDomain (by positivity) hμ hp
  have hD' {p : ℂ × ℝ}
      (hp : p ∈ wideDomain (2 * δ₁) μ (D - μ * (s₀ + 2)) (-2 * δ₁) (D - μ * (d + 1))) :
      p ∈ wideDomain (2 * δ₁) μ (D - μ * (s₀ + 2)) (-2 * δ₁) D :=
    wideDomain_subset le_rfl le_rfl le_rfl hdD hp
  have hstrip : F.IsLineStrip (-σ) w (wideDomain (2 * δ₁) μ (D - μ * (s₀ + 2)) (-2 * δ₁) D)
      fun p => F.page (P p.1, θ p) :=
    F.isLineStrip_page hP hE (by rcases hσ with rfl | rfl <;> simp) (isOpen_wideDomain _ _ _ _ _)
      (fun p hp => (him hp).trans (by linarith)) (fun p hp m => by simpa [wideDomain] using hp)
      (ordConnected_wideDomain (by positivity) hμ _ _ _)
      (fun p hp => (hθ p (hsub' hp)).1.contDiffWithinAt) hθw (fun p hp => (hθ p (hsub' hp)).2.2.1)
      fun p hp => (hθ p (hsub' hp)).2.1
  have hcl {δ' r s : ℝ} (hδ' : δ' ≤ 2 * δ₁) (hr' : r ≤ D - μ * (s₀ + 2)) (hs : -2 * δ₁ ≤ s) :
      IsClosed ((fun p => F.page (P p.1, θ p)) '' closedDomain δ' μ r s (D - μ * (d + 1))) := by
    have h0 {p : ℂ × ℝ} (hp : p ∈ closedDomain δ' μ r s (D - μ * (d + 1))) :
        p ∈ wideDomain (4 * δ₁) μ (D - μ * (s₀ + 1)) (-(4 * δ₁)) D :=
      hsub hs ⟨hp.1, hp.2.imp (fun h => ⟨h.1.trans hr', h.2.trans hδ'⟩)
        fun h => h.trans (mul_le_mul_of_nonneg_right hδ' (Real.exp_pos _).le)⟩
    refine isClosed_image_of_periodic (δ := 4 * δ₁) hw (isClosed_closedDomain _ _ _ _ _)
      (fun p hp => ⟨(abs_im_lt_of_mem_wideDomain (by positivity) hμ (h0 hp)).le, hp.1⟩)
      (fun p hp m => by simpa [closedDomain] using hp) fun p hp => ?_
    obtain ⟨h1, -, h2, -⟩ := hθ p (h0 hp)
    have h3 : |p.1.im| < δ :=
      (abs_im_lt_of_mem_wideDomain (by positivity) hμ (h0 hp)).trans (by linarith)
    refine ⟨?_, fun m => ?_⟩
    · have h4 : ContinuousAt P p.1 := hP.contMDiffOn.continuousOn.continuousAt
        ((isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const).mem_nhds h3)
      have h5 : ContinuousAt (fun p : ℂ × ℝ => (P p.1, θ p)) p :=
        (ContinuousAt.comp (f := Prod.fst) h4 continuousAt_fst).prodMk h1.continuousAt
      exact ContinuousAt.comp (f := fun p : ℂ × ℝ => (P p.1, θ p)) (F.page.continuousAt h2) h5
    · have h4 : P (p.1 + m * w) = P p.1 :=
        ((hP.eq_iff _ _ h3 (by simpa using h3)).2 ⟨m, rfl⟩).symm
      have h5 : θ (p.1 + m * w, p.2) = θ p :=
        Function.Periodic.int_mul (f := fun z => θ (z, p.2)) (fun z => hθw z p.2) m _
      rw [h4, h5]
  have hexp {p : ℂ × ℝ} (h0 : 0 ≤ p.2) (hp : |p.1.im| ≤ 2 * δ₁ * Real.exp (-2 * max p.2 0 / μ)) :
      |p.1.im| ≤ κ₀ * Real.exp (-2 * (p.2 / μ)) := by
    rw [max_eq_left h0, mul_div_assoc] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hκ₀ (Real.exp_pos _).le)
  refine
    { isSmoothChart := hφ
      source_eq := hφB
      target_subset := hφA
      det_pos := hφH
      exists_page_eq_axis := hφP
      lt_delay := by linarith [mul_lt_mul_of_pos_left hs₀ hμ]
      turn_eq := fun z t hz ht => ?_
      exp_le := fun t ht => Handle.mul_exp_le_stretch hD hd hμ (by linarith) hδκ ht.2
      height_eq_zero := fun z hz =>
        (hprod z 0 (by linarith) (by simpa using hδ₁)).2.2.self_of_nhds
      page_mem := fun z t hz ht => ?_
      line_eq_page := fun z t hz ht => ?_
      line_eq_handle := fun z t ht hz hB' => ?_
      isLineStrip := hstrip
      exists_page_eq_line := fun p hp => ⟨θ p, (hθ p (hsub' hp)).2.2.1, rfl⟩
      line_mem := fun p hp ht => interior_subset ((hθ p (hsub' hp)).2.2.2 ht)
      line_notMem := fun p hp => ?_
      isLineMap := fun p hp ht => ?_
      hasSameLengths := fun p hp hpφ ℓ hℓ => ?_
      closure_subset := ?_
      closure_subset_interior := ?_ }
  · have h1 : d + 1 ≤ (D - t) / μ := (le_div_iff₀ hμ).2 (by linarith [ht.2])
    rw [hνκ z _ (hz.trans (by linarith)) ((one_le_div hμ).2 ht.1)]
    have h2 := Handle.exp_eq_stretch hD hμ h1
    rw [mul_div_cancel₀ _ hμ.ne', sub_sub_cancel] at h2
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ) * I) h2
  · have h1 : Real.exp (-(1 / 8)) ≤ Real.exp (-2 * max t 0 / μ) := by
      refine Real.exp_le_exp.2 ?_
      rw [le_div_iff₀ hμ]
      linarith [max_le ht.2.le (by positivity : (0 : ℝ) ≤ μ / 16)]
    have h2 := Real.add_one_le_exp (-(1 / 8))
    have h3 : (z, t) ∈ wideDomain (4 * δ₁) μ (D - μ * (s₀ + 1)) (-(4 * δ₁)) D := by
      refine ⟨⟨by linarith [ht.1], ?_⟩, .inr (hz.trans ?_)⟩
      · linarith [ht.2, mul_pos hμ (by linarith : 0 < d + 1)]
      · change δ₁ < 4 * δ₁ * Real.exp (-2 * max t 0 / μ)
        nlinarith
    obtain ⟨-, -, h4, -⟩ := hθ _ h3
    rw [hθ0 z t (by linarith [ht.2])] at h4
    convert h4 using 2
    ring
  · have h1 : θ (z, t) = 3 / 2 - σ * (1 / 2 - ε) - σ * t := hθ0 _ _ (by linarith [ht.2])
    simp only [h1]
    congr 2
    ring
  · have h1 : t ≤ s₀ := by
      by_contra h1
      linarith [mem_ball_zero_iff.1 hB', hr (not_le.1 h1), H.radius_le_norm_neckPoint z ht.le]
    exact hn z t ⟨ht, h1⟩ (hz.trans (hK t ⟨ht.le, h1⟩))
  · rintro ⟨q, hq, hqp⟩
    have h1 := mem_closedBall_zero_iff.1 hq
    have h2 : H.radius (d + 1) < B + 1 :=
      (H.radius_le_norm_neckPoint 0 (by linarith)).trans_lt
        (mem_ball_zero_iff.1 (hBd 0 (by simpa using sq_nonneg _)))
    have h3 := hr (by linarith : 0 < d + 1)
    have h4 : 0 < min ((D - p.2) / μ) s₀ :=
      lt_min (div_pos (sub_pos.2 hp.1.2) hμ) (by linarith)
    have h5 := hR p (hsub' hp) q (mem_ball_zero_iff.2 (by linarith)) hqp.symm _
      ⟨h4.le, min_le_right _ _⟩ (by
        have h6 := (le_div_iff₀ hμ).1 (min_le_left ((D - p.2) / μ) s₀)
        linarith)
    linarith [hr h4]
  · have h1 := him (hD' hp)
    have h2 : |p.2| < 4 * δ₁ := abs_lt.2 ⟨by linarith [hp.1.1], by linarith⟩
    obtain ⟨h3, h4, h5⟩ := hprod p.1 p.2 (h1.trans (by linarith)) h2
    obtain ⟨-, -, h6, -⟩ := hθ p (hsub' (hD' hp))
    rw [hθ0 p.1 p.2 (by linarith)] at h6
    refine F.isLineMap_page hP (h1.trans (by linarith)) h6 (hE _ _ (h1.trans (by linarith)) h6)
      h3 h4 h5 (hν.mfderiv_apply p.1 (p.2 / μ) h1 ((div_le_iff₀ hμ).2 (by linarith))) ?_
    have h10 : Tendsto (fun q : ℂ × ℝ => q.2) (𝓝 (p.1, p.2)) (𝓝 p.2) := continuous_snd.tendsto _
    filter_upwards [h10.eventually_lt_const (by linarith : p.2 < μ / 4)] with q hq
    rw [← hθ0 q.1 q.2 hq.le]
  · obtain ⟨q, hq, hqp⟩ : ∃ q ∈ ball 0 (B + 1), φ q = F.page (P p.1, θ p) :=
      ⟨φ.symm (F.page (P p.1, θ p)), hφB ▸ φ.map_target hpφ, φ.right_inv hpφ⟩
    have h1 : p.2 = D - μ * ((D - p.2) / μ) := by
      field_simp
      ring
    have h2 : d + 1 < (D - p.2) / μ := (lt_div_iff₀ hμ).2 (by linarith [hp.1.2])
    have h3 : (D - p.2) / μ < s₀ := by
      by_contra h
      have h4 := (le_div_iff₀ hμ).1 (not_lt.1 h)
      have h5 := hR p (hsub' (hD' hp)) q hq hqp.symm s₀ ⟨by linarith, le_rfl⟩ (by linarith)
      linarith [mem_ball_zero_iff.1 hq]
    have h5 := (div_lt_iff₀ hμ).1 h3
    have h4 : μ ≤ p.2 := by linarith
    have h6 : |p.1.im| < 2 * δ₁ * Real.exp (-2 * max p.2 0 / μ) :=
      hp.2.resolve_left fun h => by linarith [h.1]
    rw [hνκ _ _ (him (hD' hp)) ((one_le_div hμ).2 h4)] at hℓ
    exact Handle.hasSameLengths hφ hσ hd hμ hD hK hn h2.le h3 h1 (hexp (by linarith) h6.le)
      (hstrip.contMDiffAt p (hD' hp)) (fun z hz h => hφp z _ ⟨by linarith, h3.le⟩ hz (h ▸ hpφ)) hℓ
  · refine (closure_minimal (image_mono wideDomain_subset_closedDomain)
      (hcl (by linarith) (by linarith) (by linarith))).trans ?_
    rintro _ ⟨p, hp, rfl⟩
    rcases hp.1.2.lt_or_eq with h2 | h2
    · exact .inl ⟨p, ⟨⟨by linarith [hp.1.1], h2⟩, hp.2.imp
        (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        fun h => h.trans_lt (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _))⟩, rfl⟩
    · have h1 : |p.1.im| ≤ δ₁ * Real.exp (-2 * max p.2 0 / μ) := hp.2.resolve_left fun h => by
        have h3 := mul_lt_mul_of_pos_left hs₀ hμ
        linarith [h.1]
      obtain ⟨z, hz, -, hzn⟩ := Handle.exists_neckPoint
        (n := fun p => F.page (P p.1, θ p)) hσ hd hμ hD hK hn le_rfl hs₀.le h2
        (hexp (by linarith) (h1.trans (mul_le_mul_of_nonneg_right (by linarith)
          (Real.exp_pos _).le)))
      refine .inr ?_
      change F.page (P p.1, θ p) ∈ φ.target
      rw [hzn]
      exact φ.map_source (hφB ▸ hBd z hz)
  · refine (closure_minimal (image_mono fun p hp => ?_)
      (hcl le_rfl le_rfl (by linarith : -2 * δ₁ ≤ μ / 16))).trans ?_
    · exact ⟨⟨hp.2, hp.1.1.2.le⟩, (wideDomain_subset_closedDomain hp.1).2⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hθ p (hsub (by linarith) hp)).2.2.2 (by linarith [hp.1.1])

end SeibergWitten.HeegaardPlug
