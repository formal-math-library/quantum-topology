/-
The ways from the field of a plug to static aligned fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsRise
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsAlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PlugSaddleLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentSaddles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentZeros

/-!
# From the field of a plug to a static aligned field

A static aligned field differs from an aligned field in the necks of the handles only. We connect
the field of a plug with such fields, and these with each other, by exact fields with one frame. All
of them have the zeros of the plug, and the lines which stay in the plug are those of the common
points of the curves.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_isVariant_of_hasTurnedHandles`: the fields are
  variants of the plug.
-/

open Complex Filter Manifold Metric Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

/-- The one-form is positive on all fields with the same two-form. -/
theorem ExactField.density_pos_of_form_eq {G G' : ExactField o} (h : G'.form = G.form)
    (hG : ∀ x, G.field x ≠ 0 → 0 < G.density x) {x : M} (hx : G'.field x ≠ 0) :
    0 < G'.density x := by
  obtain ⟨k, hk, h1⟩ := exists_vector_eq_smul_vector (F := G) (N := G') (x := x) (by rw [h])
  have h2 : G.field x ≠ 0 := fun h2 => hx (by
    rw [h2, ← G.coord_symm_apply, map_zero, smul_zero, ← G'.coord_symm_apply] at h1
    exact (G'.coord x).symm.map_eq_zero_iff.1 h1)
  have h3 : G'.density x = k * G.density x := by
    rw [density, h1, h]
    refine ((G.form x).map_smul_univ (fun _ => k) fun _ => G.vector (G.field x) x).trans ?_
    simp [density]
  rw [h3]
  exact mul_pos hk (hG x h2)

section

variable {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- Small handles lie in small balls. -/
private theorem AlignedField.IsFlat.image_subset {ρ r : ℝ}
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (hN : N.IsFlat ρ f) (hρ : 0 < ρ)
    (hr : 0 < r) (hB : 0 < B) (hμ : μ ^ 2 ≤ ρ ^ 2 * (r / B) ^ 3) (j : Fin g ⊕ Fin g) :
    N.handle j '' ball 0 B ⊆ f j '' closedBall 0 r := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, rfl⟩ := exists_spacePoint p
  obtain ⟨l, α, hl, h1, h2⟩ := hN j
  refine ⟨_, ?_, (h2 q hp).2.symm⟩
  have h3 : l ≤ r / B := by
    rw [← h1] at hμ
    exact le_of_pow_le_pow_left₀ three_ne_zero (by positivity)
      (le_of_mul_le_mul_left hμ (by positivity))
  have h4 : l * ‖spacePoint q‖ ≤ r := by
    rw [le_div_iff₀ hB] at h3
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hp).le hl.le).trans h3
  have h5 := norm_spacePoint_sq q
  have h6 : ‖q.1‖ ≤ ‖spacePoint q‖ := abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _) |>.2
  have h7 : |q.2| ≤ ‖spacePoint q‖ := abs_le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  constructor
  · rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_left h6 hl.le).trans h4
  · rw [norm_mul, Real.norm_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_left h7 hl.le).trans h4

end

/-- **Fields with turned handles** are variants of the field of the plug, after we add differentials
to their one-forms. Paths of such fields are mild. -/
theorem IsThinning.exists_isVariant_of_hasTurnedHandles [T2Space M] [CompactSpace M]
    [RiemannSurface S] {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}
    (hF : IsThinning F) (hD : IsPlugDiagram a b c T) (ht : (F 0).HasTime) {E : ℝ}
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField E 0) {A : ℕ → Set M}
    (hA : IsShrinking F A) : ∀ᶠ n in atTop, ∀ {d : ℝ} (H : Handle w d) (l C : ℝ),
    H.core < l → ∃ B₀, ∀ B ≥ B₀, ∀ μ' > 0, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ (P : Fin g ⊕ Fin g → ℂ → S)
      (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℝ) (N : AlignedField (F n) (A n) H P ν ε δ μ B),
      N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) →
      ∃ u u' : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u' ∧
        (∀ j, u (Sum.elim (F 0).lower (F 0).upper j 0) = 0) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ G, N.HasTurnedHandles l C t G → ∀ G' : ExactField o,
          G'.frame = N.frame → G'.form = G.form + differential (𝓡 3) u + t • differential (𝓡 3) u' →
            (F n).IsVariant (A n) G' E μ') ∧
        ∀ (t : ℝ → ℝ) (G G' : ℝ → ExactField o), ContDiff ℝ ∞ t →
          (IsSmoothFunctionFamily fun s x k => (G s).form x fun _ => N.frame k x) →
          (∀ s ∈ Icc (0 : ℝ) 1, t s ∈ Icc (0 : ℝ) 1 ∧ N.HasTurnedHandles l C (t s) (G s)) →
          (∀ s, (G' s).frame = N.frame ∧
            (G' s).form = (G s).form + differential (𝓡 3) u + t s • differential (𝓡 3) u') →
          IsMildPath G' := by
  obtain ⟨r, hr, hlines⟩ := PlugField.exists_forall_mem_range hD ht (hF.handles_subset 0)
  set f := Sum.elim (F 0).lower (F 0).upper with hf
  have hf0 := (F 0).isFlatZero
  have hσ (j : Fin g ⊕ Fin g) : |(zeroSign j : ℝ)| = 1 := by obtain i | i := j <;> simp [zeroSign]
  have hdens (x : M) : (F 0).field x ≠ 0 → 0 < (F 0).density x := by
    obtain ⟨n, hn⟩ := hv.exists
    exact ExactField.density_pos_of_form_eq (hF.form_eq n).symm hn.hasMildZeros.density_pos
  have hinj : Function.Injective fun j => f j 0 := by
    obtain ⟨n, hn⟩ := hv.exists
    refine fun i j hij => hn.injective_zero ?_
    have h1 (j : Fin g ⊕ Fin g) : Sum.elim (fun i => (F n).lower i 0) (fun i => (F n).upper i 0) j =
        f j 0 := by
      rw [hf, ← hF.zero_eq n]
      obtain i | i := j <;> rfl
    rw [h1, h1]
    exact hij
  have hdisj : Pairwise fun i j => Disjoint (f i).target (f j).target := fun i j hij =>
    (hf0 i).disjoint_target (hf0 j) (F 0).scale_pos (abs_pos.1 (by simp [hσ])) (hinj.ne hij)
  filter_upwards [hv, hA.eventually_disjoint_middle hF hD.lt] with n hn hmid d H l C₀ hl
  obtain ⟨h, e, r', C, hr'0, hr'1, hH⟩ := H.exists_isRise hl C₀
  have hc := H.core_pos
  have hc1 : 1 ≤ H.core := H.one_lt_tubeLength.le.trans H.tubeLength_le_core
  refine ⟨max H.core C₀ + 1, fun B hB μ' hμ' => ?_⟩
  have hBc : H.core < B := ((le_max_left _ _).trans_lt (lt_add_one _)).trans_le hB
  have hBC : C₀ < B := ((le_max_right _ _).trans_lt (lt_add_one _)).trans_le hB
  have hB0 : 0 < B := hc.trans hBc
  have hzero (j : Fin g ⊕ Fin g) : Sum.elim (F n).lower (F n).upper j 0 = f j 0 := hF.zero_eq n j
  have hAz (j : Fin g ⊕ Fin g) : A n ∈ 𝓝 (f j 0) := by
    rw [← mem_interior_iff_mem_nhds, ← hzero]
    exact hA.handles_subset n ((F n).target_subset j
      ((Sum.elim (F n).lower (F n).upper j).map_source ((F n).zero_mem_source j)))
  obtain ⟨K, hK, K', hK', hfun⟩ := PlugField.exists_handle_functions hD ht hdens hdisj hAz hH B
  have hs0 := (F 0).scale_pos
  have hsq : Tendsto (fun μ : ℝ => μ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hsqC : Tendsto (fun μ : ℝ => C * μ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hsq.const_mul C
  filter_upwards [hfun, self_mem_nhdsWithin, hsqC.eventually_lt_const hK,
    hsqC.eventually_lt_const (mul_pos hμ' hK'),
    hsq.eventually_lt_const (show 0 < (F 0).scale ^ 2 * (r / B) ^ 3 by positivity)]
    with μ hfun hμ hμK hμK' hμr P ν ε δ N hN
  obtain ⟨u, v, hu, hv, huA, huv, hpos, hh⟩ := hfun _ (F n) (A n) P ν ε δ N hN
  obtain ⟨u', hu', hu'0, hh'⟩ := N.exists_form_add_eq le_rfl hBc (hF.form_eq n).symm hf0 hN
    hH.contDiff_gauge hH.gauge_eq_zero
  have hhandle (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
      N.handle j p ∈ A n :=
    N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸ hp))
  have hu'A (x : M) (hx : x ∉ A n) : u' x = 0 := by
    refine hu'0 x fun j hj => hx ?_
    obtain ⟨p, hp, rfl⟩ := hj
    exact hhandle j (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp).trans_lt hBc))
  have hsad {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {G G' : ExactField o}
      (hG : N.HasTurnedHandles l C₀ s G) (hG' : G'.frame = N.frame)
      (hG'' : G'.form = G.form + differential (𝓡 3) u + s • differential (𝓡 3) u') :
      (F 0).HasSaddles f G' u v r μ' :=
    hG.hasSaddles hl hs (hF.form_eq n) hdisj hN hH ⟨hr'0, hr'1⟩ hμ hBc hBC
      (hN.image_subset hs0 hr hB0 hμr.le) hμK hμK'.le hu hv hu' huv hpos hh hu'0 hh' hG' hG''
  obtain ⟨k, hk, f', hf'0, hf'⟩ := N.exists_isCubicZero hB0
  have hf'1 (j : Fin g ⊕ Fin g) : f' j 0 = f j 0 := by
    rw [hf'0, N.handle_zero, ← hzero]
    obtain i | i := j <;> rfl
  have hcub {s : ℝ} {G G' : ExactField o} (hG : N.HasTurnedHandles l C₀ s G)
      (hG' : G'.frame = N.frame)
      (hG'' : G'.form = G.form + differential (𝓡 3) u + s • differential (𝓡 3) u')
      (j : Fin g ⊕ Fin g) : G'.IsCubicZero (zeroSign j) μ ((1 - s) / 2) (s * k) (f' j) := by
    refine hf' G' s j hG' fun p hp => ?_
    refine N.field_handle hμ (hF.form_eq n).symm hf0 hN hG' hp ?_
    rw [ExactField.extDeriv_form_eq hu hu' hG'']
    exact hG.extDeriv_form_eq hl hBc hBC j ((mem_ball_zero_iff.1 hp.1).le.trans hc1)
  have hmild (t : ℝ → ℝ) (G G' : ℝ → ExactField o) (h0 : ContDiff ℝ ∞ t)
      (h1 : IsSmoothFunctionFamily fun s x k => (G s).form x fun _ => N.frame k x)
      (h2 : ∀ s ∈ Icc (0 : ℝ) 1, t s ∈ Icc (0 : ℝ) 1 ∧ N.HasTurnedHandles l C₀ (t s) (G s))
      (h3 : ∀ s, (G' s).frame = N.frame ∧
        (G' s).form = (G s).form + differential (𝓡 3) u + t s • differential (𝓡 3) u') :
      IsMildPath G' := by
    refine isMildPath_of_isCubicZero hσ hμ hk (fun s => (h3 s).1.trans (h3 0).1.symm) ?_
      (fun s hs => (h2 s hs).1) (fun s hs => hcub (h2 s hs).2 (h3 s).1 (h3 s).2) fun s hs x hx =>
        (hsad (h2 s hs).1 (h2 s hs).2 (h3 s).1 (h3 s).2).density_pos x fun j hj =>
          hx j (hj.trans (hf'1 j).symm)
    obtain ⟨E, hE, hE'⟩ := exists_exactField N.isPositiveFrame (isSmoothForm_differential hu)
    obtain ⟨E', hE₁, hE₁'⟩ := exists_exactField N.isPositiveFrame (isSmoothForm_differential hu')
    refine ((ContMDiff.add h1 (E.contMDiff_form.comp contMDiff_snd)).add ((h0.contMDiff.comp
      contMDiff_fst).smul (E'.contMDiff_form.comp contMDiff_snd))).congr fun p => funext fun k => ?_
    simp only [(h3 0).1, (h3 p.1).2, ← hE', ← hE₁', ← hE]
    have h4 (k : Fin 3) : E'.frame k p.2 = E.frame k p.2 := by rw [hE₁, hE]
    simp [h4]
  refine ⟨u, u', hu, hu', fun j => (huv j).1, fun s hs G hG G' hG' hG'' => ?_, hmild⟩
  have hsimple (j : Fin g ⊕ Fin g) :
      G'.IsSimpleZero (SignType.sign (-zeroSign j)) (f' j 0) := by
    refine (hcub hG hG' hG'' j).isSimpleZero (abs_pos.1 (by simp [hσ])) hμ (by linarith [hs.2])
      (by linarith [hs.1]) (mul_nonneg hs.1 hk.le) ?_
    obtain h1 | h1 := hs.2.lt_or_eq
    · linarith [mul_nonneg hs.1 hk.le]
    · simpa [h1] using hk
  exact {
    isClosed := hA.isClosed n
    handles_subset := (hA.handles_subset n).trans interior_subset
    disjoint := hmid
    isProductAt_page := hn.isProductAt_page
    frame_eq := fun x hx k => by rw [hG', N.frame_eq x hx]
    form_eq := fun x hx => by
      have h1 : N.form x = (F n).form x := N.form_eq x fun j hj => hx (by
        obtain ⟨p, hp, rfl⟩ := hj
        exact hhandle j (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp).trans_lt hBc)))
      have h2 : G.form x = (1 - s) • (F n).form x + s • N.form x := hG.form_eq x fun j hj => hx (by
        obtain ⟨p, hp, rfl⟩ := hj
        exact hhandle j (mem_ball_zero_iff.2 (hp.1.trans_lt hBC)))
      have h3 {u : M → ℝ} (hu : ∀ x ∉ A n, u x = 0) : differential (𝓡 3) u x = 0 := by
        have h3 : u =ᶠ[𝓝 x] fun _ => 0 :=
          mem_of_superset ((hA.isClosed n).isOpen_compl.mem_nhds hx) fun y hy => hu y hy
        have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x :=
          mdifferentiableAt_const.congr_of_eventuallyEq h3
        ext v
        rw [show v = ![v 0] by ext i; fin_cases i; rfl, differential_apply h4, h3.mfderiv_eq,
          mfderiv_const]
        rfl
      rw [hG'', Pi.add_apply, Pi.add_apply, Pi.smul_apply, h2, h1, h3 huA, h3 hu'A, smul_zero,
        add_zero, add_zero, ← add_smul, sub_add_cancel, one_smul]
    hasMildZeros := (hmild (fun _ => s) (fun _ => G) (fun _ => G') contDiff_const
      (hG.frame_eq ▸ G.contMDiff_form.comp contMDiff_snd) (fun _ _ => ⟨hs, hG⟩)
        fun _ => ⟨hG', hG''⟩).hasMildZeros 0 ⟨le_rfl, zero_le_one⟩
    isSimpleZero_lower := fun i => by
      simpa [zeroSign, hf'0, N.handle_zero] using hsimple (.inl i)
    isSimpleZero_upper := fun i => by
      simpa [zeroSign, hf'0, N.handle_zero] using hsimple (.inr i)
    eq_of_field_eq_zero := fun x hx => by
      by_contra! h1
      refine ((hsad hs hG hG' hG'').density_pos x fun j => ?_).ne' ?_
      · rw [← hzero]
        obtain i | i := j
        exacts [(h1 i).1, (h1 i).2]
      · rw [ExactField.density, hx, ← ExactField.coord_symm_apply, map_zero]
        exact (G'.form x).map_coord_zero 0 rfl
    injective_zero := hn.injective_zero
    lt_integral := hn.lt_integral
    integral_short := hn.integral_short
    exists_mem_range := fun γ hγ h0 ho hW => by
      have h1 : (F n).outside = (F 0).outside := by
        rw [PlugField.outside, hF.back_eq, PlugField.outside]
      rw [h1] at ho
      rw [hF.winding_eq] at hW
      obtain ⟨i, j, p, hp, h1, h2, h3, h4, h5⟩ := hlines G' u v μ' (hsad hs hG hG' hG'') γ hγ h0 ho
        hW
      refine ⟨i, j, p, hp, ?_, ?_, ?_, ?_, ?_⟩
      · rwa [hF.page_eq]
      · rwa [hF.page_eq]
      · exact (hzero (.inl i)).symm ▸ h3
      · exact (hzero (.inr j)).symm ▸ h4
      · rwa [PlugField.lineLength, hF.form_eq, hF.page_eq] }

end SeibergWitten.HeegaardPlug
