/-
One-forms relative to the surface of a disc are positive behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CoordinateForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceForm
import Canon.Lemmas.SeibergWitten.MovingPath.StaticForm

/-!
# Joined one-forms are positive

Behind the pages there is a one-form that vanishes on the surface of a holomorphic disc near the
curves of the diagram, and does not move elsewhere. We show that its derivative is positive for the
field that follows the disc, and strictly positive off the surface and the planes of the handles.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsJoinedForm.exists_isPositiveAt`: positivity.
-/

open Complex HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The points of the plane of a handle are in its neck, or near the zero. -/
private theorem Handle.exists_neckPoint_eq {w d : ℝ} (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 = 0) (h1 : H.radius 1 < ‖p‖) :
    ∃ x t : ℝ, 1 < t ∧ H.radius t = ‖p‖ ∧ neckPoint w H.radius (x, t) = p := by
  obtain ⟨t, ht⟩ : ∃ t, H.radius t = ‖p‖ := by
    obtain ⟨T, hT1, hT⟩ := ((Filter.eventually_ge_atTop 1).and
      (H.tendsto_radius.eventually_ge_atTop ‖p‖)).exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT1 H.contDiff_radius.continuous.continuousOn
      ⟨h1.le, hT⟩
    exact ⟨t, ht⟩
  set z : ℂ := ⟨p 0, p 1⟩
  have hz : ‖z‖ = ‖p‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← normSq_eq_norm_sq, normSq_apply, hp]
    simp [z, sq]
  refine ⟨z.arg * w / (2 * π), t, H.strictMono_radius.lt_iff_lt.1 (h1.trans_eq ht.symm), ht, ?_⟩
  have hw := H.period_ne_zero
  have h3 : (2 * π * ((z.arg * w / (2 * π) : ℝ) : ℂ).re / w : ℂ) = z.arg := by
    rw [ofReal_re]
    push_cast
    have : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw
    field_simp
  have h4 : neckPoint w H.radius ((z.arg * w / (2 * π) : ℝ), t) = spacePoint (z, 0) := by
    rw [neckPoint, h3, ht, ← hz, norm_mul_exp_arg_mul_I, ofReal_im, mul_zero, zero_div]
  rw [h4]
  ext k
  fin_cases k
  exacts [rfl, rfl, hp.symm]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

private theorem zeroSign_eq_or (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
  cases j <;> simp [zeroSign]

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B}

/-- Off the strips a field that follows a disc does not move. -/
private theorem IsGuided.field_eq [T2Space M] {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) {x : M}
    (hx : ∀ j, ∀ p ∈ N.strip η j, p.2 ∈ Ioo (μ / 16) (N.delay j - μ) → N.line j p ≠ x) (s : ℝ) :
    (G s).field x = N.field x := by
  by_contra hne
  let C (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) :=
    {p | p.2 ∈ Icc (μ / 16) (N.delay j - μ) ∧ |p.1.im| ≤ η * N.height j p.2}
  have hD (j : Fin g ⊕ Fin g) : C j ⊆ lineDomain δ μ (-δ) (N.delay j) := fun p hp =>
    h.mem_lineDomain j p ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ hp.2
  have hK := isCompact_iUnion fun j => (N.isLineStrip j).isCompact_image H.period_ne_zero
    (continuous_const.mul (contDiff_neckHeight H.contDiff_stretch).continuous) (hD j)
  -- near the point the fields are different
  have h1 : ∀ᶠ y in 𝓝 x, (G s).field y ≠ N.field y :=
    ((G s).contMDiff.continuous.continuousAt.ne_iff_eventually_ne
      N.contMDiff.continuous.continuousAt).1 hne
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ ⋃ j, N.line j '' C j := by
    refine h1.mono fun y hy => ?_
    by_contra hyK
    refine hy (ExactField.field_eq_of_eventually ((hK.isClosed.isOpen_compl.eventually_mem hyK).mono
      fun z hz => h.form_eq s z fun j p hp ht hpz => hz ?_) fun k => by rw [h.frame_eq s])
    exact mem_iUnion.2 ⟨j, p, ⟨Ioo_subset_Icc_self ht, hp.2.le⟩, hpz⟩
  obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h2.self_of_nhds
  have hn := N.isLineStrip j
  have h3 : ∀ᶠ p' in 𝓝 p, p' ∈ C j := by
    filter_upwards [(hn.contMDiffAt p (hD j hp)).continuousAt.eventually h2,
      hn.isOpen.mem_nhds (hD j hp)] with p' h3 h4
    obtain ⟨i, p'', h5, h6⟩ := mem_iUnion.1 h3
    obtain rfl | hij := eq_or_ne i j
    · obtain ⟨k, rfl⟩ := (hn.eq_iff p'' p' (hD i h5) h4).1 h6
      simpa [C] using h5
    · exact (disjoint_left.1 (N.disjoint hij) (.inr ⟨p'', hD i h5, rfl⟩)
        (h6 ▸ .inr ⟨p', h4, rfl⟩)).elim
  have h4 : p.2 ∈ Ioo (μ / 16) (N.delay j - μ) := by
    have h4 : ContinuousAt (fun t : ℝ => (p.1, t)) p.2 := by fun_prop
    exact Icc_mem_nhds_iff.1 ((h4.eventually h3).mono fun t ht => ht.1)
  have h5 : |p.1.im| < η * N.height j p.2 := by
    have h4 : ContinuousAt (fun y : ℝ => ((p.1.re + y * I : ℂ), p.2)) p.1.im := by fun_prop
    rw [ContinuousAt, re_add_im] at h4
    refine abs_lt.2 (Icc_mem_nhds_iff.1 ((h4.eventually h3).mono fun t ht => abs_le.1 ?_))
    simpa using ht.2
  exact hx j p ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, h5⟩ h4 rfl

/-- The strips have a positive width. -/
theorem collarHeight_pos (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (j : Fin g ⊕ Fin g)
    (t : ℝ) : 0 < collarHeight μ (N.height j) t := by
  have h1 (t) : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
  exact (convex_Ioi (0 : ℝ)).add_smul_sub_mem (h1 0) (h1 t)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem isOpen_collar (N : AlignedField F A H P ν ε δ μ B) (η ℓ : ℝ) (j : Fin g ⊕ Fin g) :
    IsOpen (N.collar η ℓ j) := by
  have h1 := continuous_collarHeight (μ := μ) (contDiff_neckHeight (μ := μ) (D := N.delay j)
    H.contDiff_stretch).continuous
  exact (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|)
    (by fun_prop) (continuous_const.mul (h1.comp continuous_snd)))

/-- The lines behind the pages are given where the strips begin. -/
theorem le_of_collar_subset (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hd : 0 < d)
    {η ℓ r : ℝ} (hη : 0 < η) (hℓ : 0 < ℓ) {j : Fin g ⊕ Fin g}
    (hD : N.collar η ℓ j ⊆ lineDomain δ μ (-r) (N.delay j)) : ℓ ≤ r := by
  by_contra h1
  have h2 : max r 0 < ℓ := max_lt (not_le.1 h1) hℓ
  have h3 := le_max_left r 0
  have h4 := le_max_right r 0
  have hD0 : 0 < N.delay j := (by positivity : 0 < μ * (d + 2)).trans (N.lt_delay j)
  have h5 := hD (a := ((0 : ℂ), -(max r 0 + ℓ) / 2))
    ⟨⟨by linarith, by linarith⟩, by simpa using mul_pos hη (N.collarHeight_pos hμ j _)⟩
  linarith [h5.1.1]

variable {r δ₁ ℓ₁ κ K C : ℝ} {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ}
  {m : Fin g ⊕ Fin g → ℝ → ℝ} {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {η ℓ ℓ' : ℝ}

/-- A barrier vanishes on the lines near the curves and on the planes of the handles only. -/
private theorem IsBarrier.mem_planes (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ)
    (hη : 0 < η) (hℓ' : 0 < ℓ') (hℓ : ℓ' < ℓ) (hεℓ : ε + 2 * ℓ < 1 / 2) (hδℓ : ℓ < δ)
    (hδ : δ + 2 * ε + ℓ' < 1)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) (hd : 0 < d)
    (hB : H.radius (d + 1) + 1 ≤ B) {x : M} (hx : x ∈ N.back r ℓ' φ) (hxℓ : x ∈ N.back r ℓ₁ φ)
    (h0 : h x = 0)
    (hx' : ∀ j, ∀ p ∈ N.collar η ℓ j, p.2 < N.delay j - μ → N.line j p ≠ x) (s : ℝ) :
    (s, x) ∈ N.planes (H.radius 1) := by
  have hR := H.strictMono_radius
  have hδ0 : 0 < δ := by linarith
  have hnorm (y : ℝ) {t : ℝ} (ht : 0 < t) : ‖neckPoint w H.radius (y, t)‖ = H.radius t := by
    refine (sq_eq_sq₀ (norm_nonneg _) (H.radius_pos ht.le).le).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neckPoint_sq_add_sq]
    simp [neckPoint_eq]
  have key (j : Fin g ⊕ Fin g) (y : ℝ) {t : ℝ} (ht : 0 < t) (htB : H.radius t < B) :
      N.line j (y, N.delay j - μ * t) = N.handle j (neckPoint w H.radius (y, t)) := by
    have h1 := N.line_eq_handle j y t ht (by simpa using pow_pos (H.stretch_pos t) 2) (by
      rwa [mem_ball_zero_iff, hnorm y ht])
    simpa using h1
  obtain ⟨j, ⟨p, hp, hp0, hpx⟩ | ⟨u, hu, hu2, hux⟩⟩ := hb.exists_eq_of_eq_zero x hxℓ h0
  · rcases lt_or_ge p.2 (N.delay j - μ) with h1 | h1
    · rcases lt_or_ge (-ℓ) p.2 with h2 | h2
      · refine (hx' j p ⟨⟨h2, hp.1.2⟩, ?_⟩ h1 hpx).elim
        rw [hp0, abs_zero]
        exact mul_pos hη (N.collarHeight_pos hμ j p.2)
      · have hz : |p.1.im| < δ := by rwa [hp0, abs_zero]
        have ht : p.2 ∈ Ioo (-δ) (μ / 16) := ⟨hp.1.1, by linarith⟩
        refine (hx.2 _ (N.page_mem j p.1 p.2 hz ht) ?_ ?_).elim
        · rcases zeroSign_eq_or j with h | h <;> rw [h] <;> constructor <;> linarith [ht.1]
        · rw [← N.line_eq_page j p.1 p.2 hz ht, hpx]
    · have h2 : 0 < (N.delay j - p.2) / μ := div_pos (by linarith [hp.1.2]) hμ
      have h3 : (N.delay j - p.2) / μ ≤ 1 := (div_le_one hμ).2 (by linarith)
      have h4 := hR.monotone h3
      have h5 := hR.monotone (show 1 ≤ d + 1 by linarith)
      have h6 := key j p.1.re h2 (by linarith)
      refine ⟨j, _, ?_, (hnorm p.1.re h2).trans_le h4, h6.symm.trans ?_⟩
      · simp [neckPoint_eq]
      · rw [mul_div_cancel₀ _ hμ.ne', sub_sub_cancel, ← hpx]
        congr 2
        exact Complex.ext rfl hp0.symm
  · by_cases h1 : ‖u‖ ≤ H.radius 1
    · exact ⟨j, u, hu2, h1, hux⟩
    obtain ⟨y, t, ht, h2, h3⟩ := H.exists_neckPoint_eq hu2 (not_le.1 h1)
    have h4 : H.radius t < B := h2.trans_lt (mem_ball_zero_iff.1 hu)
    have h5 : N.line j (y, N.delay j - μ * t) = x := by
      rw [key j y (by linarith) h4, h3, hux]
    have h6 : -ℓ < N.delay j - μ * t := by
      by_contra h6
      have hD0 : 0 < N.delay j := (by positivity : 0 < μ * (d + 2)).trans (N.lt_delay j)
      have h7 : 0 < (N.delay j + ℓ) / μ := div_pos (by linarith) hμ
      have h8 : (N.delay j + ℓ) / μ ≤ t := (div_le_iff₀ hμ).2 (by linarith)
      have h9 := (hR.monotone h8).trans_lt h4
      have h10 := key j y h7 h9
      have hz : |(y : ℂ).im| < δ := by simpa using hδ0
      have ht : -ℓ ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, by linarith⟩
      rw [mul_div_cancel₀ _ hμ.ne', sub_add_cancel_left, N.line_eq_page j y _ hz ht] at h10
      refine hF _ (N.page_mem j y _ hz ht) ?_ ?_
      · rcases zeroSign_eq_or j with h | h <;> rw [h] <;> constructor <;> linarith
      · rw [h10]
        refine N.handle_subset j ((N.handle j).map_source ?_)
        rwa [(N.isScaled j).source_eq, mem_ball_zero_iff, hnorm y h7]
    refine (hx' j _ ⟨⟨h6, by nlinarith⟩, ?_⟩ (by nlinarith) h5).elim
    simpa using mul_pos hη (N.collarHeight_pos hμ j _)

variable {B₀ : ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {φ' : ℝ → M → ℝ}
  {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Joined one-forms are positive** behind the pages. -/
theorem IsJoinedForm.exists_isPositiveAt [T2Space M]
    (hJ : N.IsJoinedForm (N.back r ℓ' φ) B₀ η ℓ K m h β f φ' α)
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ) (hK : 0 < K) (hη : 0 < η)
    (hℓ' : 0 < ℓ') (hℓ : ℓ' < ℓ) (hεℓ : ε + 2 * ℓ < 1 / 2)
    (hD : ∀ j, N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hδ : δ + 2 * ε + ℓ' < 1)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hR : ∀ j, ContDiffOn ℝ ∞ (N.relativeForm B₀ η K (m j) j (f j))
      (univ ×ˢ N.collar η (4 * ℓ) j))
    (hS : N.IsSteep B₀ η ℓ K m f) (hd : 0 < d) (hB : H.radius (d + 1) + 1 ≤ B)
    {K₀ κ₀ ℓ₀ : ℝ} (hℓ₀ : ℓ ≤ ℓ₀) {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
    (hG : N.IsGuided K₀ κ₀ ℓ₀ η q G (fun j => (N.guide j (f j)).curve)
      fun j => curlField (N.edgeForm η j (f j))) :
    ∃ γ > 0, ∀ k, |k| ≤ γ → ∀ s, ∀ x ∈ N.back r ℓ' φ,
      let θ := PathForm.ofSlowForm N.frame (fun _ => k) φ' α
      IsPositiveAt ((G s).field x) (θ.1 s x) (θ.2 s x) ∧
        ((s, x) ∉ N.surface q (fun j => (N.guide j (f j)).curve) ∪ N.planes (H.radius 1) →
          IsStrictlyPositiveAt ((G s).field x) (θ.1 s x) (θ.2 s x)) := by
  obtain ⟨C', hC'⟩ := hb.exists_isPositiveAt
  have hE : 1 ≤ 4 * |C'| * (1 + K) + 1 := by
    have : 0 ≤ 4 * |C'| * (1 + K) := by positivity
    linarith
  refine ⟨(4 * |C'| * (1 + K) + 1)⁻¹, inv_pos.2 (one_pos.trans_le hE), fun k hk s x hx => ?_⟩
  intro θ
  have hk1 : |k| ≤ 1 := hk.trans (inv_le_one_of_one_le₀ hE)
  obtain ⟨hk2, hk3⟩ : 4 * |k| * |C'| ≤ 1 ∧ 4 * |k| * |C'| * K ≤ 1 := by
    rw [← one_div, le_div_iff₀ (one_pos.trans_le hE)] at hk
    have h1 : 0 ≤ |k| * |C'| := by positivity
    have h2 := mul_nonneg h1 hK.le
    have h3 := abs_nonneg k
    constructor <;> linarith
  have hℓδ : 4 * ℓ ≤ min δ ℓ₁ :=
    N.le_of_collar_subset hμ hd hη (by linarith) (hD hx.1.choose)
  have hδℓ := hℓδ.trans (min_le_left _ _)
  have hxℓ : x ∈ N.back r ℓ₁ φ := by
    have h1 := hℓδ.trans (min_le_right _ _)
    exact ⟨hx.1, fun q hq ht => hx.2 q hq ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  by_cases hx' : ∀ j, ∀ p ∈ N.collar η ℓ j, p.2 < N.delay j - μ → N.line j p ≠ x
  · obtain ⟨-, h2, h3, h4⟩ := hJ.still s x hx hx'
    have h5 : (G s).field x = N.field x := hG.field_eq hμ (fun j p hp ht => hx' j p
      ⟨⟨by linarith [ht.1], hp.1.2⟩, by
        rw [collarHeight_eq hμ ht.1.le]
        exact hp.2⟩ ht.2) s
    have h6 (s' : ℝ) (hs' : s' ∈ ({-1, 1} : Set ℝ)) : IsPositiveAt (N.field x)
        (|C'| • N.gradient h x + s' • fun k => β x fun _ => N.frame k x) (|C'| • N.field x) := by
      rcases le_or_gt 0 C' with h7 | h7
      · rw [abs_of_nonneg h7]
        exact hC' x hxℓ s' hs'
      · suffices h8 : N.field x = 0 by simp [IsPositiveAt, h8]
        by_contra h8
        have h9 : 0 < N.field x ⬝ᵥ N.field x :=
          (Finset.sum_nonneg fun i _ => mul_self_nonneg (N.field x i)).lt_of_ne fun h =>
            h8 (dotProduct_self_eq_zero.1 h.symm)
        have h10 := isPositiveAt_iff.1 (hb.isPositiveAt x hxℓ) (N.field x)
        have h11 := (by positivity : (0 : ℝ) ≤ _ * _).trans (hC' x hxℓ (-1) (by simp))
        have h12 := (by positivity : (0 : ℝ) ≤ _ * _).trans (hC' x hxℓ 1 (by simp))
        simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h10 h11 h12
        have h13 : 0 ≤ N.gradient h x ⬝ᵥ N.field x := by
          refine nonneg_of_mul_nonneg_right (a := N.field x ⬝ᵥ N.field x) ?_ h9
          linarith
        nlinarith
    have h7 := isPositiveAt_of_growth hK (abs_nonneg C') (hb.isPositiveAt x hxℓ) h6 hk2 hk3
    have h8 : θ.1 s x = (2 * K)⁻¹ • N.gradient h x + k • fun i => β x fun _ => N.frame i x := by
      rw [← h3, ← h2]
      rfl
    have h9 : θ.2 s x = N.field x := (add_zero _).trans h4
    rw [h5, h8, h9]
    exact ⟨h7.1, fun hn => h7.2 (hb.dotProduct_pos x hxℓ fun h0 => hn (.inr
      (hb.mem_planes hμ hη hℓ' hℓ hεℓ (by linarith) hδ hF hd hB hx hxℓ h0 hx' s)))⟩
  · push Not at hx'
    obtain ⟨j, p, hp, ht, rfl⟩ := hx'
    have hpc : N.collar η ℓ j ⊆ N.collar η (4 * ℓ) j := fun p hp =>
      ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.2⟩
    have hp1 := hD j (hpc hp)
    have hp2 : p ∈ lineDomain δ μ (-δ) (N.delay j) :=
      ⟨⟨by linarith [hp.1.1], hp1.1.2⟩, hp1.2⟩
    have hpD : μ < N.delay j - μ * (d + 1) := by linarith [N.lt_delay j]
    have hstrip (h : μ / 16 < p.2) : p ∈ N.strip η j :=
      ⟨⟨by linarith, hp.1.2⟩, by simpa only [collarHeight_eq hμ h.le] using hp.2⟩
    -- the lines
    have hn : N.IsLineMap (-zeroSign j) (N.turn j p) (N.line j) p := by
      rcases le_or_gt p.2 (μ / 16) with h1 | h1
      · rw [turn, stripTurn, if_pos (by linarith)]
        exact N.isLineMap j p.1 p.2 ⟨hp2.1.1, by linarith⟩ hp2.2
      · exact hG.isLineMap j p (hstrip h1)
    -- the field
    have hV : (G s).vector ((G s).field (N.line j p)) (N.line j p) =
        -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p
          ((N.guide j (f j)).field η μ (N.height j) (s, p)) := by
      rcases le_or_gt p.2 (μ / 16) with h1 | h1
      · have h2 : (G s).field (N.line j p) = N.field (N.line j p) := by
          refine hG.field_eq hμ (fun i p' hp' ht' h2 => ?_) s
          have h3 := hG.mem_lineDomain i p' hp'.1 hp'.2.le
          obtain rfl | hij := eq_or_ne i j
          · obtain ⟨k, rfl⟩ := ((N.isLineStrip i).eq_iff p' p h3 hp2).1 h2
            exact h1.not_gt ht'.1
          · exact disjoint_left.1 (N.disjoint hij) (.inr ⟨p', h3, rfl⟩) (h2 ▸ .inr ⟨p, hp2, rfl⟩)
        have h3 : zeroSign j * zeroSign j = 1 := by
          rcases zeroSign_eq_or j with h | h <;> simp [h]
        rw [Guide.field, if_pos h1, h2, hn.mfderiv_apply, smul_smul, neg_mul_neg, h3, one_smul,
          ExactField.vector, hG.frame_eq s]
        rfl
      · rw [Guide.field, if_neg (not_le.2 h1)]
        exact hG.vector_field j s p (hstrip h1)
    obtain ⟨k', h1, h2, h3⟩ := hS j s p hp ht
    have hk' : 0 ≤ k' := by
      refine le_trans ?_ h1
      have h4 := hb.turn_mul_le j p
        ⟨⟨by linarith [hp.1.1, hℓδ.trans (min_le_right _ _)], ht⟩, hp1.2⟩
      have h5 : 0 ≤ deriv (m j) p.2 := by
        have h6 := hn.im_pos.le
        exact nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ _ * _).trans h4) hK
      rw [deriv_div_const]
      positivity
    have hopen (ℓ : ℝ) : IsOpen (univ ×ˢ N.collar η ℓ j : Set (ℝ × ℂ × ℝ)) :=
      isOpen_univ.prod (N.isOpen_collar η ℓ j)
    have h4 := IsPositiveForm.isPositiveAt (c := k) hJ.smooth_function hJ.smooth_form
      (((hR j).contDiffAt ((hopen _).mem_nhds ⟨mem_univ s, hpc hp⟩)).differentiableAt (by simp)) (by
        filter_upwards [(hopen ℓ).mem_nhds ⟨mem_univ s, hp⟩,
          (isOpen_lt (f := fun x : ℝ × ℂ × ℝ => x.2.2) (by fun_prop) continuous_const).mem_nhds ht]
          with x hx hx' using hJ.line j x.1 x.2 hx.2 hx')
      (by rcases zeroSign_eq_or j with h | h <;> simp [h]) hn (hG.frame_eq s) hV hk'
      (by rwa [neg_neg]) hk1
    refine ⟨h4.1, fun hn' => h4.2 (h2 fun i hi => hn' (.inl ?_))⟩
    -- the surface
    set z := (N.guide j (f j)).curve (s, p.2) with hz
    have h5 : (z, p.2) ∈ lineDomain δ μ (-δ) (N.delay j) := by
      refine ⟨hp2.1, ?_⟩
      have h5 := hp2.2
      rw [hi] at h5
      simpa using h5
    have h6 : N.line j (z, p.2) = N.line j p :=
      ((N.isLineStrip j).eq_iff _ _ h5 hp2).2 ⟨i, Prod.ext hi rfl⟩
    rcases le_or_gt 0 p.2 with h7 | h7
    · exact .inl (.inr ⟨j, p.2, ⟨h7, hp.1.2⟩, h6⟩)
    have hz : |z.im| < δ := h5.2.trans_le (mul_exp_max_le (by linarith) hμ _)
    have ht : p.2 ∈ Ioo (-δ) (μ / 16) := ⟨hp2.1.1, by linarith⟩
    refine .inl (.inl ⟨⟨1 / 2 + zeroSign j * (1 / 2 - ε + p.2), s⟩, ?_, P j z,
      (hG.points_eq j s p.2 ⟨by linarith [hp.1.1], h7.le⟩ _).2 ⟨j, rfl, rfl⟩, ?_, ?_⟩)
    · rcases zeroSign_eq_or j with h | h <;> rw [h] <;> constructor <;> linarith [hp.1.1]
    · have h8 := N.page_mem j z p.2 hz ht
      rw [F.page_source] at h8
      exact h8.1
    · rw [discMap, N.height_eq_zero j z hz, sub_zero, ← h6, N.line_eq_page j z p.2 hz ht]
      congr 3
      ring

end AlignedField

end SeibergWitten.HeegaardPlug
