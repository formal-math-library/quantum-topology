/-
Fields of the plug with handles of a given form in the place of their zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsHandlePlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsShrinking
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrontSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InsertedHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsCollar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Squeeze
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UniformProduct

/-!
# Aligned fields exist

The fields of a thinning sequence are changed in small sets about their zeros, such that they have a
given handle there. Near the zeros their frames are multiples of the old ones.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_alignedField`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- In an aligned field smaller balls can be taken about the zeros. -/
theorem AlignedField.exists_of_le {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B B' : ℝ} (N : AlignedField F A H P ν ε δ μ B')
    (hB : B ≤ B') : ∃ N' : AlignedField F A H P ν ε δ μ B,
      (∀ j p, N'.handle j p = N.handle j p) ∧ N'.line = N.line ∧ N'.delay = N.delay ∧
        N'.frame = N.frame := by
  have hs : ball (0 : EuclideanSpace ℝ (Fin 3)) B ⊆ ball 0 B' := ball_subset_ball hB
  exact ⟨{
    toExactField := N.toExactField
    handle j := (N.handle j).restr (ball 0 B)
    line := N.line
    delay := N.delay
    reach := N.reach
    frame_eq := N.frame_eq
    form_eq := N.form_eq
    abs_form_sub_le := N.abs_form_sub_le
    exists_path := N.exists_path
    vector_ne := N.vector_ne
    isScaled j :=
      { isSmoothChart := (N.isScaled j).isSmoothChart.restr _
        source_eq := by
          rw [OpenPartialHomeomorph.restr_source, isOpen_ball.interior_eq, (N.isScaled j).source_eq,
            inter_eq_right.2 hs]
        mfderiv_frame p hp := (N.isScaled j).mfderiv_frame p (hs hp)
        field_apply p hp := (N.isScaled j).field_apply p (hs hp) }
    handle_zero := N.handle_zero
    handle_subset j := inter_subset_left.trans (N.handle_subset j)
    exists_page_eq_axis j r hr := N.exists_page_eq_axis j r ⟨hr.1, hr.2.trans_le hB⟩
    dotProduct_self := N.dotProduct_self
    lt_delay := N.lt_delay
    turn_eq := N.turn_eq
    exp_le := N.exp_le
    height_eq_zero := N.height_eq_zero
    page_mem := N.page_mem
    line_eq_page := N.line_eq_page
    line_eq_handle j z t ht hz hB := N.line_eq_handle j z t ht hz (hs hB)
    isLineStrip_wide := N.isLineStrip_wide
    isLineMap_wide := N.isLineMap_wide
    exists_page_eq_line_wide := N.exists_page_eq_line_wide
    line_mem_wide := N.line_mem_wide
    line_notMem_wide := N.line_notMem_wide
    disjoint_wide i j hij := (N.disjoint_wide hij).mono
      (union_subset_union_left _ inter_subset_left)
      (union_subset_union_left _ inter_subset_left) }, fun _ _ => rfl, rfl, rfl, rfl⟩

variable [RiemannSurface S] [T2Space M] {w d : ℝ}

omit [T2Space M] in
/-- Small collars of the curves do not meet the disc about the base point. -/
private theorem IsCollar.exists_forall_notMem (hD : IsPlugDiagram a b c T) (hw : 0 < w)
    {j : Fin g ⊕ Fin g} {δ : ℝ} (hδ : 0 < δ) {P : ℂ → S}
    (h : IsCollar (range (Sum.elim a b j)) w δ P) :
    ∃ r > 0, ∀ z : ℂ, |z.im| < r → P z ∉ c.symm '' closedBall 0 1 := by
  have h1 : Disjoint (range (Sum.elim a b j)) (c.symm '' closedBall 0 2) := by
    rcases j with i | i
    exacts [hD.disjoint_lower i, hD.disjoint_upper i]
  have h2 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have h3 : IsClosed (c.symm '' closedBall 0 1) := ((isCompact_closedBall 0 1).image_of_continuousOn
    (c.continuousOn_symm.mono (h2.trans hD.closedBall_subset))).isClosed
  have h4 : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨r, hr, h5⟩ := exists_strip hw
    (Q := fun z _ => |z.im| < δ → P z ∉ c.symm '' closedBall 0 1) (fun m _ z _ h5 hz => by
      have hz' : |(z + m * w).im| < δ := by simpa using hz
      exact (h.eq_iff z _ hz hz').2 ⟨m, rfl⟩ ▸ h5 hz') fun x x' => by
      have hx : |(x : ℂ).im| < δ := by simpa using hδ
      have h5 := (h.contMDiffOn.continuousOn.continuousAt (h4.mem_nhds hx)).eventually
        (h3.isOpen_compl.mem_nhds fun h6 =>
          disjoint_left.1 h1 ((h.mem_iff x hx).2 (ofReal_im x)) (image_mono h2 h6))
      exact ((continuous_fst.tendsto ((x : ℂ), (x' : ℂ))).eventually h5).mono fun _ h6 _ => h6
  exact ⟨min r δ, lt_min hr hδ, fun z hz => h5 z z (hz.trans_le (min_le_left _ _))
    (hz.trans_le (min_le_left _ _)) (hz.trans_le (min_le_right _ _))⟩

/-- Small collars of all zeros, with lines that end in disjoint neighbourhoods of the zeros. -/
theorem PlugField.exists_hasCollar_subset {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ (P : Fin g ⊕ Fin g → ℂ → S) (W : Fin g ⊕ Fin g → Set M),
      (Pairwise fun i j => Disjoint (W i) (W j)) ∧ ∀ j, W j ∈ 𝓝 (Sum.elim F.lower F.upper j 0) ∧
        F.HasCollar (zeroSign j) w δ δ (Sum.elim F.lower F.upper j) (range (Sum.elim a b j)) (P j) ∧
        (∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1) ∧
        ∀ z : ℂ, ∀ R ∈ Ioc 0 δ, |z.im| < δ * R ^ 2 →
          Sum.elim F.lower F.upper j (flatPoint (zeroSign j) F.scale w R z) ∈ W j := by
  have h1 (j : Fin g ⊕ Fin g) : ∃ (δ R₀ : ℝ) (P : ℂ → S), 0 < δ ∧ 0 < R₀ ∧ F.HasCollar (zeroSign j)
      w δ R₀ (Sum.elim F.lower F.upper j) (range (Sum.elim a b j)) P := by
    rcases j with i | i
    exacts [F.exists_hasCollar_lower hD i hw, F.exists_hasCollar_upper hD i hw]
  choose δ R₀ P hδ hR₀ hP using h1
  have h2 (f : Fin g ⊕ Fin g → ℝ) (hf : ∀ j, 0 < f j) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ j, r ≤ f j :=
    eventually_all.2 fun j => ((eventually_lt_nhds (hf j)).filter_mono nhdsWithin_le_nhds).mono
      fun _ => le_of_lt
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hrδ, hrR⟩ := (h3.and ((h2 δ hδ).and (h2 R₀ hR₀))).exists
  have h4 := F.injective_zero hD hw hr hr fun j => (hP j).mono (hrδ j) (hrR j)
  obtain ⟨U, hU, hUd⟩ := (finite_range fun j => Sum.elim F.lower F.upper j 0).t2_separation
  have h5 (j : Fin g ⊕ Fin g) : ∃ r > 0, ∀ z : ℂ, ∀ R ∈ Ioc 0 r, |z.im| < r * R ^ 2 →
      Sum.elim F.lower F.upper j (flatPoint (zeroSign j) F.scale w R z) ∈
        U (Sum.elim F.lower F.upper j 0) := by
    refine exists_forall_flatPoint_mem ?_ ?_ hw F.scale_pos ((hU _).2.mem_nhds (hU _).1)
    · rcases j with i | i
      · exact (F.isFlatZero_lower i).source_eq ▸ by simp
      · exact (F.isFlatZero_upper i).source_eq ▸ by simp
    · rcases j with i | i
      exacts [Or.inl rfl, Or.inr rfl]
  choose r' hr' h6 using h5
  choose q hq h7 using fun j => (hP j).isCollar.exists_forall_notMem hD hw (hδ j)
  obtain ⟨s, hs, hsr, hsr', hsq, hs1⟩ := (h3.and ((h2 (fun _ => r) fun _ => hr).and
    ((h2 r' hr').and ((h2 q hq).and
      ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds))))).exists
  refine ⟨s, ⟨hs, hs1.le⟩, P, fun j => U (Sum.elim F.lower F.upper j 0), fun i j hij =>
    hUd (mem_range_self i) (mem_range_self j) (h4.ne hij), fun j => ⟨(hU _).2.mem_nhds (hU _).1,
      (hP j).mono ((hsr j).trans (hrδ j)) ((hsr j).trans (hrR j)),
      fun z hz => h7 j z (hz.trans_le (hsq j)), fun z R hR hz =>
        h6 j z R ⟨hR.1, hR.2.trans (hsr' j)⟩ (hz.trans_le ?_)⟩⟩
  exact mul_le_mul_of_nonneg_right (hsr' j) (sq_nonneg R)

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L}

omit [RiemannSurface S] in
/-- The zeros of the fields of a thinning sequence are the same. -/
theorem IsThinning.zero_eq (hF : IsThinning F) (n : ℕ) (j : Fin g ⊕ Fin g) :
    Sum.elim (F n).lower (F n).upper j 0 = Sum.elim (F 0).lower (F 0).upper j 0 := by
  rcases j with i | i
  · have h1 := (F n).tendsto_lower i _ (mem_range_self 1)
    rw [hF.page_eq] at h1
    exact tendsto_nhds_unique h1 ((F 0).tendsto_lower i _ (mem_range_self 1))
  · have h1 := (F n).tendsto_upper i _ (mem_range_self 1)
    rw [hF.page_eq] at h1
    exact tendsto_nhds_unique h1 ((F 0).tendsto_upper i _ (mem_range_self 1))

omit [T2Space M] in
/-- The complex structure behind the pages, with a given small factor in the end. -/
theorem IsThinning.exists_isSqueeze [CompactSpace S] (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T) (hw : 0 < w) {σ δ : ℝ} (hδ : δ ∈ Ioc 0 1)
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} {C : Set S} {P : ℂ → S}
    (hC : (F 0).HasCollar σ w δ δ f C P) (hf : f.target ⊆ (F 0).handles) :
    ∃ k₀ > 0, ∀ k ∈ Ioc (0 : ℝ) k₀, ∃ ν, IsSqueeze w (δ * δ ^ 2) P ν ∧
      ∀ z t, |z.im| < δ * δ ^ 2 → 1 ≤ t → ν (z, t) = k * Real.exp (-2 * t) * I := by
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ * δ ^ 2 ≤ δ := mul_le_of_le_one_right hδ0.le (pow_le_one₀ hδ0.le hδ.2)
  refine (hC.isCollar.mono hδ1).exists_isSqueeze hw (by positivity) fun z hz => ?_
  obtain ⟨h1, t, h2, h3⟩ := hC.exists_page_eq z δ hδ0 le_rfl hz
  have h4 := (F 0).eventually_height_eq_zero (by linarith [hD.lt]) h2
    (mem_of_superset (h3 ▸ f.open_target.mem_nhds (f.map_source h1)) hf)
  have h5 : (P z, (3 / 2 : ℝ)) ∈ (F 0).page.source := by
    refine PlugField.mem_page_source_of_mem_Ioo ?_ (by norm_num)
    rw [(F 0).page_source] at h2
    exact h2.1
  obtain ⟨n, hn⟩ := (hF.eventually_isProductAt hD (by norm_num : (0 : ℝ) < 1 / 4)).exists
  have h6 := hn _ h5 (by norm_num)
  have h7 := hC.extDeriv_apply z (3 / 2) (hz.trans_le hδ1) h5
  refine (F n).im_conj_mul_pos (t := 3 / 2) ?_ ?_ ?_
  · rw [hF.page_eq, hF.form_eq]
    exact h7
  · rw [hF.page_eq, hF.height_eq]
    exact h6
  · rw [hF.height_eq]
    exact h4

omit [RiemannSurface S] in
/-- **Aligned fields**, for one field of a thinning sequence. -/
theorem IsThinning.eventually_exists_alignedField [CompactSpace M] (hF : IsThinning F)
    (hT : 0 < T) (hw : 0 < w) (hd : 0 < d) (H : Handle w d) (n : ℕ) {A₀ A : Set M}
    (hA₀ : (F n).handles ⊆ interior A₀) (hA : A₀ ⊆ A) {δ R₀ : ℝ} (hδ : 0 < δ) (hR₀ : R₀ ≤ 1)
    {C : Fin g ⊕ Fin g → Set S} {P : Fin g ⊕ Fin g → ℂ → S} {W : Fin g ⊕ Fin g → Set M}
    (hWd : Pairwise fun i j => Disjoint (W i) (W j))
    (hW : ∀ j, W j ∈ 𝓝 (Sum.elim (F 0).lower (F 0).upper j 0))
    (hP : ∀ j, (F 0).HasCollar (zeroSign j) w δ R₀ (Sum.elim (F 0).lower (F 0).upper j) (C j) (P j))
    (hWP : ∀ j, ∀ z : ℂ, ∀ R ∈ Ioc 0 R₀, |z.im| < δ * R ^ 2 →
      Sum.elim (F 0).lower (F 0).upper j (flatPoint (zeroSign j) (F 0).scale w R z) ∈ W j)
    {ε δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδε : 8 * (4 * δ₁) ≤ ε) (hε : ε < 1 / 2)
    (hprod : ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε / 2) (2 - ε / 2) →
      (F 0).page q ∉ A₀ ∧ (F n).IsProductAt (F 0).height (F 0).page q)
    (hfr : ∀ j, (F 0).IsFront A (zeroSign j) w δ R₀ (4 * δ₁)
      (3 / 2 - zeroSign j * (1 / 2 - ε)) (Sum.elim (F 0).lower (F 0).upper j) (P j))
    (hfe : ∀ x, (F 0).field x = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ k, (F n).frame k y = r • (F 0).frame k y)
    {κ₀ : ℝ} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} (hν : ∀ j, IsSqueeze w (2 * δ₁) (P j) (ν j))
    (hνκ : ∀ j z t, |z.im| < 2 * δ₁ → 1 ≤ t → ν j (z, t) = κ₀ * Real.exp (-2 * t) * I)
    (hκ₀ : 2 * δ₁ ≤ κ₀) (hδκ : ∀ s ∈ Icc 0 (d + 1),
      δ₁ * H.stretch (d + 1) ^ 2 ≤ κ₀ * H.stretch s ^ 2) {B B' s₀ : ℝ} (hB : B ≤ B')
    (hBH : H.core < B')
    (hBd : H.radius (d + 1) + w * H.stretch (d + 1) ^ 2 / (π * H.core ^ 2) < B' + 1)
    (hs₀ : d + 1 < s₀) (hBs : B' + 1 < H.radius s₀) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ N : AlignedField (F n) A H P ν ε δ₁ μ B,
      N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) ∧
      N.HasFlatLines (F 0).scale (max δ R₀) (Sum.elim (F 0).lower (F 0).upper) ∧
      JoinedFrames {x | (F n).field x = 0} (F n).frame N.frame := by
  -- a smaller neighbourhood of the handles
  obtain ⟨U, hU, hFU, hUA⟩ :=
    normal_exists_closure_subset (F n).isClosed_handles isOpen_interior hA₀
  have hμ0 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ := self_mem_nhdsWithin
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
    rcases j with i | i
    exacts [Or.inl rfl, Or.inr rfl]
  have hδ' (j : Fin g ⊕ Fin g) : 4 * δ₁ < δ := by
    obtain ⟨R, hR, h1, -⟩ := (hfr j).exists_page_eq 0 0 (by simpa using hδ₁)
      ⟨by linarith, by positivity⟩
    have h2 := mul_le_of_le_one_right hδ.le (pow_le_one₀ (n := 2) hR.1.le (hR.2.trans hR₀))
    linarith
  have hprod' (j : Fin g ⊕ Fin g) (z : ℂ) (t : ℝ) (hz : |z.im| < 4 * δ₁) (ht : |t| < 4 * δ₁) :
      let q := (P j z, 3 / 2 - zeroSign j * (1 / 2 - ε) - zeroSign j * t)
      (F n).IsProductAt (F 0).height (F 0).page q ∧ (F 0).page q ∉ (F n).handles := by
    obtain ⟨-, -, -, h1, -⟩ := (hfr j).exists_page_eq z t hz (abs_le.1 ht.le)
    have h2 := abs_lt.1 ht
    obtain ⟨h3, h4⟩ := hprod _ h1 (by
      rcases hσ j with h | h <;> rw [h] <;> constructor <;> linarith)
    exact ⟨h4, fun h => h3 (interior_subset (hA₀ h))⟩
  have hzero (j : Fin g ⊕ Fin g) : closure U ∈ 𝓝 (Sum.elim (F 0).lower (F 0).upper j 0) := by
    refine mem_of_superset (hU.mem_nhds (hFU ?_)) subset_closure
    rw [← hF.zero_eq n]
    rcases j with i | i
    · exact (F n).balls_subset i (.inl ((F n).lower i |>.map_source
        ((F n).isFlatZero_lower i |>.source_eq ▸ by simp)))
    · exact (F n).balls_subset i (.inr ((F n).upper i |>.map_source
        ((F n).isFlatZero_upper i |>.source_eq ▸ by simp)))
  have hplace (j : Fin g ⊕ Fin g) := (hfr j).eventually_exists_isHandlePlace (F' := F n)
    (hP j) hT hw hd hδ₁ (hδ' j) H (hF.form_eq n) (hF.page_eq n) (hF.height_eq n) (hprod' j)
    (hzero j) (hW j) (hWP j) (hν j) (hνκ j) hκ₀ hδκ hBd hs₀ hBs
  filter_upwards [hμ0, eventually_all.2 hplace] with μ hμ h1
  choose D φ m γ h2 h3 hl hv h4 h5 h6 h7 h8 using h1
  have h9 (j : Fin g ⊕ Fin g) :
      φ j 0 = Sum.elim (fun i => (F n).lower i 0) (fun i => (F n).upper i 0) j := by
    refine (h3 j).trans ((hF.zero_eq n j).symm.trans ?_)
    rcases j with i | i <;> rfl
  -- the frames near the zeros
  have h10 (j : Fin g ⊕ Fin g) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∀ k,
      mfderiv (𝓡 3) (𝓡 3) (φ j) p (H.frame k p) = r • (F n).frame k (φ j p) := by
    obtain ⟨l, hl, -, -, -, h10, -⟩ := hl j
    obtain ⟨r, hr, h11⟩ := hfe (φ j 0) (by
      rw [h3]
      rcases j with i | i
      exacts [((F 0).isFlatZero_lower i).field_zero, ((F 0).isFlatZero_upper i).field_zero])
    have h12 : 0 < B' + 1 := by linarith [H.core_pos]
    refine ⟨l * (F 0).scale * r⁻¹, mul_pos (mul_pos hl (F 0).scale_pos) (inv_pos.2 hr), ?_⟩
    filter_upwards [((φ j).continuousAt ((h2 j).source_eq ▸ mem_ball_self h12)).eventually h11,
      ball_mem_nhds 0 one_pos, ball_mem_nhds 0 h12] with p hp hp1 hpB k
    rw [H.frame_eq_single hp1, h10 p hpB, hp, smul_smul, inv_mul_cancel_right₀ hr.ne']
  obtain ⟨N, -, hNφ, hNm, hND, hNe⟩ := (F n).exists_alignedField isClosed_closure
    (hUA.trans (interior_mono hA)) (hFU.trans subset_closure) hd H hδ₁ hμ hBH hν h2 h9 hv h10
    (fun i j hij => (hWd hij).mono (h4 i) (h4 j)) h5 h6 h7 h8
  obtain ⟨N', hN'φ, hN'm, hN'D, hN'e⟩ := N.exists_of_le hB
  refine ⟨N', fun j => ?_, fun j p hp => ?_, hN'e ▸ hNe.mono fun x hx => ?_⟩
  · obtain ⟨l, hl, h11, h12, h13, -⟩ := hl j
    refine ⟨l, 0, hl, h11, fun p hp => ⟨?_, (hN'φ j _).trans ((hNφ j _).trans ?_)⟩⟩
    · exact (mul_lt_mul_of_pos_left ((mem_ball_zero_iff.1 hp).trans_le (by linarith)) hl).trans h12
    · simpa using h13 p
  · obtain ⟨l, hl, h11, -, -, -, h12⟩ := hl j
    rw [hN'D, hND] at hp ⊢
    obtain ⟨R, hR, h13, h14, h15⟩ := h12 p hp
    refine ⟨R, ⟨hR.1, hR.2.trans (le_max_right _ _)⟩,
      h13.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg R)), ?_,
      fun l' hl' h16 s hs hsB hps => ?_⟩
    · rw [hN'm, hNm]
      exact h14
    · have h17 : l' = l := (pow_left_inj₀ hl'.le hl.le three_ne_zero).1
        (mul_left_cancel₀ (pow_ne_zero 2 (F 0).scale_pos.ne') (h16.trans h11.symm))
      exact h17 ▸ h15 s ⟨hs, (H.strictMono_radius.lt_iff_lt.1 (by linarith)).le⟩ hps
  · obtain ⟨i, h11 | h11⟩ := (F n).eq_of_field_eq_zero x hx
    exacts [⟨.inl i, (h9 _).trans h11.symm⟩, ⟨.inr i, (h9 _).trans h11.symm⟩]

variable [CompactSpace S] [CompactSpace M]

/-- **Aligned fields exist**: off small sets, which shrink with the handles, they are equal to the
fields of a thinning sequence, and at the zeros they have the given handle. Behind the pages their
lines run through small flat balls. If the frames of the sequence are multiples of each other near
the zeros, the aligned fields have frames that are joined to those of the sequence. -/
theorem IsThinning.exists_alignedField (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
    (hw : 0 < w) (hfe : ∀ n x, (F 0).field x = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ k, (F n).frame k y = r • (F 0).frame k y) :
    ∃ (A : ℕ → Set M) (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℕ → ℝ)
      (δ₀ : ℝ), IsAligning F w A P ν ε δ δ₀ ∧
      (∀ r > 0, ∀ᶠ n in atTop, ∃ δ' ∈ Ioc 0 r, ∃ R' ∈ Ioc 0 r, ∀ j,
        (F 0).IsFront (A n) (zeroSign j) w δ' R' (4 * δ n) (3 / 2 - zeroSign j * (1 / 2 - ε n))
          (Sum.elim (F 0).lower (F 0).upper j) (P j)) ∧
      ∀ d > 0, ∀ H : Handle w d, ∀ r > 0, ∀ᶠ n in atTop, ∀ H' : Handle w d,
        H'.core = H.core → H'.radius = H.radius → H'.stretch = H.stretch → ∀ B,
          ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ N : AlignedField (F n) (A n) H' P ν (ε n) (δ n) μ B,
            N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) ∧
            N.HasFlatLines (F 0).scale r (Sum.elim (F 0).lower (F 0).upper) ∧
            JoinedFrames {x | (F n).field x = 0} (F n).frame N.frame := by
  obtain ⟨δ, hδ, P, W, hWd, hP⟩ := (F 0).exists_hasCollar_subset hD hw
  obtain ⟨A₀, hA₀⟩ := hF.exists_isShrinking hD.lt
  obtain ⟨A, ε, δ₁, δ', R', hA, hA₀A, hn0, ⟨hε, hδ₁, hδ', hR'⟩, hfr⟩ :=
    hF.exists_isFront hD hA₀ hw hδ.1 hδ.1 fun j => (hP j).2.1
  have h2 (j : Fin g ⊕ Fin g) := hF.exists_isSqueeze hD hw hδ (hP j).2.1 (by
    rcases j with i | i
    exacts [subset_union_left.trans ((F 0).balls_subset i),
      subset_union_right.trans ((F 0).balls_subset i)])
  choose k₀ hk₀ h2 using h2
  obtain ⟨κ, hκ, hκk⟩ : ∃ κ > 0, ∀ j, κ ≤ k₀ j := ((eventually_mem_nhdsWithin (s := Ioi 0)).and
    (eventually_all.2 fun j => (eventually_le_nhds (hk₀ j)).filter_mono nhdsWithin_le_nhds)).exists
  choose ν hν hνκ using fun j => h2 j κ ⟨hκ, hκk j⟩
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ * δ ^ 2 ≤ δ := mul_le_of_le_one_right hδ0.le (pow_le_one₀ hδ0.le hδ.2)
  have h3 {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, δ₁ n < r := hδ₁.eventually_lt_const hr
  have h4 {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop, δ' n < r ∧ R' n < r :=
    (hδ'.eventually_lt_const hr).and (hR'.eventually_lt_const hr)
  have h8 (n : ℕ) : 4 * (δ₁ n / 4) = δ₁ n := by ring
  refine ⟨A, P, ν, ε, fun n => δ₁ n / 4, δ * δ ^ 2,
    { toIsShrinking := hA
      pos_left := fun n => (hn0 n).1
      pos_right := fun n => by linarith [(hn0 n).2.1]
      tendsto := hε
      tendsto_right := by simpa using hδ₁.div_const 4
      eventually_isProductAt := ?_
      pos := by positivity
      isCollar := fun j => (hP j).2.1.isCollar.mono hδ1
      notMem := fun j z hz => (hP j).2.2.1 z (hz.trans_le hδ1)
      exists_hasCollar := ⟨δ, hδ0, fun j => (hP j).2.1⟩
      isSqueeze := hν
      exists_eq_exp := ⟨κ, hκ, hνκ⟩ }, fun r hr => ?_, fun d hd H => ?_⟩
  · filter_upwards [hfr] with n hn q hq ht
    have h1 := (hn0 n).1
    exact ⟨hn.2.1 q hq ht, (hn.2.2.1 q hq ⟨by linarith [ht.1], by linarith [ht.2]⟩).2⟩
  · filter_upwards [hfr, h4 hr] with n hn hnr
    exact ⟨δ' n, ⟨(hn0 n).2.2.1.1, hnr.1.le⟩, R' n, ⟨(hn0 n).2.2.2.1, hnr.2.le⟩, fun j => by
      rw [h8]
      exact hn.2.2.2 j⟩
  obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := 0) (b := d + 1)).exists_isMinOn
    (nonempty_Icc.2 (by positivity)) (H.contDiff_stretch.continuous.pow 2).continuousOn
  have hB (B : ℝ) : ∃ B' s₀, B ≤ B' ∧ H.core < B' ∧
      H.radius (d + 1) + w * H.stretch (d + 1) ^ 2 / (π * H.core ^ 2) < B' + 1 ∧ d + 1 < s₀ ∧
        B' + 1 < H.radius s₀ := by
    obtain ⟨B', h1, h2, h3⟩ := ((eventually_ge_atTop B).and ((eventually_gt_atTop H.core).and
      ((tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually_gt_atTop _))).exists
    obtain ⟨s₀, h4⟩ :=
      ((eventually_gt_atTop (d + 1)).and (H.tendsto_radius.eventually_gt_atTop (B' + 1))).exists
    exact ⟨B', s₀, h1, h2, h3, h4⟩
  choose B' s₀ hB hBH hBd hs₀ hBs using hB
  intro r hr
  have hs0 := H.stretch_pos s
  have hd0 := H.stretch_pos (d + 1)
  filter_upwards [hfr, h3 (by positivity : 0 < δ * δ ^ 2), h3 hκ,
    h3 (div_pos (mul_pos hκ (pow_pos hs0 2)) (pow_pos hd0 2)),
    hε.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2), h4 hr]
    with n hn hnδ hnκ hnκ' hnε hnr H' hH'c hH'r hH's B
  obtain ⟨h5, -, h6, h7⟩ := hn
  obtain ⟨-, h9, h10, h11⟩ := hn0 n
  exact (hF.eventually_exists_alignedField (δ₁ := δ₁ n / 4) (by linarith [hD.lt]) hw hd H' n
    (hA₀.handles_subset n) (hA₀A n) h10.1 (h11.2.trans hδ.2) hWd (fun j => (hP j).1)
    (fun j => (hP j).2.1.mono h10.2 h11.2) (fun j z R hR hz =>
      (hP j).2.2.2 z R ⟨hR.1, hR.2.trans h11.2⟩
        (hz.trans_le (mul_le_mul_of_nonneg_right h10.2 (sq_nonneg R)))) (by linarith)
    (by rwa [h8]) hnε h6 (fun j => by rw [h8]; exact h7 j) (hfe n)
    (fun j => (hν j).mono (by linarith)) (fun j z t hz => hνκ j z t (by linarith))
    (by linarith) (fun t ht => by
      have h12 := (lt_div_iff₀ (pow_pos hd0 2)).1 hnκ'
      have h13 : κ * H.stretch s ^ 2 ≤ κ * H.stretch t ^ 2 :=
        mul_le_mul_of_nonneg_left (isMinOn_iff.1 hs t ht) hκ.le
      have h14 : 0 ≤ δ₁ n * H.stretch (d + 1) ^ 2 := by positivity
      rw [hH's]
      linarith) (hB B) (hH'c ▸ hBH B) (by rw [hH'c, hH'r, hH's]; exact hBd B) (hs₀ B)
      (hH'r ▸ hBs B)).mono fun μ ⟨N, h12, h13, h14⟩ =>
        ⟨N, h12, h13.mono (max_le hnr.1.le hnr.2.le), h14⟩

end SeibergWitten.HeegaardPlug
