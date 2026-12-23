import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchStep
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SegmentFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient

/-!
# Pushing both branches of a saddle off finitely many orbits of a segment of fields

An orbit into or out of a linear zero with one stable or unstable direction crosses one of two
points of the axis. Near a branch of a saddle of index one the points met by finitely many orbits
of the fields of a segment are covered by countably many curves in the transverse plane, so a
small push sends the branches, for all parameters at once, through other points.

## Main results

* `IsLinearChart.exists_flow_eq_axis`: the two points of the axis;
* `exists_offset_avoiding`: a small offset off all the orbits;
* `exists_push_avoiding`: the push.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

section Axis

variable {n i : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin n)} {p x : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {φ : ℝ → M → M}

/-- An orbit tending, in the direction `d`, to a zero at which all coordinates but one grow in
that direction passes through one of two given points of the remaining axis. -/
theorem IsLinearChart.exists_flow_eq_axis (hc : IsLinearChart X p i e) (hF : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {r d : ℝ} (hd : d = 1 ∨ d = -1) (hr0 : 0 < r) (hr : coordBox r ⊆ e.target) {l₀ : Fin n}
    (hl : ∀ l, l ≠ l₀ → morseSign i l = d) (hx : x ≠ p)
    (hlim : Tendsto (fun t => φ (d * t) x) atTop (𝓝 p)) :
    ∃ t σ : ℝ, (σ = 1 ∨ σ = -1) ∧ φ t x = e.symm ((σ * r) • EuclideanSpace.single l₀ 1) := by
  obtain ⟨t, hs, hbox, hzero⟩ := (hc.tendsto_iff hF hX hd hr0 hr).1 hlim
  set u := e (φ t x) l₀
  have hy : e (φ t x) = u • EuclideanSpace.single l₀ 1 := by
    ext l
    by_cases h : l = l₀
    · subst h; simp [u]
    · simp [h, hzero l (hl l h)]
  have hu : u ≠ 0 := fun h0 => hx <| by
    rw [h0, zero_smul, ← hc.map_center] at hy
    have := congrArg (φ (-t)) (e.injOn hs hc.mem_source hy)
    rwa [hF.neg_apply, hc.flow_center hF hX] at this
  set τ := morseSign i l₀ * log (r / |u|)
  have hexp : exp (morseSign i l₀ * τ) = r / |u| := by
    rcases morseSign_eq_or i l₀ with h | h <;> simp [τ, h, exp_log (div_pos hr0 (abs_pos.2 hu))]
  have hlin : linFlow i τ (e (φ t x)) = (u / |u| * r) • EuclideanSpace.single l₀ 1 := by
    rw [hy]
    ext l
    by_cases h : l = l₀
    · subst h; simp [hexp]; ring
    · simp [h]
  refine ⟨τ + t, u / |u|, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hu with h | h
    · exact Or.inr (by rw [abs_of_neg h, div_neg, div_self hu])
    · exact Or.inl (by rw [abs_of_pos h, div_self hu])
  · rw [hF.map_add, hc.flow_eq hF hX hr hs hbox, hlin]
    intro l
    rw [hlin]
    by_cases h : l = l₀
    · subst h; simp [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hu), abs_of_pos hr0]
    · simp [h, hr0.le]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Two fields linear in one chart are linear there on the whole segment between them. -/
theorem IsLinearChart.segment {Y : M → EuclideanSpace ℝ (Fin n)} (hX : IsLinearChart X p i e)
    (hY : IsLinearChart Y p i e) (u : ℝ) :
    IsLinearChart (fun x => (1 - u) • X x + u • Y x) p i e :=
  ⟨hX.mem_atlas, hX.mem_source, hX.map_center, fun x hx l => by
    rw [map_add, map_smul, map_smul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hX.differential_apply x hx l,
      hY.differential_apply x hx l]
    ring⟩

end Axis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {f : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin 3)}
  {b : M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}

/-- Arbitrarily near a branch there is a point of the transverse plane met by none of the orbits
of finitely many points under the fields of a segment. -/
theorem exists_offset_avoiding (hcX : IsLinearChart X b 1 e) (hcY : IsLinearChart Y b 1 e)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M))
    {Φ : ℝ → ℝ → M → M} (hΦs : ∀ t x, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun u => Φ u t x)
    (hΦ : ∀ u ∈ Icc (0 : ℝ) 1, IsFlowOf (Φ u) fun x => (1 - u) • X x + u • Y x)
    {Q : Set M} (hQ : Q.Finite) {r x₂ η s : ℝ} (hr : coordBox r ⊆ e.target)
    (hs : s = 1 ∨ s = -1) (hx₂ : 0 < x₂) (hx₂r : 2 * x₂ ≤ r) (hη : 0 < η) :
    ∃ y ∈ coordBox r, s * y 0 = x₂ ∧ ‖perp y‖ < η ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Q, ∀ t, Φ u t q ≠ e.symm y := by
  have hss : s * s = 1 := by rcases hs with e | e <;> simp [e]
  have habs : |s| = 1 := by rcases hs with e | e <;> simp [e]
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun z =>
    (s * x₂) • EuclideanSpace.single 0 1 + z 0 • EuclideanSpace.single 1 1 +
      z 1 • EuclideanSpace.single 2 1
  let pr : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun y =>
    (s * y 0 / x₂) • WithLp.toLp 2 ![y 1, y 2]
  have := hQ.to_subtype
  let g : Q × ℚ → ℝ → EuclideanSpace ℝ (Fin 2) := fun j u => pr (e (Φ u j.2 j.1))
  let D : Q × ℚ → Set ℝ := fun j => {u | Φ u j.2 j.1 ∈ e.source}
  have hg : ∀ j, ∀ u ∈ D j, ContDiffAt ℝ 1 (g j) u := fun j u hu => by
    have h : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (fun u => e (Φ u j.2 j.1)) u :=
      (contMDiffAt_of_mem_maximalAtlas hcX.mem_atlas hu).comp u (hΦs _ _).contMDiffAt
    have hp : ContDiff ℝ 1 pr := by
      refine ((contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0)).div_const x₂).smul ?_
      refine (contDiff_piLp 2).2 fun l => ?_
      fin_cases l
      · exact contDiff_euclidean.1 contDiff_id 1
      · exact contDiff_euclidean.1 contDiff_id 2
    exact hp.contDiffAt.comp u (h.contDiffAt.of_le (by simp))
  have hd : Dense (⋃ j, g j '' D j)ᶜ := dense_compl_of_dimH_lt_finrank <| by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun j => dimH_image_le_of_contDiffAt (hg j)) ?_
    simp
  have hη' : 0 < min η x₂ / 3 := by positivity
  obtain ⟨z, hz, hzD⟩ := hd.inter_open_nonempty (ball 0 (min η x₂ / 3)) isOpen_ball
    ⟨0, mem_ball_self hη'⟩
  have hzl : ∀ l, |z l| < min η x₂ / 3 := fun l =>
    (PiLp.norm_apply_le z l).trans_lt (mem_ball_zero_iff.1 hz)
  have hmin := min_le_left η x₂
  have hmin' := min_le_right η x₂
  have hJ0 : s * J z 0 = x₂ := by simp [J, ← mul_assoc, hss]
  have hJb : ∀ l, |J z l| ≤ x₂ := fun l => by
    fin_cases l
    · simp [J, abs_mul, habs, abs_of_pos hx₂]
    · simp [J]; linarith [hzl 0]
    · simp [J]; linarith [hzl 1]
  have hperp : ‖perp (J z)‖ < η := by
    have e' : perp (J z) = z 0 • EuclideanSpace.single 1 1 + z 1 • EuclideanSpace.single 2 1 := by
      ext l; fin_cases l <;> simp [perp, J]
    rw [e']
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    linarith [hzl 0, hzl 1]
  refine ⟨J z, fun l => (hJb l).trans (by linarith), hJ0, hperp, fun u hu q hq t hqt => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_rat_btwn (show t - log 2 < t + log 2 by
    linarith [log_pos one_lt_two])
  have hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, (1 - u) • X x + u • Y x⟩ : TangentBundle (𝓡 3) M) :=
    hX.const_smul_section.add_section hY.const_smul_section
  have hc := hcX.segment hcY u
  have hmem : linFlow 1 ((k : ℝ) - t) (J z) ∈ coordBox r := fun l => by
    rw [linFlow_apply, abs_mul, abs_exp]
    have : exp (morseSign 1 l * ((k : ℝ) - t)) ≤ 2 := by
      rw [← exp_log two_pos]
      refine exp_le_exp.2 ?_
      rcases morseSign_eq_or 1 l with h | h <;> rw [h] <;> linarith
    nlinarith [hJb l, abs_nonneg (J z l)]
  have hk : Φ u k q = e.symm (linFlow 1 ((k : ℝ) - t) (J z)) := by
    rw [← hc.flow_symm (hΦ u hu) hZ hr (fun l => (hJb l).trans (by linarith)) hmem, ← hqt,
      ← (hΦ u hu).map_add, sub_add_cancel]
  refine hzD (mem_iUnion.2 ⟨(⟨q, hq⟩, k), u, ?_, ?_⟩)
  · show Φ u k q ∈ e.source
    rw [hk]
    exact e.map_target (hr hmem)
  · show pr (e (Φ u k q)) = z
    rw [hk, e.right_inv (hr hmem)]
    ext l
    fin_cases l <;> simp [pr, J, morseSign] <;> field_simp <;>
      rw [mul_assoc (s ^ 2), ← exp_add, sq, hss] <;> simp

omit [T2Space M] in
/-- A change supported on a set without critical points and smaller than the field keeps a
pseudo-gradient one. -/
theorem IsPseudoGradient.add (h : IsPseudoGradient f X) {P : M → EuclideanSpace ℝ (Fin 3)}
    (hP : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, P x⟩ : TangentBundle (𝓡 3) M))
    {K : Set M} (hK0 : ∀ x ∉ K, P x = 0) (hKc : ∀ x ∈ K, ¬IsCriticalPoint (𝓡 3) f x)
    (hlt : ∀ x ∈ K, |differential (𝓡 3) 𝓘(ℝ, ℝ) f x (P x)| <
      differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x)) :
    IsPseudoGradient f fun x => X x + P x where
  contMDiff_field := h.contMDiff_field.add_section hP
  eq_zero p hp := by rw [h.eq_zero p hp, hK0 p fun hp' => hKc p hp' hp, add_zero]
  pos x hx := by
    rw [map_add]
    by_cases hxK : x ∈ K
    · linarith [hlt x hxK, neg_abs_le (differential (𝓡 3) 𝓘(ℝ, ℝ) f x (P x))]
    · simpa [hK0 x hxK] using h.pos x hx

/-- A small push in the chart of a saddle of index one, above a given height, after which the
branches of all the fields of a segment pass, below this height, off the orbits of given points. -/
theorem exists_push_avoiding (hf : IsMorseFunction (𝓡 3) f) (hPX : IsPseudoGradient f X)
    (hPY : IsPseudoGradient f Y) (hcX : IsLinearChart X b 1 e) (hcY : IsLinearChart Y b 1 e)
    {Φ : ℝ → ℝ → M → M} (hΦs : ∀ t x, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun u => Φ u t x)
    (hΦ : ∀ u ∈ Icc (0 : ℝ) 1, IsFlowOf (Φ u) fun x => (1 - u) • X x + u • Y x)
    {Q : Set M} (hQ : Q.Finite) {r m : ℝ} (hr0 : 0 < r) (hrt : coordBox r ⊆ e.target)
    (hm1 : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      f (e.symm ((σ * (r / 2)) • EuclideanSpace.single 0 1)) < m) (hm2 : m < f b) :
    ∃ (P : M → EuclideanSpace ℝ (Fin 3)) (K : Set M),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, P x⟩ : TangentBundle (𝓡 3) M)) ∧
      IsCompact K ∧ K ⊆ e.source ∧ b ∉ K ∧ (∀ z ∈ K, m < f z) ∧ (∀ z ∉ K, P z = 0) ∧
      IsPseudoGradient f (fun x => X x + P x) ∧ IsPseudoGradient f (fun x => Y x + P x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ (W : M → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → M → M),
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) →
        IsFlowOf ψ W → (∀ z ∈ e.source, W z = ((1 - u) • X z + u • Y z) + P z) →
        ∀ x, x ≠ b → Tendsto (fun t => ψ t x) atTop (𝓝 b) →
          ∃ T, f (ψ T x) < m ∧ ∀ q ∈ Q, ∀ t, Φ u t q ≠ ψ T x := by
  have hz0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ e.target :=
    hcX.map_center ▸ e.map_source hcX.mem_source
  have hsymm0 : e.symm 0 = b := by rw [← hcX.map_center, e.left_inv hcX.mem_source]
  have hne : ∀ z ∈ e.source, z ≠ b → ¬IsCriticalPoint (𝓡 3) f z := fun z hz hzb hzc =>
    hzb ((hcX.eq_zero_iff hz).1 (hPX.eq_zero z hzc))
  set x₂ := r / 2 with hx₂
  have hx₂0 : 0 < x₂ := half_pos hr0
  set ax : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s u => (s * u) • EuclideanSpace.single 0 1
  obtain ⟨r₁, hr₁, hr₁m⟩ := exists_coordBox_subset
    (((hf.1.continuous.continuousAt).comp (e.continuousAt_symm hz0)).preimage_mem_nhds
      (Ioi_mem_nhds (show m < (f ∘ e.symm) 0 by simpa [hsymm0] using hm2)))
  set x₁ := min r₁ x₂
  set x₀ := x₁ / 2 with hx₀
  set δ := x₁ / 2 with hδ'
  have hx₁0 : 0 < x₁ := lt_min hr₁ hx₂0
  have hx₁2 : x₁ ≤ x₂ := min_le_right _ _
  have hx₁r : x₁ ≤ r := hx₁2.trans (by linarith)
  have hx₀0 : 0 < x₀ := half_pos hx₁0
  have hx01 : x₀ < x₁ := half_lt_self hx₁0
  have hδ : 0 < δ := half_pos hx₁0
  set B : Set (EuclideanSpace ℝ (Fin 3)) := box 1 x₀ x₁ δ ∪ box (-1) x₀ x₁ δ
  have hBbox : B ⊆ coordBox x₁ := fun y hy l => by
    have key : ∀ s, |s| = 1 → y ∈ box s x₀ x₁ δ → |y l| ≤ x₁ := by
      intro s hs hy
      by_cases hl : l = 0
      · rw [hl, ← one_mul |y 0|, ← hs, ← abs_mul, abs_le]
        exact ⟨by linarith [hy.1.1], hy.1.2⟩
      · have e' : y l = perp y l := by simp [perp, hl]
        rw [e']
        exact (PiLp.norm_apply_le _ l).trans (hy.2.trans (by linarith))
    rcases hy with hy | hy
    · exact key 1 abs_one hy
    · exact key (-1) (by simp) hy
  have hBr : B ⊆ coordBox r := fun y hy l => (hBbox hy l).trans hx₁r
  have hKt : B ⊆ e.target := hBr.trans hrt
  have hB0 : ∀ y ∈ B, y ≠ 0 := by
    rintro y hy rfl
    rcases hy with hy | hy <;> simp [box] at hy <;> linarith
  have hBm : ∀ y ∈ B, m < f (e.symm y) := fun y hy =>
    hr₁m fun l => (hBbox hy l).trans (min_le_left _ _)
  have hBc : IsCompact B := (isCompact_box abs_one).union (isCompact_box (by simp))
  have hBb : ∀ z ∈ e.symm '' B, z ≠ b := by
    rintro _ ⟨y, hy, rfl⟩ hh
    exact hB0 y hy (by rw [← e.right_inv (hKt hy), hh, hcX.map_center])
  have hBs : e.symm '' B ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hKt hy)
  have hcrit : ∀ z ∈ e.symm '' B, ¬IsCriticalPoint (𝓡 3) f z := fun z hz =>
    hne z (hBs hz) (hBb z hz)
  set g := f ∘ e.symm
  have hg : ContDiffOn ℝ ∞ g e.target :=
    (hf.1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hcX.mem_atlas)).contDiffOn
  have hdf : ∀ z ∈ e.source, ∀ v, differential (𝓡 3) 𝓘(ℝ, ℝ) f z v =
      fderiv ℝ g (e z) (differential (𝓡 3) (𝓡 3) e z v) := fun z hz =>
    differential_apply_of_eq_comp hcX.mem_atlas hz
      ((hg.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds (e.map_source hz)))
      fun y hy => congrArg f (e.left_inv hy).symm
  have hg' : ContinuousOn (fderiv ℝ g) B :=
    (hg.continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono fun y hy => hKt hy
  obtain ⟨c, hc0, hc'⟩ : ∃ c, 0 < c ∧ ∀ y ∈ B, c ≤ fderiv ℝ g y (saddleField y) := by
    refine hBc.exists_forall_le' (hg'.clm_apply (by unfold saddleField; fun_prop)) fun y hy => ?_
    have := hPX.pos _ (hcrit _ (mem_image_of_mem _ hy))
    rwa [hdf _ (e.map_target (hKt hy)),
      hcX.differential_eq_saddleField (e.map_target (hKt hy)), e.right_inv (hKt hy)] at this
  obtain ⟨L, hL⟩ := hBc.exists_bound_of_continuousOn hg'
  obtain ⟨C, hC⟩ := exists_norm_pushField_le hx01
  set A := max L 0 * max C 0
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η, 0 < η ∧ x₂ * η / x₀ ≤ min (δ / 2) r ∧
      A * (2 * (x₂ * η)) < c := by
    have hpos : 0 < min (δ / 2) r := lt_min (by linarith) hr0
    have hev₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ), x₂ * η / x₀ ≤ min (δ / 2) r :=
      (((continuous_const.mul continuous_id).div_const x₀).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds (eventually_le_nhds hpos)
    have hev₂ : ∀ᶠ η in 𝓝[>] (0 : ℝ), A * (2 * (x₂ * η)) < c :=
      ((continuous_const.mul (continuous_const.mul (continuous_const.mul continuous_id))).tendsto'
        0 0 (by simp)).mono_left nhdsWithin_le_nhds (eventually_lt_nhds hc0)
    exact (eventually_mem_nhdsWithin.and (hev₁.and hev₂)).exists
  have hpt : ∀ s, s = 1 ∨ s = -1 → ∃ y ∈ coordBox r, s * y 0 = x₂ ∧ ‖perp y‖ < η ∧
      f (e.symm y) < m ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Q, ∀ t, Φ u t q ≠ e.symm y := by
    intro s hs
    have hax : ax s x₂ ∈ e.target := hrt fun l => by
      rcases hs with rfl | rfl <;> fin_cases l <;>
        simp [ax, abs_of_pos hx₂0, hr0.le] <;> linarith
    obtain ⟨η', hη', hball⟩ := Metric.mem_nhds_iff.1
      (((hf.1.continuous.continuousAt).comp (e.continuousAt_symm hax)).preimage_mem_nhds
        (Iio_mem_nhds (hm1 s hs)))
    obtain ⟨y, hy, hy0, hyp, hav⟩ := exists_offset_avoiding hcX hcY hPX.contMDiff_field
      hPY.contMDiff_field hΦs hΦ hQ hrt hs hx₂0 (by linarith) (lt_min hη0 hη')
    refine ⟨y, hy, hy0, hyp.trans_le (min_le_left _ _), hball ?_, hav⟩
    have hss : s * s = 1 := by rcases hs with e | e <;> simp [e]
    rw [mem_ball, dist_eq_norm]
    have : y - ax s x₂ = perp y := by
      simp only [perp, ax, ← hy0, ← mul_assoc, hss, one_mul]
    rw [this]
    exact hyp.trans_le (min_le_right _ _)
  obtain ⟨y₁, hy₁⟩ := hpt 1 (Or.inl rfl)
  obtain ⟨y₂, hy₂⟩ := hpt (-1) (Or.inr rfl)
  set w := fun y => pushField 1 x₀ x₁ hδ (x₂ • perp y₁) y +
    pushField (-1) x₀ x₁ hδ (x₂ • perp y₂) y
  have hw0 : ∀ y ∉ B, w y = 0 := fun y hy => by
    simp only [w, pushField_eq_zero hx01 hδ fun h' => hy (Or.inl h'),
      pushField_eq_zero hx01 hδ fun h' => hy (Or.inr h'), add_zero]
  have hw : ContDiff ℝ ∞ w := (contDiff_pushField hδ).add (contDiff_pushField hδ)
  set P := chartPush e w with hP
  have hP0 : ∀ z ∉ e.symm '' B, P z = 0 := fun z hz => chartPush_eq_zero hw0 hz
  have hBM : IsCompact (e.symm '' B) := hBc.image_of_continuousOn (e.continuousOn_symm.mono hKt)
  have hwnorm : ∀ y, ‖w y‖ ≤ max C 0 * (2 * (x₂ * η)) := fun y => by
    have hb : ∀ s, ∀ z : EuclideanSpace ℝ (Fin 3), ‖perp z‖ < η →
        ‖pushField s x₀ x₁ hδ (x₂ • perp z) y‖ ≤ max C 0 * (x₂ * η) := fun s z hz => by
      refine (hC s hδ _ y).trans
        (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) (le_max_right _ _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx₂0]
      exact mul_le_mul_of_nonneg_left hz.le hx₂0.le
    calc ‖w y‖ ≤ max C 0 * (x₂ * η) + max C 0 * (x₂ * η) :=
          (norm_add_le _ _).trans (add_le_add (hb 1 y₁ hy₁.2.2.1) (hb (-1) y₂ hy₂.2.2.1))
      _ = _ := by ring
  have hPs := contMDiff_chartPush hcX.mem_atlas hw hKt hBc hw0
  have hadd : ∀ Z, IsPseudoGradient f Z → IsLinearChart Z b 1 e →
      IsPseudoGradient f fun x => Z x + P x := fun Z hZ hcZ => by
    refine hZ.add hPs hP0 hcrit ?_
    rintro _ ⟨y, hy, rfl⟩
    have hys := e.map_target (hKt hy)
    rw [hdf _ hys, hdf _ hys, differential_chartPush hcX.mem_atlas w hys,
      hcZ.differential_eq_saddleField hys, e.right_inv (hKt hy)]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hη2 (hc' y hy))
    rw [← Real.norm_eq_abs, mul_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((hL y hy).trans (le_max_left _ _))
      (hwnorm y) (norm_nonneg _) (le_max_right _ _))
  refine ⟨P, e.symm '' B, hPs, hBM, hBs, fun h => hBb b h rfl, ?_, hP0, hadd X hPX hcX,
    hadd Y hPY hcY, fun u hu W ψ hW hψ hWe x hxb hx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hBm y hy
  have hWw : ∀ z ∈ e.source, differential (𝓡 3) (𝓡 3) e z (W z) =
      saddleField (e z) + w (e z) := fun z hz => by
    rw [hWe z hz, map_add, map_add, map_smul, map_smul, hcX.differential_eq_saddleField hz,
      hcY.differential_eq_saddleField hz, differential_chartPush hcX.mem_atlas w hz, ← add_smul,
      sub_add_cancel, one_smul]
  -- near the saddle the field is linear and the orbit crosses one of two points of the axis
  set ρ := x₀ / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hx₀0
  have hρB : ∀ y ∈ coordBox ρ, y ∉ B := by
    intro y hy hyB
    rcases hyB with hyB | hyB <;> linarith [hyB.1.1, (abs_le.1 (hy 0)).1, (abs_le.1 (hy 0)).2]
  have hsrc := e.restr_source' (e.symm '' B)ᶜ hBM.isClosed.isOpen_compl
  have hc₂ : IsLinearChart W b 1 (e.restr (e.symm '' B)ᶜ) := by
    refine ⟨restr_mem_maximalAtlas _ hcX.mem_atlas hBM.isClosed.isOpen_compl, ?_, hcX.map_center,
      fun z hz l => ?_⟩
    · rw [hsrc]
      exact ⟨hcX.mem_source, fun h => hBb b h rfl⟩
    · rw [hsrc] at hz
      change differential (𝓡 3) (𝓡 3) e z (W z) l = morseSign 1 l * e z l
      rw [hWe z hz.1, hP0 z hz.2, add_zero, map_add, map_smul, map_smul]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcX.differential_apply z hz.1 l,
        hcY.differential_apply z hz.1 l]
      ring
  have hρr : (coordBox ρ : Set (EuclideanSpace ℝ (Fin 3))) ⊆ coordBox r :=
    fun y hy l => (hy l).trans (by linarith)
  have hρt : coordBox ρ ⊆ (e.restr (e.symm '' B)ᶜ).target := fun y hy => by
    refine ⟨hrt (hρr hy), ?_⟩
    change e.symm y ∈ interior (e.symm '' B)ᶜ
    rw [hBM.isClosed.isOpen_compl.interior_eq]
    rintro ⟨y', hy', e'⟩
    exact hρB y hy (e.symm.injOn (hKt hy') (hrt (hρr hy)) e' ▸ hy')
  obtain ⟨t₁, s, hs, ht₁⟩ := hc₂.exists_flow_eq_axis hψ hW (l₀ := 0) (Or.inl rfl) hρ0 hρt
    (fun l hl => by fin_cases l <;> simp [morseSign] at hl ⊢) hxb (by simpa using hx)
  -- the bent branch joins the point of the axis to the chosen one
  set T := log (x₂ / ρ)
  have hT0 : 0 ≤ T := log_nonneg (by rw [one_le_div hρ0]; linarith)
  have hT' : x₂ * exp (-T) = ρ := by
    rw [exp_neg, exp_log (div_pos hx₂0 hρ0), inv_div]
    field_simp
  have hfut : ∀ y, s * y 0 = x₂ → ‖perp y‖ < η →
      (∀ z, 0 < s * z 0 → w z = pushField s x₀ x₁ hδ (x₂ • perp y) z) →
      ψ T (e.symm y) = ψ t₁ x := by
    intro y hy0 hyη hw'
    have hss : s * s = 1 := by rcases hs with e | e <;> simp [e]
    have hb : ‖x₂ • perp y‖ / x₀ ≤ x₂ * η / x₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx₂0]
      gcongr
    rw [ht₁, OpenPartialHomeomorph.restr_symm_apply, ← hT']
    refine flow_eq_pushCurve hcX hW hψ hrt hs hx01 hx₀0 hx₁2 (by linarith) hδ
      (by simp [perp_apply_zero]) (hb.trans (hη1.trans (min_le_left _ _)))
      (hb.trans (hη1.trans (min_le_right _ _))) hWw hw' ?_ hT0 (by linarith)
    rw [smul_smul, inv_mul_cancel₀ hx₂0.ne', one_smul, ← hy0, ← mul_assoc, hss, one_mul,
      smul_single_add_perp]
  obtain ⟨y, hym, hav, hyT⟩ : ∃ y, f (e.symm y) < m ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Q, ∀ t, Φ u t q ≠ e.symm y) ∧ ψ T (e.symm y) = ψ t₁ x := by
    rcases hs with rfl | rfl
    · refine ⟨y₁, hy₁.2.2.2.1, hy₁.2.2.2.2, hfut y₁ hy₁.2.1 hy₁.2.2.1 fun z hz => ?_⟩
      simp only [w]
      rw [pushField_eq_zero (s := -1) hx01 hδ fun hb => by linarith [hb.1.1], add_zero]
    · refine ⟨y₂, hy₂.2.2.2.1, hy₂.2.2.2.2, hfut y₂ hy₂.2.1 hy₂.2.2.1 fun z hz => ?_⟩
      simp only [w]
      rw [pushField_eq_zero (s := 1) hx01 hδ fun hb => by linarith [hb.1.1], zero_add]
  have heq : ψ (-T + t₁) x = e.symm y := by rw [hψ.map_add, ← hyT, hψ.neg_apply]
  exact ⟨-T + t₁, heq ▸ hym, fun q hq t => heq ▸ hav u hu q hq t⟩

end Canon
