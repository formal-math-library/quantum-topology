/-
Zeros of sections at late times near a sheet that comes to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartBox
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentZeros

/-!
# Late zeros near a sheet that comes to rest

A section on the product of the line with a three-manifold comes to rest, and a sheet of its zeros
tends to an arc of transverse zeros of the limit. Then all late zeros near a point of the arc are
points of the sheet.

## Main results

* `SeibergWitten.VortexSurface.exists_nhds_forall_eq_of_apply_eq`: one function tells the zeros near
  a transverse zero apart, for all sections near the given one.
* `SeibergWitten.VortexSurface.HasEnd.eventually_exists_eq_sheet`: **late zeros are on the sheet.**
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Metric Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- **Zeros near a transverse zero** are told apart by one function, for all sections that are near
the given one, with their derivatives. -/
theorem exists_nhds_forall_eq_of_apply_eq
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {s : Y → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) {y₀ : Y} (h0 : ∃ h₀ : ℍ[ℝ], ∀ h : ℍ[ℝ], h.re = 0 →
      pathDeriv e (fun _ => s) 0 y₀ h = 0 → ∃ a : ℝ, h = a • h₀) :
    ∃ N ∈ 𝓝 y₀, ∃ f : Y → ℝ, ContinuousOn f N ∧ ∃ η > 0, ∀ w : Y → ℍ[ℝ],
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w →
      (∀ y k, ‖frameDeriv e k (fun z => w z - s z) y‖ ≤ η) →
        ∀ y ∈ N, ∀ y' ∈ N, w y = 0 → w y' = 0 → f y = f y' → y = y' := by
  obtain ⟨G, hGs, hGi, hG⟩ := exists_tangentVector_inChart he y₀
  set φ := extChartAt (𝓡 3) y₀ with hφ
  have hT : φ.target ∈ 𝓝 (φ y₀) := extChartAt_target_mem_nhds y₀
  have hy₀ : φ y₀ ∈ φ.target := mem_extChartAt_target y₀
  -- derivatives in the chart
  have hc {w : Y → ℍ[ℝ]} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w) {x : Space} (hx : x ∈ φ.target) :
      ContDiffAt ℝ ∞ (w ∘ φ.symm) x :=
    (hw.contMDiffAt.comp x ((contMDiffOn_extChartAt_symm y₀).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless y₀).mem_nhds hx))).contDiffAt
  have hD {w : Y → ℍ[ℝ]} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w) {x : Space} (hx : x ∈ φ.target)
      (v : Space) : fderiv ℝ (w ∘ φ.symm) x v =
        pathDeriv e (fun _ => w) 0 (φ.symm x) ((G x).inverse (0, v)) := by
    have h1 := fderiv_inChart hG (V := fun _ => w) (hw.comp contMDiff_snd) (q := (0, x)) hx
      ((G x).inverse (0, v))
    rw [(hGi x hx).self_apply_inverse] at h1
    rw [← h1]
    have h2 := HasFDerivAt.comp (f := fun q : ℝ × Space => q.2) (0, x)
      ((hc hw hx).differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
    exact (congrArg (fun A : ℝ × Space →L[ℝ] ℍ[ℝ] => A (0, v)) h2.fderiv).symm
  -- the derivative of `s` and a function on its kernel
  have hg := (hc hs hy₀).hasStrictFDerivAt (by simp)
  set g := s ∘ φ.symm
  set A := fderiv ℝ g (φ y₀)
  obtain ⟨h₀, h0⟩ := h0
  let v₀ : Space := (G (φ y₀) h₀).2
  have hA (v : Space) (hv : A v = 0) : ∃ a : ℝ, v = a • v₀ := by
    have h1 : G (φ y₀) ((G (φ y₀)).inverse (0, v)) = (0, v) := (hGi _ hy₀).self_apply_inverse _
    have h2 (h : ℍ[ℝ]) : (G (φ y₀) h).1 = h.re := by
      rw [← hG (0, y₀) (mem_extChartAt_source y₀)]
      rfl
    obtain ⟨a, ha⟩ := h0 ((G (φ y₀)).inverse (0, v)) (by rw [← h2, h1]) (by
      rw [← hv, hD hs hy₀, extChartAt_to_inv])
    refine ⟨a, ?_⟩
    have h3 := congrArg Prod.snd h1
    rwa [ha, map_smul, Prod.smul_snd, eq_comm] at h3
  let B : Space →L[ℝ] ℍ[ℝ] × ℝ := A.prod (innerSL ℝ v₀)
  have hB : Function.Injective B := (injective_iff_map_eq_zero B).2 fun v hv => by
    obtain ⟨a, rfl⟩ := hA v (congrArg Prod.fst hv)
    have h1 : ⟪v₀, a • v₀⟫ = 0 := congrArg Prod.snd hv
    rw [inner_smul_right, mul_eq_zero, inner_self_eq_zero] at h1
    exact smul_eq_zero.2 h1
  obtain ⟨K, hK0, hK⟩ := (B : Space →ₗ[ℝ] ℍ[ℝ] × ℝ).injective_iff_antilipschitz.1 hB
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  -- a ball in the chart
  have hI : ContinuousAt (fun x => ‖(G x).inverse‖) (φ y₀) :=
    ContinuousAt.norm (E := ℝ × Space →L[ℝ] ℍ[ℝ])
      (((hGi _ hy₀).contDiffAt_map_inverse (n := 0)).continuousAt.comp
        (hGs.continuousOn.continuousAt hT))
  set M := ‖(G (φ y₀)).inverse‖ + 1
  have hM : 0 < M := by positivity
  have h1 := hg.isLittleO.def (c := (K : ℝ)⁻¹ / 4) (by positivity)
  rw [nhds_prod_eq] at h1
  obtain ⟨U, hU, hUg⟩ := (eventually_prod_self_iff (r := fun x y =>
    ‖g x - g y - A (x - y)‖ ≤ (K : ℝ)⁻¹ / 4 * ‖x - y‖)).1 h1
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (inter_mem hT
    (hI.eventually_lt_const (lt_add_one ‖(G (φ y₀)).inverse‖))))
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ y₀) r, inter_mem (extChartAt_source_mem_nhds y₀)
    ((continuousAt_extChartAt y₀).preimage_mem_nhds (ball_mem_nhds _ hr)), fun y => ⟪v₀, φ y⟫,
    (innerSL ℝ v₀).continuous.comp_continuousOn ((continuousOn_extChartAt y₀).mono
      inter_subset_left), (K : ℝ)⁻¹ / (16 * M), by positivity, fun w hw hws y hy y' hy' h0 h0' hf =>
        φ.injOn hy.1 hy'.1 ?_⟩
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => w z - s z := hw.sub hs
  have h2 := (convex_ball (φ y₀) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := (fun z => w z - s z) ∘ φ.symm) (C := (K : ℝ)⁻¹ / 4)
    (fun x hx => (hc hd (hrU hx).2.1).differentiableAt (by simp)) (fun x hx => ?_) hy'.2 hy.2
  · have h3 {y : Y} (hy : y ∈ φ.source) (h0 : w y = 0) :
        ((fun z => w z - s z) ∘ φ.symm) (φ y) = -g (φ y) := by
      simp only [g, Function.comp_apply, φ.left_inv hy, h0, zero_sub]
    rw [h3 hy.1 h0, h3 hy'.1 h0', neg_sub_neg, norm_sub_rev] at h2
    have h4 := hUg _ (hrU hy.2).1 _ (hrU hy'.2).1
    have h5 := hK.le_mul_dist (φ y) (φ y')
    have h6 : dist (B (φ y)) (B (φ y')) = ‖A (φ y - φ y')‖ := by
      rw [dist_eq_norm, ← map_sub]
      change max ‖A (φ y - φ y')‖ ‖⟪v₀, φ y - φ y'⟫‖ = _
      rw [inner_sub_right, sub_eq_zero.2 hf, norm_zero, max_eq_left (norm_nonneg _)]
    have h7 : ‖A (φ y - φ y')‖ ≤ (K : ℝ)⁻¹ / 2 * ‖φ y - φ y'‖ := by
      have h8 := norm_sub_norm_le (A (φ y - φ y')) (g (φ y) - g (φ y'))
      rw [norm_sub_rev (A _)] at h8
      linarith
    have h8 : K * dist (B (φ y)) (B (φ y')) ≤ ‖φ y - φ y'‖ / 2 := by
      rw [h6]
      refine (mul_le_mul_of_nonneg_left h7 hK0'.le).trans_eq ?_
      field_simp
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    have h9 : dist (φ y) (φ y') ≤ ‖φ y - φ y'‖ / 2 := h5.trans h8
    rw [dist_eq_norm] at h9
    linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hD hd (hrU hx).2.1]
    have h3 := norm_pathDeriv_le (e := e) (f := fun _ z => w z - s z) (t := 0) (y := φ.symm x)
      (C := (K : ℝ)⁻¹ / (16 * M)) (fun k => by
        refine Fin.cases ?_ (fun k => ?_) k
        · rw [pathDeriv_unit_zero, deriv_const, norm_zero]
          positivity
        · rw [pathDeriv_unit_succ]
          exact hws _ k) ((G x).inverse (0, v))
    have h4 : ‖(G x).inverse (0, v)‖ ≤ M * ‖v‖ :=
      ((G x).inverse.le_opNorm _).trans (mul_le_mul (hrU hx).2.2.le (by simp [Prod.norm_def])
        (norm_nonneg _) hM.le)
    refine h3.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_)
    field_simp
    ring

/-- **Late zeros of a section near a sheet that comes to rest are on the sheet.** The section `σ`
tends to `s` at the end `ς` of the time. The zeros of `s` are transverse at the point `P x₀`, and
the sheet `F` of zeros of `σ` tends to the arc `P`. -/
theorem HasEnd.eventually_exists_eq_sheet [T2Space Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {σ : ℝ → Y → ℍ[ℝ]}
    {s : Y → ℍ[ℝ]} {ς c T x₀ : ℝ} (hς : |ς| = 1) (hc : 0 < c)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (h : HasEnd e s fun t => σ (ς * t)) {F : ℂ → ℝ × Y}
    {P : ℝ → Y} {I : Set ℝ} (hI : IsOpen I) (hx₀ : x₀ ∈ I) (hP : InjOn P I)
    (h0 : ∃ h₀ : ℍ[ℝ], ∀ h : ℍ[ℝ], h.re = 0 → pathDeriv e (fun _ => s) 0 (P x₀) h = 0 →
      ∃ a : ℝ, h = a • h₀)
    (hF : ContinuousOn F {z | z.re ∈ I ∧ T ≤ ς * z.im})
    (hF0 : ∀ z, z.re ∈ I → T ≤ ς * z.im → (F z).1 = c * z.im ∧ σ (F z).1 (F z).2 = 0)
    (hFP : ∀ x ∈ I, Tendsto (fun z => (F z).2)
      (comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop) (𝓝 (P x))) {U : Set ℝ} (hU : U ∈ 𝓝 x₀) :
    ∀ᶠ p : ℝ × Y in comap (fun p => ς * p.1) atTop ⊓ comap Prod.snd (𝓝 (P x₀)),
      σ p.1 p.2 = 0 → ∃ z : ℂ, z.re ∈ U ∧ T ≤ ς * z.im ∧ F z = p := by
  have hςς (t : ℝ) : ς * (ς * t) = t := by
    rw [← mul_assoc, ← abs_mul_abs_self, hς, one_mul, one_mul]
  obtain ⟨N, hN, f, hf, η, hη, H⟩ := exists_nhds_forall_eq_of_apply_eq he hs h0
  obtain ⟨N₁, ⟨hN₁, hN₁c⟩, hN₁N⟩ := (closed_nhds_basis (P x₀)).mem_iff.1 hN
  -- late points of the plane
  let L (x : ℝ) : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
  have hL (x : ℝ) : (L x).HasBasis (fun p : ℝ × ℝ => 0 < p.1 ∧ True)
      fun p => re ⁻¹' {y | |y - x| < p.1} ∩ (fun z : ℂ => ς * z.im) ⁻¹' Ici p.2 :=
    ((nhds_basis_abs_sub_lt x).comap re).inf (atTop_basis.comap fun z : ℂ => ς * z.im)
  have hLne (x : ℝ) : (L x).NeBot := (hL x).neBot_iff.2 fun {p} hp =>
    ⟨⟨x, ς * p.2⟩, by simpa using hp.1, (hςς p.2).ge⟩
  have hre (x : ℝ) : Tendsto re (L x) (𝓝 x) := tendsto_comap.mono_left inf_le_left
  have him (x : ℝ) : Tendsto (fun z : ℂ => ς * z.im) (L x) atTop :=
    tendsto_comap.mono_left inf_le_right
  obtain ⟨⟨δ, T₂⟩, ⟨hδ, -⟩, hδN⟩ := (hL x₀).mem_iff.1 (hFP x₀ hx₀ hN₁)
  obtain ⟨δ', hδ', hUI⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (hI.mem_nhds hx₀))
  obtain ⟨m, hm, hmδ⟩ : ∃ m > 0, m < min δ δ' := exists_between (lt_min hδ hδ')
  let J : Set ℝ := Icc (x₀ - m) (x₀ + m)
  have hJ {x : ℝ} (hx : x ∈ J) : |x - x₀| < δ ∧ x ∈ U ∧ x ∈ I := by
    have h1 : |x - x₀| < min δ δ' :=
      (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩ : |x - x₀| ≤ m).trans_lt hmδ
    exact ⟨h1.trans_le (min_le_left _ _),
      hUI (mem_ball_iff_norm.2 (h1.trans_le (min_le_right _ _)))⟩
  have hlate {x : ℝ} (hx : x ∈ J) : ∀ᶠ z in L x, (F z).2 ∈ N₁ := by
    filter_upwards [((hre x).sub_const x₀).abs.eventually_lt_const (hJ hx).1,
      (him x).eventually_ge_atTop T₂] with z h1 h2 using hδN ⟨h1, h2⟩
  have hdom {x : ℝ} (hx : x ∈ J) : ∀ᶠ z in L x, z.re ∈ I ∧ T ≤ ς * z.im :=
    ((hre x).eventually (hI.mem_nhds (hJ hx).2.2)).and ((him x).eventually_ge_atTop T)
  -- the arc
  have hPN {x : ℝ} (hx : x ∈ J) : P x ∈ N :=
    hN₁N (hN₁c.mem_of_tendsto (hFP x (hJ hx).2.2) (hlate hx))
  have hq {x : ℝ} (hx : x ∈ J) : Tendsto (fun z => f (F z).2) (L x) (𝓝 (f (P x))) :=
    (hf _ (hPN hx)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hFP x (hJ hx).2.2, (hlate hx).mono fun z hz => hN₁N hz⟩)
  have hsP {x : ℝ} (hx : x ∈ J) : s (P x) = 0 := by
    have h1 : Tendsto (fun z => ς * (F z).1) (L x) atTop :=
      ((him x).const_mul_atTop hc).congr' ((hdom hx).mono fun z hz => by
        change c * (ς * z.im) = ς * (F z).1
        rw [(hF0 z hz.1 hz.2).1, mul_left_comm])
    have h2 : TendstoUniformly (fun z => σ (ς * (ς * (F z).1))) s (L x) := fun u hu =>
      h1.eventually (h.tendstoUniformly u hu)
    refine tendsto_nhds_unique (h2.tendsto_comp hs.continuous.continuousAt (hFP x (hJ hx).2.2))
      (tendsto_const_nhds.congr' ((hdom hx).mono fun z hz => ?_))
    change 0 = σ (ς * (ς * (F z).1)) (F z).2
    rw [hςς, (hF0 z hz.1 hz.2).2]
  have hinj : InjOn (fun x => f (P x)) J := fun x hx x' hx' hxx => hP (hJ hx).2.2 (hJ hx').2.2
    (H s hs (fun y k => by simp [FrameHodge.frameDeriv_constant, hη.le]) _ (hPN hx) _ (hPN hx')
      (hsP hx) (hsP hx') hxx)
  have hcont : ContinuousOn (fun x => f (P x)) J := fun x hx => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨⟨δ₁, T₃⟩, ⟨hδ₁, -⟩, h1⟩ := (hL x).mem_iff.1
      (Metric.tendsto_nhds.1 (hq hx) _ (half_pos hε))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ₁)]
      with x' hx' h2
    refine (le_of_tendsto ((hq hx').dist tendsto_const_nhds) ?_).trans_lt (half_lt_self hε)
    filter_upwards [(hre x').eventually (isOpen_ball.mem_nhds h2),
      (him x').eventually_ge_atTop T₃] with z h3 h4 using (h1 ⟨h3, h4⟩).le
  have hx₀J : x₀ ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ J, ∃ b ∈ J, f (P a) < f (P x₀) ∧ f (P x₀) < f (P b) := by
    have h1 : x₀ - m ∈ J := ⟨le_rfl, by linarith⟩
    have h2 : x₀ + m ∈ J := ⟨by linarith, le_rfl⟩
    have h3 : x₀ - m < x₀ := by linarith
    have h4 : x₀ < x₀ + m := by linarith
    exact (hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinj).elim
      (fun h => ⟨_, h1, _, h2, h h1 hx₀J h3, h hx₀J h2 h4⟩)
      fun h => ⟨_, h2, _, h1, h hx₀J h2 h4, h h1 hx₀J h3⟩
  -- late zeros
  let Q : Filter (ℝ × Y) := comap (fun p => ς * p.1) atTop ⊓ comap Prod.snd (𝓝 (P x₀))
  have hQ : Tendsto (fun p : ℝ × Y => ς * p.1) Q atTop := tendsto_comap.mono_left inf_le_left
  have hQ' : Tendsto Prod.snd Q (𝓝 (P x₀)) := tendsto_comap.mono_left inf_le_right
  have hpt (x : ℝ) : Tendsto (fun p : ℝ × Y => (⟨x, p.1 / c⟩ : ℂ)) Q (L x) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_const_nhds, tendsto_comap_iff.2
      ((hQ.atTop_div_const hc).congr fun p => mul_div_assoc _ _ _)⟩
  have hf₀ : Tendsto (fun p : ℝ × Y => f p.2) Q (𝓝 (f (P x₀))) :=
    (hf.continuousAt hN).tendsto.comp hQ'
  have hsmall : ∀ᶠ p : ℝ × Y in Q, ∀ y k, ‖frameDeriv e k (fun z => σ p.1 z - s z) y‖ ≤ η := by
    obtain ⟨ε, hε, h⟩ := h
    choose C hC using fun k : Fin 3 => h [k.succ]
    have h1 (k : Fin 3) : Tendsto (fun p : ℝ × Y => C k * Real.exp (-(ε * (ς * p.1)))) Q (𝓝 0) := by
      simpa [Function.comp_def] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hε)).const_mul (C k)).comp hQ
    filter_upwards [hQ.eventually_ge_atTop 0, eventually_all.2 fun k =>
      (h1 k).eventually_lt_const hη] with p h2 h3 y k
    have h4 := hC k _ h2 y
    simp only [pathDerivs, pathDeriv_unit_succ, hςς] at h4
    exact h4.trans (h3 k).le
  filter_upwards [((hq ha).comp (hpt a)).eventually_lt hf₀ hab.1,
    hf₀.eventually_lt ((hq hb).comp (hpt b)) hab.2, hQ' hN, hsmall,
    ((him x₀).comp (hpt x₀)).eventually_ge_atTop (max T T₂)] with p h1 h2 h3 h4 h5 hp
  obtain ⟨hT, hT₂⟩ := max_le_iff.1 h5
  have hFN {x : ℝ} (hx : x ∈ J) : (F ⟨x, p.1 / c⟩).2 ∈ N := hN₁N (hδN ⟨(hJ hx).1, hT₂⟩)
  obtain ⟨x, hx, hxp⟩ := isPreconnected_Icc.intermediate_value ha hb
    (f := fun x => f (F ⟨x, p.1 / c⟩).2) (hf.comp (continuous_snd.comp_continuousOn
      (hF.comp (equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn fun x hx => ⟨(hJ hx).2.2, hT⟩))
          fun x hx => hFN hx) ⟨h1.le, h2.le⟩
  have h6 := hF0 ⟨x, p.1 / c⟩ (hJ hx).2.2 hT
  have h7 : (F ⟨x, p.1 / c⟩).1 = p.1 := h6.1.trans (mul_div_cancel₀ _ hc.ne')
  exact ⟨⟨x, p.1 / c⟩, (hJ hx).2.1, hT, Prod.ext h7 (H (σ p.1)
    (hσ.comp (contMDiff_const.prodMk contMDiff_id)) h4 _ (hFN hx) _ h3
      ((congrArg (σ · (F ⟨x, p.1 / c⟩).2) h7.symm).trans h6.2) hp hxp)⟩

end SeibergWitten.VortexSurface
