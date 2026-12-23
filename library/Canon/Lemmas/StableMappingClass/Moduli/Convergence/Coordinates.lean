/-
Coordinates on curves nearly within nodal data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Beltrami.Chart
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Coordinates on curves nearly within nodal data

Let stable curves `D a` be nearly within fixed data by maps `h a`, up to bounds tending to zero,
outside discs shrinking to the special points.  Round a point `x` off the special points a
coordinate of `X` on a small disc is then the limit of coordinates of the curves `D a` on the
images of that disc.

## Main results

* `StableMappingClass.Moduli.IsCoordinateSystem.exists_nhds_subset_core`
* `StableMappingClass.Moduli.exists_coordinates`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

section Affine

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The homeomorphism `u ↦ c + R u` of the plane. -/
def affineHomeomorph (c : ℂ) {R : ℂ} (hR : R ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ R hR).trans (Homeomorph.addLeft c)

/-- An affine change of a coordinate is a coordinate. -/
theorem transHomeomorph_affine_mem_maximalAtlas [IsManifold 𝓘(ℂ) ω M]
    {e : OpenPartialHomeomorph M ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M) (c : ℂ) {R : ℂ}
    (hR : R ≠ 0) :
    e.transHomeomorph (affineHomeomorph c hR) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_const.mul contDiff_id))
      : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun u => c + R * u).comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas he)
  · refine (contMDiffOn_symm_of_mem_maximalAtlas he).comp ?_ fun u hu => hu
    exact (contMDiff_iff_contDiff.2 (contDiff_const.mul (contDiff_const.add contDiff_id)) :
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun u => R⁻¹ * (-c + u)).contMDiffOn

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]

/-- A map with a bijective complex derivative has dilatation zero. -/
theorem hasDilatationLE_zero_of_bijective {f : M → N} {K : Set M}
    (hf : ∀ x ∈ K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hb : ∀ x ∈ K, Bijective (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x)) : HasDilatationLE f K 0 := by
  intro x hx L hL
  obtain ⟨P, hP⟩ : ∃ P : ℂ →L[ℂ] ℂ, P = mfderiv 𝓘(ℂ) 𝓘(ℂ) f x := ⟨_, rfl⟩
  have hd : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f x P := hP ▸ (hf x hx).hasMFDerivAt
  have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (P.restrictScalars ℝ) :=
    ⟨hd.1, hd.2.restrictScalars ℝ⟩
  obtain rfl : L = P.restrictScalars ℝ := hL.trans hR.mfderiv
  have hPb : Bijective P := hP ▸ hb x hx
  refine ⟨hPb, ?_⟩
  have h1 : P Complex.I = Complex.I * P 1 := by simpa using P.map_smul Complex.I (1 : ℂ)
  simp only [ContinuousLinearMap.coe_restrictScalars', h1, zero_mul]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, norm_zero]

end Affine

variable {X σ ι α : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A point off the special points has a neighbourhood in all cores of small radius. -/
theorem IsCoordinateSystem.exists_nhds_subset_core [T2Space X] [Finite σ] {p : σ → X}
    {z : σ → OpenPartialHomeomorph X ℂ} (hz : IsCoordinateSystem p z) {x : X}
    (hx : ∀ s, p s ≠ x) : ∃ N ∈ 𝓝 x, ∀ᶠ r in 𝓝 (0 : ℝ), N ⊆ core z r := by
  have key : ∀ s, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ x ∉ (z s).symm '' closedBall 0 ρ := fun s => by
    by_cases hxs : x ∈ (z s).symm '' closedBall 0 1
    · obtain ⟨v, hv, rfl⟩ := hxs
      have hT := (hz.1 s).2.2.2
      have hv0 : v ≠ 0 := fun h => hx s (by
        rw [h, ← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1])
      have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hle : ‖v‖ / 2 ≤ 1 := by linarith [mem_closedBall_zero_iff.1 hv]
      refine ⟨‖v‖ / 2, half_pos hpos, hle, ?_⟩
      rintro ⟨w, hw, he⟩
      rw [(z s).symm.injOn (hT (closedBall_subset_closedBall hle hw)) (hT hv) he,
        mem_closedBall_zero_iff] at hw
      linarith
    · exact ⟨1, one_pos, le_rfl, hxs⟩
  choose ρ hρ hρ1 hxρ using key
  have hcl : ∀ s, IsClosed ((z s).symm '' closedBall 0 (ρ s)) := fun s =>
    ((isCompact_closedBall _ _).image_of_continuousOn ((z s).continuousOn_symm.mono
      ((closedBall_subset_closedBall (hρ1 s)).trans (hz.1 s).2.2.2))).isClosed
  refine ⟨⋂ s, ((z s).symm '' closedBall 0 (ρ s))ᶜ,
    (isOpen_iInter_of_finite fun s => (hcl s).isOpen_compl).mem_nhds (mem_iInter.2 hxρ), ?_⟩
  filter_upwards [eventually_all.2 fun s => gt_mem_nhds (hρ s)] with r hr y hy s hys
  exact mem_iInter.1 hy s (image_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (hr s).le)) hys)

/-- A family for which every error is eventually attained has a choice with errors tending to
zero. -/
theorem exists_choice_tendsto {β : α → Type*} [∀ a, Nonempty (β a)] {l : Filter α} {η : α → ℝ}
    (hη : ∀ᶠ a in l, 0 < η a) (hη0 : Tendsto η l (𝓝 0)) {P : ∀ a, β a → ℝ → Prop}
    (hP : ∀ δ > 0, ∀ᶠ a in l, ∃ b, P a b δ)
    (hmono : ∀ a b δ δ', P a b δ → δ ≤ δ' → P a b δ') :
    ∃ b : ∀ a, β a, ∀ δ > 0, ∀ᶠ a in l, P a (b a) δ := by
  classical
  let S : α → Set ℝ := fun a => {δ | 0 < δ ∧ ∃ b, P a b δ}
  let b : ∀ a, β a := fun a =>
    if h : ∃ b, P a b (sInf (S a) + η a) then h.choose else Classical.arbitrary _
  refine ⟨b, fun δ hδ => ?_⟩
  filter_upwards [hP (δ / 2) (half_pos hδ), hη, hη0.eventually (gt_mem_nhds (half_pos hδ))]
    with a ⟨b', hb'⟩ ha ha'
  have hne : (S a).Nonempty := ⟨δ / 2, half_pos hδ, b', hb'⟩
  have hle : sInf (S a) ≤ δ / 2 := csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨half_pos hδ, b', hb'⟩
  obtain ⟨t, ⟨-, b'', hb''⟩, ht⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (S a)) ha)
  have h : ∃ b, P a b (sInf (S a) + η a) := ⟨b'', hmono _ _ _ _ hb'' ht.le⟩
  refine hmono _ _ _ _ ?_ (by linarith : sInf (S a) + η a ≤ δ)
  simp only [b, dif_pos h]
  exact h.choose_spec

variable {g n : ℕ}

/-- **Coordinates**: round a point off the special points a coordinate `e` of `X` is, on small
discs, the limit of coordinates of curves nearly within the data by `h a`, up to bounds tending
to zero outside discs shrinking to the special points. -/
theorem exists_coordinates [RiemannSurface X] [Finite ι]
    {p : (ι × Bool) ⊕ Fin n → X} {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}
    (hz : IsCoordinateSystem p z) {l : Filter α} {r ε : α → ℝ} (hr : Tendsto r l (𝓝[>] 0))
    (hε : Tendsto ε l (𝓝 0)) {D : α → StableNodalCurve g n} {h : ∀ a, X → (D a).carrier}
    (hD : ∀ᶠ a in l, IsNearlyWithinBy z (r a) (ε a) (D a) (h a)) {x : X} (hx : ∀ s, p s ≠ x)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hxe : x ∈ e.source) :
    ∃ R > 0, closedBall (e x) (2 * R) ⊆ e.target ∧
      (∀ᶠ a in l, e.symm '' closedBall (e x) (2 * R) ⊆ core z (r a)) ∧
      ∀ rad ∈ Ioc 0 R, ∃ φ : ∀ a, OpenPartialHomeomorph (D a).carrier ℂ,
        (∀ᶠ a in l, φ a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D a).carrier ∧
          (φ a).source = h a '' (e.symm '' ball (e x) rad) ∧
          ball (e x) (rad / 2) ⊆ (φ a).target) ∧
        TendstoUniformlyOn (fun a w => φ a (h a (e.symm w))) id l (ball (e x) rad) := by
  obtain ⟨N, hN, hcore⟩ := hz.exists_nhds_subset_core hx
  have hN' : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hxe))
      ((e.tendsto_symm hxe).eventually hN)
  obtain ⟨R, hR, hRN⟩ := nhds_basis_closedBall.mem_iff.1 hN'
  have hcore' := (tendsto_nhds_of_tendsto_nhdsWithin hr).eventually hcore
  refine ⟨R / 2, half_pos hR, ?_, ?_, fun rad hrad => ?_⟩
  · exact (closedBall_subset_closedBall (by linarith)).trans fun w hw => (hRN hw).1
  · filter_upwards [hcore'] with a ha
    rintro _ ⟨w, hw, rfl⟩
    exact ha (hRN (closedBall_subset_closedBall (by linarith) hw)).2
  obtain ⟨hrad0, hrad⟩ := hrad
  have hRad : ((2 * rad : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  -- the unit disc as the disc of radius `2 * rad`
  let q : ℂ → X := fun u => e.symm (e x + (2 * rad : ℝ) * u)
  have hq : ∀ u ∈ ball (0 : ℂ) 1, e x + (2 * rad : ℝ) * u ∈ closedBall (e x) R := fun u hu => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    rw [mem_ball_zero_iff] at hu
    nlinarith [norm_nonneg u]
  let e₁ := e.transHomeomorph (affineHomeomorph (e x) hRad).symm
  have he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := by
    have := transHomeomorph_affine_mem_maximalAtlas he (-(e x) / (2 * rad : ℝ)) (inv_ne_zero hRad)
    convert this using 2
    ext u
    show ((2 * rad : ℝ) : ℂ)⁻¹ * (-(e x) + u) = _
    simp [affineHomeomorph]
    ring
  have hqT : ∀ u ∈ ball (0 : ℂ) 1, u ∈ e₁.symm.source := fun u hu => (hRN (hq u hu)).1
  have hqd : e₁.symm.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_symm_of_mem_maximalAtlas he₁).mdifferentiableOn (by simp),
      (contMDiffOn_of_mem_maximalAtlas he₁).mdifferentiableOn (by simp)⟩
  have hqc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω q (ball 0 1) :=
    (contMDiffOn_symm_of_mem_maximalAtlas he₁).mono hqT
  have hqdil : HasDilatationLE q (ball 0 1) 0 :=
    hasDilatationLE_zero_of_bijective (f := e₁.symm)
      (fun u hu => hqd.mdifferentiableAt (hqT u hu)) (fun u hu => hqd.mfderiv_bijective (hqT u hu))
  have hqinj : InjOn q (ball 0 1) := e₁.symm.injOn.mono hqT
  have hball : (fun u => e x + (2 * rad : ℝ) * u) '' ball (0 : ℂ) (1 / 2) = ball (e x) rad := by
    ext w
    refine ⟨?_, fun hw => ⟨(w - e x) / (2 * rad : ℝ), ?_, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      rw [mem_ball_zero_iff] at hu
      nlinarith
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_lt_iff₀ (by positivity)]
      rw [mem_ball_iff_norm] at hw
      linarith
    · show e x + _ * _ = w
      rw [mul_div_cancel₀ _ hRad]
      abel
  -- a coordinate with a given error
  let P : ∀ a, OpenPartialHomeomorph (D a).carrier ℂ → ℝ → Prop := fun a φ δ =>
    φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D a).carrier ∧
      φ.source = h a '' (e.symm '' ball (e x) rad) ∧ ball (e x) (rad / 2) ⊆ φ.target ∧
      ∀ w ∈ ball (e x) rad, ‖φ (h a (e.symm w)) - w‖ ≤ δ
  have : ∀ a, Nonempty (OpenPartialHomeomorph (D a).carrier ℂ) := fun a => ⟨chartAt ℂ (h a x)⟩
  suffices hP : ∀ δ > 0, ∀ᶠ a in l, ∃ φ, P a φ δ by
    obtain ⟨φ, hφ⟩ := exists_choice_tendsto (P := P) (η := fun a => max (r a) (ε a))
      ((hr.eventually self_mem_nhdsWithin).mono fun a ha => lt_max_of_lt_left ha)
      (by simpa using (tendsto_nhds_of_tendsto_nhdsWithin hr).max hε) hP
      (fun a b δ δ' hb hle => ⟨hb.1, hb.2.1, hb.2.2.1, fun w hw => (hb.2.2.2 w hw).trans hle⟩)
    refine ⟨φ, (hφ 1 one_pos).mono fun a ha => ⟨ha.1, ha.2.1, ha.2.2.1⟩,
      Metric.tendstoUniformlyOn_iff.2 fun δ hδ => ?_⟩
    filter_upwards [hφ (δ / 2) (half_pos hδ)] with a ha w hw
    rw [id, dist_comm, dist_eq_norm]
    exact (ha.2.2.2 w hw).trans_lt (half_lt_self hδ)
  intro δ hδ
  obtain ⟨ε₀, hε₀, hA⟩ := exists_chart_near_inverse
    (show 0 < min (1 / 4) (δ / (2 * rad)) from lt_min (by norm_num) (by positivity))
  filter_upwards [hD, hcore', hε.eventually (gt_mem_nhds hε₀)] with a ha hca hεa
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, -⟩ := ha
  have hmaps : MapsTo q (ball 0 1) (core z (r a)) := fun u hu => hca (hRN (hq u hu)).2
  have hqR : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 q (ball 0 1) :=
    (contMDiffOn_real_of_mdifferentiableOn isOpen_ball
      (hqc.mdifferentiableOn (by simp))).of_le (by exact_mod_cast le_top)
  have hfdil : HasDilatationLE (h a ∘ q) (ball 0 1) ((0 + ε a) / (1 - 0 * ε a)) :=
    HasDilatationLE.comp (hdil.mono hmaps.image_subset le_rfl) hqdil
      (fun u hu => (hqR.mdifferentiableOn (by simp)).mdifferentiableAt
        (isOpen_ball.mem_nhds hu))
      (fun u hu => (hh.mdifferentiableOn (by simp)).mdifferentiableAt
        (hU.mem_nhds (hKU (hmaps hu)))) (by simp)
  obtain ⟨ψ, hψ, hψs, hψe, hψt⟩ := hA (D a).carrier (h a ∘ q)
    (hh.comp hqR fun u hu => hKU (hmaps hu)) (hinj.comp hqinj fun u hu => hKU (hmaps hu))
    (hfdil.mono Subset.rfl (by simpa using hεa.le))
  refine ⟨ψ.transHomeomorph (affineHomeomorph (e x) hRad),
    transHomeomorph_affine_mem_maximalAtlas hψ _ _, ?_, ?_, fun w hw => ?_⟩
  · refine hψs.trans ((image_comp (h a) q _).trans (congrArg (h a '' ·) ?_))
    show (fun u => e.symm (e x + (2 * rad : ℝ) * u)) '' ball 0 (1 / 2) = _
    rw [← image_image e.symm, hball]
  · intro w hw
    show (affineHomeomorph (e x) hRad).symm w ∈ ψ.target
    refine hψt ?_
    rw [mem_ball_zero_iff]
    show ‖((2 * rad : ℝ) : ℂ)⁻¹ * (-(e x) + w)‖ < _
    rw [mem_ball_iff_norm] at hw
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      neg_add_eq_sub, inv_mul_lt_iff₀ (by positivity)]
    nlinarith [min_le_left (1 / 4 : ℝ) (δ / (2 * rad))]
  · obtain ⟨u, hu, rfl⟩ := hball.symm.subset hw
    show ‖e x + (2 * rad : ℝ) * ψ (h a (q u)) - _‖ ≤ δ
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have := (hψe u hu).trans (min_le_right _ _)
    calc 2 * rad * ‖ψ (h a (q u)) - u‖ ≤ 2 * rad * (δ / (2 * rad)) := by
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = δ := mul_div_cancel₀ _ (by positivity)

end StableMappingClass.Moduli
