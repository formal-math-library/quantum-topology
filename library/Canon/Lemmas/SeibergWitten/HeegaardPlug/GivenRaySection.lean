/-
The normal section of the rays is a given section for the surfaces of the discs and pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayNormal
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStart
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenSection

/-!
# The given section near the rays

Near the rays of its handles an aligned field has an explicit normal section. It vanishes on the
rays, and it is the explicit section of the flat charts where these charts are.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isGivenSection`: this section is a given section
  near a part of the rays.
-/

open Complex Filter SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

private theorem axisProjection_apply (q : ℍ[ℝ]) : (axisProjection q).re = q.re ∧
    (axisProjection q).imI = q.imI ∧ (axisProjection q).imJ = 0 ∧ (axisProjection q).imK = 0 := by
  have h1 : (VortexSurface.unit 1).re = 0 ∧ (VortexSurface.unit 1).imI = 1 ∧
    (VortexSurface.unit 1).imJ = 0 ∧ (VortexSurface.unit 1).imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  simp [axisProjection, Quaternion.inner_def, h1]

private theorem alphaPart_smul (v n : Fin 3 → ℝ) (c : ℝ) (w : ℍ[ℝ]) :
    alphaPart v n (c • w) = c • alphaPart v n w := by
  simp only [alphaPart, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm c]

/-- What holds near a compact part of an axis holds in a tube about it. -/
private theorem exists_tube {l₁ l₂ : ℝ} (hl : l₁ ≤ l₂) {P : ℂ × ℝ → Prop}
    (h : ∀ r ∈ Icc l₁ l₂, ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)), P p) : ∃ η > 0, ∀ p : ℂ × ℝ,
      p.1.re ∈ Icc (l₁ - η) (l₂ + η) → p.1.im ^ 2 + p.2 ^ 2 ≤ η ^ 2 → ∀ᶠ q in 𝓝 p, P q := by
  have h1 : IsCompact ((fun r : ℝ => ((r : ℂ), (0 : ℝ))) '' Icc l₁ l₂) :=
    isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, h2⟩ := h1.exists_cthickening_subset_open (isOpen_interior (s := {p | P p}))
    (image_subset_iff.2 fun r hr => mem_interior_iff_mem_nhds.2 (h r hr))
  refine ⟨δ / 2, half_pos hδ, fun p hp hpw => mem_interior_iff_mem_nhds.1 (h2 ?_)⟩
  have h3 : |p.1.im| ≤ δ / 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) (half_pos hδ).le
  have h4 : |p.2| ≤ δ / 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1.im]) (half_pos hδ).le
  refine Metric.mem_cthickening_of_dist_le p _ δ _
    (mem_image_of_mem _ (⟨le_max_left _ _, max_le hl (min_le_right p.1.re l₂)⟩ :
      max l₁ (min p.1.re l₂) ∈ Icc l₁ l₂)) ?_
  rw [Prod.dist_eq, dist_eq_norm, Real.dist_0_eq_abs]
  refine max_le ?_ (by linarith)
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have h5 : |p.1.re - max l₁ (min p.1.re l₂)| ≤ δ / 2 := by
    obtain ⟨h5, h6⟩ := hp
    rw [max_def, min_def, abs_le]
    split_ifs <;> constructor <;> linarith
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  linarith

/-- Bounds near each point of a compact part of an axis have a common value. -/
private theorem exists_bound {l₁ l₂ : ℝ} {P : ℝ → ℂ × ℝ → Prop}
    (hP : ∀ C C' p, 1 ≤ C → C ≤ C' → P C p → P C' p)
    (h : ∀ r ∈ Icc l₁ l₂, ∃ C, 1 ≤ C ∧ ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)), P C p) :
    ∃ C, 1 ≤ C ∧ ∀ r ∈ Icc l₁ l₂, ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)), P C p := by
  refine (isCompact_Icc (a := l₁) (b := l₂)).induction_on
    (p := fun S : Set ℝ => ∃ C, 1 ≤ C ∧ ∀ r ∈ S, ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)), P C p)
    ⟨1, le_rfl, by simp⟩
    (fun S T hST ⟨C, hC, h⟩ => ⟨C, hC, fun r hr => h r (hST hr)⟩)
    (fun S T ⟨C, hC, h⟩ ⟨C', hC', h'⟩ => ⟨max C C', hC.trans (le_max_left _ _), fun r hr =>
      hr.elim (fun hr => (h r hr).mono fun p => hP _ _ p hC (le_max_left _ _))
        fun hr => (h' r hr).mono fun p => hP _ _ p hC' (le_max_right _ _)⟩) fun r hr => ?_
  obtain ⟨C, hC, h1⟩ := h r hr
  have h2 : ContinuousAt (fun r : ℝ => ((r : ℂ), (0 : ℝ))) r := by fun_prop
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (h2.eventually h1.eventually_nhds), C, hC, fun r hr => hr⟩

section

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- The foot is a smooth function of the points of the handles. -/
private theorem contMDiffAt_axisFoot {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Metric.ball 0 B) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ N.axisFoot (N.handle j p) := by
  have hs := (N.isScaled j).source_eq
  have hp' : p ∈ (N.handle j).source := hs ▸ hp
  have h1 := (N.handle j).map_source hp'
  have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (N.handle j).symm (N.handle j p) :=
    (N.isScaled j).isSmoothChart.contMDiffOn_symm.contMDiffAt ((N.handle j).open_target.mem_nhds h1)
  have h3 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => spacePoint (q 0, 0) :=
    isBoundedLinearMap_spacePoint.contDiff.comp
      ((ofRealCLM ∘L (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).contDiff.prodMk
        contDiff_const)
  have h4 : spacePoint (p 0, 0) ∈ (N.handle j).source := N.axis_mem_source j <| by
    rw [mem_ball_zero_iff] at hp
    exact (PiLp.norm_apply_le p 0).trans_lt hp
  have h5 := (N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt
    ((N.handle j).open_source.mem_nhds h4)
  rw [← (N.handle j).left_inv hp'] at h5
  refine (h5.comp (N.handle j p) (h3.contMDiff.contMDiffAt.comp (N.handle j p)
    h2)).congr_of_eventuallyEq ?_
  filter_upwards [(N.handle j).open_target.mem_nhds h1] with y hy
  have h6 := hs ▸ (N.handle j).map_target hy
  rw [← (N.handle j).right_inv hy, N.axisFoot_handle j h6, (N.handle j).right_inv hy]
  rfl

/-- The derivative of the foot is the projection to the axis. -/
private theorem mfderiv_axisFoot {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {j : Fin g ⊕ Fin g}
    {l δ' : ℝ} (hf : N.IsFlatRay (zeroSign j) μ l δ' H.speed H.rate fun p =>
      N.handle j (spacePoint p)) (hμ : 0 < μ) {p : ℂ × ℝ} (hp : p ∈ rayDomain l δ')
    (hp₀ : ((p.1.re : ℂ), (0 : ℝ)) ∈ rayDomain l δ') (hps : spacePoint p ∈ Metric.ball 0 B)
    (he : ∀ k, e k (N.handle j (spacePoint p)) = N.frame k (N.handle j (spacePoint p)))
    (he₀ : ∀ k, e k (N.handle j (spacePoint (p.1.re, 0))) =
      N.frame k (N.handle j (spacePoint (p.1.re, 0)))) (t : ℝ) (h : ℍ[ℝ]) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun q : ℝ × M => (q.1, N.axisFoot q.2))
      (t, N.handle j (spacePoint p)) (tangentVector e (t, N.handle j (spacePoint p)) h) =
        tangentVector e (t, N.axisFoot (N.handle j (spacePoint p))) (axisProjection h) := by
  let φ (p : ℂ × ℝ) : M := N.handle j (spacePoint p)
  have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) N.axisFoot (φ p) (mfderiv (𝓡 3) (𝓡 3) N.axisFoot (φ p)) :=
    ((contMDiffAt_axisFoot hps).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 {p} (hp : p ∈ rayDomain l δ') :
      HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ p (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ p) :=
    ((hf.contMDiffOn.contMDiffAt (isOpen_rayDomain.mem_nhds hp)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  let π : ℂ × ℝ →L[ℝ] ℂ × ℝ := (ofRealCLM ∘L reCLM ∘L .fst ℝ ℂ ℝ).prod 0
  have h3 : N.axisFoot ∘ φ =ᶠ[𝓝 p] φ ∘ π := by
    filter_upwards [isBoundedLinearMap_spacePoint.continuous.continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds hps)] with q hq
    exact N.axisFoot_handle j hq
  have h4 : mfderiv (𝓡 3) (𝓡 3) N.axisFoot (φ p) ∘L mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ p =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ (π p) ∘L π :=
    hasMFDerivAt_unique ((h1.comp p (h2 hp)).congr_of_eventuallyEq h3.symm)
      ((h2 (p := π p) hp₀).comp p π.hasMFDerivAt)
  have h5 := mfderiv_prodMap (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (J' := 𝓡 3)
    (p := (t, φ p)) (f := id) (g := N.axisFoot) mdifferentiableAt_id h1.mdifferentiableAt
  obtain ⟨v, hv⟩ : ∃ v : ℂ × ℝ, v = (⟨h.imI / μ, h.imJ / μ⟩, h.imK / μ) := ⟨_, rfl⟩
  have h6 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ p v =
      h.imI • e 0 (φ p) + h.imJ • e 1 (φ p) + h.imK • e 2 (φ p) := by
    refine (hf.mfderiv_apply p hp v).trans ?_
    rw [ExactField.vector, Fin.sum_univ_three, he 0, he 1, he 2, hv]
    simp [mul_div_cancel₀, hμ.ne']
  have h7 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ (π p) (π v) = h.imI • e 0 (φ (π p)) := by
    have h7 : ![μ * (π v).1.re, μ * (π v).1.im, μ * (π v).2] = ![h.imI, 0, 0] := by
      ext i
      fin_cases i <;> simp [π, hv, mul_div_cancel₀, hμ.ne']
    have h8 (y : M) : N.vector ![h.imI, 0, 0] y = h.imI • N.frame 0 y := by
      simp [ExactField.vector, Fin.sum_univ_three]
    exact ((hf.mfderiv_apply (π p) hp₀ (π v)).trans (congrArg (N.vector · _) h7)).trans
      ((h8 _).trans (congrArg (h.imI • ·) (he₀ 0).symm))
  have h8 : N.axisFoot (φ p) = φ (π p) := h3.self_of_nhds
  have h9 : mfderiv (𝓡 3) (𝓡 3) N.axisFoot (φ p)
      (h.imI • e 0 (φ p) + h.imJ • e 1 (φ p) + h.imK • e 2 (φ p)) = h.imI • e 0 (φ (π p)) := by
    rw [← h6]
    exact (congrArg (fun L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) h4).trans h7
  refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
    L (tangentVector e (t, φ p) h)) h5).trans ?_
  refine Prod.ext ?_ (h9.trans ?_)
  · change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id t h.re = (axisProjection h).re
    rw [mfderiv_id, (axisProjection_apply h).1]
    rfl
  · rw [← h8]
    have h10 (y : M) : (tangentVector e (t, y) (axisProjection h)).2 = h.imI • e 0 y := by
      simp [tangentVector, axisProjection_apply]
      rfl
    exact (h10 _).symm

/-- The spinors are smooth where the function is. -/
private theorem contMDiffAt_axisField (x : Fin g ⊕ Fin g → ℍ[ℝ]) {h : ℝ → ℝ} {j : Fin g ⊕ Fin g}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Metric.ball 0 B) (hh : ContDiffAt ℝ ∞ h (p 0)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (N.axisField x h) (N.handle j p) := by
  have hp' : p ∈ (N.handle j).source := (N.isScaled j).source_eq ▸ hp
  have h1 := (N.handle j).map_source hp'
  have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (N.handle j).symm (N.handle j p) :=
    (N.isScaled j).isSmoothChart.contMDiffOn_symm.contMDiffAt ((N.handle j).open_target.mem_nhds h1)
  have h3 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => h (q 0) • x j) p :=
    (hh.comp p (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt).smul
      contDiffAt_const
  refine (ContDiffAt.comp_contMDiffAt ((N.handle j).left_inv hp' ▸ h3) h2).congr_of_eventuallyEq ?_
  filter_upwards [(N.handle j).open_target.mem_nhds h1] with y hy
  have h4 := (N.handle j).map_target hy
  rw [(N.isScaled j).source_eq] at h4
  rw [← (N.handle j).right_inv hy, N.axisField_handle j h4, (N.handle j).right_inv hy]
  rfl

variable [T2Space M] [CompactSpace M] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y}

/-- The normal section of the rays continues to the whole manifold. -/
private theorem exists_section (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : ℝ → M → Fin 3 → ℝ}
    (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (x : Fin g ⊕ Fin g → ℍ[ℝ]) {l₁ l₂ : ℝ}
    (hl : Icc l₁ l₂ ⊆ Ioo (-B) B) (hr : ∀ r ∈ Icc l₁ l₂, 0 < H.rate r) :
    ∃ σ β : ℝ → M → ℍ[ℝ], IsSteady e σ ∧ IsSteady e β ∧
      (∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) ∧
      (∀ t y, imQ (v t y) * β t y = -(β t y * imQ (direction he u y))) ∧
      ∀ j, ∀ r ∈ Icc l₁ l₂, ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), ∀ t,
        σ t y = N.raySection x (direction he u) v t y ∧
        β t y = N.raySpinor x (direction he u) v t y := by
  let X₁ := N.axisField x fun r => 2 * μ / H.rate r
  let X₂ := N.axisField x fun r => H.rate r / μ
  let γ (j) (r : ℝ) : M := N.handle j (spacePoint (r, 0))
  have hps (j) (r : ℝ) (hr : r ∈ Icc l₁ l₂) : spacePoint (r, 0) ∈ (N.handle j).source :=
    N.axis_mem_source j (abs_lt.2 (hl hr))
  have h1 (j) (r : ℝ) (hr' : r ∈ Icc l₁ l₂) : ∀ᶠ y in 𝓝 (γ j r),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X₁ y ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X₂ y := by
    have h1 : ∀ᶠ p in 𝓝 (spacePoint (r, 0)), p ∈ (N.handle j).source ∧ 0 < H.rate (p 0) := by
      have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => H.rate (p 0) :=
        H.isRayProfile.contDiff_rate.continuous.comp (by fun_prop)
      exact (eventually_of_mem ((N.handle j).open_source.mem_nhds (hps j r hr')) fun _ h => h).and
        (h2.continuousAt.eventually_const_lt (by simpa [spacePoint] using hr r hr'))
    rw [← (N.handle j).map_nhds_eq (hps j r hr'), eventually_map]
    filter_upwards [h1] with p hp
    rw [(N.isScaled j).source_eq] at hp
    have h2 := H.isRayProfile.contDiff_rate.contDiffAt (x := p 0)
    exact ⟨contMDiffAt_axisField x hp.1 (contDiffAt_const.div h2 hp.2.ne'),
      contMDiffAt_axisField x hp.1 (h2.div_const μ)⟩
  have hQ : IsCompact (⋃ j, γ j '' Icc l₁ l₂) := isCompact_iUnion fun j =>
    isCompact_Icc.image_of_continuousOn fun r hr =>
      (N.continuousAt_axis j (abs_lt.2 (hl hr))).continuousWithinAt
  obtain ⟨K, hK, hQK, hKU⟩ := exists_compact_between hQ (U := interior {y |
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X₁ y ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X₂ y}) isOpen_interior
    (iUnion_subset fun j => image_subset_iff.2 fun r hr => mem_interior_iff_mem_nhds.2 (h1 j r hr))
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hQ.isClosed hQK
  have h2 {X : M → ℍ[ℝ]} (hX : ∀ y ∈ K, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X y) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => χ y • X y := fun y => by
    by_cases hy : y ∈ K
    · exact χ.contMDiff.contMDiffAt.smul (hX y hy)
    · refine contMDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
      rw [hχ0 z hz, zero_smul]
  have h3 := h2 (X := X₁) fun y hy => (interior_subset (hKU hy)).1
  have h4 := h2 (X := X₂) fun y hy => (interior_subset (hKU hy)).2
  have h5 {X : M → ℍ[ℝ]} (hX : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ X) :
      IsSteady e fun t y => alphaPart (v t y) (direction he u y) (X y) := by
    have h1 := (isSteady_alphaCLM he hn hv).apply he (.const he hX)
    simpa only [alphaCLM_apply] using h1
  refine ⟨fun t y => alphaPart (v t y) (direction he u y) (χ y • X₁ y),
    fun t y => betaPart (v t y) (direction he u y) (χ y • X₂ y), h5 h3, ?_,
    fun t y => imQ_mul_alphaPart (hv1 t y) (hn1 y), fun t y => imQ_mul_betaPart (hv1 t y) (hn1 y),
    fun j r hr => ?_⟩
  · have h6 := (IsSteady.const he h4).sub he (h5 h4)
    refine (congrArg (IsSteady e) (funext₂ fun t y => ?_)).mp h6
    exact sub_eq_of_eq_add' (alphaPart_add_betaPart _ _ _).symm
  · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet
      (mem_iUnion.2 ⟨j, mem_image_of_mem (γ j) hr⟩))] with y hy t
    simp only [hy, one_smul]
    exact ⟨rfl, rfl⟩

/-- At the point `y` the section `σ` has the bounds of a normal section. -/
private structure IsNormalAt (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : M) → TangentSpace (𝓡 3) y) (v : ℝ → M → Fin 3 → ℝ) (σ₀ σ β : ℝ → M → ℍ[ℝ]) (C : ℝ)
    (y : M) : Prop where
  exists_smul (t : ℝ) : ∃ f ∈ Icc C⁻¹ C, σ t y = f • σ₀ t y
  pathDirac_le (t : ℝ) : ‖pathDirac he u 0 σ t y - (1 / 2 : ℝ) •
    (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * β t y)‖ ≤ C * ‖σ t y‖ ^ 2
  normalVector_le (t : ℝ) (w : ℍ[ℝ]) (hw : imQ (v t y) * w = w * imQ (direction he u y)) :
    |‖normalVector e σ t y w‖ ^ 2 - ‖w‖ ^ 2| ≤ C * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2

omit [T2Space M] [CompactSpace M] in
private theorem IsNormalAt.mono {v : ℝ → M → Fin 3 → ℝ} {σ₀ σ β : ℝ → M → ℍ[ℝ]} {C C' : ℝ} {y : M}
    (h : IsNormalAt he u v σ₀ σ β C y) (hC : 1 ≤ C) (hCC' : C ≤ C') :
    IsNormalAt he u v σ₀ σ β C' y where
  exists_smul t := (h.exists_smul t).imp fun f hf =>
    ⟨⟨(inv_anti₀ (by linarith) hCC').trans hf.1.1, hf.1.2.trans hCC'⟩, hf.2⟩
  pathDirac_le t := (h.pathDirac_le t).trans (by gcongr)
  normalVector_le t w hw := (h.normalVector_le t w hw).trans (by gcongr)

/-- **The explicit normal section of the rays** is a given section near their part from `l₁` to
`l₂`, if there `v` is the direction of the aligned field and `σ₀` is a part of the spinors `x`. -/
theorem exists_isGivenSection (N : AlignedField F A H P ν ε δ μ B)
    (Z : StillSet he u (Fin g ⊕ Fin g)) {v : ℝ → M → Fin 3 → ℝ} {J : Type*} {T : J → LinearTube e}
    {σ₀ : ℝ → M → ℍ[ℝ]} {x : Fin g ⊕ Fin g → ℍ[ℝ]} (hμ : 0 < μ) (hB : H.radius 0 < B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : IsSteady e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {l l₀ l₁ l₂ : ℝ} (hl₀ : 0 < l₀) (hl₁ : l₀ < l₁)
    (hl : l₁ ≤ l₂) (hl₂ : l₂ < H.tubeLength) (hs : ∀ r, l₀ < r → H.speed r = 1)
    (hr : ∀ r ∈ Icc l₁ l₂, 0 < H.rate r) (hr1 : ∀ᶠ r in 𝓝ˢ (Iic l), H.rate r = 1) {δ₁ : ℝ}
    (hZ : ∀ j, IsRayChart (Z.chart j) (N.handle j) H.speed (zeroSign j) μ l δ₁) (hl4 : 1 / 4 ≤ l)
    (hδ₁ : 0 ≤ δ₁) (hlB : l + δ₁ < B) (hx : ∀ j, ‖x j‖ = 1 ∧ (Z.chart j).spinor = x j)
    (h : ∀ j, ∀ r ∈ Icc l₁ l₂, ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), y ∉ Z.carrier ∧
      (∀ i, y ∉ (T i).image (T i).radius) ∧ (∀ k, e k y = N.frame k y) ∧
      imQ ![zeroSign j, 0, 0] * x j = -(x j * imQ (direction he u y)) ∧
      ∀ t, v t y = (√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y ∧
        σ₀ t y = alphaPart (v t y) (direction he u y) ((2 * μ) • x j)) :
    ∃ (K : Set M) (σ β : ℝ → M → ℍ[ℝ]), (∀ᶠ y in 𝓝ˢ K, ∀ t,
        σ t y = N.raySection x (direction he u) v t y ∧
        β t y = N.raySpinor x (direction he u) v t y) ∧
      ∀ᶠ r in 𝓝[>] 0, Z.IsGivenSection v T σ₀ (N.rayTube l₁ l₂ r) K σ (fun _ _ => 0) β
        N.axisFoot fun _ => axisProjection := by
  have hcB : H.tubeLength < B := (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)).trans_lt hB
  have hIB : Icc l₁ l₂ ⊆ Ioo (-B) B := fun r hr =>
    ⟨by linarith [hr.1, H.one_lt_tubeLength], by linarith [hr.2]⟩
  obtain ⟨σ, β, hσ, hβ, hσv, hβv, hσβ⟩ := exists_section (N := N) hn hn1 hv hv1 x hIB hr
  choose δ' hδ' hf using fun j =>
    N.exists_isFlatRay j (zero_lt_one.trans H.one_lt_tubeLength) le_rfl hB
  let φ (j) (p : ℂ × ℝ) : M := N.handle j (spacePoint p)
  have hps {r : ℝ} (hr : r ∈ Icc l₁ l₂) (j) : spacePoint (r, 0) ∈ (N.handle j).source :=
    N.axis_mem_source j (abs_lt.2 (hIB hr))
  have hsp : Continuous spacePoint := isBoundedLinearMap_spacePoint.continuous
  have hrD {r : ℝ} (hr : r ∈ Icc l₁ l₂) (j) :
      ((r : ℂ), (0 : ℝ)) ∈ rayDomain H.tubeLength (δ' j) := by
    refine .inr ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact hl₀.trans (hl₁.trans_le hr.1)
    · exact hr.2.trans_lt hl₂
    · simpa using hδ' j
    · simpa using hδ' j
  have h1 {r : ℝ} (hr' : r ∈ Icc l₁ l₂) (j) : ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)),
      spacePoint p ∈ (N.handle j).source ∧ 0 < H.rate p.1.re ∧ φ j p ∉ Z.carrier ∧
      (∀ i, φ j p ∉ (T i).image (T i).radius) ∧ (∀ k, e k (φ j p) = N.frame k (φ j p)) ∧
      (imQ ![zeroSign j, 0, 0] * x j = -(x j * imQ (direction he u (φ j p))) ∧
        p ∈ rayDomain H.tubeLength (δ' j)) ∧ ∀ t,
        v t (φ j p) = (√(N.field (φ j p) ⬝ᵥ N.field (φ j p)))⁻¹ • N.field (φ j p) ∧
        σ₀ t (φ j p) = alphaPart (v t (φ j p)) (direction he u (φ j p)) ((2 * μ) • x j) ∧
        σ t (φ j p) = N.raySection x (direction he u) v t (φ j p) ∧
        β t (φ j p) = N.raySpinor x (direction he u) v t (φ j p) := by
    have h1 : ContinuousAt (φ j) ((r : ℂ), (0 : ℝ)) :=
      ((N.handle j).continuousAt (hps hr' j)).comp hsp.continuousAt
    have h2 : Continuous fun p : ℂ × ℝ => H.rate p.1.re :=
      H.isRayProfile.contDiff_rate.continuous.comp (by fun_prop)
    filter_upwards [hsp.continuousAt.eventually ((N.handle j).open_source.mem_nhds (hps hr' j)),
      h2.continuousAt.eventually_const_lt (hr r hr'), h1.eventually (h j r hr'),
      h1.eventually (hσβ j r hr'), isOpen_rayDomain.mem_nhds (hrD hr' j)] with p h3 h4 h5 h6 h7
    exact ⟨h3, h4, h5.1, h5.2.1, h5.2.2.1, ⟨h5.2.2.2.1, h7⟩, fun t =>
      ⟨(h5.2.2.2.2 t).1, (h5.2.2.2.2 t).2, h6 t⟩⟩
  have hσφ {j p t} (hp : spacePoint p ∈ (N.handle j).source)
      (h : σ t (φ j p) = N.raySection x (direction he u) v t (φ j p) ∧
        β t (φ j p) = N.raySpinor x (direction he u) v t (φ j p)) :
      σ t (φ j p) = (2 * μ / H.rate p.1.re) •
          alphaPart (v t (φ j p)) (direction he u (φ j p)) (x j) ∧
        β t (φ j p) = (H.rate p.1.re / μ) •
          betaPart (v t (φ j p)) (direction he u (φ j p)) (x j) := by
    rw [(N.isScaled j).source_eq] at hp
    exact ⟨h.1.trans (N.raySection_handle j hp x _ v t),
      h.2.trans (N.raySpinor_handle j hp x _ v t)⟩
  have h2 {r : ℝ} (hr' : r ∈ Icc l₁ l₂) (j) : ∃ C, 1 ≤ C ∧ ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)),
      IsNormalAt he u v σ₀ σ β C (φ j p) ∧ ∀ t, (σ t (φ j p) = 0 ↔ p.1.im = 0 ∧ p.2 = 0) ∧
        (σ t (φ j p) = 0 → ∀ w, axisProjection (normalVector e σ t (φ j p) w) = 0) := by
    obtain ⟨C, hC⟩ := (hf j).exists_normal_le (he := he) (u := u) (v := v) (σ := σ) (B := β)
      (x := x j) (by cases j <;> simp [zeroSign]) hμ (r := r)
      ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ (hδ' j)
      (eventually_of_mem (isOpen_Ioi.mem_nhds (hl₁.trans_le hr'.1)) hs)
      (H.isRayProfile.contDiff_rate.of_le (by simp)) (hr r hr') (hx j).1 hσ.toHasBoundedDerivs
      (by
        filter_upwards [h1 hr' j] with p h3
        exact ⟨h3.2.2.2.2.1, h3.2.2.2.2.2.1.1, fun t =>
          ⟨(h3.2.2.2.2.2.2 t).1, hσφ h3.1 (h3.2.2.2.2.2.2 t).2.2⟩⟩)
    have h5 : Continuous fun p : ℂ × ℝ => H.rate p.1.re :=
      H.isRayProfile.contDiff_rate.continuous.comp (by fun_prop)
    obtain ⟨C', h6, h7, h8, h9⟩ : ∃ C', 1 ≤ C' ∧ C ≤ C' ∧ H.rate r < C' ∧ C'⁻¹ < H.rate r := by
      have h6 := hr r hr'
      refine ⟨max (max 1 C) (max (H.rate r + 1) (2 / H.rate r)), (le_max_left _ _).trans'
        (le_max_left _ _), (le_max_left _ _).trans' (le_max_right _ _), (lt_add_one _).trans_le
          ((le_max_right _ _).trans' (le_max_left _ _)), ?_⟩
      refine (inv_anti₀ (by positivity) ((le_max_right _ _).trans' (le_max_right _ _))).trans_lt ?_
      rw [inv_div]
      exact half_lt_self h6
    refine ⟨C', h6, ?_⟩
    filter_upwards [h1 hr' j, hC, h5.continuousAt.eventually_lt_const h8,
      h5.continuousAt.eventually_const_lt h9] with p h10 h12 h13 h14
    refine ⟨⟨fun t => ?_, fun t => ?_, fun t w hw => ?_⟩, fun t => ⟨(h12 t).1, fun h0 w => ?_⟩⟩
    · refine ⟨(H.rate p.1.re)⁻¹, ⟨inv_anti₀ h10.2.1 h13.le,
        inv_le_of_inv_le₀ (zero_lt_one.trans_le h6) h14.le⟩, ?_⟩
      rw [(hσφ h10.1 (h10.2.2.2.2.2.2 t).2.2).1, (h10.2.2.2.2.2.2 t).2.1, alphaPart_smul,
        smul_smul, div_eq_inv_mul]
    · exact (h12 t).2.2.1.trans (by gcongr)
    · exact ((h12 t).2.2.2 w hw).trans (by gcongr)
    · obtain ⟨h15, h16⟩ := (h12 t).2.1 h0 w
      obtain ⟨h17, h18, h19, h20⟩ := axisProjection_apply (normalVector e σ t (φ j p) w)
      exact QuaternionAlgebra.ext (h17.trans h15) (h18.trans h16) h19 h20
  obtain ⟨C, hC1, hC⟩ := exists_bound (l₁ := l₁) (l₂ := l₂)
    (P := fun C p => ∀ j, IsNormalAt he u v σ₀ σ β C (φ j p) ∧ ∀ t,
      (σ t (φ j p) = 0 ↔ p.1.im = 0 ∧ p.2 = 0) ∧
        (σ t (φ j p) = 0 → ∀ w, axisProjection (normalVector e σ t (φ j p) w) = 0))
    (fun C C' p hC hCC' h j => ⟨(h j).1.mono hC hCC', (h j).2⟩) fun r hr => by
      choose C hC h3 using h2 hr
      obtain ⟨M, hM⟩ := Finite.exists_le C
      refine ⟨max 1 M, le_max_left _ _, eventually_all.2 fun j => (h3 j).mono fun p hp => ?_⟩
      exact ⟨hp.1.mono (hC j) ((hM j).trans (le_max_right _ _)), hp.2⟩
  obtain ⟨η, hη, hK⟩ := exists_tube hl fun r hr => (eventually_all.2 (h1 hr)).and (hC r hr)
  have hψ (q : EuclideanSpace ℝ (Fin 3)) : spacePoint (⟨q 0, q 1⟩, q 2) = q := by
    ext i
    fin_cases i <;> rfl
  have hψc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => ((⟨q 0, q 1⟩, q 2) : ℂ × ℝ) := by
    have h3 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => ((q 0 + q 1 * I : ℂ), q 2) := by
      fun_prop
    simpa only [← mk_eq_add_mul_I] using h3
  have hnear {j p} (hp : spacePoint p ∈ (N.handle j).source) {A : M → Prop}
      (hA : ∀ᶠ q in 𝓝 p, A (φ j q)) : ∀ᶠ y in 𝓝 (φ j p), A y := by
    rw [← (N.handle j).map_nhds_eq hp, eventually_map]
    filter_upwards [(hψc.tendsto (spacePoint p)).eventually hA] with q hq
    rwa [← hψ q]
  have hfoot (j) {p} (hp : spacePoint p ∈ (N.handle j).source) :
      N.axisFoot (φ j p) = φ j (p.1.re, 0) := by
    rw [(N.isScaled j).source_eq] at hp
    exact N.axisFoot_handle j hp
  let K := N.rayTube (l₁ - η) (l₂ + η) η
  have hK1 {r₁ r₂ ρ : ℝ} (hr₁ : l₁ - η ≤ r₁) (hr₂ : r₂ ≤ l₂ + η) (hρ : 0 ≤ ρ) (hρη : ρ ≤ η) :
      IsClosed (N.rayTube r₁ r₂ ρ) := by
    have hi (i : Fin 3) : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := by fun_prop
    refine isClosed_iUnion_of_finite fun j => ?_
    have h3 : {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ Icc r₁ r₂ ∧ q 1 ^ 2 + q 2 ^ 2 ≤ ρ ^ 2} ⊆
        (N.handle j).source := fun q hq => by
      have h4 := ((hK (⟨q 0, q 1⟩, q 2) ⟨hr₁.trans hq.1.1, hq.1.2.trans hr₂⟩
        (hq.2.trans (by gcongr))).self_of_nhds.1 j).1
      rwa [hψ] at h4
    refine (IsCompact.image_of_continuousOn ?_ ((N.handle j).continuousOn.mono h3)).isClosed
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_Icc.preimage (hi 0)).inter
      (isClosed_le (((hi 1).pow 2).add ((hi 2).pow 2)) continuous_const)) ?_
    exact Metric.isBounded_ball.subset (h3.trans_eq (N.isScaled j).source_eq)
  have hK2 {y : M} (hy : y ∈ K) : ∃ j p, φ j p = y ∧ p.1.re ∈ Icc (l₁ - η) (l₂ + η) ∧
      p.1.im ^ 2 + p.2 ^ 2 ≤ η ^ 2 := by
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
    exact ⟨j, (⟨q 0, q 1⟩, q 2), congrArg (N.handle j) (hψ q), hq⟩
  have hK3 {j p} (hp : p.1.re ∈ Icc (l₁ - η) (l₂ + η)) (hp' : p.1.im ^ 2 + p.2 ^ 2 ≤ η ^ 2) :
      φ j p ∈ K := mem_iUnion.2 ⟨j, spacePoint p, ⟨hp, hp'⟩, rfl⟩
  refine ⟨K, σ, β, eventually_nhdsSet_iff_forall.2 fun y hy => ?_, ?_⟩
  · obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 hy
    refine hnear ((hK p hp hp').self_of_nhds.1 j).1 ((hK p hp hp').mono fun q hq t => ?_)
    exact ((hq.1 j).2.2.2.2.2.2 t).2.2
  filter_upwards [Ioo_mem_nhdsGT hη] with r hr
  exact {
    isClosed := hK1 (by linarith) (by linarith) hr.1.le hr.2.le
    isClosed' := hK1 le_rfl le_rfl hη.le le_rfl
    subset_interior := fun y hy => by
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
      have h3 : q 1 ^ 2 + q 2 ^ 2 < η ^ 2 := hq.2.trans_lt (by gcongr; exacts [hr.1.le, hr.2])
      have h4 : q 0 ∈ Ioo (l₁ - η) (l₂ + η) := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
      obtain ⟨p, hp⟩ : ∃ p, p = ((⟨q 0, q 1⟩, q 2) : ℂ × ℝ) := ⟨_, rfl⟩
      have h5 : φ j p = N.handle j q := by rw [hp]; exact congrArg (N.handle j) (hψ q)
      rw [← h5, mem_interior_iff_mem_nhds]
      have h6 : p.1.re ∈ Ioo (l₁ - η) (l₂ + η) ∧ p.1.im ^ 2 + p.2 ^ 2 < η ^ 2 := hp ▸ ⟨h4, h3⟩
      refine hnear (A := (· ∈ K)) ((hK p (Ioo_subset_Icc_self h6.1) h6.2.le).self_of_nhds.1 j).1 ?_
      have h7 : Continuous fun p : ℂ × ℝ => p.1.re := by fun_prop
      have h8 : Continuous fun p : ℂ × ℝ => p.1.im ^ 2 + p.2 ^ 2 := by fun_prop
      filter_upwards [h7.continuousAt.eventually (isOpen_Ioo.mem_nhds h6.1),
        h8.continuousAt.eventually_lt_const h6.2] with q hq hq'
      exact hK3 (Ioo_subset_Icc_self hq) hq'.le
    disjoint_carrier := disjoint_left.2 fun y hy => by
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 hy
      exact ((hK p hp hp').self_of_nhds.1 j).2.2.1
    disjoint_tube := fun i => disjoint_left.2 fun y hy => by
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 hy
      exact ((hK p hp hp').self_of_nhds.1 j).2.2.2.1 i
    isSteady := fun i => by
      fin_cases i
      exacts [hσ, .const he contMDiff_const, hβ]
    isNormalSection := {
      contMDiff := hσ.contMDiff
      contMDiff_form := contMDiff_const
      contMDiff_spinor := hβ.contMDiff
      exists_norm_le := fun l => by
        obtain ⟨C₁, h3⟩ := hσ.exists_norm_le l
        obtain ⟨C₂, h4⟩ := hβ.exists_norm_le l
        refine ⟨max C₁ C₂, fun t y => ⟨(h3 t y).trans (le_max_left _ _), ?_,
          (h4 t y).trans (le_max_right _ _)⟩⟩
        rw [pathDerivs_zero, norm_zero]
        exact ((norm_nonneg _).trans (h3 t y)).trans (le_max_left _ _)
      imQ_mul := hσv
      imQ_mul_spinor := hβv
      exists_pathDirac_le := ⟨C, fun t y hy => by
        obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 hy
        exact ((hK p hp hp').self_of_nhds.2 j).1.pathDirac_le t⟩
      exists_normalVector_le := ⟨C, fun t y hy => by
        obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 hy
        exact ((hK p hp hp').self_of_nhds.2 j).1.normalVector_le t⟩ }
    exists_smul := by
      refine ⟨C⁻¹, C, by positivity, eventually_nhdsSet_iff_forall.2 fun y hy => ?_⟩
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 hy
      exact hnear ((hK p hp hp').self_of_nhds.1 j).1 ((hK p hp hp').mono fun q hq =>
        (hq.2 j).1.exists_smul)
    eventually_eq := fun j p hp hpK => by
      have hς2 : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
      obtain ⟨q, hq⟩ : ∃ q : ℂ × ℝ, q = ((zeroSign j * p.1 + p.2.re * I) / μ,
        zeroSign j * p.2.im / μ) := ⟨_, rfl⟩
      have h3 : (Z.chart j).toFun p = φ j q := by rw [(hZ j).toFun_eq, hq]
      have h4 : zeroSign j * p.1 ∈ Icc (μ * (-1 / 4)) (μ * l) ∧ ‖p.2‖ ≤ μ * δ₁ := by
        rw [(hZ j).region_eq] at hp
        refine closure_minimal (t := {p : ℝ × ℂ | zeroSign j * p.1 ∈ Icc (μ * (-1 / 4)) (μ * l) ∧
          ‖p.2‖ ≤ μ * δ₁}) (fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.le⟩) ?_ hp
        exact (isClosed_Icc.preimage (f := fun p : ℝ × ℂ => zeroSign j * p.1) (by fun_prop)).inter
          (isClosed_le (f := fun p : ℝ × ℂ => ‖p.2‖) (by fun_prop) continuous_const)
      have h5 : q.1.re = zeroSign j * p.1 / μ := by
        simp [hq]
      have h6 : q.1.re ∈ Icc (-1 / 4) l := by
        rw [h5]
        exact ⟨(le_div_iff₀' hμ).2 h4.1.1, (div_le_iff₀' hμ).2 h4.1.2⟩
      have h7 : spacePoint q ∈ (N.handle j).source := by
        have h7 : ‖spacePoint q‖ ^ 2 = q.1.re ^ 2 + (‖p.2‖ / μ) ^ 2 := by
          have h7 : q.1.im = p.2.re / μ := by simp [hq]
          have h8 : q.2 = zeroSign j * p.2.im / μ := by rw [hq]
          have h9 : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by
            rw [← normSq_eq_norm_sq, normSq_apply]
            ring
          rw [norm_spacePoint_sq, ← normSq_eq_norm_sq, normSq_apply, h7, h8, div_pow,
            div_pow ‖p.2‖, h9]
          have h10 : (zeroSign j : ℝ) ^ 2 = 1 := by rw [← sq_abs, hς2, one_pow]
          linear_combination (p.2.im ^ 2 / μ ^ 2) * h10
        have h8 : ‖p.2‖ / μ ≤ δ₁ := (div_le_iff₀' hμ).2 h4.2
        rw [(N.isScaled j).source_eq, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith),
          h7]
        have h9 : q.1.re ^ 2 ≤ l ^ 2 := sq_le_sq' (by linarith [h6.1]) h6.2
        have h10 : (‖p.2‖ / μ) ^ 2 ≤ δ₁ ^ 2 := by gcongr
        nlinarith
      obtain ⟨i, p', h8, h9, h10⟩ := hK2 hpK
      have h11 := ((hK p' h9 h10).self_of_nhds.1 i).1
      have h12 : i = j := by
        by_contra hij
        refine disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source h11)) (.inl ?_)
        rw [show N.handle i (spacePoint p') = N.handle j (spacePoint q) from h8.trans h3]
        exact (N.handle j).map_source h7
      subst h12
      have h13 : spacePoint p' = spacePoint q := (N.handle i).injOn h11 h7 (h8.trans h3)
      have h14 : p'.1.re = q.1.re := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h13
      have h15 : ∀ᶠ p in 𝓝 p', H.rate p.1.re = 1 := by
        have h15 : Continuous fun p : ℂ × ℝ => p.1.re := by fun_prop
        exact h15.continuousAt.eventually
          (eventually_nhdsSet_iff_forall.1 hr1 _ (h14.trans_le h6.2))
      have h16 : ‖(Z.chart i).rate‖ = (2 * μ)⁻¹ := by
        rw [(hZ i).rate_eq, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_neg,
          abs_div, hς2, abs_of_pos (by positivity), one_div]
      rw [← h8, h16, (hx i).2]
      refine hnear h11 ?_
      filter_upwards [hK p' h9 h10, h15] with p'' h17 h18 t
      have h19 := h17.1 i
      obtain ⟨h20, h21⟩ := hσφ h19.1 (h19.2.2.2.2.2.2 t).2.2
      rw [h20, h21, h18, div_one, inv_inv, mul_inv, mul_inv_cancel_left₀ two_ne_zero, one_div]
      exact ⟨rfl, rfl, rfl⟩
    eq_zero_time := fun t y hy => by
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 hy
      have h3 := ((hK p hp hp').self_of_nhds.1 j).2.2.2.2.2.2
      rw [(h3 t).2.2.1, (h3 0).2.2.1, raySection, raySection, (h3 t).1, (h3 0).1]
    contMDiffOn := fun y hy => by
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 (interior_subset hy)
      have h3 := ((hK p hp hp').self_of_nhds.1 j).1
      rw [(N.isScaled j).source_eq] at h3
      exact (contMDiffAt_axisFoot h3).contMDiffWithinAt
    mapsTo := fun y hy => by
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 (interior_subset hy)
      have h3 : ((p.1.re : ℂ), (0 : ℝ)).1.im ^ 2 + ((p.1.re : ℂ), (0 : ℝ)).2 ^ 2 ≤ η ^ 2 := by
        simp [sq_nonneg]
      rw [hfoot j ((hK p hp hp').self_of_nhds.1 j).1]
      exact ⟨hK3 (p := (p.1.re, 0)) hp h3,
        (((hK (p.1.re, 0) hp h3).self_of_nhds.2 j).2 0).1.2 ⟨ofReal_im _, rfl⟩⟩
    eq_self := fun y hy h0 => by
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 (interior_subset hy)
      have h3 := (((hK p hp hp').self_of_nhds.2 j).2 0).1.1 h0
      rw [hfoot j ((hK p hp hp').self_of_nhds.1 j).1]
      exact congrArg (φ j) (Prod.ext (Complex.ext rfl h3.1.symm) h3.2.symm)
    mfderiv_apply := fun t y hy h => by
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 (interior_subset hy)
      have h3 : ((p.1.re : ℂ), (0 : ℝ)).1.im ^ 2 + ((p.1.re : ℂ), (0 : ℝ)).2 ^ 2 ≤ η ^ 2 := by
        simp [sq_nonneg]
      have h4 := (hK p hp hp').self_of_nhds.1 j
      have h5 := (hK (p.1.re, 0) hp h3).self_of_nhds.1 j
      have h6 := h4.1
      rw [(N.isScaled j).source_eq] at h6
      exact mfderiv_axisFoot (hf j) hμ h4.2.2.2.2.2.1.2 h5.2.2.2.2.2.1.2 h6 h4.2.2.2.2.1
        h5.2.2.2.2.1 t h
    apply_normalVector := fun y hy h0 w => by
      obtain ⟨j, p, rfl, hp, hp'⟩ := hK2 (interior_subset hy)
      exact (((hK p hp hp').self_of_nhds.2 j).2 0).2 h0 w }

end

end SeibergWitten.HeegaardPlug.AlignedField
