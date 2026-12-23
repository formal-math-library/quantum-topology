/-
The collar of a zero of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSaddle
import Canon.Models.InvarianceOfDomain.Final
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The collar of a zero

Near the curve of a zero of a plug the lines through the pages run into the flat ball about the
zero. The angle about the axis of the ball and the area are coordinates near the curve.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_isLineSaddle_upper`,
  `SeibergWitten.HeegaardPlug.PlugField.exists_isLineSaddle_lower`: the lines near the zeros.
* `SeibergWitten.HeegaardPlug.PlugField.exists_hasCollar_upper`: zeros at which lines end.
* `SeibergWitten.HeegaardPlug.PlugField.exists_hasCollar_lower`: zeros at which lines begin.
-/

open Complex Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]

/-- In the plane `y = 0` all directions belong to lines that run into the zero, if these lines form
a closed curve. -/
theorem IsLineSaddle.mem_target {e : OpenPartialHomeomorph (S × ℝ) M}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} {O : Set S} {r : ℝ} {γ : Circle → S}
    (h : IsLineSaddle e f O (range γ) r) (hγ : Continuous γ) (hγi : Injective γ) {u : ℂ}
    (hu : ‖u‖ = 1) {R : ℝ} (hR : R ∈ Ioo 0 r) : f (saddlePoint u 0 R) ∈ e.target := by
  have hr : r / 2 ∈ Ioo 0 r := ⟨half_pos h.pos, half_lt_self h.pos⟩
  set F : Circle → M := fun u => f (saddlePoint u 0 (r / 2))
  set D : Set Circle := F ⁻¹' e.target
  have hF : Continuous F := by
    have h1 : Continuous fun u : Circle => saddlePoint u 0 (r / 2) := by
      unfold saddlePoint
      fun_prop
    refine f.continuousOn.comp_continuous h1 fun u => h.ball_subset ?_
    exact saddlePoint_mem_ball (Circle.norm_coe u) hr
      (by rw [abs_zero]; exact mul_pos h.pos (pow_pos hr.1 2))
  have hD : IsOpen D := e.open_target.preimage hF
  have h1 (u : Circle) : ∃ v : Circle, u ∈ D → γ v = (e.symm (F u)).1 := by
    by_cases hu : u ∈ D
    · obtain ⟨v, hv⟩ := h.foot_mem (Circle.norm_coe u) hr hu
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h => (hu h).elim⟩
  choose Φ hΦ using h1
  have h2 (v : Circle) : ∃ u ∈ D, Φ u = v := by
    obtain ⟨u, hu, h2⟩ := h.exists_direction (mem_range_self v)
    obtain ⟨u, rfl⟩ : ∃ v : Circle, (v : ℂ) = u := ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
    have h3 := h2 _ hr
    exact ⟨u, h3.1, hγi ((hΦ u h3.1).trans h3.2)⟩
  choose Ψ hΨD hΨ using h2
  have hΦi : InjOn Φ D := fun u hu u' hu' h3 => Circle.ext (h.direction_unique (Circle.norm_coe u)
    (Circle.norm_coe u') hr hr hu hu' ((hΦ u hu).symm.trans ((congrArg γ h3).trans (hΦ u' hu'))))
  have hΦc : ContinuousOn Φ D := by
    rw [(hγ.isClosedEmbedding hγi).isInducing.continuousOn_iff]
    refine ContinuousOn.congr (f := fun u => (e.symm (F u)).1) ?_ fun u hu => hΦ u hu
    exact continuous_fst.comp_continuousOn
      (e.continuousOn_symm.comp hF.continuousOn fun u hu => hu)
  have hΨc : Continuous Ψ := by
    refine continuous_def.2 fun V hV => ?_
    have h3 : Ψ ⁻¹' V = Φ '' (D ∩ V) := by
      ext v
      constructor
      · exact fun hv => ⟨Ψ v, ⟨hΨD v, hv⟩, hΨ v⟩
      · rintro ⟨u, hu, rfl⟩
        rw [mem_preimage, hΦi (hΨD _) hu.1 (hΨ _)]
        exact hu.2
    rw [h3]
    exact InvarianceOfDomain.isOpen_image_of_charted (E := EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin 1)) rfl (hD.inter hV)
      (hΦc.mono inter_subset_left) (hΦi.mono inter_subset_left)
  have h3 : range Ψ = D := subset_antisymm (range_subset_iff.2 hΨD) fun u hu =>
    ⟨Φ u, hΦi (hΨD _) hu (hΨ _)⟩
  have h4 : D = univ := IsClopen.eq_univ
    ⟨h3 ▸ (isCompact_range hΨc).isClosed, hD⟩ ⟨Ψ 1, hΨD 1⟩
  obtain ⟨u, rfl⟩ : ∃ v : Circle, (v : ℂ) = u := ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
  have h5 : u ∈ D := h4 ▸ mem_univ _
  exact (h.forall_foot_eq_zero hu hr h5 R hR).1

variable [IsManifold (𝓡 3) ∞ M] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **The collar of a zero**: near the curve of a zero the lines through the pages run into the flat
ball about the zero. -/
theorem PlugField.exists_hasCollar (F : PlugField o ι a b c thin T L)
    {e : OpenPartialHomeomorph (S × ℝ) M} {f : OpenPartialHomeomorph (ℂ × ℝ) M} {O : Set S} {r : ℝ}
    {γ : Circle → S} (h : IsLineSaddle e f O (range γ) r) (hγ : Continuous γ) (hγi : Injective γ)
    {σ t₀ : ℝ} (he : ∀ q ∈ e.source, (q.1, t₀ - σ * q.2) ∈ F.page.source ∧
      e q = F.page (q.1, t₀ - σ * q.2)) (hσ : σ ^ 2 = 1) (hf : F.IsFlatZero σ F.scale f)
    {w : ℝ} (hw : 0 < w) : ∃ (δ R₀ : ℝ) (P : ℂ → S), 0 < δ ∧ 0 < R₀ ∧
      F.HasCollar σ w δ R₀ f (range γ) P := by
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    norm_num at hσ
  obtain ⟨δ, R₀, hδ, hR₀, h1, h2, h3⟩ := h.exists_isCollar (σ := σ) (ρ := F.scale)
    (fun u hu R hR => h.mem_target hγ hγi hu hR) hσ0 F.scale_pos.ne' hw
  refine ⟨δ, R₀, _, hδ, hR₀, h1, fun z R hR hRR hz => ?_, fun z t hz ht => ?_⟩
  · obtain ⟨h4, s, hs, h5⟩ := h3 z R hR hRR hz
    exact ⟨h4, t₀ - σ * s, (he _ hs).1, (he _ hs).2.symm.trans h5⟩
  · set P : ℂ → S := fun z => (e.symm (f (flatPoint σ F.scale w R₀ z))).1
    set τ : ℂ → ℝ := fun z => t₀ - σ * (e.symm (f (flatPoint σ F.scale w R₀ z))).2
    have hQ (z : ℂ) (hz : |z.im| < δ) : (P z, τ z) ∈ F.page.source ∧
        F.page (P z, τ z) = f (flatPoint σ F.scale w R₀ z) :=
      ⟨(he _ (e.map_target (h2 z hz).2)).1,
        (he _ (e.map_target (h2 z hz).2)).2.symm.trans (e.right_inv (h2 z hz).2)⟩
    refine (F.extDeriv_page_eq ht (hQ z hz).1 _ _).trans ?_
    set p := flatPoint σ F.scale w R₀ z
    set A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P z, τ z)
    set B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p
    have hU : {z : ℂ | |z.im| < δ} ∈ 𝓝 z :=
      (isOpen_lt continuous_im.abs continuous_const).mem_nhds hz
    have hP : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z) :=
      ((h1.contMDiffOn.contMDiffAt hU).mdifferentiableAt (by simp)).hasMFDerivAt
    have hτ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) τ z := by
      have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
          (fun z => (e.symm (f (flatPoint σ F.scale w R₀ z))).2) z :=
        mdifferentiableAt_snd.comp z ((h.mdifferentiableAt_symm (h2 z hz).1 (h2 z hz).2).comp z
          (hasFDerivAt_flatPoint z).hasMFDerivAt.mdifferentiableAt)
      exact ((h4.differentiableAt.const_mul σ).const_sub t₀).mdifferentiableAt
    have h4 := ((F.isSmoothChart_page.eventually_contMDiffAt
      (hQ z hz).1).self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
        (hP.prodMk hτ.hasMFDerivAt)
    have h5 := ((h.isSmoothChart.eventually_contMDiffAt (h2 z hz).1).self_of_nhds.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp z (hasFDerivAt_flatPoint z).hasMFDerivAt
    have h6 : F.page ∘ (fun z => (P z, τ z)) =ᶠ[𝓝 z] f ∘ flatPoint σ F.scale w R₀ := by
      filter_upwards [hU] with z hz using (hQ z hz).2
    have h7 := hasMFDerivAt_unique h4 (h5.congr_of_eventuallyEq h6)
    set dP : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z
    set dτ : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) τ z
    have hA (u : ℂ) : A (dP u, 0) = B (u.re • (2 * π / w * I * p.1),
        σ * w / (π * F.scale ^ 2 * R₀ ^ 2) * u.im) + (-dτ u) • A (0, 1) := by
      have h8 : A (dP u, dτ u) = B (u.re • (2 * π / w * I * p.1),
          σ * w / (π * F.scale ^ 2 * R₀ ^ 2) * u.im) :=
        congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L u) h7
      rw [← h8, ← map_smul, ← map_add]
      exact congrArg A (Prod.ext (by simp) (by simp))
    have h8 := hf.extDeriv_apply hσ F.scale_pos.ne' hw.ne' hR₀.ne' (h2 z hz).1
    set θ : M → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := extDeriv (𝓡 3) F.form
    have h9 : θ (F.page (P z, τ z)) ![A (dP 1, 0), A (dP I, 0)] = 1 := by
      have hk (u : EuclideanSpace ℝ (Fin 3)) : θ (F.page (P z, τ z)) ![A (0, 1), u] = 0 :=
        F.extDeriv_page (hQ z hz).1 u
      rw [hA, hA]
      refine (apply_add_smul_of_kernel hk _ _ _ _).trans ?_
      rw [(hQ z hz).2]
      refine Eq.trans (congrArg (θ (f p)) ?_) h8
      rw [one_re, one_im, I_re, I_im, one_smul, zero_smul, mul_zero, mul_one]
      rfl
    exact h9

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]

omit [T2Space M] in
/-- The lines of the curve `b i` end at a zero, and run into the saddle there. -/
theorem PlugField.exists_isLineSaddle_upper [RiemannSurface S] (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) (i : Fin g) :
    ∃ (e : OpenPartialHomeomorph (S × ℝ) M) (O : Set S) (r : ℝ),
      IsLineSaddle e (F.upper i) O (range (b i)) r ∧ ∀ q ∈ e.source,
        (q.1, 2 - -1 * q.2) ∈ F.page.source ∧ e q = F.page (q.1, 2 - -1 * q.2) := by
  refine F.exists_isLineSaddle (t₀ := 2) hD.lt (fun j => hD.isCurveFamily_upper.continuous j) i
    (fun j hj => hD.isCurveFamily_upper.disjoint hj.symm)
    ((hD.disjoint_upper i).mono_right (image_mono (closedBall_subset_closedBall one_le_two)))
    (by norm_num) (F.isFlatZero_upper i) (fun p s hs => ?_) fun p hp => ?_
  · have h1 := abs_lt.1 hs
    simp only [F.page_source, pageDomain, mem_ofPred, mem_singleton_iff, mem_Ioo]
    constructor
    · exact fun h2 => ⟨h2.1, fun h3 => h2.2.2.2 (by linarith)⟩
    · exact fun h2 => ⟨h2.1, ⟨by linarith, by linarith⟩, fun h3 => by linarith,
        fun h3 => h2.2 (by linarith)⟩
  · refine (F.tendsto_upper i p hp).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Continuous fun s : ℝ => 2 - -1 * s := by fun_prop
      exact (h1.tendsto' 0 2 (by norm_num)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 2 - -1 * s < 2
      linarith [show s < 0 from hs]

omit [T2Space M] in
/-- The lines of the curve `a i` begin at a zero. Backwards they run into the saddle there. -/
theorem PlugField.exists_isLineSaddle_lower [RiemannSurface S] (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) (i : Fin g) :
    ∃ (e : OpenPartialHomeomorph (S × ℝ) M) (O : Set S) (r : ℝ),
      IsLineSaddle e (F.lower i) O (range (a i)) r ∧ ∀ q ∈ e.source,
        (q.1, 1 - 1 * q.2) ∈ F.page.source ∧ e q = F.page (q.1, 1 - 1 * q.2) := by
  refine F.exists_isLineSaddle (t₀ := 1) hD.lt (fun j => hD.isCurveFamily_lower.continuous j) i
    (fun j hj => hD.isCurveFamily_lower.disjoint hj.symm)
    ((hD.disjoint_lower i).mono_right (image_mono (closedBall_subset_closedBall one_le_two)))
    (by norm_num) (F.isFlatZero_lower i) (fun p s hs => ?_) fun p hp => ?_
  · have h1 := abs_lt.1 hs
    simp only [F.page_source, pageDomain, mem_ofPred, mem_singleton_iff, mem_Ioo]
    constructor
    · exact fun h2 => ⟨h2.1, fun h3 => h2.2.2.1 (by linarith)⟩
    · exact fun h2 => ⟨h2.1, ⟨by linarith, by linarith⟩, fun h3 => h2.2 (by linarith),
        fun h3 => by linarith⟩
  · refine (F.tendsto_lower i p hp).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Continuous fun s : ℝ => 1 - 1 * s := by fun_prop
      exact (h1.tendsto' 0 1 (by norm_num)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 1 < 1 - 1 * s
      linarith [show s < 0 from hs]

/-- **The collar of a zero** at which the lines of the curve `b i` end. -/
theorem PlugField.exists_hasCollar_upper [RiemannSurface S] (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) (i : Fin g) {w : ℝ} (hw : 0 < w) :
    ∃ (δ R₀ : ℝ) (P : ℂ → S), 0 < δ ∧ 0 < R₀ ∧
      F.HasCollar (-1) w δ R₀ (F.upper i) (range (b i)) P := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex _
  obtain ⟨e, O, r, h, he⟩ := F.exists_isLineSaddle_upper hD i
  exact F.exists_hasCollar h (hD.isCurveFamily_upper.continuous i)
    (hD.isCurveFamily_upper.injective i) he (by norm_num) (F.isFlatZero_upper i) hw

/-- **The collar of a zero** at which the lines of the curve `a i` begin. -/
theorem PlugField.exists_hasCollar_lower [RiemannSurface S] (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) (i : Fin g) {w : ℝ} (hw : 0 < w) :
    ∃ (δ R₀ : ℝ) (P : ℂ → S), 0 < δ ∧ 0 < R₀ ∧
      F.HasCollar 1 w δ R₀ (F.lower i) (range (a i)) P := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex _
  obtain ⟨e, O, r, h, he⟩ := F.exists_isLineSaddle_lower hD i
  exact F.exists_hasCollar h (hD.isCurveFamily_lower.continuous i)
    (hD.isCurveFamily_lower.injective i) he (by norm_num) (F.isFlatZero_lower i) hw

end SeibergWitten.HeegaardPlug
