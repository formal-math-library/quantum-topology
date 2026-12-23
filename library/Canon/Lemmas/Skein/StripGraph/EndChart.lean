/-
Coordinates of a surface at a point where a strip of a banded graph enters a disc.
-/
import Canon.Lemmas.Skein.StripGraph.Cells
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coordinates at the end of a strip

The end of a strip is a regular smooth arc of the surface.  At an inner point of it there are
coordinates, centred at the point, in which the open strip is the left half plane and the open
disc of the vertex the right one.

The coordinates are the inverse of `z ↦ g (s + z.im) + z.re · i g' (s)` for the end `g` read in a
chart.  Near the point the boundaries of the two cells lie on the end: for the strip this is
injectivity, for the disc it is monotonicity of the argument along the end, read on the circle.

## Main results

* `Skein.exists_smooth_localInverse`: a smooth map of `ℂ` with invertible derivative at a point
  has a smooth local inverse there.
* `Skein.StripGraph.exists_endChart`: the coordinates at an end.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Skein

/-- A smooth map of the plane with an invertible derivative at a point is, near the point, a
diffeomorphism onto an open set. -/
theorem exists_smooth_localInverse {Ψ : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΨ : ContDiffOn ℝ ∞ Ψ Ω) {a : ℂ} (ha : a ∈ Ω) {L : ℂ ≃L[ℝ] ℂ}
    (hL : HasFDerivAt Ψ (L : ℂ →L[ℝ] ℂ) a) :
    ∃ G : OpenPartialHomeomorph ℂ ℂ, a ∈ G.source ∧ G.source ⊆ Ω ∧ (∀ z, G z = Ψ z) ∧
      ContDiffOn ℝ ∞ G.symm G.target := by
  have hat : ContDiffAt ℝ ∞ Ψ a := hΨ.contDiffAt (hΩ.mem_nhds ha)
  set G₀ := hat.toOpenPartialHomeomorph Ψ hL (by simp)
  have hΩ' : IsOpen (Ω ∩ fderiv ℝ Ψ ⁻¹' range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)) :=
    (hΨ.continuousOn_fderiv_of_isOpen hΩ (by simp)).isOpen_inter_preimage hΩ
      ContinuousLinearEquiv.isOpen
  refine ⟨G₀.restrOpen _ hΩ', ?_, fun z hz => hz.2.1, fun z => rfl, fun w hw => ?_⟩
  · exact ⟨hat.mem_toOpenPartialHomeomorph_source hL (by simp), ha, L, hL.fderiv.symm⟩
  · have hz : (G₀.restrOpen _ hΩ').symm w ∈ (G₀.restrOpen _ hΩ').source :=
      (G₀.restrOpen _ hΩ').map_target hw
    obtain ⟨-, hzΩ, L', hL'⟩ := hz
    have hd : ContDiffAt ℝ ∞ Ψ ((G₀.restrOpen _ hΩ').symm w) := hΨ.contDiffAt (hΩ.mem_nhds hzΩ)
    have hf := (hd.differentiableAt (by simp)).hasFDerivAt
    rw [← hL'] at hf
    exact ((G₀.restrOpen _ hΩ').contDiffAt_symm hw hf hd).contDiffWithinAt

namespace StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} (G : StripGraph F nV nE)

/-- Near an inner point of the end of a strip, the boundary of the strip is that end. -/
theorem exists_nhds_strip_frontier [T2Space F] (e : Fin nE) (b : Bool) {s₀ a : ℝ}
    (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) (ha : 0 < a) :
    ∃ W : Set F, IsOpen W ∧ G.strip e (if b then 1 else 0, s₀) ∈ W ∧
      ∀ x ∈ W, x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) →
        x ∉ G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) →
          ∃ s, |s - s₀| < a ∧ G.strip e (if b then 1 else 0, s) = x := by
  set β : ℝ := if b then 1 else 0
  obtain ⟨hlo, hhi⟩ := hs₀
  set d := min a (min (s₀ + 1) (1 - s₀))
  have hd : 0 < d := lt_min ha (lt_min (by linarith) (by linarith))
  set Ω : Set (ℝ × ℝ) := ball β (1 / 2) ×ˢ ball s₀ d
  set R : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc (-1) 1) ∩ (Ioo 0 1 ×ˢ Ioo (-1) 1)ᶜ ∩ Ωᶜ
  have hR : IsCompact R :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl).inter_right
      (isOpen_ball.prod isOpen_ball).isClosed_compl
  have hRsub : R ⊆ Icc 0 1 ×ˢ Icc (-1) 1 := fun q hq => hq.1.1
  refine ⟨(G.strip e '' R)ᶜ,
    (hR.image_of_continuousOn ((G.contMDiffOn_strip e).continuousOn.mono hRsub)).isClosed.isOpen_compl,
    ?_, ?_⟩
  · rintro ⟨q, hq, hqp⟩
    have hq' := (G.strip_injective e e q (hRsub hq) (β, s₀)
      ⟨by cases b <;> simp [β], hlo.le, hhi.le⟩ hqp).2
    exact hq.2 (hq' ▸ ⟨mem_ball_self (by norm_num), mem_ball_self hd⟩)
  · rintro x hxW ⟨q, hq, rfl⟩ hxo
    have hqΩ : q ∈ Ω := by
      by_contra h
      exact hxW ⟨q, ⟨⟨hq, fun ho => hxo ⟨q, ho, rfl⟩⟩, h⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hqΩ
    rw [mem_ball, Real.dist_eq] at h1 h2
    have h3 : |q.2 - s₀| < a := h2.trans_le (min_le_left _ _)
    have h4 : q.2 ∈ Ioo (-1 : ℝ) 1 := by
      have h5 := h2.trans_le (min_le_right a (min (s₀ + 1) (1 - s₀)))
      obtain ⟨h6, h7⟩ := abs_lt.1 h5
      constructor <;> linarith [min_le_left (s₀ + 1) (1 - s₀), min_le_right (s₀ + 1) (1 - s₀)]
    have h5 : q.1 = 0 ∨ q.1 = 1 := by
      by_contra hne
      push Not at hne
      exact hxo ⟨q, ⟨⟨lt_of_le_of_ne hq.1.1 (Ne.symm hne.1), lt_of_le_of_ne hq.1.2 hne.2⟩, h4⟩,
        rfl⟩
    have h6 : q.1 = β := by
      obtain ⟨h7, h8⟩ := abs_lt.1 h1
      cases b <;> simp only [β, Bool.false_eq_true, if_true, if_false] at h7 h8 ⊢ <;>
        rcases h5 with h5 | h5 <;> linarith
    exact ⟨q.2, h3, by rw [← h6]⟩

/-- Near an inner point of the end of a strip, the boundary of the disc of the vertex is that
end. -/
theorem exists_nhds_disc_frontier [T2Space F] (e : Fin nE) (b : Bool) {φ : ℂ → F}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1))
    (him : φ '' closedBall 0 1 = G.disc (G.ends e b))
    (hd : ∀ e, Disjoint (φ '' ball 0 1) (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) {s₀ a : ℝ}
    (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) (ha : 0 < a) :
    ∃ W : Set F, IsOpen W ∧ G.strip e (if b then 1 else 0, s₀) ∈ W ∧
      ∀ x ∈ W, x ∈ φ '' closedBall 0 1 → x ∉ φ '' ball 0 1 →
        ∃ s, |s - s₀| < a ∧ G.strip e (if b then 1 else 0, s) = x := by
  set β : ℝ := if b then 1 else 0
  set σ : ℝ → F := fun s => G.strip e (β, s)
  set χ := Function.invFunOn φ (closedBall (0 : ℂ) 1)
  obtain ⟨hlo, hhi⟩ := hs₀
  have hpar : ∀ s ∈ Icc (-1 : ℝ) 1, (β, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by cases b <;> simp [β], hs⟩
  have hσD : ∀ s ∈ Icc (-1 : ℝ) 1, σ s ∈ φ '' closedBall 0 1 := fun s hs =>
    him ▸ G.strip_end_mem_disc e b hs
  have hσ1 : ∀ s ∈ Icc (-1 : ℝ) 1, ‖χ (σ s)‖ = 1 := fun s hs =>
    G.norm_invFunOn_eq_one him hd (him ▸ hσD s hs) (mem_image_of_mem _ (hpar s hs))
  have hχc : ContinuousOn χ (φ '' closedBall 0 1) :=
    Jordan.continuousOn_invFunOn (isCompact_closedBall 0 1) hφ hinj
  set p := σ s₀
  have hs₀' : s₀ ∈ Icc (-1 : ℝ) 1 := ⟨hlo.le, hhi.le⟩
  have hu : χ p ≠ 0 := by rw [← norm_ne_zero_iff, hσ1 s₀ hs₀']; exact one_ne_zero
  set θ : F → ℝ := fun x => (χ x / χ p).arg
  have hone : χ p / χ p ∈ Complex.slitPlane := by rw [div_self hu]; exact Complex.one_mem_slitPlane
  have hθc : ∀ x ∈ φ '' closedBall 0 1, χ x / χ p ∈ Complex.slitPlane →
      ContinuousWithinAt θ (φ '' closedBall 0 1) x := fun x hx hslit =>
    (Complex.continuousAt_arg hslit).comp_continuousWithinAt (f := fun x => χ x / χ p)
      ((hχc x hx).div_const _)
  have hθ0 : θ p = 0 := by simp [θ]
  -- an interval along which the argument is continuous
  have hσc : ContinuousOn σ (Icc (-1) 1) :=
    (G.contMDiffOn_strip e).continuousOn.comp (by fun_prop) hpar
  have hχσ : ContinuousOn (fun s => χ (σ s) / χ p) (Icc (-1) 1) :=
    (hχc.comp hσc hσD).div_const _
  obtain ⟨d, hd0, hdlo, hdhi, hda, hslit⟩ : ∃ d > 0, -1 ≤ s₀ - d ∧ s₀ + d ≤ 1 ∧ d < a ∧
      ∀ s ∈ Icc (s₀ - d) (s₀ + d), χ (σ s) / χ p ∈ Complex.slitPlane := by
    have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 s₀ := Icc_mem_nhds hlo hhi
    obtain ⟨d, hd, hball⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem hnhds (((hχσ s₀ hs₀').continuousAt hnhds).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hone)))
    refine ⟨min d (a / 2), lt_min hd (by linarith), ?_, ?_,
      (min_le_right _ _).trans_lt (by linarith), fun s hs => ?_⟩
    · have h := (hball (by simp [abs_of_pos hd] : s₀ - d ∈ closedBall s₀ d)).1.1
      linarith [min_le_left d (a / 2)]
    · have h := (hball (by simp [abs_of_pos hd] : s₀ + d ∈ closedBall s₀ d)).1.2
      linarith [min_le_left d (a / 2)]
    · refine (hball ?_).2
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hs.1, hs.2, min_le_left d (a / 2)]
  set J := Icc (s₀ - d) (s₀ + d)
  have hJ : J ⊆ Icc (-1) 1 := Icc_subset_Icc hdlo hdhi
  have hTc : ContinuousOn (fun s => θ (σ s)) J := fun s hs =>
    (hθc _ (hσD s (hJ hs)) (hslit s hs)).comp (hσc.mono hJ s hs) fun t ht => hσD t (hJ ht)
  have heq : ∀ x ∈ φ '' closedBall 0 1, ∀ y ∈ φ '' closedBall 0 1, ‖χ x‖ = 1 → ‖χ y‖ = 1 →
      θ x = θ y → x = y := by
    intro x hx y hy hx1 hy1 hxy
    have h : χ x / χ p = χ y / χ p := by
      rw [← Complex.norm_mul_exp_arg_mul_I (χ x / χ p),
        ← Complex.norm_mul_exp_arg_mul_I (χ y / χ p), norm_div, norm_div, hx1, hy1]
      congr 3
      exact congrArg _ hxy
    rw [← Function.invFunOn_eq hx, ← Function.invFunOn_eq hy]
    exact congrArg φ ((div_left_inj' hu).1 h)
  have hTi : InjOn (fun s => θ (σ s)) J := fun s hs t ht h => by
    have := (G.strip_injective e e _ (hpar s (hJ hs)) _ (hpar t (hJ ht))
      (heq _ (hσD s (hJ hs)) _ (hσD t (hJ ht)) (hσ1 s (hJ hs)) (hσ1 t (hJ ht)) h)).2
    exact (Prod.ext_iff.1 this).2
  have hs₀J : s₀ ∈ J := ⟨by linarith, by linarith⟩
  have hl : s₀ - d ∈ J := ⟨le_rfl, by linarith⟩
  have hr : s₀ + d ∈ J := ⟨by linarith, le_rfl⟩
  -- the arguments cover an interval around zero
  obtain ⟨η, hη, hcover⟩ : ∃ η > 0, ∀ y, |y| < η → ∃ s ∈ J, θ (σ s) = y := by
    rcases hTc.strictMonoOn_of_injOn_Icc' (by linarith) hTi with hm | hm
    · have h1 : θ (σ (s₀ - d)) < 0 := hθ0 ▸ hm hl hs₀J (by linarith)
      have h2 : 0 < θ (σ (s₀ + d)) := hθ0 ▸ hm hs₀J hr (by linarith)
      refine ⟨min (-θ (σ (s₀ - d))) (θ (σ (s₀ + d))), lt_min (neg_pos.2 h1) h2, fun y hy => ?_⟩
      obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
      exact intermediate_value_Icc (by linarith) hTc
        ⟨by linarith [min_le_left (-θ (σ (s₀ - d))) (θ (σ (s₀ + d)))],
          by linarith [min_le_right (-θ (σ (s₀ - d))) (θ (σ (s₀ + d)))]⟩
    · have h1 : 0 < θ (σ (s₀ - d)) := hθ0 ▸ hm hl hs₀J (by linarith)
      have h2 : θ (σ (s₀ + d)) < 0 := hθ0 ▸ hm hs₀J hr (by linarith)
      refine ⟨min (θ (σ (s₀ - d))) (-θ (σ (s₀ + d))), lt_min h1 (neg_pos.2 h2), fun y hy => ?_⟩
      obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
      exact intermediate_value_Icc' (by linarith) hTc
        ⟨by linarith [min_le_right (θ (σ (s₀ - d))) (-θ (σ (s₀ + d)))],
          by linarith [min_le_left (θ (σ (s₀ - d))) (-θ (σ (s₀ + d)))]⟩
  have hpD : p ∈ φ '' closedBall 0 1 := hσD s₀ hs₀'
  obtain ⟨W, hW, hpW, hWsub⟩ : ∃ W : Set F, IsOpen W ∧ p ∈ W ∧
      W ∩ φ '' closedBall 0 1 ⊆ θ ⁻¹' ball 0 η := by
    refine mem_nhdsWithin.1 ((hθc p hpD hone).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds ?_))
    simpa [hθ0] using hη
  refine ⟨W, hW, hpW, fun x hxW hxD hxo => ?_⟩
  have hy : |θ x| < η := by simpa using hWsub ⟨hxW, hxD⟩
  obtain ⟨s, hs, hsx⟩ := hcover _ hy
  have hx1 : ‖χ x‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 (Function.invFunOn_mem hxD)) (not_lt.1 fun h => ?_)
    exact hxo ⟨χ x, mem_ball_zero_iff.2 h, Function.invFunOn_eq hxD⟩
  refine ⟨s, ?_, heq _ (hσD s (hJ hs)) x hxD (hσ1 s (hJ hs)) hx1 hsx⟩
  rw [abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- The end of a strip read in smooth coordinates is a regular curve. -/
theorem deriv_end_ne_zero (e : Fin nE) (b : Bool) {c : OpenPartialHomeomorph F ℂ}
    (hc' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ c.symm c.target) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1)
    (hp : G.strip e (if b then 1 else 0, s₀) ∈ c.source)
    (hd : DifferentiableAt ℝ (fun s => c (G.strip e (if b then 1 else 0, s))) s₀) :
    deriv (fun s => c (G.strip e (if b then 1 else 0, s))) s₀ ≠ 0 := by
  set β : ℝ := if b then 1 else 0
  set g : ℝ → ℂ := fun s => c (G.strip e (β, s))
  intro h0
  have hpar : ∀ s ∈ Ioo (-1 : ℝ) 1, (β, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by cases b <;> simp [β], Ioo_subset_Icc_self hs⟩
  have hk : HasFDerivAt (fun s : ℝ => (β, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) s₀ :=
    (hasFDerivAt_const β s₀).prodMk (hasFDerivAt_id s₀)
  -- the derivative of the end
  have hstrip := ((G.contMDiffOn_strip e (β, s₀) (hpar s₀ hs₀)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s => G.strip e (β, s)) (Ioo (-1) 1) s₀ _ :=
    hstrip.comp s₀ hk.hasMFDerivAt.hasMFDerivWithinAt hpar
  have h2 := h1.hasMFDerivAt (isOpen_Ioo.mem_nhds hs₀)
  -- it vanishes
  have hg0 : HasFDerivAt g (0 : ℝ →L[ℝ] ℂ) s₀ := by
    have := hd.hasDerivAt
    rw [h0] at this
    simpa using this.hasFDerivAt
  have hsym : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) c.symm (g s₀) :=
    (hc'.contMDiffAt (c.open_target.mem_nhds (c.map_source hp))).mdifferentiableAt (by simp)
  have h3 := hsym.hasMFDerivAt.comp s₀ hg0.hasMFDerivAt
  have heq : (fun s => G.strip e (β, s)) =ᶠ[𝓝 s₀] (c.symm ∘ g) := by
    filter_upwards [h2.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with s hs
    exact (c.left_inv hs).symm
  have h4 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq heq) h2
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (G.strip e) (Icc 0 1 ×ˢ Icc (-1) 1) (β, s₀)
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c.symm (g s₀)
  have h5 : B.comp (0 : ℝ →L[ℝ] ℂ) = A.comp (ContinuousLinearMap.inr ℝ ℝ ℝ) := h4
  have h6 : A (0, 1) = 0 := by simpa using (DFunLike.congr_fun h5 1).symm
  have h7 : ((0, 1) : ℝ × ℝ) = 0 :=
    G.mfderivWithin_strip_injective e _ (hpar s₀ hs₀) (h6.trans A.map_zero.symm)
  simp at h7

variable [IsManifold (𝓡 2) ∞ F]

/-- **Coordinates at an end.**  At an inner point of an end of a strip there are smooth
coordinates in which the open strip is the left half plane and the open disc of the vertex the
right one. -/
theorem exists_endChart [T2Space F] (e : Fin nE) (b : Bool) {φ : ℂ → F}
    (hφ : ContinuousOn φ (closedBall 0 1)) (hinj : InjOn φ (closedBall 0 1))
    (him : φ '' closedBall 0 1 = G.disc (G.ends e b))
    (hd : ∀ e, Disjoint (φ '' ball 0 1) (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1) :
    ∃ E : OpenPartialHomeomorph F ℂ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target ∧ (0 : ℂ) ∈ E.target ∧
      E.symm 0 = G.strip e (if b then 1 else 0, s₀) ∧
      ∀ z ∈ E.target, (E.symm z ∈ G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ↔ z.re < 0) ∧
        (E.symm z ∈ φ '' ball 0 1 ↔ 0 < z.re) := by
  set β : ℝ := if b then 1 else 0 with hβ
  set σ : ℝ → F := fun s => G.strip e (β, s)
  set p := σ s₀
  set K := G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)
  set Ko := G.strip e '' (Ioo 0 1 ×ˢ Ioo (-1) 1)
  set Do := φ '' ball 0 1
  have hpar : ∀ s ∈ Ioo (-1 : ℝ) 1, (β, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by cases b <;> simp [β], Ioo_subset_Icc_self hs⟩
  -- a chart at the point
  let ι : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set c : OpenPartialHomeomorph F ℂ :=
    (chartAt (EuclideanSpace ℝ (Fin 2)) p).transHomeomorph ι.symm.toHomeomorph
  have hpc : p ∈ c.source := mem_chart_source _ p
  have hc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ c c.source :=
    ι.symm.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := p))
  have hc' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ c.symm c.target :=
    (contMDiffOn_chart_symm (x := p)).comp ι.contDiff.contMDiff.contMDiffOn fun z hz => hz
  -- the end read in the chart
  set I₀ := Ioo (-1 : ℝ) 1 ∩ σ ⁻¹' c.source
  have hσs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ σ (Ioo (-1) 1) :=
    (G.contMDiffOn_strip e).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn hpar
  have hI₀ : IsOpen I₀ := hσs.continuousOn.isOpen_inter_preimage isOpen_Ioo c.open_source
  set g : ℝ → ℂ := fun s => c (σ s)
  have hg : ContDiffOn ℝ ∞ g I₀ :=
    contMDiffOn_iff_contDiffOn.1 (hc.comp (hσs.mono inter_subset_left) fun s hs => hs.2)
  have hs₀I : s₀ ∈ I₀ := ⟨hs₀, hpc⟩
  have hgd : HasDerivAt g (deriv g s₀) s₀ :=
    ((hg.contDiffAt (hI₀.mem_nhds hs₀I)).differentiableAt (by simp)).hasDerivAt
  set d := deriv g s₀ with hd_def
  have hd0 : Complex.I * d ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (G.deriv_end_ne_zero e b hc' hs₀ hpc hgd.differentiableAt)
  -- the map to invert
  set Ψ : ℂ → ℂ := fun z => g (s₀ + z.im) + z.re • (Complex.I * d)
  set Ω : Set ℂ := (fun z : ℂ => s₀ + z.im) ⁻¹' I₀
  have hΩ : IsOpen Ω := hI₀.preimage (by fun_prop)
  have hΨ : ContDiffOn ℝ ∞ Ψ Ω :=
    (hg.comp (contDiff_const.add Complex.imCLM.contDiff).contDiffOn fun z hz => hz).add
      (Complex.reCLM.contDiff.smul contDiff_const).contDiffOn
  let L : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans
    ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd0)).restrictScalars ℝ)
  have hL : HasFDerivAt Ψ (L : ℂ →L[ℝ] ℂ) 0 := by
    have h1 : HasFDerivAt (fun z : ℂ => s₀ + z.im) Complex.imCLM 0 :=
      Complex.imCLM.hasFDerivAt.const_add s₀
    have h2 : HasDerivAt g d (s₀ + (0 : ℂ).im) := by simpa using hgd
    refine ((h2.hasFDerivAt.comp (0 : ℂ) h1).add
      (Complex.reCLM.hasFDerivAt.smul_const (Complex.I * d))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun z => ?_
    simp [L, Complex.ext_iff]
    constructor <;> ring
  obtain ⟨H, h0H, hHΩ, hHΨ, hHs⟩ :=
    exists_smooth_localInverse hΩ hΨ (by simpa [Ω] using hs₀I) hL
  set E₀ := c.trans H.symm
  have hsym : ∀ z, E₀.symm z = c.symm (Ψ z) := fun z => congrArg c.symm (hHΨ z)
  have htgt : ∀ z, z ∈ E₀.target ↔ z ∈ H.source ∧ Ψ z ∈ c.target := fun z => by
    simp [E₀, hHΨ]
  have hE₀0 : (0 : ℂ) ∈ E₀.target ∧ E₀.symm 0 = p := by
    have h : Ψ 0 = c p := by simp [Ψ, g, p]
    exact ⟨(htgt 0).2 ⟨h0H, h ▸ c.map_source hpc⟩, by rw [hsym, h, c.left_inv hpc]⟩
  have haxis : ∀ z ∈ E₀.target, z.re = 0 → E₀.symm z = σ (s₀ + z.im) := by
    intro z hz hre
    have h := hHΩ ((htgt z).1 hz).1
    rw [hsym, show Ψ z = c (σ (s₀ + z.im)) by simp [Ψ, g, hre], c.left_inv h.2]
  obtain ⟨ρ₀, hρ₀, hρ₀sub⟩ := Metric.mem_nhds_iff.1 (E₀.open_target.mem_nhds hE₀0.1)
  obtain ⟨W₁, hW₁, hpW₁, hW₁K⟩ := G.exists_nhds_strip_frontier e b hs₀ hρ₀
  obtain ⟨W₂, hW₂, hpW₂, hW₂D⟩ := G.exists_nhds_disc_frontier e b hφ hinj him hd hs₀ hρ₀
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (0 : ℂ) hρ₀)
    ((E₀.continuousAt_symm hE₀0.1).preimage_mem_nhds ((hW₁.inter hW₂).mem_nhds
      (hE₀0.2.symm ▸ ⟨hpW₁, hpW₂⟩ : E₀.symm 0 ∈ W₁ ∩ W₂))))
  set B := ball (0 : ℂ) ρ
  have hBt : B ⊆ E₀.target := fun z hz => hρ₀sub (hρsub hz).1
  have hon : ∀ z ∈ B, ∀ s, |s - s₀| < ρ₀ → σ s = E₀.symm z → z.re = 0 := by
    intro z hz s hs hσ
    have hw : ((s - s₀ : ℝ) : ℂ) * Complex.I ∈ E₀.target := hρ₀sub (mem_ball_zero_iff.2 <| by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hs)
    have h1 := haxis _ hw (by simp)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, add_sub_cancel] at h1
    rw [← E₀.symm.injOn hw (hBt hz) (h1.trans hσ)]
    simp
  have hKaxis : ∀ z ∈ B, E₀.symm z ∈ K → E₀.symm z ∉ Ko → z.re = 0 := fun z hz h1 h2 => by
    obtain ⟨s, hs, hsx⟩ := hW₁K _ (hρsub hz).2.1 h1 h2
    exact hon z hz s hs hsx
  have hDaxis : ∀ z ∈ B, E₀.symm z ∈ φ '' closedBall 0 1 → E₀.symm z ∉ Do → z.re = 0 :=
    fun z hz h1 h2 => by
      obtain ⟨s, hs, hsx⟩ := hW₂D _ (hρsub hz).2.2 h1 h2
      exact hon z hz s hs hsx
  obtain ⟨ψ, hψ, hψi, hψK, hψo⟩ := G.exists_strip_param e
  have hKo : IsOpen Ko := by
    have h := isOpen_image_ball hψ hψi
    rwa [hψo] at h
  have hDo : IsOpen Do := isOpen_image_ball hφ hinj
  have hKcl : IsClosed K := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (G.contMDiffOn_strip e).continuousOn).isClosed
  have hDcl : IsClosed (φ '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hφ).isClosed
  have hKoK : Ko ⊆ K := image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hsep : ∀ x ∈ Do, x ∉ K := fun x hx => Set.disjoint_left.1 (hd e) hx
  have hax : ∀ z ∈ B, z.re = 0 → E₀.symm z ∉ Ko ∧ E₀.symm z ∉ Do := by
    intro z hz hre
    have hs := (hHΩ ((htgt z).1 (hBt hz)).1).1
    rw [haxis z (hBt hz) hre]
    refine ⟨?_, fun h => hsep _ h (mem_image_of_mem _ (hpar _ hs))⟩
    rintro ⟨q, hq, hqx⟩
    have h := (G.strip_injective e e q (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq) _
      (hpar _ hs) hqx).2
    have h1 := hq.1
    rw [h] at h1
    cases b <;> simp [β] at h1
  -- the two half discs
  let H₁ : Set ℂ := B ∩ {z | 0 < z.re}
  let H₂ : Set ℂ := B ∩ {z | z.re < 0}
  have hpre : ∀ S : Set ℂ, S ⊆ B → Convex ℝ S → IsPreconnected (E₀.symm '' S) := fun S hS hSc =>
    hSc.isPreconnected.image _ (E₀.continuousOn_symm.mono (hS.trans hBt))
  have hH₁ : IsPreconnected (E₀.symm '' H₁) := hpre _ inter_subset_left
    ((convex_ball _ _).inter (convex_halfSpace_re_gt 0))
  have hH₂ : IsPreconnected (E₀.symm '' H₂) := hpre _ inter_subset_left
    ((convex_ball _ _).inter (convex_halfSpace_re_lt 0))
  have hdicho : ∀ S : Set ℂ, S ⊆ B → (∀ z ∈ S, z.re ≠ 0) → IsPreconnected (E₀.symm '' S) →
      (E₀.symm '' S ⊆ Ko ∨ E₀.symm '' S ⊆ Kᶜ) ∧
        (E₀.symm '' S ⊆ Do ∨ E₀.symm '' S ⊆ (φ '' closedBall 0 1)ᶜ) := by
    intro S hS hne hSp
    constructor
    · refine hSp.subset_or_subset hKo hKcl.isOpen_compl
        (Set.disjoint_left.2 fun x hx hx' => hx' (hKoK hx)) ?_
      rintro _ ⟨z, hz, rfl⟩
      by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      exact hne z hz (hKaxis z (hS hz) h.2 h.1)
    · refine hSp.subset_or_subset hDo hDcl.isOpen_compl
        (Set.disjoint_left.2 fun x hx hx' => hx' (image_mono ball_subset_closedBall hx)) ?_
      rintro _ ⟨z, hz, rfl⟩
      by_contra h
      simp only [mem_union, mem_compl_iff, not_or, not_not] at h
      exact hne z hz (hDaxis z (hS hz) h.2 h.1)
  have hd₁ := hdicho H₁ inter_subset_left (fun z hz => hz.2.ne') hH₁
  have hd₂ := hdicho H₂ inter_subset_left (fun z hz => hz.2.ne) hH₂
  -- each open cell comes to the point
  have hBopen : IsOpen (E₀.symm '' B) :=
    E₀.symm.isOpen_image_of_subset_source isOpen_ball hBt
  have hpB : p ∈ E₀.symm '' B := ⟨0, mem_ball_self hρ, hE₀0.2⟩
  have hclK : p ∈ closure Ko := by
    refine ((G.contMDiffOn_strip e).continuousOn _ (hpar s₀ hs₀)).mono
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) |>.mem_closure_image ?_
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioo (by norm_num)]
    exact hpar s₀ hs₀
  have hpD : p ∈ φ '' closedBall 0 1 :=
    him ▸ G.strip_end_mem_disc e b (Ioo_subset_Icc_self hs₀)
  have hclD : p ∈ closure Do := by
    obtain ⟨z, hz, hzp⟩ := hpD
    rw [← hzp]
    exact ((hφ z hz).mono ball_subset_closedBall).mem_closure_image
      (by rw [closure_ball _ one_ne_zero]; exact hz)
  obtain ⟨x, ⟨zK, hzK, rfl⟩, hxK⟩ := mem_closure_iff.1 hclK _ hBopen hpB
  obtain ⟨x, ⟨zD, hzD, rfl⟩, hxD⟩ := mem_closure_iff.1 hclD _ hBopen hpB
  have hnotboth : ¬ (E₀.symm '' H₁ ⊆ Ko ∧ E₀.symm '' H₂ ⊆ Ko) := by
    rintro ⟨h1, h2⟩
    have hsub : E₀.symm '' B ⊆ ψ '' closedBall 0 1 := by
      rw [hψK]
      rintro _ ⟨z, hz, rfl⟩
      rcases lt_trichotomy z.re 0 with h | h | h
      · exact hKoK (h2 ⟨z, ⟨hz, h⟩, rfl⟩)
      · rw [haxis z (hBt hz) h]
        exact mem_image_of_mem _ (hpar _ (hHΩ ((htgt z).1 (hBt hz)).1).1)
      · exact hKoK (h1 ⟨z, ⟨hz, h⟩, rfl⟩)
    have h := subset_image_ball_of_isOpen hψ hψi hBopen hsub ⟨0, mem_ball_self hρ, rfl⟩
    rw [hψo] at h
    exact (hax 0 (mem_ball_self hρ) rfl).1 h
  -- the strip is on one side, the disc on the other
  obtain ⟨ε, hε, hside⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ z ∈ B,
      (E₀.symm z ∈ Ko ↔ ε * z.re < 0) ∧ (E₀.symm z ∈ Do ↔ 0 < ε * z.re) := by
    have key : ∀ (Hs Ht : Set ℂ), E₀.symm '' Hs ⊆ Ko →
        (E₀.symm '' Ht ⊆ Kᶜ) → (E₀.symm '' Ht ⊆ Do ∨ E₀.symm '' Ht ⊆ (φ '' closedBall 0 1)ᶜ) →
        (∀ z ∈ B, z.re ≠ 0 → z ∈ Hs ∨ z ∈ Ht) → E₀.symm '' Ht ⊆ Do := by
      intro Hs Ht hs ht htD hcov
      refine htD.resolve_right fun h => ?_
      rcases hcov zD hzD fun h0 => (hax zD hzD h0).2 hxD with h' | h'
      · exact hsep _ hxD (hKoK (hs ⟨zD, h', rfl⟩))
      · exact h ⟨zD, h', rfl⟩ (image_mono ball_subset_closedBall hxD)
    rcases hd₁.1 with h1 | h1
    · have h2 : E₀.symm '' H₂ ⊆ Kᶜ := hd₂.1.resolve_left fun h => hnotboth ⟨h1, h⟩
      have h2D := key H₁ H₂ h1 h2 hd₂.2 fun z hz hne =>
        hne.lt_or_gt.elim (fun h => Or.inr ⟨hz, h⟩) fun h => Or.inl ⟨hz, h⟩
      refine ⟨-1, Or.inr rfl, fun z hz => ?_⟩
      simp only [neg_mul, one_mul, neg_lt_zero, neg_pos]
      rcases lt_trichotomy z.re 0 with h | h | h
      · exact ⟨iff_of_false (fun h' => h2 ⟨z, ⟨hz, h⟩, rfl⟩ (hKoK h')) h.not_gt,
          iff_of_true (h2D ⟨z, ⟨hz, h⟩, rfl⟩) h⟩
      · exact ⟨iff_of_false (hax z hz h).1 h.not_gt, iff_of_false (hax z hz h).2 h.not_lt⟩
      · exact ⟨iff_of_true (h1 ⟨z, ⟨hz, h⟩, rfl⟩) h,
          iff_of_false (fun h' => hsep _ h' (hKoK (h1 ⟨z, ⟨hz, h⟩, rfl⟩))) h.not_gt⟩
    · have h2 : E₀.symm '' H₂ ⊆ Ko := hd₂.1.resolve_right fun h2 => by
        rcases lt_trichotomy zK.re 0 with h | h | h
        · exact h2 ⟨zK, ⟨hzK, h⟩, rfl⟩ (hKoK hxK)
        · exact (hax zK hzK h).1 hxK
        · exact h1 ⟨zK, ⟨hzK, h⟩, rfl⟩ (hKoK hxK)
      have h1D := key H₂ H₁ h2 h1 hd₁.2 fun z hz hne =>
        hne.lt_or_gt.elim (fun h => Or.inl ⟨hz, h⟩) fun h => Or.inr ⟨hz, h⟩
      refine ⟨1, Or.inl rfl, fun z hz => ?_⟩
      rw [one_mul]
      rcases lt_trichotomy z.re 0 with h | h | h
      · exact ⟨iff_of_true (h2 ⟨z, ⟨hz, h⟩, rfl⟩) h,
          iff_of_false (fun h' => hsep _ h' (hKoK (h2 ⟨z, ⟨hz, h⟩, rfl⟩))) h.not_gt⟩
      · exact ⟨iff_of_false (hax z hz h).1 h.not_lt, iff_of_false (hax z hz h).2 h.not_gt⟩
      · exact ⟨iff_of_false (fun h' => h1 ⟨z, ⟨hz, h⟩, rfl⟩ (hKoK h')) h.not_gt,
          iff_of_true (h1D ⟨z, ⟨hz, h⟩, rfl⟩) h⟩
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεinv : ε⁻¹ = ε := by rcases hε with rfl | rfl <;> norm_num
  let M : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 ε hεne)
  set E := ((E₀.symm.restrOpen B isOpen_ball).symm).transHomeomorph M.toHomeomorph
  have hE₀ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E₀ E₀.source :=
    (contMDiffOn_iff_contDiffOn.2 hHs).comp (hc.mono fun x hx => hx.1) fun x hx => hx.2
  have hE₀' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E₀.symm E₀.target :=
    (hc'.comp (contMDiffOn_iff_contDiffOn.2 (hΨ.mono fun z hz => hHΩ ((htgt z).1 hz).1))
      fun z hz => ((htgt z).1 hz).2).congr fun z _ => hsym z
  have hEsymm : ∀ z, E.symm z = E₀.symm (ε • z) := fun z => by
    show E₀.symm (M.symm z) = _
    rw [show M.symm z = (Units.mk0 ε hεne)⁻¹ • z from rfl, Units.smul_def]
    simp [hεinv]
  have hEmem : ∀ z, z ∈ E.target ↔ ε • z ∈ E₀.target ∧ ε • z ∈ B := fun z => by
    rw [show E.target = M.symm ⁻¹' (E₀.target ∩ B) from rfl, mem_preimage,
      show M.symm z = (Units.mk0 ε hεne)⁻¹ • z from rfl, Units.smul_def]
    simp [hεinv]
  refine ⟨E, M.contDiff.contMDiff.comp_contMDiffOn (hE₀.mono fun x hx => hx.1),
    (hE₀'.comp (contDiff_const_smul ε).contMDiff.contMDiffOn fun z hz => ((hEmem z).1 hz).1).congr
      fun z _ => hEsymm z, (hEmem 0).2 (by simp [hE₀0.1, B, hρ]), ?_, fun z hz => ?_⟩
  · rw [hEsymm, smul_zero, hE₀0.2]
  · have h := hside _ ((hEmem z).1 hz).2
    have hre : ε * (ε • z).re = z.re := by
      rw [Complex.smul_re, smul_eq_mul, ← mul_assoc, ← sq, ← sq_abs, hεabs, one_pow, one_mul]
    rw [hre, ← hEsymm z] at h
    exact h

end StripGraph

end Skein
