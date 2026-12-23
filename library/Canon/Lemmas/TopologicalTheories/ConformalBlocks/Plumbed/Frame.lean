/-
The coordinates at the two points read in the frames of a glueing, and their linearisation.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Discs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Linearise

/-!
# Frames at the glued points

A frame is a map `P` of the plane into the surface with invertible differential at the origin.
The coordinate at `P 0`, read in it, has as differential a linear map of the plane, smooth in
time along a smooth path, and after a diffeomorphism of the discs supported near the origin it
is this linear map near the origin.  Two linear maps whose product is positive on each vector are
conjugate up to a positive factor.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.frameDifferential`: the differential in a frame.

## Main results

* `FarTopology.ConformalBlocks.exists_eq_mul_conj`: positive products give conjugate maps.
* `FarTopology.ConformalBlocks.PointedCurve.IsDiscFamily.exists_linearised`: the linearisation.
-/

noncomputable section

open BordismB Set Filter Metric Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

/-- **Linear maps with positive product are conjugate up to a positive factor.** -/
theorem exists_eq_mul_conj {E : Type*} [AddCommGroup E] [Module ℝ E] (L M : E →ₗ[ℝ] ℂ)
    (hL : Function.Bijective L) (h : ∀ x ≠ 0, ∃ r : ℝ, 0 < r ∧ L x * M x = r) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, M x = a * conj (L x) := by
  let e := LinearEquiv.ofBijective L hL
  let T : ℂ →ₗ[ℝ] ℂ := Complex.conjAe.toLinearMap.comp (M.comp (e.symm : ℂ →ₗ[ℝ] E))
  have hT : ∀ w ≠ 0, ∃ b : ℝ, 0 < b ∧ T w = b • w := fun w hw => by
    obtain ⟨x, rfl⟩ := hL.2 w
    obtain ⟨r, hr, hx⟩ := h x fun h0 => hw (by simp [h0])
    refine ⟨r / Complex.normSq (L x), div_pos hr (Complex.normSq_pos.2 hw), ?_⟩
    have hM : M x = r / L x := by rw [eq_div_iff hw, mul_comm, hx]
    show conj (M (e.symm (L x))) = _
    rw [show e.symm (L x) = x from e.symm_apply_apply x, hM, map_div₀, Complex.conj_ofReal,
      Complex.real_smul, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self]
    field_simp
  obtain ⟨a, ha, hTa⟩ := hT 1 one_ne_zero
  obtain ⟨b, -, hTb⟩ := hT Complex.I Complex.I_ne_zero
  obtain ⟨d, -, hTd⟩ := hT (1 + Complex.I) (by simp [Complex.ext_iff])
  rw [map_add, hTa, hTb] at hTd
  have h1 := congrArg Complex.re hTd
  have h2 := congrArg Complex.im hTd
  simp at h1 h2
  refine ⟨a, ha, fun x => ?_⟩
  have hw : ∀ w : ℂ, T w = a • w := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul, hTa, hTb, h2, ← h1]
    simp [Complex.ext_iff, mul_comm]
  have := congrArg conj (hw (L x))
  simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  rw [show e.symm (L x) = x from e.symm_apply_apply x] at this
  simpa [Complex.real_smul] using this

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- The differential at the origin of the coordinate at `i` read in the frame `P`. -/
def frameDifferential (c : PointedCurve S m) (i : PointIndex S m)
    (P : EuclideanSpace ℝ (Fin 2) → S.surface.carrier) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  fderiv ℝ (fun x => c.coord i (P x)) 0

variable {c : ℝ → PointedCurve S m} {i : PointIndex S m}
  {P : EuclideanSpace ℝ (Fin 2) → S.surface.carrier}

/-- The differential in a frame is that of the coordinate after that of the frame. -/
theorem frameDifferential_apply (c : PointedCurve S m) (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P)
    {x : S.surface.carrier} (hPx : P 0 = x) (hx : x ∈ c.coordDomain i)
    (v : EuclideanSpace ℝ (Fin 2)) :
    c.frameDifferential i P v =
      coordinateDifferential (c.coord i) x (mfderiv (𝓡 2) (𝓡 2) P 0 v) := by
  subst hPx
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (c.coord i) (P 0) :=
    ((c.contMDiffOn_coord i).contMDiffAt
      ((c.insertion.coord i).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [frameDifferential, ← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun (mfderiv_comp 0 hd (hP.mdifferentiableAt (by simp))) v

/-- The differential in a frame is bijective. -/
theorem bijective_frameDifferential (c : PointedCurve S m) (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P)
    (hb : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) P 0)) (hx : P 0 ∈ c.coordDomain i) :
    Function.Bijective (c.frameDifferential i P) := by
  have h := (bijective_coordinateDifferential_of_preservesAt (c.preservesAt_coord hx)).comp hb
  refine (funext fun v => ?_ : (c.frameDifferential i P : _ → ℂ) = _) ▸ h
  exact c.frameDifferential_apply hP rfl hx v

namespace IsDiscFamily

variable {I : Set ℝ} {V : Set S.surface.carrier} {R : ℝ} (h : IsDiscFamily c i I V R)

include h

/-- The coordinate read in a frame is smooth in time and point. -/
theorem contDiffOn_frame (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) :
    ContDiffOn ℝ ∞ (fun a : ℝ × EuclideanSpace ℝ (Fin 2) => (c a.1).coord i (P a.2))
      (I ×ˢ (P ⁻¹' V)) := by
  refine contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn.comp
    (f := fun a : ℝ × EuclideanSpace ℝ (Fin 2) => (a.1, P a.2)) ?_ fun a ha => ⟨ha.1, ha.2⟩)
  exact contDiff_fst.contMDiff.contMDiffOn.prodMk
    (hP.comp contDiff_snd.contMDiff).contMDiffOn

/-- The differential in a frame is smooth in time. -/
theorem contDiffOn_frameDifferential (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) (hP0 : P 0 ∈ V) :
    ContDiffOn ℝ ∞ (fun s => (c s).frameDifferential i P) I := by
  have ho : IsOpen (I ×ˢ (P ⁻¹' V)) :=
    h.isOpen_times.prod (h.isOpen_set.preimage hP.continuous)
  have hg := h.contDiffOn_frame hP
  have hD := hg.fderiv_of_isOpen ho (m := ∞) (by simp)
  have hs : ContDiffOn ℝ ∞ (fun s : ℝ => (s, (0 : EuclideanSpace ℝ (Fin 2)))) I :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  refine ((hD.comp hs fun s hsI => ⟨hsI, hP0⟩).clm_comp (contDiffOn_const
    (c := ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))))).congr fun s hsI => ?_
  show fderiv ℝ (fun x => (c s).coord i (P x)) 0 = _
  exact (((hg.contDiffAt (ho.mem_nhds (show (s, (0 : EuclideanSpace ℝ (Fin 2))) ∈ _ from
    ⟨hsI, hP0⟩))).differentiableAt (by simp)).hasFDerivAt.comp
    (0 : EuclideanSpace ℝ (Fin 2))
    (hasFDerivAt_prodMk_right s (0 : EuclideanSpace ℝ (Fin 2)))).fderiv

/-- **The coordinates become linear in a frame** after diffeomorphisms of the plane supported
near the origin. -/
theorem exists_linearised (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P)
    (hb : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) P 0)) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hpt : ∀ s ∈ I, (c s).point i = P 0) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ N : ℝ → ℂ → ℂ,
      Ioo (s₀ - ε) (s₀ + ε) ⊆ I ∧
      ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => N a.1 a.2) (Ioo (s₀ - ε) (s₀ + ε) ×ˢ univ) ∧
      ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε),
        Function.Bijective (N s) ∧ (∀ z, 0 < (fderiv ℝ (N s) z).det) ∧
        (∀ z, ‖N s z - z‖ ≤ ‖z‖ / 2) ∧ (∀ z, 2 * κ ≤ ‖z‖ → N s z = z) ∧
        ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ < ρ → P x ∈ V ∧
          (c s).coord i (P x) ∈ ball (0 : ℂ) R ∧ ‖(c s).frameDifferential i P x‖ ≤ κ ∧
          N s ((c s).coord i (P x)) = (c s).frameDifferential i P x := by
  have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ P 0 :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun _ => hP.contMDiffAt) hb
  have hP0 : P 0 ∈ V := by
    rw [← hpt s₀ hs₀, ← coordInv_zero]
    exact h.mapsTo s₀ hs₀ (mem_ball_self h.radius_pos)
  let Pinv := hloc.localInverse
  let O : Set (ℝ × ℂ) := (I ×ˢ ball 0 R) ∩
    (fun a : ℝ × ℂ => (c a.1).coordInv i a.2) ⁻¹' Pinv.source
  have hOo : IsOpen O :=
    h.contMDiffOn_coordInv.continuousOn.isOpen_inter_preimage (h.isOpen_times.prod isOpen_ball)
      hloc.localInverse_open_source
  have hO0 : (s₀, (0 : ℂ)) ∈ O := ⟨⟨hs₀, mem_ball_self h.radius_pos⟩, by
    show (c s₀).coordInv i 0 ∈ Pinv.source
    rw [coordInv_zero, hpt s₀ hs₀]
    exact hloc.localInverse_mem_source⟩
  let E : ℝ × ℂ → ℂ := fun a => (c a.1).frameDifferential i P (Pinv ((c a.1).coordInv i a.2))
  have hE : ContDiffOn ℝ ∞ E O := by
    have h1 : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => (Pinv ((c a.1).coordInv i a.2) :
        EuclideanSpace ℝ (Fin 2))) O :=
      contMDiffOn_iff_contDiffOn.1 (hloc.contmdiffOn_localInverse.comp
        (h.contMDiffOn_coordInv.mono inter_subset_left) fun a ha => ha.2)
    exact ((h.contDiffOn_frameDifferential hP hP0).comp contDiff_fst.contDiffOn
      fun a ha => ha.1.1).clm_apply h1
  have hE0 : ∀ s, (s, (0 : ℂ)) ∈ O → E (s, 0) = 0 := fun s hs => by
    show (c s).frameDifferential i P (Pinv ((c s).coordInv i 0)) = 0
    rw [coordInv_zero, hpt s hs.1.1, hloc.localInverse_left_inv hloc.localInverse_mem_target,
      map_zero]
  -- near the origin the germ undoes the coordinate read in the frame
  have hgerm : ∀ᶠ a : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (s₀, 0),
      P a.2 ∈ V ∧ (a.1, (c a.1).coord i (P a.2)) ∈ O ∧
      E (a.1, (c a.1).coord i (P a.2)) = (c a.1).frameDifferential i P a.2 := by
    have ho : IsOpen (I ×ˢ (P ⁻¹' V)) :=
      h.isOpen_times.prod (h.isOpen_set.preimage hP.continuous)
    have hc' : ContinuousAt (fun a : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (a.1, (c a.1).coord i (P a.2))) (s₀, 0) :=
      continuous_fst.continuousAt.prodMk
        ((h.contDiffOn_frame hP).continuousOn.continuousAt (ho.mem_nhds ⟨hs₀, hP0⟩))
    have hval : (c s₀).coord i (P 0) = 0 := by
      rw [← hpt s₀ hs₀]
      exact ((c s₀).insertion.2 i).2.2
    filter_upwards [ho.eventually_mem (show (s₀, (0 : EuclideanSpace ℝ (Fin 2))) ∈ _ from
        ⟨hs₀, hP0⟩), hc'.preimage_mem_nhds (hOo.mem_nhds (by simpa [hval] using hO0)),
      continuous_snd.continuousAt.preimage_mem_nhds
        (hloc.localInverse.open_target.mem_nhds hloc.localInverse_mem_target)] with a ha ha' ha''
    refine ⟨ha.2, ha', ?_⟩
    show (c a.1).frameDifferential i P (Pinv ((c a.1).coordInv i _)) = _
    rw [(c a.1).coordInv_coord (h.subset_domain _ ha.1 ha.2), hloc.localInverse_left_inv ha'']
  have h1 : HasFDerivAt (fun z => E (s₀, z)) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hd : HasFDerivAt (fun z => E (s₀, z)) (fderiv ℝ (fun z => E (s₀, z)) 0) 0 :=
      (((hE.contDiffAt (hOo.mem_nhds hO0)).differentiableAt (by simp)).comp (0 : ℂ)
        ((differentiableAt_const s₀).prodMk differentiableAt_id)).hasFDerivAt
    have ho : IsOpen (I ×ˢ (P ⁻¹' V)) :=
      h.isOpen_times.prod (h.isOpen_set.preimage hP.continuous)
    have hx : HasFDerivAt (fun x => (c s₀).coord i (P x)) ((c s₀).frameDifferential i P) 0 :=
      ((((h.contDiffOn_frame hP).contDiffAt (ho.mem_nhds
        (show (s₀, (0 : EuclideanSpace ℝ (Fin 2))) ∈ _ from ⟨hs₀, hP0⟩))).differentiableAt
        (by simp)).comp (0 : EuclideanSpace ℝ (Fin 2))
          ((differentiableAt_const s₀).prodMk differentiableAt_id)).hasFDerivAt
    have hx0 : (c s₀).coord i (P 0) = 0 := by
      rw [← hpt s₀ hs₀]
      exact ((c s₀).insertion.2 i).2.2
    have hd' : HasFDerivAt (fun z => E (s₀, z)) (fderiv ℝ (fun z => E (s₀, z)) 0)
        ((c s₀).coord i (P 0)) := by rwa [hx0]
    have hcomp := hd'.comp 0 hx
    have hev : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        E (s₀, (c s₀).coord i (P x)) = (c s₀).frameDifferential i P x :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually hgerm).mono
        fun x hx => hx.2.2
    have huniq := (hcomp.congr_of_eventuallyEq (hev.mono fun x hx => hx.symm)).unique
      ((c s₀).frameDifferential i P).hasFDerivAt
    refine (ContinuousLinearMap.ext fun w => ?_ :
      fderiv ℝ (fun z => E (s₀, z)) 0 = ContinuousLinearMap.id ℝ ℂ) ▸ hd
    obtain ⟨v, rfl⟩ :=
      ((c s₀).bijective_frameDifferential hP hb (h.subset_domain s₀ hs₀ hP0)).2 w
    exact DFunLike.congr_fun huniq v
  obtain ⟨ε₁, hε₁, κ₀, hκ₀, hN⟩ := exists_spread (hOo.mem_nhds hO0) hE hE0 h1
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨N, hNs, hN⟩ := hN κ hκ
  have hsmall : ∀ᶠ a : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 (s₀, 0),
      P a.2 ∈ V ∧ (c a.1).coord i (P a.2) ∈ ball (0 : ℂ) R ∧
        ‖(c a.1).frameDifferential i P a.2‖ ≤ κ ∧
        E (a.1, (c a.1).coord i (P a.2)) = (c a.1).frameDifferential i P a.2 ∧
        ‖(c a.1).coord i (P a.2)‖ ≤ κ := by
    have ho : IsOpen (I ×ˢ (P ⁻¹' V)) :=
      h.isOpen_times.prod (h.isOpen_set.preimage hP.continuous)
    have hc1 : ContinuousAt (fun a : ℝ × EuclideanSpace ℝ (Fin 2) => (c a.1).coord i (P a.2))
        (s₀, 0) := (h.contDiffOn_frame hP).continuousOn.continuousAt (ho.mem_nhds ⟨hs₀, hP0⟩)
    have hc2 : ContinuousAt (fun a : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (c a.1).frameDifferential i P a.2) (s₀, 0) :=
      (((h.contDiffOn_frameDifferential hP hP0).continuousOn.continuousAt
        (h.isOpen_times.mem_nhds hs₀)).comp (g := fun s => (c s).frameDifferential i P)
          (x := (s₀, (0 : EuclideanSpace ℝ (Fin 2))))
          (f := Prod.fst) continuous_fst.continuousAt).clm_apply
          continuous_snd.continuousAt
    have hx0 : (c s₀).coord i (P 0) = 0 := by
      rw [← hpt s₀ hs₀]
      exact ((c s₀).insertion.2 i).2.2
    filter_upwards [hgerm, hc1.preimage_mem_nhds (closedBall_mem_nhds _ hκ.1),
      hc2.preimage_mem_nhds (closedBall_mem_nhds _ hκ.1)] with a ha h2 h3
    simp only [mem_preimage, hx0, map_zero, mem_closedBall_zero_iff] at h2 h3
    exact ⟨ha.1, ha.2.1.1.2, h3, ha.2.2, h2⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hsmall.and (prod_mem_nhds (h.isOpen_times.mem_nhds hs₀) univ_mem))
  refine ⟨min η ε₁, lt_min hη hε₁, η, hη, N, fun s hs => ?_, hNs.mono ?_, fun s hs => ?_⟩
  · exact (hball (s, 0) (by
      rw [← ball_prod_same, Real.ball_eq_Ioo]
      exact ⟨⟨by linarith [hs.1, min_le_left η ε₁], by linarith [hs.2, min_le_left η ε₁]⟩,
        mem_ball_self hη⟩)).2.1
  · exact prod_mono (Ioo_subset_Ioo (by linarith [min_le_right η ε₁])
      (by linarith [min_le_right η ε₁])) Subset.rfl
  obtain ⟨hbij, hdet, hmove, hout, hin⟩ :=
    hN s ⟨by linarith [hs.1, min_le_right η ε₁], by linarith [hs.2, min_le_right η ε₁]⟩
  refine ⟨hbij, hdet, hmove, hout, fun x hx => ?_⟩
  obtain ⟨hV, hR, hL, hEq, hle⟩ := (hball (s, x) (by
    rw [← ball_prod_same, Real.ball_eq_Ioo]
    exact ⟨⟨by linarith [hs.1, min_le_left η ε₁], by linarith [hs.2, min_le_left η ε₁]⟩,
      mem_ball_zero_iff.2 hx⟩)).1
  exact ⟨hV, hR, hL, (hin _ hle).trans hEq⟩

end IsDiscFamily

end PointedCurve

end FarTopology.ConformalBlocks

end
