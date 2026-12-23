/-
Closed discs of surfaces lie in embedded planes.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Jordan.DiscMove
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.MarkedSurface.GeneralPosition.Fan
import Canon.Lemmas.Surface.ArcPlane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Closed discs of surfaces in embedded planes

An embedded closed disc of a space with plane charts is the closed unit disc of an embedded plane,
which may be taken inside any given open set about it.  Near a point of its rim the disc is, in a
suitable chart, a piece of a round disc, by the theorem of Schoenflies, and is pushed into its own
inside.  Finitely many pushes carry the whole disc into its inside, which is a plane.

## Main results

* `Surface.exists_homeomorph_eqOn_of_convex`: an embedded convex cell of the plane.
* `Surface.exists_isOpenEmbedding_eqOn_disc`: the plane about a disc.
-/

open Set Metric Topology Function

namespace Surface

/-- An embedding of the closed unit disc in the plane extends to a homeomorphism of the plane. -/
theorem exists_homeomorph_eqOn_closedBall {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hi : InjOn g (closedBall 0 1)) : ∃ G : ℂ ≃ₜ ℂ, EqOn G g (closedBall 0 1) := by
  obtain ⟨hJ', hJc'⟩ := Jordan.isJordanCurve_image_sphere hg hi
  obtain ⟨hJ, hJc⟩ := Jordan.isJordanCurve_image_sphere (γ := id) continuousOn_id (injOn_id _)
  rw [image_id] at hJ
  rw [image_id, image_id] at hJc
  obtain ⟨G₀, hG₀⟩ := Jordan.exists_homeomorph_plane hJ hJ' (hg.mono sphere_subset_closedBall)
    (hi.mono sphere_subset_closedBall) rfl
  obtain ⟨G₁, hG₁, -⟩ := hJ.exists_homeomorph_of_cell (H := G₀.symm ∘ g)
    (hJc ▸ G₀.symm.continuous.comp_continuousOn hg)
    (hJc ▸ G₀.symm.injective.comp_injOn hi)
    (by rw [hJc, image_comp, ← hJc', ← Jordan.cell_image, ← hG₀.image_eq, ← image_comp,
      G₀.symm_comp_self, image_id, hJc])
    fun z hz => by rw [comp_apply, ← hG₀ hz, G₀.symm_apply_apply]
  exact ⟨G₁.trans G₀, fun z hz => by
    rw [Homeomorph.trans_apply, hG₁ (hJc.symm ▸ hz), comp_apply, G₀.apply_symm_apply]⟩

/-- An embedding of a convex cell in the plane extends to a homeomorphism of the plane. -/
theorem exists_homeomorph_eqOn_of_convex {A : Set ℂ} (hA : Convex ℝ A) (hAc : IsCompact A)
    (hAi : (interior A).Nonempty) {g : ℂ → ℂ} (hg : ContinuousOn g A) (hi : InjOn g A) :
    ∃ G : ℂ ≃ₜ ℂ, EqOn G g A := by
  obtain ⟨h, -, h1, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hA hAi hAc.isBounded
  rw [hAc.isClosed.closure_eq] at h1
  have hm : MapsTo h.symm (closedBall 0 1) A := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := h1.symm.subset hz
    rwa [h.symm_apply_apply]
  obtain ⟨G, hG⟩ := exists_homeomorph_eqOn_closedBall
    (hg.comp h.symm.continuous.continuousOn hm) (hi.comp h.symm.injective.injOn hm)
  exact ⟨h.trans G, fun z hz => by
    rw [Homeomorph.trans_apply, hG (h1.subset (mem_image_of_mem h hz)), comp_apply,
      h.symm_apply_apply]⟩

/-- A homeomorphism that pushes the part of the closed unit disc near a point `ζ` of the circle into
the inside. -/
private theorem exists_push {ζ : ℂ} (hζ : ‖ζ‖ = 1) {η : ℝ} (hη : η ≤ 1) :
    ∃ P : ℂ ≃ₜ ℂ, (∀ z, η ≤ ‖z - ζ‖ → P z = z) ∧
      ∀ z, ‖z - ζ‖ < η → ‖P z - ζ‖ < η ∧ (‖z‖ ≤ 1 → ‖P z‖ < 1) := by
  let t : ℂ → ℝ := fun z => max (η - ‖z - ζ‖) 0 / 2
  have ht : ∀ z w, |t z - t w| ≤ 1 / 2 * ‖z - w‖ := fun z w => by
    have h1 : |max (η - ‖z - ζ‖) 0 - max (η - ‖w - ζ‖) 0| ≤ ‖z - w‖ := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left]
      refine (abs_norm_sub_norm_le _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_right, norm_sub_rev]
    rw [← sub_div, abs_div, abs_two]
    linarith
  have hP : ApproximatesLinearOn (fun z => z - t z • ζ)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ (1 / 2) := fun z _ w _ => by
    rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply,
      show z - t z • ζ - (w - t w • ζ) - (z - w) = (t w - t z) • ζ by rw [sub_smul]; ring,
      norm_smul, hζ, mul_one, Real.norm_eq_abs, abs_sub_comm]
    simpa using ht z w
  refine ⟨hP.toHomeomorph _ (.inr ?_), fun z hz => ?_, fun z hz => ?_⟩
  · have h : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      ext
      simp
    rw [h, inv_one, ← NNReal.coe_lt_coe]
    norm_num
  · change z - t z • ζ = z
    rw [show t z = 0 by rw [show t z = max (η - ‖z - ζ‖) 0 / 2 from rfl,
      max_eq_right (sub_nonpos.2 hz), zero_div], zero_smul, sub_zero]
  · have ht0 : t z = (η - ‖z - ζ‖) / 2 := by
      rw [show t z = max (η - ‖z - ζ‖) 0 / 2 from rfl, max_eq_left (sub_nonneg.2 hz.le)]
    have hz0 := norm_nonneg (z - ζ)
    change ‖z - t z • ζ - ζ‖ < η ∧ (‖z‖ ≤ 1 → ‖z - t z • ζ‖ < 1)
    refine ⟨?_, fun h1 => ?_⟩
    · rw [sub_right_comm]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [show z - t z • ζ = (1 - t z) • z + t z • (z - ζ) by
        rw [sub_smul, one_smul, smul_sub]
        ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by linarith)]
      nlinarith

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source)
  {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1)) (hi : InjOn f (closedBall 0 1))
  {W : Set X} (hW : IsOpen W) (hfW : f '' closedBall 0 1 ⊆ W)
include hX hf hi hW hfW

/-- Near a point of its rim a disc is pushed into its inside. -/
private theorem exists_push_disc {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ η > 0, ∃ H : X ≃ₜ X, (∀ x ∉ W, H x = x) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (‖z - ζ‖ < η → H (f z) ∈ f '' ball 0 1) ∧
        (η ≤ ‖z - ζ‖ → H (f z) = f z) := by
  have hζ1 : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  -- a plane about the point
  obtain ⟨j₀, hj₀, hj₀W, hζj⟩ : ∃ j₀ : ℂ → X, IsOpenEmbedding j₀ ∧ range j₀ ⊆ W ∧
      f ζ ∈ range j₀ := by
    obtain ⟨e, he⟩ := hX (f ζ)
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hW) (e (f ζ))
      ⟨e.map_source he, by
        rw [mem_preimage, e.left_inv he]
        exact hfW (mem_image_of_mem f hζ1)⟩
    have hu : ∀ z, OpenPartialHomeomorph.univBall (e (f ζ)) r z ∈ ball (e (f ζ)) r := fun z => by
      rw [← OpenPartialHomeomorph.univBall_target (e (f ζ)) hr]
      exact OpenPartialHomeomorph.map_source _ (by simp)
    refine ⟨(OpenPartialHomeomorph.univBall (e (f ζ)) r).trans e.symm,
      OpenPartialHomeomorph.isOpenEmbedding _ (eq_univ_of_forall fun z => ?_),
      range_subset_iff.2 fun z => (hrW (hu z)).2, 0, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨by simp, (hrW (hu z)).1⟩
    · rw [OpenPartialHomeomorph.coe_trans, comp_apply, OpenPartialHomeomorph.univBall_apply_zero,
        e.left_inv he]
  -- the piece of the disc in it
  obtain ⟨ρ, hρ, hρj⟩ : ∃ ρ > 0, f '' (closedBall 0 1 ∩ closedBall ζ ρ) ⊆ range j₀ := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1
      (hf ζ hζ1 (hj₀.isOpen_range.mem_nhds hζj))
    exact ⟨ε / 2, half_pos hε, image_subset_iff.2 fun z hz =>
      h ⟨closedBall_subset_ball (half_lt_self hε) hz.2, hz.1⟩⟩
  have hA : Convex ℝ (closedBall (0 : ℂ) 1 ∩ closedBall ζ ρ) :=
    (convex_closedBall _ _).inter (convex_closedBall _ _)
  have hAi : (interior (closedBall (0 : ℂ) 1 ∩ closedBall ζ ρ)).Nonempty := by
    obtain ⟨p, hp, hp1⟩ := mem_closure_iff_nhds.1
      ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hζ1) _ (ball_mem_nhds ζ hρ)
    exact ⟨p, mem_interior.2 ⟨ball 0 1 ∩ ball ζ ρ, inter_subset_inter ball_subset_closedBall
      ball_subset_closedBall, isOpen_ball.inter isOpen_ball, hp1, hp⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ ≃ₜ ℂ, ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall ζ ρ, j₀ (G z) = f z := by
    have hval : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall ζ ρ, ∃ w, j₀ w = f z := fun z hz =>
      hρj (mem_image_of_mem f hz)
    choose! g hg using hval
    obtain ⟨G, hG⟩ := exists_homeomorph_eqOn_of_convex hA
      ((isCompact_closedBall _ _).inter_right isClosed_closedBall) hAi
      (hj₀.isInducing.continuousOn_iff.2 ((hf.mono inter_subset_left).congr hg))
      fun z hz w hw h => hi hz.1 hw.1 (by rw [← hg z hz, ← hg w hw, h])
    exact ⟨G, fun z hz => by rw [hG hz, hg z hz]⟩
  -- the rest of the disc is away from the point
  have hj : IsOpenEmbedding (j₀ ∘ G) := hj₀.comp G.isOpenEmbedding
  have hK : IsClosed (f '' (closedBall 0 1 \ ball ζ ρ)) :=
    (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      (hf.mono sdiff_subset)).isClosed
  obtain ⟨η₀, hη₀, hη₀K⟩ := nhds_basis_closedBall.mem_iff.1
    (hj.continuous.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds (x := (j₀ ∘ G) ζ) (by
      rw [comp_apply, hG ζ ⟨hζ1, mem_closedBall_self hρ.le⟩]
      rintro ⟨w, hw, hwζ⟩
      exact hw.2 (hi hw.1 hζ1 hwζ ▸ mem_ball_self hρ))))
  obtain ⟨η, hη, hη1, hηρ, hηK⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ρ ∧
      ∀ z, ‖z - ζ‖ ≤ η → j₀ (G z) ∉ f '' (closedBall 0 1 \ ball ζ ρ) :=
    ⟨min η₀ (min 1 ρ), lt_min hη₀ (lt_min one_pos hρ), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), fun z hz =>
        hη₀K (mem_closedBall_iff_norm.2 (hz.trans (min_le_left _ _)))⟩
  obtain ⟨P, hPfix, hP⟩ := exists_push hζ hη1
  obtain ⟨H, hHj, hH⟩ := exists_homeomorph_extend_plane hj P (isCompact_closedBall ζ η)
    fun z hz => hPfix z (not_le.1 fun h => hz (mem_closedBall_iff_norm.2 h)).le
  refine ⟨η, hη, H, fun x hx => hH x ?_, fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rintro ⟨z, -, rfl⟩
    exact hx (hj₀W (mem_range_self _))
  · obtain ⟨h1, h2⟩ := hP z h
    have h2 := h2 (mem_closedBall_zero_iff.1 hz)
    rw [← hG z ⟨hz, mem_closedBall_iff_norm.2 (h.le.trans hηρ)⟩]
    exact ⟨P z, mem_ball_zero_iff.2 h2, ((hHj z).trans (hG _ ⟨mem_closedBall_zero_iff.2 h2.le,
      mem_closedBall_iff_norm.2 (h1.le.trans hηρ)⟩)).symm⟩
  · by_cases hm : f z ∈ (j₀ ∘ G) '' closedBall ζ η
    · obtain ⟨w, hw, hwz⟩ := hm
      have hzρ : z ∈ ball ζ ρ := by_contra fun hzρ =>
        hηK w (mem_closedBall_iff_norm.1 hw) ⟨z, ⟨hz, hzρ⟩, hwz.symm⟩
      rw [← hG z ⟨hz, ball_subset_closedBall hzρ⟩]
      exact (hHj z).trans (congrArg (j₀ ∘ G) (hPfix z h))
    · exact hH _ hm

/-- **The plane about a disc.**  An embedded closed disc is the closed unit disc of an embedded
plane in any open set about it. -/
theorem exists_isOpenEmbedding_eqOn_disc : ∃ d : ℂ → X, IsOpenEmbedding d ∧
    EqOn d f (closedBall 0 1) ∧ range d ⊆ W := by
  -- finitely many pushes carry the rim into the inside
  obtain ⟨H, hHW, hH, hHS⟩ : ∃ H : X ≃ₜ X, (∀ x ∉ W, H x = x) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, H (f z) ∈ f '' ball 0 1 ∨ H (f z) = f z) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 → H (f z) ∈ f '' ball 0 1 := by
    refine (isCompact_sphere (0 : ℂ) 1).induction_on (p := fun A => ∃ H : X ≃ₜ X,
        (∀ x ∉ W, H x = x) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, H (f z) ∈ f '' ball 0 1 ∨ H (f z) = f z) ∧
        ∀ z ∈ A, z ∈ closedBall (0 : ℂ) 1 → H (f z) ∈ f '' ball 0 1)
      ⟨Homeomorph.refl X, fun _ _ => rfl, fun _ _ => .inr rfl, fun _ h => h.elim⟩
      (fun A B hAB ⟨H, h₁, h₂, h₃⟩ => ⟨H, h₁, h₂, fun z hz => h₃ z (hAB hz)⟩)
      (fun A B ⟨H, h₁, h₂, h₃⟩ ⟨K, k₁, k₂, k₃⟩ => ?_) fun ζ hζ => ?_
    · have hin : ∀ x ∈ f '' ball 0 1, K x ∈ f '' ball 0 1 := by
        rintro _ ⟨w, hw, rfl⟩
        exact (k₂ w (ball_subset_closedBall hw)).elim id fun h => h.symm ▸ mem_image_of_mem f hw
      refine ⟨H.trans K, fun x hx => ?_, fun z hz => ?_, ?_⟩
      · rw [Homeomorph.trans_apply, h₁ x hx, k₁ x hx]
      · exact (h₂ z hz).elim (fun h => .inl (hin _ h)) fun h => by
          rw [Homeomorph.trans_apply, h]
          exact k₂ z hz
      · rintro z (hz | hz) hz1
        · exact hin _ (h₃ z hz hz1)
        · exact (h₂ z hz1).elim (hin _) fun h => by
            rw [Homeomorph.trans_apply, h]
            exact k₃ z hz hz1
    · obtain ⟨η, hη, H, h₁, h₂⟩ := exists_push_disc hX hf hi hW hfW (mem_sphere_zero_iff_norm.1 hζ)
      exact ⟨ball ζ η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ζ hη), H, h₁, fun z hz =>
        (lt_or_ge ‖z - ζ‖ η).imp (h₂ z hz).1 (h₂ z hz).2,
        fun z hz hz1 => (h₂ z hz1).1 (mem_ball_iff_norm.1 hz)⟩
  have hHD : ∀ z ∈ closedBall (0 : ℂ) 1, H (f z) ∈ f '' ball 0 1 := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact (hH z hz).elim id fun h' => h'.symm ▸ mem_image_of_mem f (mem_ball_zero_iff.2 h)
    · exact hHS z (mem_sphere_zero_iff_norm.2 h) hz
  -- so the disc lies in a plane
  have hu : ∀ z : ℂ, (Homeomorph.unitBall z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z =>
    ball_subset_closedBall (Homeomorph.unitBall z).2
  have hc : Continuous fun z : ℂ => H.symm (f (Homeomorph.unitBall z)) :=
    H.symm.continuous.comp (hf.comp_continuous
      (continuous_subtype_val.comp Homeomorph.unitBall.continuous) hu)
  have hinj : Injective fun z : ℂ => H.symm (f (Homeomorph.unitBall z)) := fun z w h =>
    Homeomorph.unitBall.injective (Subtype.ext (hi (hu z) (hu w) (H.symm.injective h)))
  have hd : IsOpenEmbedding fun z : ℂ => H.symm (f (Homeomorph.unitBall z)) :=
    .of_continuous_injective_isOpenMap hc hinj (Brouwer.isOpenMap_of_continuous_of_injective
      (E := ℂ) (F := ℂ) rfl continuous_id injective_id
      (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩) hX hc hinj)
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ w : ℂ, H.symm (f (Homeomorph.unitBall w)) = f z := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hHD z hz
    exact ⟨Homeomorph.unitBall.symm ⟨w, hw⟩, by
      rw [Homeomorph.apply_symm_apply, hwz, H.symm_apply_apply]⟩
  choose! g hg using hval
  obtain ⟨G, hG⟩ := exists_homeomorph_eqOn_closedBall
    (hd.isInducing.continuousOn_iff.2 (hf.congr hg))
    fun z hz w hw h => hi hz hw (by rw [← hg z hz, ← hg w hw, h])
  refine ⟨_, hd.comp G.isOpenEmbedding, fun z hz => ?_, range_subset_iff.2 fun z => ?_⟩
  · rw [comp_apply, hG hz, hg z hz]
  · by_contra h
    have h' := hHW _ h
    rw [comp_apply, H.apply_symm_apply] at h'
    exact h (mem_of_eq_of_mem h'.symm (hfW (mem_image_of_mem f (hu _))))

end Surface
