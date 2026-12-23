/-
Tubes from periodic local parametrisations.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tubes from periodic local parametrisations

A periodic map of `ℝ × ℂ` into space which is continuous and injective near each point of the axis
and injective on the axis up to the period restricts to an open embedding of a solid torus.

## Main results

* `SkeinStructure.StateSurface.exists_tube_of_local`
-/

open Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface

/-- A complex number squeezed into the ball of radius `ρ`. -/
def squeezeBall (ρ : ℝ) (w : ℂ) : ℂ := (ρ / (1 + ‖w‖)) • w

/-- The squeeze into a ball is an open embedding with short values. -/
theorem squeezeBall_spec {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpenEmbedding (squeezeBall ρ) ∧ ∀ w, ‖squeezeBall ρ w‖ < ρ := by
  have hn : ∀ w, ‖squeezeBall ρ w‖ = ρ * ‖w‖ / (1 + ‖w‖) := fun w => by
    rw [squeezeBall, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div]
  have hlt : ∀ w, ‖squeezeBall ρ w‖ < ρ := fun w => by
    rw [hn, div_lt_iff₀ (by positivity)]
    nlinarith
  have hinj : Function.Injective (squeezeBall ρ) := fun v w h => by
    have hvw : ‖v‖ = ‖w‖ := by
      have h1 : ‖squeezeBall ρ v‖ = ‖squeezeBall ρ w‖ := by rw [h]
      rw [hn, hn, div_eq_div_iff (by positivity) (by positivity)] at h1
      nlinarith
    rw [squeezeBall, squeezeBall, hvw] at h
    exact smul_right_injective ℂ (by positivity : ρ / (1 + ‖w‖) ≠ 0) h
  have hc : Continuous (squeezeBall ρ) :=
    (continuous_const.div (continuous_const.add continuous_norm) fun w =>
      (by positivity : (1 : ℝ) + ‖w‖ ≠ 0)).smul
      continuous_id
  exact ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj fun U hU =>
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hc.continuousOn hinj.injOn, hlt⟩

/-- A map which is periodic in the first variable, continuous and injective near each point of the
axis and injective on the axis up to the period gives a tube about the image of the axis. -/
theorem exists_tube_of_local {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hper : ∀ r w, f (r + 2 * Real.pi, w) = f (r, w))
    (hloc : ∀ r, ∃ U ∈ 𝓝 ((r, 0) : ℝ × ℂ), ContinuousOn f U ∧ InjOn f U)
    (hcore : ∀ r s, f (r, 0) = f (s, 0) → ∃ k : ℤ, s = r + k * (2 * Real.pi)) :
    ∃ ρ > 0, ∃ μ : Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding μ ∧
      ∀ r w, μ (Circle.exp r, w) = f (r, ((ρ / (1 + ‖w‖) : ℝ) : ℂ) * w) := by
  set F : Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun p => f ((p.1 : ℂ).arg, p.2)
  have hF : ∀ r w, F (Circle.exp r, w) = f (r, w) := fun r w => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp r))
    show f ((Circle.exp r : ℂ).arg, w) = _
    rw [hk]
    exact Function.Periodic.int_mul (f := fun t => f (t, w)) (fun t => hper t w) k r
  have hlocal : ∀ z : Circle, ∃ W : Set (Circle × ℂ), IsOpen W ∧ (z, 0) ∈ W ∧ ContinuousOn F W ∧
      InjOn F W ∧ ∀ V, IsOpen V → V ⊆ W → IsOpen (F '' V) := by
    intro z
    obtain ⟨r, rfl⟩ : ∃ r, Circle.exp r = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨U, hU, hfc, hfi⟩ := hloc r
    obtain ⟨c, hc, hceq⟩ := isLocalHomeomorph_circleExp r
    set G : OpenPartialHomeomorph (ℝ × ℂ) (Circle × ℂ) :=
      (c.prod (OpenPartialHomeomorph.refl ℂ)).restrOpen (interior U) isOpen_interior with hG
    have hsrc : G.source ⊆ U := fun p hp => interior_subset hp.2
    have heq : EqOn F (f ∘ G.symm) G.target := by
      intro p hp
      have h : G (G.symm p) = p := G.right_inv hp
      calc F p = F (G (G.symm p)) := by rw [h]
        _ = f (G.symm p) := by
          show F (c _, _) = _
          rw [← hceq, hF]
          rfl
    refine ⟨G.target, G.open_target, ?_, ?_, ?_, fun V hV hVW => ?_⟩
    · have hmem : ((r, 0) : ℝ × ℂ) ∈ G.source := ⟨⟨hc, trivial⟩, mem_interior_iff_mem_nhds.2 hU⟩
      simpa [hG, hceq] using G.map_source hmem
    · exact ((hfc.mono hsrc).comp G.continuousOn_symm fun p hp => G.map_target hp).congr heq
    · exact (InjOn.comp (hfi.mono hsrc) G.symm.injOn fun p hp => G.map_target hp).congr heq.symm
    · have himg : G.symm '' V ⊆ G.source := image_subset_iff.2 fun p hp => G.map_target (hVW hp)
      rw [(heq.mono hVW).image_eq, image_comp]
      exact Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp)
        (G.symm.isOpen_image_of_subset_source hV hVW) (hfc.mono (himg.trans hsrc))
        (hfi.mono (himg.trans hsrc))
  choose W hWo hW hWc hWi hWimg using hlocal
  have hcomp : IsCompact ((univ : Set Circle) ×ˢ ({0} : Set ℂ)) :=
    isCompact_univ.prod isCompact_singleton
  have hWmem : (univ : Set Circle) ×ˢ ({0} : Set ℂ) ⊆ ⋃ z, W z := by
    rintro ⟨z, w⟩ ⟨-, rfl⟩
    exact mem_iUnion.2 ⟨z, hW z⟩
  obtain ⟨T, hT, hTinj⟩ := InjOn.exists_mem_nhdsSet (f := F)
    (s := (univ : Set Circle) ×ˢ ({0} : Set ℂ)) (by
      rintro ⟨z, w⟩ ⟨-, rfl⟩ ⟨z', w'⟩ ⟨-, rfl⟩ h
      obtain ⟨r, rfl⟩ : ∃ r, Circle.exp r = z := ⟨_, Circle.exp_arg z⟩
      obtain ⟨s, rfl⟩ : ∃ r, Circle.exp r = z' := ⟨_, Circle.exp_arg z'⟩
      rw [hF, hF] at h
      obtain ⟨k, hk⟩ := hcore r s h
      exact congrArg (·, 0) (Circle.exp_eq_exp.2 ⟨k, hk⟩).symm) hcomp
    (by
      rintro ⟨z, w⟩ ⟨-, rfl⟩
      exact (hWc z).continuousAt ((hWo z).mem_nhds (hW z)))
    (by
      rintro ⟨z, w⟩ ⟨-, rfl⟩
      exact ⟨W z, (hWo z).mem_nhds (hW z), hWi z⟩)
  obtain ⟨O, hO, hOsub, hOT⟩ := mem_nhdsSet_iff_exists.1
    (inter_mem hT ((isOpen_iUnion hWo).mem_nhdsSet.2 hWmem))
  obtain ⟨u, v, -, hv, huu, hvv, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hOsub
  obtain ⟨ρ, hρ, hρv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (hvv rfl))
  have hsub : ∀ p : Circle × ℂ, ‖p.2‖ < ρ → p ∈ T ∩ ⋃ z, W z := fun p hp =>
    hOT (huv ⟨huu trivial, hρv (mem_ball_zero_iff.2 hp)⟩)
  obtain ⟨hsq, hlt⟩ := squeezeBall_spec hρ
  set S : Circle × ℂ → Circle × ℂ := Prod.map id (squeezeBall ρ)
  have hS : IsOpenEmbedding S := IsOpenEmbedding.id.prodMap hsq
  refine ⟨ρ, hρ, F ∘ S, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun p => ?_)
    (fun p q h => hS.injective (hTinj (hsub _ (hlt _)).1 (hsub _ (hlt _)).1 h)) fun V hV => ?_,
    fun r w => ?_⟩
  · obtain ⟨z, hz⟩ := mem_iUnion.1 (hsub (S p) (hlt _)).2
    exact ((hWc z).continuousAt ((hWo z).mem_nhds hz)).comp hS.continuous.continuousAt
  · rw [image_comp]
    have hcover : S '' V = ⋃ z, S '' V ∩ W z := by
      rw [← inter_iUnion, inter_eq_left.2]
      rintro _ ⟨p, -, rfl⟩
      exact (hsub _ (hlt _)).2
    rw [hcover, image_iUnion]
    exact isOpen_iUnion fun z =>
      hWimg z _ ((hS.isOpenMap V hV).inter (hWo z)) inter_subset_right
  · simp [S, squeezeBall, hF]

end SkeinStructure.StateSurface
