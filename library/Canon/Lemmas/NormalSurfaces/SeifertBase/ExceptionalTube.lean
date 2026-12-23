import Canon.Lemmas.NormalSurfaces.SeifertBase.Charts

/-!
# Tubes about exceptional fibres

## Main results

* `NormalSurfaces.SeifertBase.exists_isTube_of_mem_exceptional`: an exceptional fibre is the core of
  a tube.
-/

open Set Topology Metric Manifold3

namespace NormalSurfaces.SeifertBase

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- An exceptional point of the base lies under the core of a tube. -/
theorem exists_isTube_of_mem_exceptional {b : Quotient S.fibres} (hb : b ∈ exceptional S) :
    ∃ p q φ, S.IsTube p q φ ∧ S.fibreMk (φ (0, 1)) = b := by
  have := S.t2Space_fibreSpace
  obtain ⟨D, hD⟩ := exists_discChart S b
  obtain ⟨v, rfl⟩ := interior_subset hD
  have hv : (v : ℂ) = 0 := by
    by_contra hv
    obtain ⟨e, he⟩ := D.exists_trivialization hv hD
    exact hb e he
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (isOpen_interior.preimage D.isClosedEmbedding_disc.continuous) v hD
  let r : ℝ := min δ 1
  have hr : 0 < r := lt_min hδ one_pos
  have hlt : ∀ z, ‖discMap 0 r z‖ < r := fun z => by
    simpa using discMap_mem_ball 0 hr z
  let h : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨discMap 0 r z, by
    simpa using (hlt z).le.trans (min_le_right δ 1)⟩
  let e : range D.torus ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    D.isClosedEmbedding_torus.isEmbedding.toHomeomorph.symm
  have hte : ∀ a, D.torus (e a) = a := fun a => congrArg Subtype.val (e.symm_apply_apply a)
  refine ⟨D.p, D.q, fun a => (e.symm (h a.1, a.2) : M), S.isTube_of_model
    (p := D.p) (q := D.q) (U := S.fibreMk ⁻¹' interior (range D.disc))
    (ψ := fun a => (h a.1, a.2)) ?_ (fun a a' => ?_)
    (isOpen_interior.preimage S.continuous_fibreMk)
    ((preimage_mono interior_subset).trans D.preimage_range.subset) D.isCoprime D.q_ne_zero
    ((isOpenEmbedding_closedBall_of_lt (h := h) (isOpenEmbedding_discMap _ hr)).prodMap .id)
    (fun a => ?_) fun a a' => ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ x hx
    exact D.preimage_range.subset ⟨_, (D.fibreMk_torus a).symm.trans (S.fibreMk_eq_iff.2 hx)⟩
  · rw [← S.fibreMk_eq_iff, ← hte a, ← hte a', D.fibreMk_torus, D.fibreMk_torus,
      D.isClosedEmbedding_disc.injective.eq_iff, Subtype.ext_iff]
    refine (tubeProj_eq_iff D.isCoprime D.q_ne_zero).trans (exists_congr fun θ => ?_)
    simp [solidTorusAct, tubeAct, Prod.ext_iff, Subtype.ext_iff]
  · show S.fibreMk (D.torus _) ∈ interior (range D.disc)
    rw [D.fibreMk_torus]
    refine hball ?_
    rw [mem_ball, Subtype.dist_eq, hv, dist_zero_right]
    simp only [toDisc, norm_tubeProj]
    exact (pow_le_of_le_one (norm_nonneg _) ((hlt _).le.trans (min_le_right _ _))
      D.q_ne_zero).trans_lt ((hlt _).trans_le (min_le_left _ _))
  · refine exists_congr fun θ => ?_
    have : solidTorusAct D.p D.q θ (h a.1, a.2) =
        (h (tubeAct D.p D.q θ a).1, (tubeAct D.p D.q θ a).2) :=
      Prod.ext (Subtype.ext (discMap_mul (by simp) a.1).symm) (by simp [solidTorusAct, tubeAct])
    rw [this]
  · show S.fibreMk (D.torus _) = _
    rw [D.fibreMk_torus]
    refine congrArg D.disc (Subtype.ext ?_)
    rw [hv]
    exact (tubeProj_eq_zero_iff D.q_ne_zero).2 (discMap_zero 0 r)

end NormalSurfaces.SeifertBase
