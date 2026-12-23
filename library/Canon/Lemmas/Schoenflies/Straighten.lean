/-
An open embedding of a normed space into itself is the identity on the unit ball, up to a
homeomorphism of the space.
-/
import Canon.Lemmas.Surface.DiscClassification

/-!
# Straightening an embedded ball

Let `γ` be an open embedding of a real normed space `E` with compact closed balls into itself.
Then some homeomorphism `Θ` of `E` undoes `γ` on the closed unit ball: `Θ (γ x) = x` for
`‖x‖ ≤ 1`.  Indeed the complement of the image of the open unit ball is the image of a closed
embedding of the exterior of the open unit ball which agrees with `γ` on the unit sphere
(`Schoenflies.exists_isClosedEmbedding_compl_image_ball`), and `γ` on the closed ball together
with that embedding on the exterior is a homeomorphism of `E`.

* `Schoenflies.exists_homeomorph_straighten`: the result.
-/

open Set Metric Topology

namespace Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- **Straightening an embedded ball.**  If `γ` is an open embedding of a nontrivial real normed
space with compact closed balls into itself, some homeomorphism `Θ` of the space satisfies
`Θ (γ x) = x` for all `x` of the closed unit ball. -/
theorem exists_homeomorph_straighten [ProperSpace E] [Nontrivial E] {γ : E → E}
    (hγ : IsOpenEmbedding γ) :
    ∃ Θ : E ≃ₜ E, ∀ x ∈ closedBall (0 : E) 1, Θ (γ x) = x := by
  obtain ⟨e, he, hrange, hsph⟩ := exists_isClosedEmbedding_compl_image_ball hγ
  -- `γ` on the closed ball, `e` on the exterior
  let Ψ : E → E := fun x => if h : 1 ≤ ‖x‖ then e ⟨x, h⟩ else γ x
  have hΨe : ∀ (x : E) (h : 1 ≤ ‖x‖), Ψ x = e ⟨x, h⟩ := fun x h => dif_pos h
  have hΨγ : ∀ x : E, ‖x‖ ≤ 1 → Ψ x = γ x := fun x hx => by
    by_cases h : 1 ≤ ‖x‖
    · rw [hΨe x h, hsph x (le_antisymm hx h)]
    · exact dif_neg h
  have hc1 : ContinuousOn Ψ (closedBall 0 1) :=
    hγ.continuous.continuousOn.congr fun x hx => hΨγ x (mem_closedBall_zero_iff.mp hx)
  have hc2 : ContinuousOn Ψ {x | 1 ≤ ‖x‖} := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have : ({x : E | 1 ≤ ‖x‖}).domRestrict Ψ = e :=
      funext fun x : {x : E // 1 ≤ ‖x‖} => hΨe x.1 x.2
    rw [this]
    exact he.continuous
  have hcl2 : IsClosed {x : E | 1 ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
  have hcont : Continuous Ψ := by
    rw [← continuousOn_univ]
    have hu : (univ : Set E) = closedBall 0 1 ∪ {x | 1 ≤ ‖x‖} := by
      ext x
      simp only [mem_univ, mem_union, mem_closedBall_zero_iff, mem_ofPred_eq, true_iff]
      exact le_total _ _
    rw [hu]
    exact hc1.union_of_isClosed hc2 isClosed_closedBall hcl2
  have hin : ∀ x : E, ‖x‖ < 1 → Ψ x ∈ γ '' ball 0 1 := fun x hx => by
    rw [hΨγ x hx.le]
    exact mem_image_of_mem γ (mem_ball_zero_iff.mpr hx)
  have hout : ∀ x : E, 1 ≤ ‖x‖ → Ψ x ∉ γ '' ball 0 1 := fun x hx => by
    have : Ψ x ∈ range e := ⟨⟨x, hx⟩, (hΨe x hx).symm⟩
    rw [hrange] at this
    exact this
  have hinj : Function.Injective Ψ := by
    intro x y hxy
    rcases lt_or_ge ‖x‖ 1 with hx | hx <;> rcases lt_or_ge ‖y‖ 1 with hy | hy
    · rw [hΨγ x hx.le, hΨγ y hy.le] at hxy
      exact hγ.injective hxy
    · exact absurd (hxy ▸ hin x hx) (hout y hy)
    · exact absurd (hxy ▸ hin y hy) (hout x hx)
    · rw [hΨe x hx, hΨe y hy] at hxy
      exact congrArg Subtype.val (he.injective hxy)
  have hsurj : Function.Surjective Ψ := by
    intro y
    by_cases hy : y ∈ γ '' ball 0 1
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hΨγ x (mem_ball_zero_iff.mp hx).le⟩
    · have : y ∈ range e := by
        rw [hrange]
        exact hy
      obtain ⟨x, rfl⟩ := this
      exact ⟨x, hΨe x.1 x.2⟩
  have hclosed : IsClosedMap Ψ := by
    intro C hC
    have himg : Ψ '' C = γ '' (C ∩ closedBall 0 1) ∪ e '' (Subtype.val ⁻¹' C) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases h : 1 ≤ ‖x‖
        · exact Or.inr ⟨⟨x, h⟩, hx, (hΨe x h).symm⟩
        · exact Or.inl ⟨x, ⟨hx, mem_closedBall_zero_iff.mpr (not_le.mp h).le⟩,
            (hΨγ x (not_le.mp h).le).symm⟩
      · rintro (⟨x, ⟨hx, hx1⟩, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, hx, hΨγ x (mem_closedBall_zero_iff.mp hx1)⟩
        · exact ⟨x, hx, hΨe x.1 x.2⟩
    rw [himg]
    refine IsClosed.union ?_ (he.isClosedMap _ (hC.preimage continuous_subtype_val))
    exact (((isCompact_closedBall (0 : E) 1).inter_left hC).image hγ.continuous).isClosed
  let Φ : E ≃ₜ E := (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hcont, hclosed, hinj, hsurj⟩).homeomorph Ψ
  refine ⟨Φ.symm, fun x hx => ?_⟩
  rw [Homeomorph.symm_apply_eq]
  exact (hΨγ x (mem_closedBall_zero_iff.mp hx)).symm

end Schoenflies
