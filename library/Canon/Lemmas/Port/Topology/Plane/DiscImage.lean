import Canon.Lemmas.Port.Topology.Plane.DiscExtension
import Canon.Lemmas.Port.Topology.Plane.Separation

/-!
# A Jordan curve bounds only one disc

Two embedded closed discs in the plane with the same boundary curve have the same image, when one of
them is cut out by a homeomorphism of the plane. For the unit circle this is Eilenberg's criterion:
a point of the open disc missed by the embedded disc would be joined to a point far away outside
the circle. By the same criterion no complementary domain of an embedded disc is bounded.
-/

noncomputable section

open Complex Set Metric Function

namespace Port

/-- An embedded closed disc has no bounded complementary domain. -/
theorem not_isBounded_connectedComponentIn_compl_image_closedBall {P : ℂ → ℂ}
    (hc : ContinuousOn P (closedBall 0 1)) (hi : InjOn P (closedBall 0 1)) {a : ℂ}
    (ha : a ∉ P '' closedBall 0 1) :
    ¬ Bornology.IsBounded (connectedComponentIn (P '' closedBall 0 1)ᶜ a) := by
  intro hbd
  have hK : IsCompact (P '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hc
  obtain ⟨b, hb⟩ := nonempty_compl.2 fun h ↦
    NormedSpace.unbounded_univ ℝ ℂ (h ▸ hbd.union hK.isBounded)
  rw [mem_compl_iff, mem_union, not_or] at hb
  obtain ⟨θ, hθ, he⟩ := hasLogOn_of_convex (f := fun x ↦ (P x - a) / (P x - b))
    (convex_closedBall (0 : ℂ) 1)
    ((hc.sub continuousOn_const).div (hc.sub continuousOn_const) fun x hx ↦
      sub_ne_zero.2 fun h ↦ hb.2 ⟨x, hx, h⟩)
    fun x hx ↦ div_ne_zero (sub_ne_zero.2 fun h ↦ ha ⟨x, hx, h⟩)
      (sub_ne_zero.2 fun h ↦ hb.2 ⟨x, hx, h⟩)
  have hlog : HasLogOn (fun z ↦ (z - a) / (z - b)) (P '' closedBall 0 1) :=
    ⟨θ ∘ invFunOn P (closedBall 0 1),
      hθ.comp (continuousOn_invFunOn (isCompact_closedBall _ _) hc hi)
        (fun z hz ↦ invFunOn_mem hz), fun z hz ↦ by
        rw [comp_apply, he _ (invFunOn_mem hz)]
        simp only [invFunOn_eq hz]⟩
  exact hb.1 ((connectedComponentIn_eq_of_hasLogOn hK ha hb.2 hlog).symm ▸
    mem_connectedComponentIn hb.2)

end Port

end
