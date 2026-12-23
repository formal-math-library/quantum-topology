import Canon.Lemmas.Port.Topology.InverseOn
import Canon.Lemmas.Port.Topology.Plane.CollarImage
import Canon.Lemmas.Port.Topology.Plane.Smoothing.RegularPoint
/-!
# Images of the closed disc in the plane

The image of the open disc under an embedding of the closed disc is a Jordan domain with frontier
the image of the circle, and embeddings with the same image of the circle have the same image.
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped Topology

namespace Port

/-- An embedding of the closed disc into the plane. -/
structure IsDiscEmbedding (f : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn f (closedBall 0 1)
  injOn : InjOn f (closedBall 0 1)

namespace IsDiscEmbedding

variable {f g : ℂ → ℂ} (hf : IsDiscEmbedding f)
include hf

/-- The image of the open disc is open. -/
lemma isOpen_image_ball : IsOpen (f '' ball 0 1) :=
  isOpen_image_of_continuousOn_injOn isOpen_ball (hf.continuousOn.mono ball_subset_closedBall)
    (hf.injOn.mono ball_subset_closedBall)

/-- The image of the closed disc is compact. -/
lemma isCompact_image : IsCompact (f '' closedBall 0 1) :=
  (isCompact_closedBall _ _).image_of_continuousOn hf.continuousOn

/-- The closure of the image of the open disc is the image of the closed one. -/
lemma closure_image_ball : closure (f '' ball 0 1) = f '' closedBall 0 1 := by
  refine (closure_minimal (image_mono ball_subset_closedBall) hf.isCompact_image.isClosed).antisymm
    ?_
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact (hf.continuousOn.mono (closure_ball (0 : ℂ) one_ne_zero).le).image_closure

/-- The image of the circle is the image of the closed disc without the open one. -/
lemma image_sphere : f '' sphere 0 1 = f '' closedBall 0 1 \ f '' ball 0 1 := by
  rw [← hf.injOn.image_sdiff_subset ball_subset_closedBall]
  congr 1
  ext z
  simp only [mem_sphere_zero_iff_norm, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff,
    not_lt]
  exact ⟨fun e => ⟨e.le, e.ge⟩, fun e => e.1.antisymm e.2⟩

/-- The frontier of the image of the open disc is the image of the circle. -/
lemma frontier_image_ball : frontier (f '' ball 0 1) = f '' sphere 0 1 := by
  rw [hf.isOpen_image_ball.frontier_eq, hf.closure_image_ball, hf.image_sphere]

/-- The inverse takes the image of the open disc into the open disc. -/
lemma mapsTo_invFunOn : MapsTo (invFunOn f (closedBall 0 1)) (f '' ball 0 1) (ball 0 1) := by
  rintro _ ⟨z, hz, rfl⟩
  rwa [hf.injOn.leftInvOn_invFunOn (ball_subset_closedBall hz)]

/-- The image of the open disc is a Jordan domain. -/
lemma isJordanDomain : IsJordanDomain (f '' ball 0 1) where
  isOpen := hf.isOpen_image_ball
  isConnected := (isConnected_ball one_pos).image f (hf.continuousOn.mono ball_subset_closedBall)
  isBounded := hf.isCompact_image.isBounded.subset (image_mono ball_subset_closedBall)
  hasLogOn φ hφ h0 := by
    refine ((hasLogOn_of_convex (f := φ ∘ f) (convex_ball 0 1)
      (hφ.continuousOn.comp (hf.continuousOn.mono ball_subset_closedBall)
        (mapsTo_image f _)) fun z hz => h0 _ (mem_image_of_mem f hz)).comp
      ((continuousOn_invFunOn (isCompact_closedBall _ _) hf.continuousOn hf.injOn).mono
        (image_mono ball_subset_closedBall)) hf.mapsTo_invFunOn).congr fun y hy => ?_
    exact congrArg φ (invFunOn_eq (image_mono ball_subset_closedBall hy))
  exists_curve := ⟨fun u => f u, hf.continuousOn.comp_continuous continuous_subtype_val
      fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le,
    fun u v h => Subtype.ext (hf.injOn (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe v).le) h), by
    rw [hf.frontier_image_ball]
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, e⟩,
      fun ⟨u, e⟩ => ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), e⟩⟩⟩

/-- The outside of an embedded disc is preconnected. -/
lemma isPreconnected_compl : IsPreconnected (f '' closedBall 0 1)ᶜ := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hne : ∀ x ∈ closedBall (0 : ℂ) 1, (f x - a) / (f x - b) ≠ 0 := fun x hx =>
    div_ne_zero (sub_ne_zero.2 fun e => ha ⟨x, hx, e⟩) (sub_ne_zero.2 fun e => hb ⟨x, hx, e⟩)
  have hlog : HasLogOn (fun z => (z - a) / (z - b)) (f '' closedBall 0 1) := by
    refine ((hasLogOn_of_convex (f := fun x => (f x - a) / (f x - b)) (convex_closedBall 0 1)
      ((hf.continuousOn.sub continuousOn_const).div (hf.continuousOn.sub continuousOn_const)
        fun x hx => sub_ne_zero.2 fun e => hb ⟨x, hx, e⟩) hne).comp
      (continuousOn_invFunOn (isCompact_closedBall _ _) hf.continuousOn hf.injOn)
      fun y hy => invFunOn_mem hy).congr fun y hy => ?_
    simp only [comp_apply, invFunOn_eq hy]
  exact ⟨_, connectedComponentIn_subset _ a, mem_connectedComponentIn ha,
    connectedComponentIn_eq_of_hasLogOn hf.isCompact_image ha hb hlog ▸ mem_connectedComponentIn hb,
    isPreconnected_connectedComponentIn⟩

/-- Embeddings of the closed disc with the same image of the circle have the same image. -/
lemma image_closedBall_subset (hg : IsDiscEmbedding g) (h : f '' sphere 0 1 = g '' sphere 0 1) :
    f '' closedBall 0 1 ⊆ g '' closedBall 0 1 := by
  rw [← compl_subset_compl]
  have hdisj : ∀ y ∈ (g '' closedBall 0 1)ᶜ, y ∉ f '' sphere 0 1 := fun y hy hys =>
    hy (image_mono sphere_subset_closedBall (h ▸ hys))
  obtain ⟨y, hy⟩ : (f '' closedBall 0 1 ∪ g '' closedBall 0 1)ᶜ.Nonempty := by
    rw [nonempty_compl]
    exact fun e => NormedSpace.unbounded_univ ℝ ℂ
      (e ▸ hf.isCompact_image.isBounded.union hg.isCompact_image.isBounded)
  rw [compl_union] at hy
  refine hg.isPreconnected_compl.subset_left_of_subset_union
    (v := f '' ball 0 1) hf.isCompact_image.isClosed.isOpen_compl hf.isOpen_image_ball
    (disjoint_compl_left.mono_right (image_mono ball_subset_closedBall)) (fun z hz => ?_)
    ⟨y, hy.2, hy.1⟩
  by_cases hzb : z ∈ f '' closedBall 0 1
  · exact .inr (by_contra fun hz' => hdisj z hz (hf.image_sphere ▸ ⟨hzb, hz'⟩))
  · exact .inl hzb

end IsDiscEmbedding

end Port
