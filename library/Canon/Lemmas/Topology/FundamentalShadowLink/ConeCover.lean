/-
The universal cover of the complement inside a cone manifold.
-/
import Canon.Hyperbolic.LinkConeVolume
import Canon.Lemmas.Covering.IntegralCover
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Hyperbolic.Branched.Deck
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceLifts

/-!
# The universal cover of the smooth part

A cone manifold on the space of a fundamental shadow link without some components contains the
complement of the link as the open set of its smooth points.  The complement has a universal
cover, and over it the lifted lengths of the cone metric.

## Main results

* `FundamentalShadowLink.smoothInclusion`, an open embedding.
* `FundamentalShadowLink.exists_universalCover`, `isLiftCover`.
-/

noncomputable section

open Set Topology Filter Hyperbolic Hyperbolic.ConeModel

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : Type*} [MetricSpace Y] (e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y)

/-- The complement of the link inside the space without the cusps. -/
def smoothInclusion (x : D.Complement) : Y :=
  e ⟨x.1, fun h => x.2 h.1⟩

/-- The complement is openly embedded. -/
theorem isOpenEmbedding_smoothInclusion : IsOpenEmbedding (smoothInclusion e) := by
  refine e.isOpenEmbedding.comp
    (f := fun x : D.Complement => (⟨x.1, fun h => x.2 h.1⟩ : ↥(deformedLinkVolume.cusps D.link a)ᶜ))
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_subtype_val.subtype_mk _) (fun x y h => Subtype.ext (congrArg (·.1) h)) ?_)
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  refine isOpen_induced_iff.2 ⟨V ∩ D.linkᶜ, hV.inter D.isClosed_link.isOpen_compl, ?_⟩
  ext z
  exact ⟨fun h => ⟨⟨z.1, h.2⟩, h.1, rfl⟩, fun ⟨x, hx, hxz⟩ => hxz ▸ ⟨hx, x.2⟩⟩

/-- The smooth points are those off the link. -/
theorem range_smoothInclusion :
    range (smoothInclusion e) = (e '' {z | (z : D.Space) ∈ D.link})ᶜ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ ⟨z, hz, he⟩
    exact x.2 ((congrArg Subtype.val (e.injective he)) ▸ hz)
  · intro hy
    exact ⟨⟨(e.symm y).1, fun h => hy ⟨e.symm y, h, e.apply_symm_apply y⟩⟩, e.apply_symm_apply y⟩

variable (hsm : ∀ x : D.Complement, HasSmoothChart Y (smoothInclusion e x))
include hsm

/-- **The universal cover** of the complement of the link. -/
theorem exists_universalCover : ∃ (E : Type) (_ : TopologicalSpace E) (p : E → D.Complement),
    IsCoveringMap p ∧ Function.Surjective p ∧ SimplyConnectedSpace E := by
  have hchart : ∀ x : D.Complement, ∃ Φ : OpenPartialHomeomorph D.Complement (ℂ × ℝ),
      x ∈ Φ.source := fun x => by
    obtain ⟨ε, hε, f, hf, himg⟩ := hsm x
    have hι := isOpenEmbedding_smoothInclusion e
    obtain ⟨ψ, hψs, hψt⟩ : ∃ ψ : OpenPartialHomeomorph Y UpperHalfSpace,
        ψ.source = Metric.ball (smoothInclusion e x) ε ∧ True := by
      have hinj : InjOn f (Metric.ball (smoothInclusion e x) ε) := fun a ha b hb h =>
        dist_eq_zero.1 (by rw [← hf a ha b hb, h, dist_self])
      have : Nonempty Y := ⟨smoothInclusion e x⟩
      refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f _) ?_ ?_
        Metric.isOpen_ball, rfl, trivial⟩
      · exact (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => by
          show dist (f a) (f b) ≤ _
          rw [NNReal.coe_one, one_mul, hf a ha b hb]).continuousOn
      · refine fun U hU => isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 hU
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hW.inter Metric.isOpen_ball) u.1
          ⟨(hWU ▸ hu : u ∈ Subtype.val ⁻¹' W), u.2⟩
        obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1
          (Metric.isOpen_ball (x := f (smoothInclusion e x)) (ε := ε)) (f u.1)
          (himg ▸ mem_image_of_mem f u.2)
        refine Metric.mem_nhds_iff.2 ⟨min r r', lt_min hr hr', fun z hz => ?_⟩
        obtain ⟨b, hb, rfl⟩ := (himg ▸ hball' (Metric.ball_subset_ball (min_le_right _ _) hz) :
          z ∈ f '' Metric.ball (smoothInclusion e x) ε)
        replace hz : dist (f b) (f u.1) < min r r' := hz
        rw [hf b hb u.1 u.2] at hz
        exact ⟨⟨b, hb⟩, hWU ▸ (hball (Metric.mem_ball.2 (hz.trans_le (min_le_left _ _)))).1, rfl⟩
    have : Nonempty D.Complement := ⟨x⟩
    have : Nonempty UpperHalfSpace := ⟨ψ (smoothInclusion e x)⟩
    refine ⟨(hι.toOpenPartialHomeomorph _).trans
      (ψ.trans (UpperHalfSpace.isOpenEmbedding_coords.toOpenPartialHomeomorph _)), ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply, mem_inter_iff, mem_univ, true_and,
      mem_preimage, and_true, hψs, Metric.mem_ball_self hε]
  let := ChartedSpace.ofForallExistsChart (ℂ × ℝ) D.Complement hchart
  exact (ChartedSpace.semilocallySimplyConnected (ℂ × ℝ) D.Complement)
    |>.exists_isCoveringMap_simplyConnectedSpace

/-- The cover with the lifted lengths. -/
theorem isLiftCover {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    {p : E → D.Complement} (hp : IsCoveringMap p) (hsurj : Function.Surjective p) :
    Branched.IsLiftCover (smoothInclusion e ∘ p) where
  isCoveringMapOn := by
    have hι := isOpenEmbedding_smoothInclusion e
    rw [range_comp, hsurj.range_eq, image_univ]
    refine IsCoveringMapOn.of_isCoveringMap_subtype hι.isOpen_range
      (fun x => mem_range_self (p x)) ?_
    exact hp.homeomorph_comp hι.isEmbedding.toHomeomorph
  continuous := (isOpenEmbedding_smoothInclusion e).continuous.comp hp.continuous
  isOpen_range := by
    rw [range_comp, hsurj.range_eq, image_univ]
    exact (isOpenEmbedding_smoothInclusion e).isOpen_range
  smooth q := hsm (p q)
  joined q q' := PathConnectedSpace.joined q q'

end FundamentalShadowLink
