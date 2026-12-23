/-
The parabolic points at the axes of a cone metric.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.RefinedNotions.DeformedVolume.ConeCover

/-!
# The parabolic points at the axes

Let the complement of a compact set `K` carry a complete hyperbolic structure with cusps, and the
whole space a cone metric with singular locus `K`.  Near each axis of the cone metric the universal
cover lies in one horoball of the complete structure, so each axis has a parabolic point.

## Main definitions

* `RefinedNotions.coverDeck`: the covering transformations of the group.

## Main results

* `RefinedNotions.exists_parabolicPoint`: **tubes about the axes have parabolic points**.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)

noncomputable section

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace Hyperbolic.InfiniteCone
  Hyperbolic.CompleteStructure Hyperbolic.CompleteStructure.IsCuspCoordinates
open scoped MatrixGroups OnePoint

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The covering transformation of an element of the group. -/
def coverDeck (γ : S.Γ) : deckTransformations (coverMap S) :=
  ⟨γ.1.toHomeomorph, funext fun p => congrArg Subtype.val (S.proj_apply_of_mem γ.2 p)⟩

variable {h : IsLiftCover (coverMap S)}

variable (h) in
/-- A point of the universal cover as a point of its completion. -/
def coverPoint (p : Hyperbolic.UpperHalfSpace) : Completion (LiftedSpace h) :=
  ((↑) : LiftedSpace h → Completion (LiftedSpace h)) p

/-- The action on the points of the universal cover. -/
theorem deckAction_coverPoint (γ : S.Γ) (p : Hyperbolic.UpperHalfSpace) :
    deckAction h (coverDeck γ) (coverPoint h p) = coverPoint h (γ • p) :=
  deckAction_coe _ _

/-- The points of the universal cover are dense in the completion. -/
theorem exists_dist_coverPoint_lt (x : Completion (LiftedSpace h)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, dist (coverPoint h p) x < ε :=
  ((Completion.denseRange_coe (α := LiftedSpace h)).exists_dist_lt x hε).imp fun _ hp => by
    rwa [dist_comm] at hp

/-- Near the point `x` of the completed universal cover lies only the horoball at `c`. -/
def IsCuspAt (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g a b)
    (x : Completion (LiftedSpace h)) (c : S.Cusp) : Prop :=
  ∃ ε > 0, ∀ p, dist (coverPoint h p) x < ε → p ∈ hc.above hΓ 2 c

variable {hΓ : S.IsOriented} {hc : S.IsCuspCoordinates m l g a b}

/-- The horoball near a point is unique. -/
theorem IsCuspAt.unique {x : Completion (LiftedSpace h)} {c c' : S.Cusp}
    (h1 : IsCuspAt hΓ hc x c) (h2 : IsCuspAt hΓ hc x c') : c = c' := by
  obtain ⟨ε, hε, h1⟩ := h1
  obtain ⟨ε', hε', h2⟩ := h2
  obtain ⟨p, hp⟩ := exists_dist_coverPoint_lt x (lt_min hε hε')
  exact hc.eq_of_mem_above hΓ one_le_two one_le_two (h1 p (hp.trans_le (min_le_left _ _)))
    (h2 p (hp.trans_le (min_le_right _ _)))

/-- The horoball near a point is near all points nearby. -/
theorem isOpen_setOf_isCuspAt (c : S.Cusp) :
    IsOpen {x : Completion (LiftedSpace h) | IsCuspAt hΓ hc x c} := by
  refine Metric.isOpen_iff.2 fun x ⟨ε, hε, hx⟩ => ⟨ε / 2, half_pos hε, fun x' hx' =>
    ⟨ε / 2, half_pos hε, fun p hp => hx p ?_⟩⟩
  linarith [dist_triangle (coverPoint h p) x' x,
    mem_ball.1 hx']

/-- The group carries horoballs near points to horoballs near points. -/
theorem IsCuspAt.smul {x : Completion (LiftedSpace h)} {c : S.Cusp}
    (h1 : IsCuspAt hΓ hc x c) (γ : S.Γ) :
    IsCuspAt hΓ hc (deckAction h (coverDeck γ) x) (letI := cuspAction hΓ; γ • c) := by
  obtain ⟨ε, hε, h1⟩ := h1
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h2 := (hc.smul_mem_above hΓ 2 γ c (γ⁻¹ • p)).2 (h1 (γ⁻¹ • p) ?_)
  · rwa [smul_inv_smul] at h2
  · rwa [← (deckAction h (coverDeck γ)).dist_eq, deckAction_coverPoint, smul_inv_smul]

variable [CompleteSpace N]

/-- **Near a point over the singular set lies one horoball.** -/
theorem exists_isCuspAt (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g a b)
    (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S))
    {x : Completion (LiftedSpace h)} (hx : x ∈ singularSet h) : ∃ c, IsCuspAt hΓ hc x c := by
  let _ := cuspAction hΓ
  have hrange := range_coverMap S
  have hy : proj x ∈ K := (mem_singularSet_iff hrange).1 hx
  obtain ⟨C, hfree⟩ := hS _ hy
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hfree (x := x) rfl
  -- the horoballs cover a neighbourhood of the singular set
  have hcpt : IsCompact (Subtype.val '' ((hc.ballSystem hΓ).ends (projMap S))ᶜ) :=
    (hc.isCompact_compl_ends hΓ).image continuous_subtype_val
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcpt.isClosed.isOpen_compl (proj x)
    (by rintro ⟨z, -, hz⟩; exact z.2 (hz ▸ hy))
  have hsub : ∀ p : Hyperbolic.UpperHalfSpace,
      dist (coverPoint h p) x < δ →
        ∃ c, p ∈ hc.above hΓ 2 c := fun p hp => by
    have h1 : dist (coverMap S p) (proj x) < δ :=
      (congrArg (dist · (proj x)) (proj_coe (h := h) p)).symm.trans_lt
        ((dist_proj_le (coverPoint h p) x).trans_lt hp)
    have h2 : S.proj p ∈ (hc.ballSystem hΓ).ends (projMap S) :=
      by_contra fun hne => hball h1 ⟨_, hne, rfl⟩
    obtain ⟨q, hq, e⟩ := h2
    obtain ⟨c, hq⟩ := mem_iUnion.1 hq
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 e
    exact ⟨(⟨γ, hγ⟩ : S.Γ) • c, (hc.smul_mem_above hΓ 2 ⟨γ, hγ⟩ c q).2 hq⟩
  -- the punctured ball is connected
  set ρ := min δ (C.radius / 8)
  have hρ : 0 < ρ := lt_min hδ (by linarith [C.radius_pos])
  have hρC : ρ ≤ C.radius / 8 := min_le_right _ _
  set B : Set Hyperbolic.UpperHalfSpace :=
    {p | dist (coverPoint h p) x < ρ}
  have hmem : ∀ v, v ∈ ball (axisPt 0) ρ → v ∈ ball (axisPt 0) (C.radius / 8) := fun v hv =>
    ball_subset_ball hρC hv
  have hzero : axisPt 0 ∈ ball (axisPt 0) (C.radius / 8) :=
    mem_ball_self (by linarith [C.radius_pos])
  have hB : B = s '' punctured ρ := by
    ext p
    constructor
    · intro hp
      have hp' : coverPoint h p ∈ ball x (C.radius / 8) :=
        lt_of_lt_of_le hp hρC
      rw [← hb.image_eq] at hp'
      obtain ⟨v, hv, hvp⟩ := hp'
      have hrad : 0 < v.rad := (hb.mem_range_coe_iff hrange hv).1 (hvp ▸ mem_range_self _)
      have hvρ : v ∈ punctured ρ := by
        refine ⟨?_, hrad⟩
        rw [mem_ball, ← hb.dist_eq v hv _ hzero, hvp, hb.map_center]
        exact hp
      exact ⟨v, hvρ, Completion.coe_injective (LiftedSpace h)
        ((hb.eq_coe v ⟨hv, hrad⟩).symm.trans hvp)⟩
    · rintro ⟨v, hv, rfl⟩
      have e : coverPoint h (s v) = Φ v := (hb.eq_coe v ⟨hmem v hv.1, hv.2⟩).symm
      show dist (coverPoint h (s v)) x < ρ
      rw [e, ← hb.map_center, hb.dist_eq v (hmem v hv.1) _ hzero]
      exact hv.1
  have hconn : IsPreconnected B := hB ▸ (isPreconnected_punctured hρ).image _
    (hb.isAxisSheet.continuousOn.mono fun v hv =>
      ⟨ball_subset_ball (by linarith [C.radius_pos]) hv.1, hv.2⟩)
  obtain ⟨p₀, hp₀⟩ := exists_dist_coverPoint_lt x hρ
  obtain ⟨c₀, hc₀⟩ := hsub p₀ (hp₀.trans_le (min_le_left _ _))
  refine ⟨c₀, ρ, hρ, hconn.subset_left_of_subset_union (hc.isOpen_above hΓ 2 c₀)
    (isOpen_iUnion fun c : {c : S.Cusp // c ≠ c₀} => hc.isOpen_above hΓ 2 c.1) ?_ (fun p hp => ?_)
      ⟨p₀, hp₀, hc₀⟩⟩
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨c, hp'⟩ := mem_iUnion.1 hp'
    exact c.2 (hc.eq_of_mem_above hΓ one_le_two one_le_two hp' hp)
  · obtain ⟨c, hpc⟩ := hsub p (lt_of_lt_of_le hp (min_le_left _ _))
    by_cases h1 : c = c₀
    · exact Or.inl (h1 ▸ hpc)
    · exact Or.inr (mem_iUnion.2 ⟨⟨c, h1⟩, hpc⟩)

/-- Near all points of an axis lies the same horoball. -/
theorem IsCuspAt.of_mem_component (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S))
    {x x' : Completion (LiftedSpace h)} {c : S.Cusp} (h1 : IsCuspAt hΓ hc x c)
    (hx' : x' ∈ connectedComponentIn (singularSet h) x) : IsCuspAt hΓ hc x' c := by
  have hx : x ∈ singularSet h := connectedComponentIn_nonempty_iff.1 ⟨x', hx'⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_setOf_isCuspAt c) (isOpen_iUnion fun c' : {c' : S.Cusp // c' ≠ c} =>
      isOpen_setOf_isCuspAt (hΓ := hΓ) (hc := hc) c'.1) ?_ (fun z hz => ?_)
        ⟨x, mem_connectedComponentIn hx, h1⟩ hx'
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨c', hz'⟩ := mem_iUnion.1 hz'
    exact c'.2 (hz'.unique hz)
  · obtain ⟨c', hz'⟩ := exists_isCuspAt hΓ hc hS (connectedComponentIn_subset _ _ hz)
    by_cases h2 : c' = c
    · exact Or.inl (h2 ▸ hz')
    · exact Or.inr (mem_iUnion.2 ⟨⟨c', h2⟩, hz'⟩)

/-- **Tubes about the axes have parabolic points.** If points of different axes are at least `2R`
apart, each axis has a parabolic point of the complete structure, in an equivariant way, and so have
the points at distance less than `R` from it. -/
theorem exists_parabolicPoint (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g a b)
    (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S)) {R : ℝ}
    (hsep : ∀ x ∈ singularSet h, ∀ x' ∈ singularSet h, dist x x' < 2 * R →
      x' ∈ connectedComponentIn (singularSet h) x) :
    letI := infinityAction hΓ
    ∃ ξ : Hyperbolic.UpperHalfSpace → OnePoint ℂ,
      ∀ p, ∀ x ∈ singularSet h, dist (coverPoint h p) x < R →
        IsParabolicFixedPoint S.Γ (ξ p) ∧ (∀ γ : S.Γ, ξ (γ • p) = γ • ξ p) ∧
        ∀ q, ∀ x' ∈ connectedComponentIn (singularSet h) x, dist (coverPoint h q) x' < R →
          ξ q = ξ p := by
  classical
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  let ξ : Hyperbolic.UpperHalfSpace → OnePoint ℂ := fun p =>
    if hp : ∃ c : S.Cusp, ∃ x ∈ singularSet h, dist (coverPoint h p) x < R ∧
      IsCuspAt hΓ hc x c then hp.choose.1 else ∞
  have key : ∀ p, ∀ x ∈ singularSet h, dist (coverPoint h p) x < R →
      ∀ c, IsCuspAt hΓ hc x c → ξ p = c.1 := fun p x hx hpx c hxc => by
    have hp : ∃ c : S.Cusp, ∃ x ∈ singularSet h, dist (coverPoint h p) x < R ∧
      IsCuspAt hΓ hc x c := ⟨c, x, hx, hpx, hxc⟩
    obtain ⟨x', hx', hpx', hxc'⟩ := hp.choose_spec
    have h1 : dist x x' < 2 * R := by
      linarith [dist_triangle_left x x' (coverPoint h p)]
    simp only [ξ, dif_pos hp]
    exact congrArg Subtype.val (hxc'.unique (hxc.of_mem_component hS (hsep x hx x' hx' h1)))
  refine ⟨ξ, fun p x hx hpx => ?_⟩
  obtain ⟨c, hxc⟩ := exists_isCuspAt hΓ hc hS hx
  have hξ := key p x hx hpx c hxc
  refine ⟨hξ ▸ c.2, fun γ => ?_, fun q x' hx' hqx' => ?_⟩
  · have hγx : deckAction h (coverDeck γ) x ∈ singularSet h := by
      rw [← image_deckAction_singularSet (range_coverMap S) (coverDeck γ)]
      exact mem_image_of_mem _ hx
    have h1 : dist (coverPoint h (γ • p)) (deckAction h (coverDeck γ) x) < R := by
      rwa [← deckAction_coverPoint, (deckAction h (coverDeck γ)).dist_eq]
    rw [key _ _ hγx h1 _ (hxc.smul γ), hξ]
    rfl
  · rw [hξ]
    exact key q x' (connectedComponentIn_subset _ _ hx') hqx' c (hxc.of_mem_component hS hx')

end RefinedNotions
