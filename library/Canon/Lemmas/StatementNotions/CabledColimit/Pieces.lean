/-
Colourings of the pieces of a surface in a diagram.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringTheory
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Strands

/-!
# Colourings of the pieces of a surface

A locally constant function on a finite disjoint union of closed connected sets is a value for each
of them.  A connected piece of a surface stays connected when the input balls are taken out along
connected links.

## Main results

* `StatementNotions.exists_pieceColours`: colourings are colours of the pieces.
* `StatementNotions.isPreconnected_inter_carrier`: pieces less a ball are connected.
-/

open scoped Manifold
open Lasagna Metric Set FloerLinks.ColouringTheory

namespace StatementNotions

/-- **A colouring of a finite disjoint union of closed connected sets is a colour for each of
them.** -/
theorem exists_pieceColours {X κ C : Type} [TopologicalSpace X] [Finite κ] {P : κ → Set X}
    (hcl : ∀ i, IsClosed (P i)) (hpre : ∀ i, IsPreconnected (P i)) (hne : ∀ i, (P i).Nonempty)
    (hcov : ∀ x, ∃ i, x ∈ P i) (hdisj : ∀ i j x, x ∈ P i → x ∈ P j → i = j) :
    ∃ e : LocallyConstant X C ≃ (κ → C), ∀ f i, ∀ x ∈ P i, f x = e f i := by
  choose lab hlab using hcov
  choose p₀ hp₀ using hne
  have hlc : IsLocallyConstant lab := (IsLocallyConstant.iff_isOpen_fiber).2 fun i => by
    have e : lab ⁻¹' {i} = (⋃ j : {j // j ≠ i}, P j)ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, Subtype.exists,
        not_exists]
      exact ⟨fun hx j hj hxj => hj ((hdisj _ _ _ hxj (hlab x)).trans hx), fun hx => by
        by_contra hne
        exact hx _ hne (hlab x)⟩
    rw [e]
    exact (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hcl j).isOpen_compl
  have hconst : ∀ (f : LocallyConstant X C) i, ∀ x ∈ P i, f x = f (p₀ i) := fun f i x hx =>
    f.isLocallyConstant.apply_eq_of_isPreconnected (hpre i) hx (hp₀ i)
  exact ⟨⟨fun f i => f (p₀ i), fun g => (⟨lab, hlc⟩ : LocallyConstant X κ).map g,
    fun f => LocallyConstant.ext fun x => (hconst f _ x (hlab x)).symm,
    fun g => funext fun i => congrArg g (hdisj _ _ _ (hlab _) (hp₀ i))⟩, hconst⟩

/-- **A connected set stays connected when a piece is cut out along a connected set.** -/
theorem isPreconnected_of_union {X : Type} [TopologicalSpace X] {P Q : Set X} (hP : IsClosed P)
    (hQ : IsClosed Q) (hPQ : IsPreconnected (P ∪ Q)) (h : IsPreconnected (P ∩ Q))
    (hne : (P ∩ Q).Nonempty) : IsPreconnected P := by
  rw [isPreconnected_closed_iff]
  -- the part that misses the common set would split the union
  have key : ∀ s t : Set X, IsClosed s → IsClosed t → P ⊆ s ∪ t → (P ∩ t).Nonempty →
      P ∩ Q ⊆ s → (P ∩ (s ∩ t)).Nonempty := by
    intro s t hs ht hst htne hsub
    obtain ⟨x, hx, hxs, hxt⟩ := isPreconnected_closed_iff.1 hPQ (P ∩ s ∪ Q) (P ∩ t)
      ((hP.inter hs).union hQ) (hP.inter ht)
      (fun x hx => hx.elim (fun hx => (hst hx).elim (fun h => .inl (.inl ⟨hx, h⟩))
        fun h => .inr ⟨hx, h⟩) fun hx => .inl (.inr hx))
      (hne.imp fun x hx => ⟨.inl hx.1, .inr hx.2⟩) (htne.imp fun x hx => ⟨.inl hx.1, hx⟩)
    exact ⟨x, hxt.1, hxs.elim (fun h => h.2) fun h => hsub ⟨hxt.1, h⟩, hxt.2⟩
  intro s t hs ht hst hsne htne
  by_cases hsub : P ∩ Q ⊆ s
  · exact key s t hs ht hst htne hsub
  by_cases hsub' : P ∩ Q ⊆ t
  · rw [inter_comm s t]
    exact key t s ht hs (union_comm s t ▸ hst) hsne hsub'
  obtain ⟨x, hx, hxs⟩ := not_subset.1 hsub
  obtain ⟨y, hy, hyt⟩ := not_subset.1 hsub'
  obtain ⟨z, hz, hzst⟩ := isPreconnected_closed_iff.1 h s t hs ht (inter_subset_left.trans hst)
    ⟨y, hy, (hst hy.1).resolve_right hyt⟩ ⟨x, hx, (hst hx.1).resolve_left hxs⟩
  exact ⟨z, hz.1, hzst⟩

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A connected piece of a surface stays connected when an input ball is taken out of it along a
connected link. -/
theorem isPreconnected_inter_carrier {ι : Type} [Finite ι] {L : ι → SphereLink} {K : SphereLink}
    (E : Diagram L K) (i : ι) (hL : IsPreconnected (L i).carrier) (hne : (L i).carrier.Nonempty)
    {A S : Set E4} (hA : IsPreconnected A) (hAc : IsClosed A) (hAS : A ⊆ S)
    (hS : (E.ball i).toFun '' closedBall 0 1 ∩ S ⊆ A)
    (hcar : E.surface.carrier = S \ (E.ball i).toFun '' Metric.ball 0 1) :
    IsPreconnected (A ∩ E.surface.carrier) := by
  obtain ⟨U, -, hU, hc, -⟩ := (E.ball i).exists_open'
  have hcb : IsCompact ((E.ball i).toFun '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hc.continuousOn.mono hU)
  have := (compactSpace_carrier E.surface).1
  have hsphere : A ∩ E.surface.carrier ∩ ((E.ball i).toFun '' closedBall 0 1 ∩ A) =
      (E.ball i).sphereMap '' (L i).carrier := by
    rw [← E.inter_image' i]
    ext x
    constructor
    · rintro ⟨⟨-, hx⟩, hx', -⟩
      exact ⟨hx, hx'⟩
    · rintro ⟨hx, hx'⟩
      have hxA : x ∈ A := hS ⟨hx', (hcar.subset hx).1⟩
      exact ⟨⟨hxA, hx⟩, hx', hxA⟩
  refine isPreconnected_of_union (Q := (E.ball i).toFun '' closedBall 0 1 ∩ A)
    (hAc.inter (isCompact_iff_compactSpace.2 this).isClosed) (hcb.isClosed.inter hAc) ?_ ?_ ?_
  · convert hA using 1
    ext x
    constructor
    · rintro (hx | hx)
      exacts [hx.1, hx.2]
    · intro hx
      by_cases hb : x ∈ (E.ball i).toFun '' Metric.ball 0 1
      · exact .inr ⟨image_mono ball_subset_closedBall hb, hx⟩
      · exact .inl ⟨hx, hcar.superset ⟨hAS hx, hb⟩⟩
  · rw [hsphere]
    exact hL.image _ (continuous_sphereMap _).continuousOn
  · rw [hsphere]
    exact hne.image _

/-- The round unknot is connected. -/
theorem isPreconnected_roundUnknot : IsPreconnected roundUnknot.carrier ∧
    roundUnknot.carrier.Nonempty := by
  have e : roundUnknot.carrier = range (Knot.SphereTube.greatCircle 0) := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, c, -, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, 1, one_pos, rfl⟩, rfl⟩
  rw [e]
  exact ⟨isPreconnected_range (Knot.SphereTube.greatCircle.contMDiff' 0).continuous,
    range_nonempty _⟩

end StatementNotions
