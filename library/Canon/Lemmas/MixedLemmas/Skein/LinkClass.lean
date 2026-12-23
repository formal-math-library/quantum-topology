/-
The class of a link of a marked surface in the relative skein module of its ends.
-/
import Canon.Lemmas.MixedLemmas.Skein.EndFamily
import Canon.Lemmas.MixedLemmas.Skein.EndUnique

/-!
# The class of a link of a marked surface in the relative skein module of its ends

A link of a marked surface is a relative link for its own ends, which lie over a list of marked
points.  So it has a class in the relative skein module of the standard ends over this list.  The
class is the same for all descriptions of the ends, and it does not change when the link moves.

## Main definitions

* `MixedLemmas.Skein.StandardSkein`: the elements of the relative skein modules of standard ends.
* `MixedLemmas.Skein.IsLinkClass`: the class of a link.

## Main results

* `MixedLemmas.Skein.IsLinkClass.unique`: a link has one class.
* `MixedLemmas.Skein.IsEndFamily.exists_isLinkClass`: moving links keep their class.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- A relative link meets the boundary in the framed points. -/
theorem inter_boundary_eq_iUnion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}
    (hL : Directed.IsRelLink I univ ξ L) (hξ : IsFramedPoints I univ ξ) :
    L ∩ I.boundary W = ⋃ e, ξ e '' Icc (-1) 1 := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  ext x
  constructor
  · rintro ⟨hx | ⟨j, s, t, hs0, hs1, ht, rfl⟩, hxb⟩
    · exact absurd hxb ((I.isInteriorPoint_iff_not_isBoundaryPoint x).1
        (HalfPlaneBand.bandSet_subset_interior hp.1 hx))
    · rw [← regionBoundary_univ_eq_boundary] at hxb
      obtain ⟨i, i', hii⟩ := hp.2.2.2.2.2.2.2.1 j
      have htI := abs_le.1 ht
      rcases (hp.2.2.2.2.2.2.1 j (s, t) ⟨⟨hs0, hs1⟩, htI⟩).2.1 hxb with h | h
      · obtain rfl : s = 0 := h
        exact mem_iUnion.2 ⟨i, -t, hneg t htI, (hii t htI).1.symm⟩
      · obtain rfl : s = 1 := h
        exact mem_iUnion.2 ⟨i', t, htI, (hii t htI).2.symm⟩
  · intro hx
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    refine ⟨Or.inr ?_, by simpa only [regionBoundary_univ_eq_boundary] using hξ.2.2.2 e t ht⟩
    obtain ⟨j, hj⟩ := hp.2.2.2.2.2.2.2.2 e
    obtain ⟨i, i', hii⟩ := hp.2.2.2.2.2.2.2.1 j
    rcases hj with hj | hj
    · rw [(hii 0 h00).1] at hj
      obtain ⟨rfl, -⟩ := hξ.2.2.1 _ _ _ (hneg 0 h00) _ h00 hj
      exact ⟨j, 0, -t, le_rfl, zero_le_one, abs_le.2 (hneg t ht), by
        rw [(hii _ (hneg t ht)).1, neg_neg]⟩
    · rw [(hii 0 h00).2] at hj
      obtain ⟨rfl, -⟩ := hξ.2.2.1 _ _ _ h00 _ h00 hj
      exact ⟨j, 1, t, zero_le_one, le_rfl, abs_le.2 ht, (hii t ht).2⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k n m : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- Elements of the relative skein modules of the standard ends over all lists of marked points. -/
abbrev StandardSkein (o : Manifold.Orientation (𝓡∂ 2) F)
    (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (R : Type*) [CommRing R] (A : Rˣ) :
    Type _ :=
  Σ (k : ℕ) (β : Fin k → Fin r),
  Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A

variable (hκ : IsEndCharts o B κ) {c : F → ℝ} (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
  (hc1 : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i) {R : Type*} [CommRing R]
  {A : Rˣ}

/-- The element `x` is the **class of the link** `L` of the marked surface in the relative skein
module of the standard ends over its marked points. -/
def IsLinkClass (L : Set (F × ℝ)) (x : StandardSkein o κ R A) : Prop :=
  ∃ (k : ℕ) (β : Fin k → Fin r) (H : Fin k → ℝ) (ζ : Fin k → ℝ → F × ℝ) (ψ θ : Fin k → ℝ → ℝ)
    (h : IsEndFrame B κ β H ζ ψ θ), Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ L ∧
      x = ⟨k, β, h.linearMap hκ hc hc1 R A (Directed.RelSkeinModule.mk _ univ ζ R A L)⟩

/-- **Moving links keep their class** for a short time. -/
theorem IsEndFamily.exists_isLinkClass {b : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → F × ℝ} (h : IsEndFamily B b a) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hd : HasDirectedEnds κ (a u₀)) :
    ∃ x : StandardSkein o κ R A, ∀ᶠ u in 𝓝[Icc 0 1] u₀,
      IsLinkClass hκ hc hc1 (bandSet (b u) ∪ arcSet (a u)) x := by
  obtain ⟨k, σ, β, ψ, ε, hε, hψ, hF⟩ := h.exists_isEndFrame hκ hu₀ hd
  have hp : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ
      (fun e => bandEnd (a u) (σ e)) (b u) (a u) := fun u hu =>
    isRelLinkParam_bandEnd (h.isBandSystem u hu) σ
  have hF₀ := hF u₀ (Metric.mem_ball_self hε) hu₀
  refine ⟨⟨k, β, hF₀.linearMap hκ hc hc1 R A (Directed.RelSkeinModule.mk _ univ _ R A
    (bandSet (b u₀) ∪ arcSet (a u₀)))⟩, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu hu1
  refine ⟨_, _, _, _, _, _, hF u hu hu1, ⟨_, _, _, _, hp u hu1, rfl⟩,
    congrArg (fun y => (⟨k, β, y⟩ : StandardSkein o κ R A)) (Eq.symm ?_)⟩
  -- the sub-bands
  set ν : Fin m → ℝ × ℝ → ℝ := fun j => blendArcs (ψ (σ.symm (.inl j))) (ψ (σ.symm (.inr j)))
  have hab : ∀ u j, ∀ t ∈ Icc (-1 : ℝ) 1,
      a u j (0, t) = bandEnd (a u) (σ (σ.symm (.inl j))) (-t) ∧
        a u j (1, t) = bandEnd (a u) (σ (σ.symm (.inr j))) t := fun u j t _ => by
    simp only [Equiv.apply_symm_apply, bandEnd, Sum.elim_inl, Sum.elim_inr, neg_neg, and_self]
  have hν : ∀ u (hu : u ∈ Metric.ball u₀ ε) (hu1 : u ∈ Icc (0 : ℝ) 1),
      IsSubBandParam (fun e => bandEnd (a u) (σ e)) (endArc κ β (fun e => (bandEnd (a u) (σ e) 0).2)
        fun e t => (κ (β e) (bandEnd (a u) (σ e) (ψ e t)).1).1 1) (a u) ν := fun u hu hu1 =>
    isSubBandParam_blendArcs (hF u hu hu1).isFramedPoints (hab u) (hF u hu hu1).isSubArcParam
      fun e t ht => ((hF u hu hu1).eq_endArc e ht).symm
  have e₀ := hF₀.isEndClass_linearMap hκ hc hc1 (R := R) (A := A) (hp u₀ hu₀)
    (hν u₀ (Metric.mem_ball_self hε) hu₀)
  refine ((hF u hu hu1).isEndClass_linearMap hκ hc hc1 (R := R) (A := A) (hp u hu1)
    (hν u hu hu1)).unique ?_
  -- the time
  set τ : ℝ → ℝ := fun v => u₀ + Real.smoothTransition v * (u - u₀) with hτd
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hτ0 : τ 0 = u₀ := by simp [hτd]
  have hτ1 : τ 1 = u := by simp [hτd]
  have hτm : ∀ v, τ v ∈ Metric.ball u₀ ε ∩ Icc 0 1 := fun v => by
    have := ((convex_ball u₀ ε).inter (convex_Icc (0 : ℝ) 1)).add_smul_sub_mem
      ⟨Metric.mem_ball_self hε, hu₀⟩ ⟨hu, hu1⟩
      ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
    exact this
  have key := IsEndClass.of_family (hκ := hκ) (R := R) (A := A) hF₀.monotone hc hc1
    (b := fun v => b (τ v)) (a := fun v => subRect (a (τ v)) ν)
    (H := fun v e => (bandEnd (a (τ v)) (σ e) 0).2)
    (θ := fun v e t => (κ (β e) (bandEnd (a (τ v)) (σ e) (ψ e t)).1).1 1)
    (i₀ := fun j => σ.symm (.inl j)) (i₁ := fun j => σ.symm (.inr j)) (u := 0) (u' := 1)
    (fun i => ?_) (fun j => ?_) (fun e => ?_) (fun v => (hF _ (hτm v).1 (hτm v).2).increasing)
    (fun e => ?_) (fun v => (hF _ (hτm v).1 (hτm v).2).isSubArcParam_coord)
    (fun v => (hν _ (hτm v).1 (hτm v).2).isRelLinkParam (hp _ (hτm v).2)
      (hF _ (hτm v).1 (hτm v).2).isFramedPoints) (fun v j t ht => ?_)
    (by rw [hτ0]; exact e₀)
  · rw [hτ1] at key
    exact key
  · exact (h.isSmooth.1 i).comp (contMDiff_iff_contDiff.2
      ((hτ.comp contDiff_fst).prodMk contDiff_snd))
  · exact (h.isSmooth.2 j).comp (contMDiffOn_iff_contDiffOn.2
      ((hτ.comp contDiff_fst).contDiffOn.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
        (((hν u hu hu1).contDiffOn j).comp contDiff_snd.contDiffOn fun q hq => hq.2))))
      fun q hq => ⟨trivial, hq.2.1, (hν u hu hu1).mem j _ hq.2⟩
  · exact contMDiff_iff_contDiff.1 (contMDiff_snd.comp (contMDiffOn_univ.1
      ((h.isMovingEnd (σ e)).contMDiffOn.comp (hτ.prodMk contDiff_const).contMDiff.contMDiffOn
        fun v _ => ⟨trivial, by norm_num⟩)))
  · exact (hψ e).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨(hτm q.1).1, hq.2⟩
  · have hv := hν _ (hτm v).1 (hτm v).2
    have hm : ∀ s ∈ ({0, 1} : Set ℝ), ν j (s, t) ∈ Icc (-1 : ℝ) 1 := by
      rintro s (rfl | rfl)
      exacts [hv.mem j _ ⟨by norm_num, ht⟩, hv.mem j _ ⟨by norm_num, ht⟩]
    obtain ⟨h1, h2⟩ := hv.ends j _ _ (hab (τ v) j) t ht
    exact ⟨(hab (τ v) j _ (hm 0 (Or.inl rfl))).1.trans h1.symm,
      (hab (τ v) j _ (hm 1 (Or.inr rfl))).2.trans h2.symm⟩

/-- **A link has one class.** -/
theorem IsLinkClass.unique {L : Set (F × ℝ)} {x x' : StandardSkein o κ R A}
    (h : IsLinkClass hκ hc hc1 L x) (h' : IsLinkClass hκ hc hc1 L x') : x = x' := by
  obtain ⟨k, β, H, ζ, ψ, θ, hF, hL, rfl⟩ := h
  obtain ⟨k', β', H', ζ', ψ', θ', hF', hL', rfl⟩ := h'
  have hS : ⋃ e, ζ e '' Icc (-1) 1 = ⋃ e, ζ' e '' Icc (-1) 1 :=
    (inter_boundary_eq_iUnion hL hF.isFramedPoints).symm.trans
      (inter_boundary_eq_iUnion hL' hF'.isFramedPoints)
  obtain rfl : k = k' := hF.length_eq hF' hκ hS
  obtain ⟨rfl : β = β', rfl : H = H'⟩ := hF.list_eq hF' hκ hS
  obtain ⟨τ, hτ, hζ'⟩ := hF.exists_reparam hF' hκ hS
  refine congrArg (fun y => (⟨k, β, y⟩ : StandardSkein o κ R A)) ?_
  rw [IsEndFrame.linearMap_of_reparam hκ hc hc1 hF' hF.isFramedPoints hτ hζ' hL]
  exact DFunLike.congr_fun (hF.linearMap_eq hκ hc hc1 _).symm _

/-- Links of the marked surface with the same ends are relative links for the same framed points. -/
theorem IsLinkClass.isRelLink {β : Fin k → Fin r} {H : Fin k → ℝ} {ζ : Fin k → ℝ → F × ℝ}
    {ψ θ : Fin k → ℝ → ℝ} {L L' : Set (F × ℝ)} {x' : StandardSkein o κ R A}
    (h' : IsLinkClass hκ hc hc1 L' x') (hF : IsEndFrame B κ β H ζ ψ θ)
    (hL : Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ L)
    (he : L ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ) =
      L' ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (F × ℝ)) :
    Directed.IsRelLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ζ L' := by
  obtain ⟨k', β', H', ζ', ψ', θ', hF', hL', -⟩ := h'
  have hS : ⋃ e, ζ e '' Icc (-1) 1 = ⋃ e, ζ' e '' Icc (-1) 1 := by
    rw [← inter_boundary_eq_iUnion hL hF.isFramedPoints,
      ← inter_boundary_eq_iUnion hL' hF'.isFramedPoints, he]
  obtain rfl : k = k' := hF.length_eq hF' hκ hS
  obtain ⟨rfl : β = β', rfl : H = H'⟩ := hF.list_eq hF' hκ hS
  obtain ⟨τ, hτ, hζ⟩ := hF'.exists_reparam hF hκ hS.symm
  exact hL'.reparam hF'.isFramedPoints hτ hζ

end MixedLemmas.Skein
