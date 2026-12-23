/-
Classes of links with horizontal ends in the relative skein module of the standard ends.
-/
import Canon.Lemmas.Skein.Relative.Transport
import Canon.Lemmas.MixedLemmas.Skein.EndArc
import Canon.Lemmas.MixedLemmas.Skein.EndHeights
import Canon.Lemmas.MixedLemmas.Skein.MovingEnds

/-!
# Links with horizontal ends

A link whose ends are horizontal arcs over the marked points has a class in the relative skein
module of the standard ends: the heights of its ends are moved to `1, 2, …, k`, and then the link
ends on sub-arcs of the standard ends.

## Main definitions

* `MixedLemmas.Skein.IsEndClass`: the class of a link with horizontal ends.

## Main results

* `MixedLemmas.Skein.IsEndClass.unique`: a link has one class.
* `MixedLemmas.Skein.IsEndClass.narrow`: cutting a link down to sub-bands does not change its class.
* `MixedLemmas.Skein.IsEndClass.of_family`: moving a link does not change its class.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- An injective map carries sub-band reparametrisations to such. -/
theorem isSubBandParam_comp_left {W W' : Type*} {k m : ℕ} {Θ : W → W'} (hΘ : Function.Injective Θ)
    {ξ ξ' : Fin k → ℝ → W} {ξ₁ ξ₁' : Fin k → ℝ → W'}
    (h : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ₁ i t)
    (h' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ' i t) = ξ₁' i t) {a : Fin m → ℝ × ℝ → W}
    {ν : Fin m → ℝ × ℝ → ℝ} (hν : IsSubBandParam ξ ξ' a ν) :
    IsSubBandParam ξ₁ ξ₁' (fun j q => Θ (a j q)) ν := by
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  refine ⟨hν.contDiffOn, hν.deriv_pos, hν.mem, fun j i i' hii t ht => ?_⟩
  have h0 := hν.mem j (0, t) ⟨left_mem_Icc.2 zero_le_one, ht⟩
  have h1 := hν.mem j (1, t) ⟨right_mem_Icc.2 zero_le_one, ht⟩
  obtain ⟨e0, e1⟩ := hν.ends j i i' (fun s hs =>
    ⟨hΘ ((hii s hs).1.trans (h i _ (hneg s hs)).symm), hΘ ((hii s hs).2.trans (h i' s hs).symm)⟩)
    t ht
  rw [← h' i _ (hneg t ht), ← h' i' t ht, e0, e1, h i _ (hneg _ h0), h i' _ h1]
  exact ⟨rfl, rfl⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r k n m : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- The element `x` of the relative skein module of the standard ends `fibreEnds κ β` is the
**class** of the set `K`, a link whose ends are the horizontal arcs at the heights `H` with the
coordinates `θ`: when these heights are moved to the standard ones, `K` becomes a link on sub-arcs
of the standard ends, and `x` is its class. -/
def IsEndClass (hκ : IsEndCharts o B κ) (β : Fin k → Fin r) (c : F → ℝ) {R : Type*} [CommRing R]
    {A : Rˣ} (H : Fin k → ℝ) (θ : Fin k → ℝ → ℝ) (K : Set (F × ℝ))
    (x : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A) : Prop :=
  ∃ hθ : ∀ e, IsSubArcParam (θ e),
    subArcEquiv (thickenedOrientation o) (isFramedPoints_fibreEnds hκ β) hθ R A x =
      Directed.RelSkeinModule.mk (thickenedOrientation o) univ
        (fun e t => fibreEnds κ β e (θ e t)) R A
        (standardHeights β c H '' K)

namespace IsEndClass

variable {hκ : IsEndCharts o B κ} {β : Fin k → Fin r} {c : F → ℝ} {R : Type*} [CommRing R]
  {A : Rˣ} {H : Fin k → ℝ} {θ θ' : Fin k → ℝ → ℝ} {K : Set (F × ℝ)}
  {x x' : Directed.RelSkeinModule (thickenedOrientation o) univ (fibreEnds κ β) R A}

/-- A link with horizontal ends has one class. -/
theorem unique (h : IsEndClass hκ β c H θ K x) (h' : IsEndClass hκ β c H θ K x') : x = x' := by
  obtain ⟨hθ, e⟩ := h
  obtain ⟨_, e'⟩ := h'
  exact (subArcEquiv _ (isFramedPoints_fibreEnds hκ β) hθ R A).injective (e.trans e'.symm)

/-- **Narrower links have the same class.** -/
theorem narrow (hβ : Monotone β) (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
    (hc1 : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i) (hH : IsIncreasing β H)
    {b : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {ν : Fin m → ℝ × ℝ → ℝ}
    (hp : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (endArc κ β H θ) b a)
    (h : IsEndClass hκ β c H θ (bandSet b ∪ arcSet a) x) {ψ : Fin k → ℝ → ℝ}
    (hψ : ∀ e, IsSubArcParam (ψ e)) (hθ' : ∀ e, IsSubArcParam (θ' e))
    (hθψ : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, θ' e t = θ e (ψ e t))
    (hν : IsSubBandParam (endArc κ β H θ) (endArc κ β H θ') a ν) :
    IsEndClass hκ β c H θ' (bandSet b ∪ arcSet (subRect a ν)) x := by
  obtain ⟨hθ, e⟩ := h
  refine ⟨hθ', ?_⟩
  obtain ⟨Θ, hΘ, -⟩ := exists_diffeomorph_standardHeights o hβ hc hH
  have hV : ∀ {θ : Fin k → ℝ → ℝ}, (∀ e, IsSubArcParam (θ e)) → ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1,
      Θ (endArc κ β H θ e t) = fibreEnds κ β e (θ e t) := fun hθ e t ht => by
    rw [hΘ]
    exact standardHeights_apply hβ hc1 hH e ((hθ e).2.2 ht)
  have key := subArcEquiv_subArcEquiv_symm_mk (thickenedOrientation o)
    (isFramedPoints_fibreEnds hκ β) R A hθ hθ' hψ hθψ (hp.image_diffeomorph Θ (hV hθ))
    (isSubBandParam_comp_left Θ.injective (hV hθ) (hV hθ') hν)
  have himg : ∀ a : Fin m → ℝ × ℝ → F × ℝ, standardHeights β c H '' (bandSet b ∪ arcSet a) =
      bandSet (fun i p => Θ (b i p)) ∪ arcSet fun j p => Θ (a j p) := fun a => by
    rw [← hΘ, image_union, bandSet_comp, arcSet_map]
  rw [himg] at e ⊢
  rw [← e, LinearEquiv.symm_apply_apply] at key
  exact key

/-- **Moving links keep their class.**  The class of a link with horizontal ends does not change
when the link moves through such links, the ends over each marked point staying in their order. -/
theorem of_family (hβ : Monotone β) (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ c)
    (hc1 : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, c ((κ i).symm (halfPoint 0 y)) = i)
    {b : ℝ → Fin n → ℝ × ℝ → F × ℝ} {a : ℝ → Fin m → ℝ × ℝ → F × ℝ} {H : ℝ → Fin k → ℝ}
    {θ : ℝ → Fin k → ℝ → ℝ} {i₀ i₁ : Fin m → Fin k}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => a q.1 j q.2) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hH : ∀ e, ContDiff ℝ ∞ fun v => H v e) (hHi : ∀ v, IsIncreasing β (H v))
    (hθ : ∀ e, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => θ q.1 e q.2) (univ ×ˢ Icc (-1) 1))
    (hθs : ∀ v e, IsSubArcParam (θ v e))
    (hp : ∀ v, IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ (endArc κ β (H v) (θ v)) (b v) (a v))
    (hi : ∀ v j, ∀ t ∈ Icc (-1 : ℝ) 1, a v j (0, t) = endArc κ β (H v) (θ v) (i₀ j) (-t) ∧
      a v j (1, t) = endArc κ β (H v) (θ v) (i₁ j) t) {u u' : ℝ}
    (h : IsEndClass hκ β c (H u) (θ u) (bandSet (b u) ∪ arcSet (a u)) x) :
    IsEndClass hκ β c (H u') (θ u') (bandSet (b u') ∪ arcSet (a u')) x := by
  obtain ⟨_, e⟩ := h
  refine ⟨hθs u', ?_⟩
  choose Θ hΘ _ using fun v => exists_diffeomorph_standardHeights o hβ hc (hHi v)
  have hV : ∀ v e, ∀ t ∈ Icc (-1 : ℝ) 1,
      Θ v (endArc κ β (H v) (θ v) e t) = fibreEnds κ β e (θ v e t) := fun v e t ht => by
    rw [hΘ]
    exact standardHeights_apply hβ hc1 (hHi v) e ((hθs v e).2.2 ht)
  have himg : ∀ v, standardHeights β c (H v) '' (bandSet (b v) ∪ arcSet (a v)) =
      bandSet (fun i p => Θ v (b v i p)) ∪ arcSet fun j p => Θ v (a v j p) := fun v => by
    rw [← hΘ, image_union, bandSet_comp, arcSet_map]
  have key := subArcEquiv_symm_mk_eq_of_family (thickenedOrientation o)
    (isFramedPoints_fibreEnds hκ β) R A (b := fun v i p => Θ v (b v i p))
    (a := fun v j p => Θ v (a v j p)) (θ := θ) (i₀ := i₀) (i₁ := i₁) (fun i => ?_) (fun j => ?_) hθ
    hθs (fun v => (hp v).image_diffeomorph (Θ v) (hV v)) (fun v j t ht => ?_) u u'
  · rw [himg] at e ⊢
    rw [← e, LinearEquiv.symm_apply_apply] at key
    rw [key, LinearEquiv.apply_symm_apply]
  · simp only [hΘ]
    exact contMDiffOn_univ.1 (contMDiffOn_standardHeights hβ hc (h := fun q : ℝ × ℝ × ℝ => H q.1)
      (fun e => ((hH e).comp contDiff_fst).contDiffOn) (fun q _ => hHi q.1) (hb i).contMDiffOn)
  · simp only [hΘ]
    exact contMDiffOn_standardHeights hβ hc (h := fun q : ℝ × ℝ × ℝ => H q.1)
      (fun e => ((hH e).comp contDiff_fst).contDiffOn) (fun q _ => hHi q.1) (ha j)
  · rw [(hi v j t ht).1, (hi v j t ht).2, hV v _ t ht, hV v _ (-t) ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩]
    exact ⟨rfl, rfl⟩

end IsEndClass

end MixedLemmas.Skein
