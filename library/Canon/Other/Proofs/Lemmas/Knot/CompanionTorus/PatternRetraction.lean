import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternSurface
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Extension

/-!
# The outer torus and the region of a pattern tube

The region retracts from the solid torus without the core of the tube, so an outer torus that
carries the fundamental group of the latter carries that of the region.

## Main results

* `Canon.CompanionTorus.IsPatternTube.bijective_outer`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

namespace CompanionTorus

open Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)
open SolidTorus

variable {f : Circle × ℂ → Circle × ℂ}

/-- An outer torus that carries the fundamental group of the solid torus without the core of the
tube carries that of the region. -/
theorem IsPatternTube.bijective_outer (hf : IsPatternTube f)
    {ι : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ f '' (univ ×ˢ {0})})}
    (hι : ∀ x, (ι x : SolidTorus) = boundaryMap x)
    (hπ : ∀ x, Bijective (FundamentalGroup.map ι x)) (x : Torus) :
    Bijective (FundamentalGroup.map hf.outer x) := by
  classical
  have hne := hf.isOpenEmbedding
  let κ : C(patternRegion f, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ f '' (univ ×ˢ {0})}) :=
    ⟨fun y => ⟨(y.1.1, ⟨y.1.2, mem_closedBall_zero_iff.2 y.2.1⟩), fun h =>
      y.2.2 (image_mono (prod_mono subset_rfl (by simp)) h)⟩, by fun_prop⟩
  -- the retraction
  let c : {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ f '' (univ ×ˢ {0})} → Circle × ℂ :=
    fun p => (p.1.1, p.1.2)
  have hc : Continuous c := by fun_prop
  let R : {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ f '' (univ ×ˢ {0})} → Circle × ℂ := fun p =>
    if h : ∃ q : Circle × ℂ, ‖q.2‖ ≤ 1 ∧ f q = c p then f (h.choose.1, direction h.choose.2)
    else c p
  have hRin : ∀ p (q : Circle × ℂ), ‖q.2‖ ≤ 1 → f q = c p → R p = f (q.1, direction q.2) := by
    intro p q hq hfq
    have h : ∃ q : Circle × ℂ, ‖q.2‖ ≤ 1 ∧ f q = c p := ⟨q, hq, hfq⟩
    simp only [R, dif_pos h, hne.injective (h.choose_spec.2.trans hfq.symm)]
  have hRout : ∀ p, c p ∉ f '' (univ ×ˢ ball 0 1) → R p = c p := by
    intro p hp
    by_cases h : ∃ q : Circle × ℂ, ‖q.2‖ ≤ 1 ∧ f q = c p
    · obtain ⟨q, hq, hfq⟩ := h
      have h1 : ‖q.2‖ = 1 := hq.antisymm (not_lt.1 fun h' =>
        hp ⟨q, ⟨trivial, mem_ball_zero_iff.2 h'⟩, hfq⟩)
      have h0 : q.2 ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)
      rw [hRin p q hq hfq, ← hfq]
      exact congrArg f (Prod.ext rfl (by rw [coe_direction h0, h1, inv_one, one_smul]))
    · exact dif_neg h
  have hRc : Continuous R := by
    rw [← continuousOn_univ, show (univ : Set {p : SolidTorus //
        (p.1, (p.2 : ℂ)) ∉ f '' (univ ×ˢ {0})}) = c ⁻¹' (f '' (univ ×ˢ closedBall 0 1)) ∪
          c ⁻¹' (f '' (univ ×ˢ ball 0 1))ᶜ from
      (eq_univ_of_forall fun p => (em (c p ∈ f '' (univ ×ˢ ball 0 1))).imp
        (fun h => image_mono (prod_mono subset_rfl ball_subset_closedBall) h) id).symm]
    refine ContinuousOn.union_of_isClosed ?_ (hc.continuousOn.congr fun p hp => hRout p hp)
      ((hf.isClosed_image_closedBall 1).preimage hc)
      ((hne.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl.preimage hc)
    rw [continuousOn_iff_continuous_domRestrict]
    let q : (c ⁻¹' (f '' (univ ×ˢ closedBall (0 : ℂ) 1)) : Set _) → Circle × ℂ := fun p =>
      hne.isEmbedding.toHomeomorph.symm ⟨c p, image_subset_range _ _ p.2⟩
    have hq : ∀ p, f (q p) = c p := fun p =>
      congrArg Subtype.val (hne.isEmbedding.toHomeomorph.apply_symm_apply _)
    have hq1 : ∀ p, ‖(q p).2‖ ≤ 1 ∧ (q p).2 ≠ 0 := fun p => by
      obtain ⟨w, ⟨-, hw⟩, hwp⟩ := p.2
      rw [← hne.injective (hwp.trans (hq p).symm)]
      exact ⟨mem_closedBall_zero_iff.1 hw, fun h0 => p.1.2 ⟨w, ⟨trivial, h0⟩, hwp⟩⟩
    have hqc : Continuous q := by fun_prop
    refine Continuous.congr (f := fun p => f ((q p).1, direction (q p).2)) ?_
      fun p => (hRin p.1 (q p) (hq1 p).1 (hq p)).symm
    exact hne.continuous.comp ((continuous_fst.comp hqc).prodMk (continuous_subtype_val.comp
      (contMDiffOn_direction.continuousOn.comp_continuous (continuous_snd.comp hqc)
        fun p => (hq1 p).2)))
  have hRmem : ∀ p, R p ∈ patternRegion f := fun p => by
    by_cases h : c p ∈ f '' (univ ×ˢ ball 0 1)
    · obtain ⟨q, hq, hfq⟩ := h
      rw [hRin p q (mem_ball_zero_iff.1 hq.2).le hfq]
      refine ⟨(hf.norm_lt _).le, fun ⟨w, hw, hwq⟩ => ?_⟩
      rw [hne.injective hwq] at hw
      simp [Circle.norm_coe] at hw
    · rw [hRout p h]
      exact ⟨mem_closedBall_zero_iff.1 p.1.2.2, h⟩
  let r : C({p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ f '' (univ ×ˢ {0})}, patternRegion f) :=
    ⟨fun p => ⟨R p, hRmem p⟩, hRc.subtype_mk _⟩
  have hrκ : ∀ y, r (κ y) = y := fun y => Subtype.ext (hRout _ y.2.2)
  have hκ : Injective (FundamentalGroup.map κ (hf.outer x)) := fun g g' h => by
    induction g using Quotient.inductionOn with | _ l
    induction g' using Quotient.inductionOn with | _ l'
    have h2 := congrArg (FundamentalGroup.mapOfEq r (hrκ _)) h
    have hl : ∀ m : Path (hf.outer x) (hf.outer x),
        FundamentalGroup.mapOfEq r (hrκ _) (FundamentalGroup.map κ _ ⟦m⟧) = ⟦m⟧ := fun m => by
      refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hrκ (m t)))
    exact (hl l).symm.trans (h2.trans (hl l'))
  have hcomp : κ.comp hf.outer = ι :=
    ContinuousMap.ext fun y => Subtype.ext (hι y).symm
  subst hcomp
  have hb : ∀ g, FundamentalGroup.map (κ.comp hf.outer) x g =
      FundamentalGroup.map κ (hf.outer x) (FundamentalGroup.map hf.outer x g) :=
    fun g => fundamentalGroup_map_comp_apply κ hf.outer x g
  refine ⟨fun g g' h => (hπ x).1 (by rw [hb, hb, h]), fun g => ?_⟩
  obtain ⟨g₀, hg₀⟩ := (hπ x).2 (FundamentalGroup.map κ (hf.outer x) g)
  exact ⟨g₀, hκ ((hb g₀).symm.trans hg₀)⟩

end CompanionTorus

end Canon
