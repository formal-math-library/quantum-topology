/-
Slides of the boundary of a marked surface back along a forward flow.
-/
import Canon.Lemmas.MixedLemmas.Skein.BoundaryMotion
import Canon.Lemmas.MixedLemmas.Skein.FlowTime

/-!
# Sliding back along a forward flow

Places on the boundary of a surface that a forward flow reaches from the marked points slide back
along this flow, those first which take the shortest time, while the marked points stay fixed.

## Main results

* `FurtherNotions.MarkedLinks.eq_of_apply_eq`: a forward flow reaches a place from one marked point.
* `FurtherNotions.MarkedLinks.exists_isSlide_apply_eq`: sliding back along a forward flow.
-/

open scoped Manifold ContDiff Topology
open Set MixedLemmas.Skein

noncomputable section

namespace FurtherNotions.MarkedLinks

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {φ : ℝ → F → F}

/-- A forward flow carries different marked points, or one at different times, to different
places. -/
theorem eq_of_apply_eq (hφ : IsForwardFlow o B φ) {p q : F × ℝ} (hp : p.1 ∈ B ∧ 0 < p.2)
    (hq : q.1 ∈ B ∧ 0 < q.2) (h : φ p.2 p.1 = φ q.2 q.1) : p = q := by
  obtain ⟨b, t⟩ := p
  obtain ⟨b', t'⟩ := q
  obtain rfl : b = b' := hφ.eq_of_apply_eq hφ hp.1 hq.1 hp.2 hq.2 h
  exact Prod.ext rfl (hφ.injective hp.1 h)

/-- **Sliding back along a forward flow.**  Finitely many places, reached from marked points by a
forward flow, slide back along the flow to the places reached in a fixed part of the time.  The
slide fixes the marked points and finitely many points off its way. -/
theorem exists_isSlide_apply_eq (hφ : IsForwardFlow o B φ) (hB : B.Finite) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) (T : Finset (F × ℝ)) (hT : ∀ p ∈ T, p.1 ∈ B ∧ 0 < p.2) {Q : Set F}
    (hQ : Q.Finite) (hQT : ∀ p ∈ T, ∀ t ∈ Icc (c * p.2) p.2, φ t p.1 ∉ Q) :
    ∃ σ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, IsSlide (B ∪ Q) σ ∧
      ∀ p ∈ T, σ (φ p.2 p.1) = φ (c * p.2) p.1 := by
  classical
  induction T using Finset.induction_on_max_value (fun p : F × ℝ => p.2) generalizing Q with
  | empty => exact ⟨_, IsSlide.refl _, by simp⟩
  | insert a s has hmax ih =>
    have ha := hT a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.1 ∈ B ∧ 0 < p.2 := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hle : ∀ {t : ℝ}, 0 < t → c * t ≤ t := fun ht => mul_le_of_le_one_left ht.le hc.2
    obtain ⟨σ, hσ, hσs⟩ := ih hs (hQ.insert (φ a.2 a.1)) fun p hp t ht h => by
      rcases h with h | h
      · have h1 := Prod.ext_iff.1 (eq_of_apply_eq hφ (p := (p.1, t))
          ⟨(hs p hp).1, (mul_pos hc.1 (hs p hp).2).trans_le ht.1⟩ ha h)
        have h2 : p = a := Prod.ext h1.1 ((hmax p hp).antisymm (h1.2.ge.trans ht.2))
        exact has (h2 ▸ hp)
      · exact hQT p (Finset.mem_insert_of_mem hp) t ht h
    set K : Set F := (B ∪ Q) ∪ (fun p : F × ℝ => φ (c * p.2) p.1) '' s with hK
    have hKf : K.Finite := (hB.union hQ).union (s.finite_toSet.image _)
    obtain ⟨ψ, hψ, hψa⟩ := exists_isSlide_of_isPreconnected hKf.isClosed
      (J := (fun t => φ t a.1) '' Icc (c * a.2) a.2)
      (isPreconnected_Icc.image _ (hφ.contMDiff_apply a.1).continuous.continuousOn)
      (by rintro _ ⟨t, -, rfl⟩; exact hφ.isBoundaryPoint ha.1 t) (disjoint_left.2 (by
        rintro _ ⟨t, ht, rfl⟩ ((h | h) | ⟨p, hp, h⟩)
        · exact (hφ.forward ha.1).1 t ((mul_pos hc.1 ha.2).trans_le ht.1) h
        · exact hQT a (Finset.mem_insert_self a s) t ht h
        · have h1 := Prod.ext_iff.1 (eq_of_apply_eq hφ (p := (p.1, c * p.2)) (q := (a.1, t))
            ⟨(hs p hp).1, mul_pos hc.1 (hs p hp).2⟩
            ⟨ha.1, (mul_pos hc.1 ha.2).trans_le ht.1⟩ h)
          have h2 : p = a := Prod.ext h1.1 ((hmax p hp).antisymm
            (le_of_mul_le_mul_left (ht.1.trans h1.2.ge) hc.1))
          exact has (h2 ▸ hp))) (x := φ a.2 a.1) (y := φ (c * a.2) a.1)
      ⟨a.2, ⟨hle ha.2, le_rfl⟩, rfl⟩ ⟨c * a.2, ⟨le_rfl, hle ha.2⟩, rfl⟩
    refine ⟨σ.trans ψ, (hσ.mono (union_subset_union_right B (subset_insert _ Q))).trans
      (hψ.mono subset_union_left), fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact (congrArg ψ (hσ.apply_eq (Or.inr (mem_insert _ Q)))).trans hψa
    · exact (congrArg ψ (hσs p hp)).trans (hψ.apply_eq (Or.inr ⟨p, hp, rfl⟩))

end FurtherNotions.MarkedLinks
