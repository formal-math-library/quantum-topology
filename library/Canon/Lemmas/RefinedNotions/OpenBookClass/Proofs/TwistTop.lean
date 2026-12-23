/-
The top generator of the upper circles of a twist.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.LensTops
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TwistTriple
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateBands

/-!
# The upper circles of a twist

In the triple of a twist the circles at one height and the slowly climbing ones meet twice in each
band but that of the twist, at the ends of two lenses, and once in that band.  The upper corners of
the lenses are on the page.

## Main results

* `RefinedNotions.OpenBookClass.exists_isOnceCrossed_twist`
-/

open Set Function HeegaardFloer Manifold3 FurtherProofs.ContactClass
open FloerTheory.TorsionNonvanishing (exists_topBands)
open FloerAnalysis.Surgery (range_graphCircle)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d}
  {κ ε k : ℝ} {z : S} {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {θ : S → M} {θ' : S → N} {H₁ H₂ : Set M} {H₁' H₂' : Set N}

/-- **The normal form of the upper circles of a twist**, with the upper corners of the lenses. -/
theorem exists_isOnceCrossed_twist (h : IsTwistSurface a G B Q i₀ κ z)
    (hs : IsSlowTwist G B i₀ κ ε k) (hoff : ∀ i ≠ i₀, G i (-Real.arccos k, κ) ∉ circleSet a)
    (hb : IsComplexHeegaardDiagram o d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => θ ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ ∘ levelCircles G κ i) (fun _ => θ z) θ)
    (hc : IsComplexHeegaardDiagram o' d 1 H₁' H₂' (fun i : Fin (d + 1 - 1) => θ' ∘ a i)
      (fun i : Fin (d + 1 - 1) => θ' ∘ slowCircles G B i₀ κ ε k i) (fun _ => θ' z) θ') :
    ∃ (n : ℕ) (em : Fin n → Fin d) (H : Fin n → ℝ × ℝ → S),
      IsOnceCrossed ((twistTriple h hs hoff hb hc).pair 1 2 (by decide)) 1 i₀ em H ∧
        ∀ i, H i (0, 0) = G (em i) (Real.arccos k, κ) := by
  obtain ⟨n, em, hem, hemr, hfam⟩ := h.exists_isBandFamily hs
  have hne : ∀ i, em i ≠ i₀ := fun i => hemr.subset (mem_range_self i)
  have hk : |k| < 1 := abs_lt.2 ⟨by linarith [hs.shift_mem.1], by linarith [hs.shift_mem.2]⟩
  obtain ⟨H, hH, hpos, hlow, hup, htop⟩ := exists_topBands hfam (f := fun _ _ => κ)
    (g := fun _ => slowHeight κ ε k) (fun _ => contDiff_const) (fun _ => contDiff_slowHeight)
    (fun _ _ => rfl) (fun _ => periodic_slowHeight) (fun _ _ => h.abs_level_lt)
    (fun _ => h.abs_slowHeight_lt hs) fun _ => isTwoCrossing_slowHeight hs.slope_mem.1 hk
  refine ⟨n, em, H, ⟨fun i j hij => disjoint_left.2 ?_, ?_, hem, Set.ext_iff.1 hemr,
    ⟨hH.isBand, hH.eq_of_apply_eq, fun i p hp hm => hH.notMem i p hp ?_⟩, hpos, fun i => ?_,
    fun i => ?_⟩, fun i => (htop i).trans (if_pos (h.isPositiveAt _))⟩
  · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    exact hij (h.exists_of_mem_inter hs hv.symm).1.symm
  · exact (congrArg ncard (h.inter_eq_singleton hs)).trans (ncard_singleton _)
  · rcases hm with ⟨_, rfl⟩ | hm
    exacts [Or.inl rfl, Or.inr hm]
  · exact (range_graphCircle ((h.isBand _).periodic_graph fun _ => rfl)).trans (hlow i).symm
  · refine (range_graphCircle ((h.isBand_update _).periodic_graph periodic_slowHeight)).trans ?_
    rw [Equiv.Perm.one_apply, update_of_ne (hne i)]
    exact (hup i).symm

end RefinedNotions.OpenBookClass

end
