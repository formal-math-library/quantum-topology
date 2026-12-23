import Canon.Bordism.FundamentalCycle
import Canon.Lemmas.ChernSimons.SurfaceCycles

/-!
# Smooth fundamental cycles

The smooth fundamental cycles `Manifold.SmoothFundamentalCycle` of a closed oriented manifold are
the fundamental cycles `BordismB.FundamentalCycle` that consist of smooth simplices, and every
fundamental cycle is homologous to one of them.
-/

open Set Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

variable {m : ℕ} {Y : BordismB.ClosedOrientedManifold m}

/-- A smooth fundamental cycle, as a fundamental cycle. -/
def ofSmooth (y : SmoothFundamentalCycle Y.orientation m) : BordismB.FundamentalCycle Y :=
  ⟨toSingularChain m y.chain, y.isFundamentalCycle⟩

variable (Y) in
/-- The smooth fundamental cycles are those fundamental cycles that are chains of smooth
simplices. -/
theorem bijOn_ofSmooth :
    BijOn (ofSmooth (Y := Y)) univ {y | y.chain ∈ range (toSingularChain (I := 𝓡 m) m)} := by
  refine ⟨fun y _ => ⟨y.chain, rfl⟩, ?_, ?_⟩
  · rintro ⟨c, hc⟩ - ⟨c', hc'⟩ - h
    obtain rfl : c = c' := toSingularChain_injective m (congrArg BordismB.FundamentalCycle.chain h)
    rfl
  · rintro ⟨_, hy⟩ ⟨c, rfl⟩
    exact ⟨⟨c, hy⟩, mem_univ _, rfl⟩

/-- Every fundamental cycle is homologous to a smooth one. -/
theorem exists_ofSmooth_homologous (y : BordismB.FundamentalCycle Y) :
    ∃ (y' : SmoothFundamentalCycle Y.orientation m) (w : singularChain Y.carrier (m + 1)),
      singularChainBoundary Y.carrier (m + 1) w = (ofSmooth y').chain - y.chain := by
  have of_mem (h : y.chain ∈ range (toSingularChain (I := 𝓡 m) m)) :
      ∃ (y' : SmoothFundamentalCycle Y.orientation m) (w : singularChain Y.carrier (m + 1)),
        singularChainBoundary Y.carrier (m + 1) w = (ofSmooth y').chain - y.chain := by
    obtain ⟨y', -, rfl⟩ := (bijOn_ofSmooth Y).surjOn h
    exact ⟨y', 0, by rw [map_zero, sub_self]⟩
  obtain _ | n := m
  · refine of_mem (Finsupp.mapDomain_surjective (fun τ => ?_) y.chain)
    let f := TopCat.toSSetObjEquiv (TopCat.of Y.carrier) _ τ
    refine ⟨⟨f, univ, fun _ => f (stdSimplex.vertex 0), isOpen_univ, subset_univ _,
      contMDiffOn_const, fun x => congrArg f (Subsingleton.elim _ x)⟩, ?_⟩
    exact Equiv.symm_apply_apply _ τ
  obtain hY | hY := isEmpty_or_nonempty Y.carrier
  · exact of_mem ⟨0, Finsupp.ext fun τ =>
      isEmptyElim (TopCat.toSSetObjEquiv (TopCat.of Y.carrier) _ τ (stdSimplex.vertex 0))⟩
  have : IsManifold (𝓡 (n + 1)) 1 Y.carrier := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hrι⟩ :=
    exists_smooth_retraction (n := n + 1) (M := Y.carrier)
  obtain ⟨c, hc, w, hw⟩ := exists_toSingularChain_homologous hι hU hr hmem hrι (n := n)
    y.isFundamentalCycle.boundary_eq_zero
  refine ⟨⟨c, y.isFundamentalCycle.of_boundary_eq_sub_sub ?_ (Submodule.zero_mem _) (w := -w) ?_⟩,
    w, hw⟩
  · rw [singularChainBoundary_toSingularChain, hc, map_zero]
    exact Submodule.zero_mem _
  · rw [map_neg, hw]
    abel

end SharedLemmasB
