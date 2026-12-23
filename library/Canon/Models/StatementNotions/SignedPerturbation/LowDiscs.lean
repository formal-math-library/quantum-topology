/-
Discs of low index that are cut out transversally.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.RegularManifold
import Canon.Models.FurtherTheory.FloerCount.Discs
import Canon.StatementNotions.SignedPerturbation

/-!
# Discs of low index

If the discs of index at most one are cut out transversally, as at a generic path, then those of
index at most zero are constant.

## Main results

* `StatementNotions.eq_of_hasRegularLowDiscs`: the discs of index at most zero.
-/

open scoped Manifold ContDiff ENNReal
open FurtherTheory.FloerCount FloerAnalysis HeegaardFloer Metric Set
open FloerAnalysis.AnalyticBridge (data)

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {D : AnalyticDiagram X.orientation}
  {J : D.StructurePath} {G : Set D.Generator}

/-- **Discs of index at most zero are constant** if those of index at most one are cut out
transversally. -/
theorem eq_of_hasRegularLowDiscs
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (H : HasRegularLowDiscs (range ∘ D.lower) (range ∘ D.upper) (Subtype.val '' G) J)
    {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {μ : ℤ} (hμ0 : μ ≤ 0) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) (c : closedBall (0 : ℂ) 1) : u c = x := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (u c)
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
    rw [← hp, ← hq]
    exact congrArg _ (funext fun k => (hd ▸ k).elim0)
  by_contra hc
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h2 : (2 : ℝ≥0∞) < 4 := by norm_num
  have h4 : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let A := data D hd
  let K : A.PathsOf := ⟨J, hJ⟩
  have hi : TR.HasDiscIndex A 4 := TR.hasDiscIndex_of_smooth h2 h4 (hasSmoothDiscs A)
  have h1 := (TR.regular_moduli (J := K) (x := x) (y := y) (φ := φ) h2 h4 hi (hasSmoothDiscs A x y)
    (fun v hv => ?_) hμ).1 hμ0
  · exact eq_empty_iff_forall_notMem.1 h1 u ⟨hu, c, ⟨-Complex.I, by simp⟩, fun e =>
      hc (e.trans (hu.2.choose.1 _ rfl))⟩
  · obtain ⟨hw, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hv.1
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ := hasDiscCharts A 4 K x y v hw
    obtain ⟨hsm, hends⟩ := hasSmoothDiscs A x y K v hw
    obtain ⟨r, hr, hm, hl, hs⟩ := H x.1 (mem_image_of_mem _ hx) y.1 (mem_image_of_mem _ hy) φ μ
      (hμ0.trans zero_le_one) hμ v hv.1
    obtain ⟨-, _, rfl, -⟩ := hv.1
    exact FloerTheory.GenericPaths.isRegularDisc_of_surjOn h2 h4 K.2.1 hw.1 hw.2 hsm hends h
      (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) K) hξ (hi K x y v hw Φ Ψ V W ρ R h ξ hξ).1
      hr hm hl hs

/-- So the path has no such discs. -/
theorem hasNoLowDiscs_of_hasRegularLowDiscs
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (H : HasRegularLowDiscs (range ∘ D.lower) (range ∘ D.upper) (Subtype.val '' G) J)
    (z : D.Surface) :
    HasNoLowDiscs f (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' G) J := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ0 hμ - u hu
  exact eq_of_hasRegularLowDiscs hJ H hx hy hμ0 hμ hu

end StatementNotions
