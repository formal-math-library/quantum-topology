import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.BetaPush
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Site
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement

/-!
# The slid circle set aside

At a site of a slide the circle which is slid is pushed to a parallel on the side away from the
bridge, by an isotopy of the surface that keeps the alpha curves.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.parallelSystem`: the system after the push.

## Main results

* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_parallelMove`: it is a beta move.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

namespace CurveSystem.SlideSite

variable {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (site : H.SlideSite o)

/-- The system with the circle that is slid replaced by its parallel at height `-δ`. -/
def parallelSystem (δ : ℝ) : CurveSystem S m k :=
  ⟨H.alpha, update H.beta site.src (range fun x => site.map (x, -δ)), H.base⟩

variable [T2Space S]

/-- The circle that is slid is carried to a parallel by an isotopy of the surface that moves
nothing outside a strip about it and keeps the alpha curves. -/
theorem exists_push (hd : Pairwise (Disjoint on H.beta)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ Φ : ℝ → S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S => Φ p.1 p.2) ∧
      (∀ z, Φ 0 z = z) ∧ (∀ t i, Φ t (H.base i) = H.base i) ∧
      IsOrientationPreserving o o (Φ 1).symm ∧
      (∀ z, Φ 1 z ∈ H.alphaUnion ↔ z ∈ H.alphaUnion) ∧
      (fun i => Φ 1 '' H.beta i) = (site.parallelSystem δ).beta := by
  have he := (site.isOrientedBand_levelBand (c := 0) (Or.inl (by norm_num))).1
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set s := 1 / (2 * (B + 1)) with hs
  have hs0 : 0 < s := by positivity
  set w : ℝ × ℝ → ℝ := fun q => -s * χ q.2 with hw
  have hws : ContDiff ℝ ∞ w := contDiff_const.mul (χ.contDiff.comp contDiff_snd)
  have hbd : ∀ q, |w q| ≤ s := fun q => by
    rw [hw, abs_mul, abs_neg, abs_of_pos hs0, abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_right hs0.le χ.le_one
  have hpos : ∀ q : ℝ × ℝ, 0 < 1 + fderiv ℝ w q (0, 1) := fun q => by
    have h1 := (((χ.contDiffAt (n := (⊤ : ℕ∞))).differentiableAt (by simp)).hasFDerivAt.comp q
      (hasFDerivAt_snd (p := q))).const_mul (-s)
    rw [show w = fun q => -s * ((χ : ℝ → ℝ) ∘ Prod.snd) q from rfl, h1.fderiv]
    have h2 : |fderiv ℝ χ q.2 1| ≤ B :=
      ((fderiv ℝ χ q.2).le_opNorm 1).trans (by simpa using hB q.2)
    have h3 : s * B < 1 := by
      rw [hs, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    nlinarith [abs_le.1 h2]
  obtain ⟨g, ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, K, hK, hKV, hfix⟩, hg⟩ :=
    he.exists_isIsotopicToIdIn_apply_eq_add (X := fun q => w q • ((0 : ℝ), (1 : ℝ))) (r := 1)
      (fun q => by simp [hw]) (fun q hq => by
        simp [hw, χ.zero_of_le_dist (show χ.rOut ≤ dist q.2 0 by simpa using hq)])
      (exists_isotopy_along hws hbd _ hpos) (V := range (site.levelBand 0))
      fun x s' _ => mem_range_self _
  have hlev : ∀ q, site.levelBand 0 q = site.map (q.1, squeezeLine (1 / 2) q.2) := fun q => by
    simp [levelBand]
  have hmem : ∀ q : ℝ × ℝ, (q.1, squeezeLine (1 / 2) q.2) ∈ bridgeDomain site.width := fun q => by
    have := site.levelBand_mem (c := 0) (Or.inl (by norm_num)) q
    rwa [zero_add] at this
  have hsq : ∀ t : ℝ, -(1 / 2) < squeezeLine (1 / 2) t ∧ squeezeLine (1 / 2) t < 1 / 2 := fun t =>
    abs_lt.1 (abs_squeezeLine_lt (by norm_num) t)
  set δ := squeezeLine (1 / 2) s with hδ
  refine ⟨δ, by rw [hδ, ← squeezeLine_zero (1 / 2)]
                exact strictMono_squeezeLine (by norm_num) hs0, (hsq s).2, Φ, hΦ, hΦ0,
    fun t i => hfix t _ fun h => ?_, ?_, fun z => ?_, funext fun i => ?_⟩
  · obtain ⟨q, hq⟩ := hKV h
    exact site.base_notMem i ⟨_, hmem q, (hlev q).symm.trans hq⟩
  · exact IsCompactlyIsotopicToId.isOrientationPreserving
      ⟨fun t => (Φ t).symm, hΦ', hΦ, fun x => (Φ 0).injective
        (((Φ 0).apply_symm_apply x).trans (hΦ0 x).symm), rfl, K, hK, fun t x hx =>
          (Φ t).injective (((Φ t).apply_symm_apply x).trans (hfix t x hx).symm)⟩
  · by_cases hz : z ∈ K
    · obtain ⟨q, rfl⟩ := hKV hz
      rw [hΦ1, hg, hlev, hlev, site.alpha_iff _ (hmem _), site.alpha_iff _ (hmem _)]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, add_zero]
      constructor <;> rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact Or.inl ⟨by linarith [(hsq q.2).2], h⟩
      · exact absurd h (by linarith [(hsq (q + w q • ((0 : ℝ), (1 : ℝ))).2).2])
      · exact Or.inl ⟨by linarith [(hsq (q + w q • ((0 : ℝ), (1 : ℝ))).2).2], h⟩
      · exact absurd h (by linarith [(hsq q.2).2])
    · rw [hfix 1 z hz]
  · simp only [parallelSystem, beta_triple]
    by_cases hi : i = site.src
    · subst hi
      rw [update_self, ← site.range_src, ← range_comp]
      congr 1
      funext x
      show Φ 1 (site.map (x, 0)) = _
      rw [← site.levelBand_zero, hΦ1, hg, hlev]
      have h1 : χ (0 : ℝ) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
      simp [hw, h1, hδ, squeezeLine_neg]
    · rw [update_of_ne hi]
      refine (image_congr fun z hz => hfix 1 z fun h => ?_).trans (image_id _)
      obtain ⟨q, rfl⟩ := hKV h
      rw [hlev] at hz
      rcases (site.beta_iff _ (hmem q)).1 (mem_iUnion.2 ⟨i, hz⟩) with h0 | h3
      · refine Set.disjoint_left.1 (hd hi) hz ?_
        rw [show squeezeLine (1 / 2) q.2 = 0 from h0, ← site.range_src]
        exact mem_range_self q.1
      · linarith [show squeezeLine (1 / 2) q.2 = 3 from h3, (hsq q.2).2]

end CurveSystem.SlideSite

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- Setting the slid circle aside is a beta move. -/
theorem exists_parallelMove (H : PointedHeegaardDiagram)
    (site : H.curves.SlideSite H.orientation) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∃ H', H.IsCurveChange (site.parallelSystem δ) H' ∧
      H.IsBetaMove H' := by
  obtain ⟨δ, hδ, hδ', Φ, hΦ, h0, hw, ho, ha, hβ⟩ := site.exists_push H.beta_disjoint
  refine ⟨δ, hδ, hδ', H.exists_betaMove_of_push hΦ h0 hw ?_ ?_⟩
  · rw [hβ]; rfl
  · have h := H.isTransverse.image_beta (Φ 1) ho ha
    rwa [hβ] at h

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
