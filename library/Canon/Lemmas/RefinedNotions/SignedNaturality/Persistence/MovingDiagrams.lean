/-
The families of a multi-diagram on nearby surfaces move.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.BaseFamily
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.MultiDiagrams
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingCrossings

/-!
# Multi-diagrams on nearby surfaces

In a trivialised family of symmetric products the families of circles of a multi-diagram move with
the diffeomorphisms of the surfaces.

## Main results

* `RefinedNotions.SignedNaturality.areMovingFamilies_curve`: they are moving families.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FurtherTheory.FloerNaturality FloerAnalysis.Transport

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {T : ℝ → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {t₀ : ℝ} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ Δ.metric g' univ t₀ W)
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T t₀} (hσ : ∀ x, h t₀ x = σ x) (hWV : W ⊆ Δ.nearDiagonal)

include hσ hWV in
/-- **The families of a multi-diagram move** with the diffeomorphisms of the surfaces. -/
theorem areMovingFamilies_curve {n : ℕ} {e : Fin n → Fin N} (he : Injective e) :
    AreMovingFamilies h Φ (fun k => D.curve (e k))
      (fun t k => (diagramAt hF (mem_univ t)).curve (e k)) t₀ where
  areCrossing := areCrossing_comp_curve he
  areCrossing' t := areCrossing_comp_curve (D := diagramAt hF (mem_univ t)) he
  curve_eq _ _ _ := rfl
  map_eq t i := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hF.apply_of_notMem t (mem_univ t) p fun hW => disjoint_left.1
      (Δ.disjoint_closure (e i)) (subset_closure (hWV hW)) ⟨p, hp, rfl⟩).trans
        (SymFamily.symmetricMap_mk (h t) p).symm
  pullback_eq := by
    have hΦ : Φ t₀ = realDiffeomorph (symMap (d := D.d) σ) := Diffeomorph.ext fun x => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      rw [hF.apply_base, realDiffeomorph_apply, symMap_mk]
      exact congrArg SymmetricProductSpace.mk (funext fun k => hσ (p k))
    rw [hΦ]
    exact (eq_pullbackPath (J' := complexStructurePath _)
      (intertwines_smul_I (symMap (d := D.d) σ))).symm
  contDiffOn := hF.contDiffOn_pullback

end RefinedNotions.SignedNaturality
