/-
The “from” cohomology is that of a complex near those of large multiples of the Reeb field.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CheckLimit
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.MonopoleFloer.Opposite.Duality
import Canon.Lemmas.SeibergWitten.VortexSurface.EnergyLevels
import Canon.Lemmas.SeibergWitten.VortexSurface.HighReducibles

/-!
# The “from” cohomology of a contact manifold

The monopole equations of a contact manifold are perturbed by large multiples of the Reeb field.
There is a complex with the “from” cohomology which is close to the complexes of these equations, up
to each level.

## Main result

* `SeibergWitten.VortexSurface.IsReebPath.exists_isClose`
-/

open Filter Manifold MonopoleFloer MonopoleFloer.LevelComplex FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {P : DataPath Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The “from” cohomology** is that of the complexes for large perturbations, in all degrees. -/
theorem IsReebPath.exists_isClose (hP : IsReebPath P o α v)
    (ht : (P.datum 0).IsOver o t (.refl (𝓡 3) Y ∞)) {W : ModuleCat.{0} ℤ}
    (hW : IsHatCohomology o t W) :
    ∃ N : ℕ, Even N ∧ (P.datum 0).HasDegreePeriod N ∧ ((P.datum 0).HasDegreePeriod 0 → N = 0) ∧
      ∀ c, ∃ K₀ : LevelComplex N ℤ,
      Nonempty (K₀.totalHomology ≃ₗ[ℤ] W) ∧
      (∀ S : Set ℤ, S.Finite → ∃ V, ∀ k ∈ S, K₀.chains k ≤ K₀.chainsBelow k V) ∧
      (∀ᶠ r in atTop, ∀ δ > 0, (reebComplexes P N c r δ).Nonempty) ∧
      ∀ S : Set ℤ, S.Finite → ∀ V, ∃ η ≥ 0, ∀ᶠ r in atTop, ∃ δ > 0,
        ∀ K ∈ reebComplexes P N c r δ, IsClose S (V + 2 * η) η K₀ K := by
  have := Manifold.metrizableSpace (𝓡 3) Y
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_isCheckHomology_of_isHatCohomology hW
  have hs : (P.opposite.datum 0).IsOver (-o) (SmoothEulerStructure.conj t) (.refl (𝓡 3) Y ∞) := by
    have : TopologicalSpace.MetrizableSpace (P.datum 0).Slice := this
    obtain ⟨ho, hu⟩ := SliceDatum.isOver_refl_iff.1 ht.opposite
    have h1 : (P.opposite.datum 0).field = (P.datum 0).opposite.field := funext fun (y : Y) => by
      change ∑ k, P.direction y k • -P.frame 0 k y = -∑ k, P.direction y k • P.frame 0 k y
      simp
    exact SliceDatum.isOver_refl_iff.2 ⟨ho, h1 ▸ hu⟩
  obtain ⟨N, hN, hNP, hN0, h⟩ := P.opposite.exists_isClose_of_isCheckHomology
    (fun r => congrArg (fun e i y => -e i y) (hP.frame_eq r)) hs hV (by norm_num : (1 : ℝ) < 3 / 2)
    (fun S hS c => hP.exists_slope_le hS c) hP.eventually_hasHighReducibles
  have h1 (y : Y) : imQ (P.direction y) = star 1 * imQ (P.direction y) * 1 := by
    rw [star_one, one_mul, mul_one]
  refine ⟨N, hN, hasPeriod_of_conjugate (P := P.opposite) contMDiff_const (fun _ => norm_one) h1
    hNP, fun h2 => hN0 (hasPeriod_of_conjugate (P' := P.opposite) contMDiff_const
      (fun _ => norm_one) h1 h2), fun c => ?_⟩
  obtain ⟨K₀, ⟨f⟩, hl, hne, hcl⟩ := h c
  obtain ⟨g⟩ := HeegaardFloer.PolynomialHomology.nonempty_addEquiv
    (LinearMap.ext K₀.action_differential)
  refine ⟨K₀, ⟨(g.trans (f.toAddEquiv.trans e)).toIntLinearEquiv⟩, fun S hS => ?_, hne, hcl⟩
  obtain ⟨b, hb⟩ := hl S hS
  exact ⟨b, fun k hk => Finsupp.supported_mono fun x hx => ⟨hx, (abs_le.1 (hb k hk x hx)).2⟩⟩

end SeibergWitten.VortexSurface
