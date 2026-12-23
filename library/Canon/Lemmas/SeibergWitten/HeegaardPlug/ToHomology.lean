/-
The “to” homology is that of a complex near those of large multiples of an exact field.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CheckLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLevels

/-!
# The “to” homology by large multiples of an exact field

Let an exact field have mild zeros.  There is a complex with the “to” monopole Floer homology which
is close to the complexes of the equations perturbed by large multiples of the field, up to each
level.

## Main result

* `SeibergWitten.HeegaardPlug.IsFieldPath.exists_isClose`
-/

open Filter Manifold MonopoleFloer MonopoleFloer.LevelComplex HeegaardFloer
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Polynomial

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The “to” homology** is that of the complexes for large multiples of an exact field. -/
theorem IsFieldPath.exists_isClose {F : ExactField (-o)} {P : DataPath Y} (hP : IsFieldPath P F)
    (hF : F.HasMildZeros) (hs : (P.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞))
    {V : ModuleCat.{0} ℤ[X]} (hV : IsCheckHomology o s V) :
    ∃ N : ℕ, Even N ∧ (P.datum 0).HasDegreePeriod N ∧ ((P.datum 0).HasDegreePeriod 0 → N = 0) ∧
      ∀ c, ∃ K₀ : LevelComplex N ℤ,
      Nonempty (polynomialHomology K₀.action K₀.differential ≃ₗ[ℤ[X]] V) ∧
      (∀ S : Set ℤ, S.Finite → ∃ b, ∀ k ∈ S, ∀ x, K₀.degree x = k → |K₀.level x k| ≤ b) ∧
      ∀ S : Set ℤ, S.Finite → ∀ b, ∃ η ≥ 0, ∀ᶠ r in atTop, ∃ δ > 0,
        ∀ K ∈ reebComplexes P N c r δ, IsClose S (b + 2 * η) η K₀ K := by
  have := Manifold.metrizableSpace (𝓡 3) Y
  obtain ⟨N, hN, hNP, hN0, h⟩ := P.opposite.exists_isClose_of_isCheckHomology
    (fun r => funext₂ fun k x => congrArg Neg.neg
      ((congrFun₂ (hP.frame_eq r) k x).trans (congrFun₂ (hP.frame_eq 0) k x).symm))
    hs hV (by norm_num : (1 : ℝ) < 49 / 48) (fun S hS c => hP.exists_slope_le hF hS c)
    (hP.eventually_hasHighReducibles hF)
  have h1 (y : Y) : imQ (P.direction y) = star 1 * imQ (P.direction y) * 1 := by
    rw [star_one, one_mul, mul_one]
  refine ⟨N, hN, hasPeriod_of_conjugate (P := P.opposite) contMDiff_const (fun _ => norm_one) h1
    hNP, fun h2 => hN0 (hasPeriod_of_conjugate (P' := P.opposite) contMDiff_const
      (fun _ => norm_one) h1 h2), fun c => ?_⟩
  obtain ⟨K₀, h3, h4, -, h5⟩ := h c
  exact ⟨K₀, h3, h4, h5⟩

end SeibergWitten.HeegaardPlug
