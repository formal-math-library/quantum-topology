/-
Paths of nearly symmetric structures continued by their end values.
-/
import Canon.Sutured.Floer

/-!
# A path of structures is its restriction to the unit interval

Whether a family is a path of nearly symmetric almost complex structures is decided by its members
with `0 ≤ s ≤ 1`, so each such family agrees there with exactly one path of the data.

## Main results

* `HeegaardFloer.IsNearlySymmetricPathFor.congr`: the property depends on the interval alone.
* `Sutured.SurfaceFloerData.existsUnique_path_eqOn`: the unique continued path.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace HeegaardFloer

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {V : Set X}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A family with the members of a nearly symmetric path on the unit interval is one too. -/
theorem IsNearlySymmetricPathFor.congr {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h : IsNearlySymmetricPathFor q V g J) (hJ : EqOn J' J (Icc 0 1)) :
    IsNearlySymmetricPathFor q V g J' := by
  obtain ⟨⟨hsq, hsm⟩, hV, ht⟩ := h
  refine ⟨⟨fun s hs p v => ?_, hsm.congr fun a ha => ?_⟩, fun s hs x hx v => ?_,
    fun s hs p hp v w hv hw => ?_⟩
  · rw [hJ hs]; exact hsq s hs p v
  · show (⟨a.2.1, J' a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X) = _
    rw [hJ ha.1]
  · rw [hJ hs]; exact hV s hs x hx v
  · rw [hJ hs] at hw; exact ht s hs p hp v w hv hw

end HeegaardFloer

namespace Sutured.SurfaceFloerData

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} (T : SurfaceFloerData a b)

/-- A family in the space of nearly symmetric paths agrees on the unit interval with exactly one
path of the data. -/
theorem existsUnique_path_eqOn
    {J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : J ∈ HeegaardFloer.nearlySymmetricPaths SymmetricProductSpace.mk T.nearDiagonal T.metric
      T.structures) :
    ∃! p : T.Path, EqOn p.1 J (Icc 0 1) := by
  let J' : HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
    fun s => J (projIcc 0 1 zero_le_one s : ℝ)
  have hJ' : EqOn J' J (Icc 0 1) := fun s hs => by
    show J (projIcc 0 1 zero_le_one s : ℝ) = J s
    rw [projIcc_of_mem zero_le_one hs]
  have hmem : J' ∈ T.paths := ⟨⟨hJ.1.congr hJ', fun s hs => by rw [hJ' hs]; exact hJ.2 s hs⟩,
    fun s => by
      show J (projIcc 0 1 zero_le_one s : ℝ) =
        J (projIcc 0 1 zero_le_one (projIcc 0 1 zero_le_one s : ℝ) : ℝ)
      rw [projIcc_val]⟩
  refine ⟨⟨J', hmem⟩, hJ', fun p hp => Subtype.ext ?_⟩
  funext s
  rw [p.2.2 s]
  exact hp (projIcc 0 1 zero_le_one s).2

end Sutured.SurfaceFloerData
