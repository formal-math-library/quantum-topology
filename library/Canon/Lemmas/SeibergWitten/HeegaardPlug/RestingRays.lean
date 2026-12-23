/-
The wide curves of constant discs have plain walls.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinearMotions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlainWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayWalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCurves

/-!
# The walls of wide curves at rest

The ends of the wide curves of discs have the same walls over the rays of the handles as all other
curves. This is so in all unitary frames on the strip.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsRestingCurve.hasPlainWalls`
* `SeibergWitten.HeegaardPlug.AlignedField.HasPlainWalls.turned`: the curves in other frames.
-/

open Complex FloerAnalysis.GenericCurves FloerAnalysis.Orientation SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {X : WideCurve M g}
  {Z : StripSize g} {u : (y : M) → TangentSpace (𝓡 3) y}

/-- **Wide curves at rest** have plain walls. -/
theorem IsRestingCurve.hasPlainWalls [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [RiemannSurface S] [Nonempty S] {G : ExactField o} {x : SymmetricProductSpace S g}
    {x' : Fin g ⊕ Fin g → ℝ} {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    (h : N.IsRestingCurve s u G x x' W X) (hs : 156 ≤ s.room) :
    N.HasPlainWalls s Z N.isFrame u X := by
  obtain ⟨-, K, κ, ℓ, t, K₁, D, p, _, R, G', hP, -, hℓ, ⟨rfl, rfl, rfl, rfl, hN⟩, -, rfl, -, -, hG,
    -, hX⟩ := h
  obtain rfl := eq_of_heq hN
  have hε := hP.mem_Ioc
  have h1 := hP.edge_mem_Ioc.2
  exact ⟨fun {t y} _ _ _ => hX.apply_smul_I hP hG.isDiscFrame (by linarith) (t, y),
    fun i e _ hx => hX.wall_eq_rate hs hP.circumference_pos hP.two_lt (by linarith [hε.2]) i e hx⟩

/-- Curves with plain walls, in other unitary frames. -/
theorem HasPlainWalls.turned {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (h : N.HasPlainWalls s Z he u X)
    (hl : IsUnitaryFrame l) : N.HasPlainWalls s Z he u (X.turned l) where
  wall_eq := h.wall_eq
  lift_smul {t y} h0 i hi b := by
    have h1 : onHermitian (l (X.π (t, y)).re) (I • b) = I • onHermitian (l (X.π (t, y)).re) b :=
      congrArg (hermitian g) (DFunLike.congr_fun (hl.commute (X.π (t, y)).re)
        ((hermitian g).symm b))
    have h2 := h.lift_smul h0 hi (onHermitian (l (X.π (t, y)).re) b)
    rwa [← h1] at h2

end SeibergWitten.HeegaardPlug.AlignedField
