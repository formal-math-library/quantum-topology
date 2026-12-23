/-
Closing the strands of a family of relative band germs over a chart disc.
-/
import Canon.Lemmas.Skein.RelFibred.ClosingData
import Canon.Lemmas.Skein.RelFibred.ClosingFamily

/-!
# Closing a local family of relative band germs

A smooth family of relative band germs which moves only over the unit disc of the base chart of
a fibre chart, and whose arcs end outside the domain of this chart, is over a larger disc a
family of closed band germs: `Skein.RelFibred.exists_closed_family_of_local` gives a smooth
family of closed band germs which moves only over the unit disc and has, over the disc of
radius `ρ > 1`, the germs of the given family at every time.

So whatever is read off the germs over the disc, such as the change of the shadow diagram and
of the half-twist number along the family, is the same for the relative family and for the
closed one, for which it is known.

The closed family consists of the closed curves of the family inside a wall circle and of the
strands into which the wall cuts the other curves, closed up outside the wall by bands of
space read in the fibre chart: closing data exist (`Skein.RelFibred.exists_isClosing`) and give
the closed family (`Skein.RelFibred.IsClosing.exists_closed_family`).
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ} {n m : ℕ}
  {B : ℝ → Fin n → ℝ × ℝ → W} {A : ℝ → Fin m → ℝ × ℝ → W}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

/-- **Closing a local family of relative band germs.**  Let a smooth family of relative band
germs move only over the unit disc of the base chart `e` of a fibre chart, let its member of
the time `0` be regular, and let the shadows of the ends of its arcs lie outside the domain of
`e`.  Then for every `ρ > 1` there is a smooth family of closed band germs which moves only over
the unit disc and which at every time of `[0, 1]` has, over the disc of radius `ρ`, the same
germs as the given family. -/
theorem exists_closed_family_of_local (hpc : Continuous p) (hψ : IsFibreChart o p e ψ)
    (hG : IsRelGermFamily I s χ δ B A)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (B u) (A u)) (relPer n m))
    (hr0 : IsRegularGermOn o p (relGerm (B 0) (A 0)) (relPer n m))
    (hend : ∀ j, p (A 0 j (0, 0)) ∉ e.source ∧ p (A 0 j (1, 0)) ∉ e.source) {ρ : ℝ}
    (hρ : 1 < ρ) :
    ∃ (n' : ℕ) (G : ℝ → Fin n' → ℝ × ℝ → W), IsGermFamily I G ∧ IsLocalFamily p e 1 G ∧
      ∀ u ∈ Icc (0 : ℝ) 1, SameGermsOver p (e.symm '' Metric.ball 0 ρ)
        (relGerm (B u) (A u)) (relPer n m) (G u) (fun _ => true) := by
  obtain ⟨ρ₁, K, x, α, β, C, μ, T, η, d, h⟩ := exists_isClosing hpc hψ hG hr0 hend hρ
  exact h.exists_closed_family hG hloc hpc hψ

end Skein.RelFibred
