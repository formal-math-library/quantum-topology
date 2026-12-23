/-
The ends of the curve of a current and of cylinders over closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitEnds

/-!
# The ends of the surfaces of a current

The surfaces of a current are its curve and cylinders over closed orbits. Each of their ends is
near a cylinder over a closed orbit.

## Main result

* `SeibergWitten.VortexSurface.exists_orbitEnds`
-/

open EmbeddedContact FarFloer.Taubes Manifold3 SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

/-- **The ends of the surfaces of a current.** -/
theorem exists_orbitEnds (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
    (hJ : IsRegularStructure α J) (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v))
    (k : Fin R.card) {n : ℕ}
    {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι}
    (hG : ∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
      (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q) :
    ∃ N : OrbitEnds (Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G :
        Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition) T,
      N.orbit = onSum (.refl _) (Fin.cases (R.current k).orbit fun j _ => i j) ∧
      N.cover = onSum (.refl _) (Fin.cases (R.current k).cover fun _ _ => 1) ∧
      N.phase = onSum (.refl _) (Fin.cases (R.current k).phase fun _ _ => 0) ∧
      N.twist = onSum (.refl _) (Fin.cases (R.current k).twist fun _ _ => 1) := by
  classical
  choose! a ha using fun p hp => exists_hasTubeEnd hP hα hn hJ R hX k (p := p) hp
  refine ⟨⟨_, _, _, onSum (.refl _) (Fin.cases a fun _ _ => 0), _, fun j => ?_⟩, rfl, rfl, rfl, rfl⟩
  refine Fin.cases (fun p hp => ha p hp) (fun j p hp => ?_) j
  obtain ⟨q, q', h⟩ := hG j
  have h1 := h.hasTubeEnd p hp
  rw [← one_mul (T (i j)).period, ← Nat.cast_one] at h1
  exact h1

end SeibergWitten.VortexSurface
