/-
An oriented coordinate ball from a smooth map of `ℝ³` with a differentiable left inverse.
-/
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.TrivialKnot

/-!
# An oriented coordinate ball from a left inverse

A smooth map `φ : ℝ³ → M` into an oriented three-manifold which has a left inverse that is
differentiable at the points of its image is injective and has bijective differentials, so it
preserves the orientation everywhere or reverses it everywhere.  In the first case `φ` is an
oriented coordinate ball (`Skein.IsOrientedBall`); in the second it becomes one after the
reflection `(x, y, z) ↦ (x, -y, z)` of `ℝ³`.

## Main result

* `Skein.Fibred.exists_isOrientedBall_of_leftInverse`: for some sign `τ`, the map
  `(x, y, z) ↦ φ (x, τ y, z)` is an oriented coordinate ball.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **An oriented coordinate ball from a left inverse.**  A smooth map `φ` of `ℝ³`
into an oriented three-manifold which has a left inverse differentiable at the points of its
image is an oriented coordinate ball, either as it stands or after the reflection
`(x, y, z) ↦ (x, -y, z)` of `ℝ³`. -/
theorem exists_isOrientedBall_of_leftInverse (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) {g : M → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ q, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (φ q))
    (hgφ : ∀ q, g (φ q) = q) :
    ∃ τ : ℝ, |τ| = 1 ∧ IsOrientedBall o fun q => φ !₂[q 0, τ * q 1, q 2] := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hbij : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ q) :=
    fun q => bijective_mfderiv_of_leftInverse (by rw [finrank_euclideanSpace_fin, hE])
      (hφ.mdifferentiableAt (by simp)) (hg q) hgφ
  have hinj : Function.Injective φ := Function.LeftInverse.injective hgφ
  have hprop : ∀ o' : Manifold.Orientation I M,
      (Manifold.Orientation.euclidean 3).PreservesAt o' φ 0 →
        (Manifold.Orientation.euclidean 3).Preserves o' φ := fun o' h x =>
    h.of_isPreconnected isPreconnected_univ (fun y _ => (hφ y).of_le (by simp))
      (fun y _ => hbij y) (mem_univ 0) (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o (hbij 0)
    with h | h
  · refine ⟨1, abs_one, ?_⟩
    have e : (fun q : EuclideanSpace ℝ (Fin 3) => φ !₂[q 0, 1 * q 1, q 2]) = φ := by
      funext q
      congr 1
      ext i
      fin_cases i <;> simp
    rw [e]
    exact ⟨hφ, hprop o h, hinj.injOn⟩
  · refine ⟨-1, by simp, ?_⟩
    have e : (fun q : EuclideanSpace ℝ (Fin 3) => φ !₂[q 0, -1 * q 1, q 2]) =
        φ ∘ ballReflection := by
      funext q
      simp only [Function.comp_apply]
      rw [ballReflection_apply, neg_one_mul]
    rw [e]
    have hrev : (Manifold.Orientation.euclidean 3).Preserves (-o) φ := hprop (-o) h
    refine ⟨hφ.comp ballReflection.contDiff.contMDiff, fun x => ?_,
      (hinj.comp ballReflection.injective).injOn⟩
    have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (ballReflection x) :=
      hφ.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ballReflection x :=
      (ballReflection.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    have h1 : (-(Manifold.Orientation.euclidean 3)).PreservesAt o φ (ballReflection x) :=
      Manifold.Orientation.preservesAt_neg_left_iff.2 (hrev _)
    exact h1.comp (preserves_neg_ballReflection x) hd1 hd2

end Skein.Fibred
