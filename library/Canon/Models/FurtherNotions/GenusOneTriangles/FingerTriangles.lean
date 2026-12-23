/-
The holomorphic triangles of the finger moves for the complex structure.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.LowerCount
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.FingerTriangles

/-!
# The triangles of the finger moves

On the torus of two angles the meridian, the longitude and the finger of the longitude have one
holomorphic triangle for the complex structure with the corners of the finger move, and it is
immersed.  The same holds after the exchange of the angles, for the finger of the meridian.

## Main results

* `FloerTheory.FingerTriangle.exists_unique_triangle_finger`: the triangle of the finger of the
  longitude.
* `FloerTheory.FingerTriangle.exists_unique_triangle_finger'`: that of the finger of the meridian.
-/

open scoped Manifold ContDiff Real
open Set Metric Complex HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps

noncomputable section

namespace FloerTheory.FingerTriangle

/-- **A holomorphic triangle of the finger of the longitude and its exchange are immersed.** -/
theorem nonempty_immersedTriangle_of_holomorphic
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : IsWhitneyTriangle (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
      (torus (range ∘ finger)) xCorner thetaCorner vCorner u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI u) :
    Nonempty (ImmersedTriangle lowerCircle upperCircle finger u) ∧
      Nonempty (ImmersedTriangle finger' lowerCircle upperCircle
        (conjTriangle (symMap swap.toHomeomorph 1) u)) := by
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, sr, su, sl⟩ := exists_planeRegion
  have hΨ := eq_of_holomorphic hR v0 v1 v2 hu hol
  have hbox : ∀ z ∈ closedBall (0 : ℂ) 1,
      (Ψ z).re ∈ Icc (π - 1) π ∧ (Ψ z).im ∈ Icc (π / 2) π := fun z hz => by
    obtain ⟨b1, b2, a1, a2⟩ := hR.inv_mapsTo hz
    exact ⟨⟨by linarith [Real.neg_one_le_cos (Ψ z).im], a2⟩, b1, b2⟩
  exact ⟨nonempty_immersedTriangle_finger hR.inv_continuousOn hbox v1 v2 sr su sl hΨ,
    nonempty_immersedTriangle_finger' hR.inv_continuousOn hbox v1 v2 sr su sl hΨ⟩

/-- **The triangle of the finger of the longitude**: it is the only one with its corners, it is
immersed and its class has multiplicity zero off the curved triangle. -/
theorem exists_unique_triangle_finger :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1))
      (k : TriangleClass (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
        (torus (range ∘ finger)) xCorner thetaCorner vCorner),
      (∀ k' w, w ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) k' ↔ k' = k ∧ w = u) ∧
      Nonempty (ImmersedTriangle lowerCircle upperCircle finger u) ∧
      ∀ p ∉ AngleTorus.proj '' curvedTriangle, IsTriangleMultiplicity p k 0 := by
  obtain ⟨Φ, Ψ, u, h, hR, v0, v1, v2, hu, hol, -, -⟩ := exists_conformalTriangle
  refine ⟨u, Quot.mk _ ⟨u, h⟩, fun k' w => ⟨?_, ?_⟩,
    (nonempty_immersedTriangle_of_holomorphic h hol).1, fun p hp => ⟨u, h, rfl, ∅, fun _ => 0,
      fun z hz => iff_of_false ?_ (Finset.notMem_empty z), by simp, by simp⟩⟩
  · rintro ⟨hw, rfl, hs, he⟩
    obtain rfl : w = u := ContinuousMap.ext fun z =>
      (eq_of_holomorphic hR v0 v1 v2 hw ⟨hs, he⟩ z).trans (hu z).symm
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨h, rfl, hol.1, hol.2⟩
  · rintro ⟨q, hq, i, rfl⟩
    rw [show diskExtension u z = u ⟨z, hz⟩ from dif_pos hz, hu] at hq
    exact hp ⟨Ψ z, hR.inv_mapsTo hz, (congrFun (TorusModel.mk_injective hq) i).symm⟩

/-- **The triangle of the finger of the meridian**: it is the only one with its corners, it is
immersed and its class has multiplicity zero off the exchanged curved triangle. -/
theorem exists_unique_triangle_finger' :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1))
      (k : TriangleClass (torus (range ∘ finger')) (torus (range ∘ lowerCircle))
        (torus (range ∘ upperCircle)) lowerThetaCorner xCorner lowerVCorner),
      (∀ k' w, w ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) k' ↔ k' = k ∧ w = u) ∧
      Nonempty (ImmersedTriangle finger' lowerCircle upperCircle u) ∧
      ∀ p ∉ AngleTorus.proj '' curvedTriangle, IsTriangleMultiplicity (swap p) k 0 := by
  obtain ⟨u, k, hk, -, hm⟩ := exists_unique_triangle_finger
  have H := isConjugateTriangleCurves_swap
  set e := symHomeomorph swap.toHomeomorph 1
  have hx : e thetaCorner = lowerThetaCorner := symHomeomorph_single _
  have hy : e xCorner = xCorner := symHomeomorph_single _
  have hv : e vCorner = lowerVCorner := symHomeomorph_single _
  have hinv : ∀ {p q}, e p = q → e.symm q = p := fun h => h ▸ e.symm_apply_apply _
  obtain ⟨hA, hB, hC⟩ := H.image_torus_eq
  have hu₀ := (hk k u).2 ⟨rfl, rfl⟩
  have hu := conjTriangle_mem_complexStructure (d := 1) H hx hy hv hu₀
  refine ⟨conjTriangle (symMap swap.toHomeomorph 1) u, triangleClassEquiv _ hA hB hC hx hy hv k,
    fun k' w => ⟨fun hw => ?_, ?_⟩,
    (nonempty_immersedTriangle_of_holomorphic hu₀.1 ⟨hu₀.2.2.1, hu₀.2.2.2⟩).2,
    fun p hp => isTriangleMultiplicity_conj H.anti hA hB hC hx hy hv rfl (hm p hp)⟩
  · have h := ((hk _ _).1 (conjTriangle_mem_complexStructure (d := 1) H.symm (hinv hy) (hinv hx)
      (hinv hv) hw)).2
    obtain rfl : w = conjTriangle (symMap swap.toHomeomorph 1) u :=
      (conjTriangle_conjTriangle e.symm w).symm.trans (congrArg _ h)
    obtain ⟨_, rfl, -⟩ := hw
    exact ⟨hu.2.1, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact hu

end FloerTheory.FingerTriangle

end
