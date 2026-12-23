/-
Two results of one oriented Dehn surgery are related by an orientation-preserving diffeomorphism.
-/
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique

/-!
# The result of an oriented Dehn surgery is unique

The relation `Manifold3.IsOrientedDehnSurgery oY T p q oM` does not build the surgered manifold;
it says that `(M, oM)` carries gluing data of the surgery.  Such data determine the oriented
manifold:

* `Manifold3.IsOrientedDehnSurgery.exists_diffeomorph`: two oriented 3-manifolds obtained from
  `(Y, oY)` by the surgery with the same coefficients along the same tube are related by an
  orientation-preserving diffeomorphism.
* `Manifold3.IsOrientedDehnSurgery.nonempty_homeomorph`: in particular they are homeomorphic.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- **Uniqueness of oriented Dehn surgery.**  Two oriented 3-manifolds obtained from `(Y, oY)` by
oriented Dehn surgery along the same tube with the same coefficients are related by a
diffeomorphism that preserves the orientations. -/
theorem IsOrientedDehnSurgery.exists_diffeomorph (h : IsOrientedDehnSurgery oY T p q oM)
    (h' : IsOrientedDehnSurgery oY T p q oM') :
    ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', oM.Preserves oM' φ := by
  obtain ⟨hM, -, e, g, r, s, he, hes, heo, hgs, hgo, hcov, hdet, hglue⟩ := h
  obtain ⟨hM', -, e', g', r', s', he', hes', heo', hgs', hgo', hcov', hdet', hglue'⟩ := h'
  obtain ⟨φ, hφ, -⟩ := SurgeryData.exists_diffeomorph he hes heo hgs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet hglue
    he' hes' heo' hgs'
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hgo' i x)) hcov' hdet' hglue'
  exact ⟨φ, hφ⟩

/-- Two 3-manifolds obtained by oriented Dehn surgery along the same tube with the same
coefficients are homeomorphic. -/
theorem IsOrientedDehnSurgery.nonempty_homeomorph (h : IsOrientedDehnSurgery oY T p q oM)
    (h' : IsOrientedDehnSurgery oY T p q oM') : Nonempty (M ≃ₜ M') := by
  obtain ⟨φ, -⟩ := h.exists_diffeomorph h'
  exact ⟨φ.toHomeomorph⟩

end Manifold3
