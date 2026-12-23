/-
Real linear automorphisms and the class of the origin.
-/
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.OrientationInvariance

/-!
# Real linear automorphisms and the class of the origin

A linear automorphism of a real vector space `V` of dimension `n` acts by a sign on the cohomology
of degree `n` of `V` relative to the vectors other than zero.

## Main results

* `OpenCochains.map_eq_or_eq_neg`.
-/

open AlgebraicTopology

namespace OpenCochains

/-- **A real linear automorphism acts by a sign** on the cohomology of top degree relative to the
vectors other than zero. -/
theorem map_eq_or_eq_neg {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {n : ℕ} (φ : V ≃L[ℝ] (Fin (n + 1) → ℝ)) (A : V ≃L[ℝ] V)
    (c : relativeCohomology R V R ({0}ᶜ : Set V) (n + 1)) :
    relativeCohomology.map R R (n + 1) (⟨A, A.continuous⟩ : C(V, V)) A.mapsTo_compl_zero c = c ∨
      relativeCohomology.map R R (n + 1) (⟨A, A.continuous⟩ : C(V, V)) A.mapsTo_compl_zero c =
        -c := by
  let B : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) := φ.symm.trans (A.trans φ)
  have hB : relativeCohomology.map R R (n + 1) (⟨B, B.continuous⟩ : C(_, _)) B.mapsTo_compl_zero
      (relativeCohomology.euclideanGenerator R (n + 1)) =
        relativeCohomology.euclideanGenerator R (n + 1) ∨
      relativeCohomology.map R R (n + 1) (⟨B, B.continuous⟩ : C(_, _)) B.mapsTo_compl_zero
        (relativeCohomology.euclideanGenerator R (n + 1)) =
          -relativeCohomology.euclideanGenerator R (n + 1) := by
    obtain h | h := lt_or_gt_of_ne B.toLinearEquiv.isUnit_det'.ne_zero
    · exact .inr (relativeCohomology.map_euclideanGenerator_of_map_orientation_eq_neg R n B
        (Pi.basisFun ℝ (Fin (n + 1))).orientation
        ((Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 h))
    · exact .inl (relativeCohomology.map_eq_self_of_det_pos R R (n + 1) (n + 1) B h _)
  let a : C(V, V) := ⟨A, A.continuous⟩
  let b : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ) := ⟨B, B.continuous⟩
  let f : C(V, Fin (n + 1) → ℝ) := ⟨φ, φ.continuous⟩
  have hf : f.comp a = b.comp f :=
    ContinuousMap.ext fun v => congrArg (fun v => φ (A v)) (φ.symm_apply_apply v).symm
  obtain ⟨c, rfl⟩ := (relativeCohomology.bijective_map_of_inverse R R (n + 1) f
    ⟨φ.symm, φ.symm.continuous⟩ φ.mapsTo_compl_zero φ.symm.mapsTo_compl_zero
    (ContinuousMap.ext φ.symm_apply_apply) (ContinuousMap.ext φ.apply_symm_apply)).2 c
  obtain ⟨r, rfl, -⟩ := relativeCohomology.existsUnique_eq_smul_euclideanGenerator R (n + 1) c
  have h1 : Set.MapsTo (f.comp a) ({0}ᶜ : Set V) ({0}ᶜ : Set (Fin (n + 1) → ℝ)) :=
    φ.mapsTo_compl_zero.comp A.mapsTo_compl_zero
  have h2 : Set.MapsTo (b.comp f) ({0}ᶜ : Set V) ({0}ᶜ : Set (Fin (n + 1) → ℝ)) :=
    B.mapsTo_compl_zero.comp φ.mapsTo_compl_zero
  rw [relativeCohomology.map_map R R (n + 1) f a _ _ _ h1, relativeCohomology.map_congr R R (n + 1)
    h1 h2 hf, ← relativeCohomology.map_map R R (n + 1) b f B.mapsTo_compl_zero
    φ.mapsTo_compl_zero _ h2, map_smul]
  exact hB.imp (fun h => by rw [h]) fun h => by rw [h, smul_neg, map_neg]

end OpenCochains
