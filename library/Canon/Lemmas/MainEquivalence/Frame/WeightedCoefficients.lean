import Canon.Lemmas.MainEquivalence.Frame.Coefficients
import Canon.Lemmas.MainEquivalence.Frame.WeightedCoordinates

/-!
# Weighted coordinates with coefficients

Weighted coordinates of a frame over a `k`-algebra stay weighted coordinates when the constants are
extended to a commutative `k`-algebra `A`: the values of the character are those over `k`.

## Main definition

* `DifferentialFrame.WeightedCoordinates.withCoefficients`: the coordinates.
-/

noncomputable section

open TensorProduct

namespace DifferentialFrame.WeightedCoordinates

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k) (A : Type*) [CommRing A] [Algebra k A]

/-- **Weighted coordinates with coefficients** in an algebra over the constants. -/
def withCoefficients : (Φ.withCoefficients W.coeff_algebraMap A).WeightedCoordinates A where
  coord i := 1 ⊗ₜ W.coord i
  weight := W.weight
  value i := algebraMap k A (W.value i)
  coeff_algebraMap a := (Algebra.TensorProduct.map_tmul _ _ a 1).trans
    (congrArg (a ⊗ₜ[k] ·) (map_one Φ.coeff))
  der_coord i j := by
    refine (congrArg ((1 : A) ⊗ₜ[k] ·) (W.der_coord i j)).trans ?_
    split_ifs
    · rfl
    · exact tmul_zero _ _
  value_eq_zero i hi := by rw [W.value_eq_zero i hi, map_zero]
  exists_sub_mem f := by
    induction f with
    | zero => exact ⟨0, zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
    | add x y hx hy =>
      obtain ⟨g, hg, hx⟩ := hx
      obtain ⟨h, hh, hy⟩ := hy
      exact ⟨g + h, add_mem hg hh, by rw [add_sub_add_comm]; exact add_mem hx hy⟩
    | tmul a r =>
      obtain ⟨g, hg, hr⟩ := W.exists_sub_mem r
      let ι : R →ₐ[k] A ⊗[k] R := Algebra.TensorProduct.includeRight
      refine ⟨a • ι g, Subalgebra.smul_mem _ ?_ a, ?_⟩
      · refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_) (fun x y _ _ hx hy => ?_)
          (fun x y _ _ hx hy => ?_) hg
        · obtain ⟨i, hi, rfl⟩ := hx
          exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
        · rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k A]
          exact Subalgebra.algebraMap_mem _ _
        · rw [map_add]
          exact add_mem hx hy
        · rw [map_mul]
          exact mul_mem hx hy
      · have h : a ⊗ₜ[k] r - a • ι g = a • ι (r - g) := by
          rw [map_sub, smul_sub]
          congr 1
          exact ((smul_tmul' a 1 r).trans (by rw [smul_eq_mul, mul_one])).symm
        rw [h]
        refine Submodule.smul_of_tower_mem _ a ?_
        have h1 := Ideal.mem_map_of_mem ι hr
        rw [Ideal.map_span, ← Set.image_comp] at h1
        exact h1

end DifferentialFrame.WeightedCoordinates
