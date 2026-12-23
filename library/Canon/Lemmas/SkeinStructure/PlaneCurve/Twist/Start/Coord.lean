import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Preimage
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Start.Chains
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Start.TupleImage
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The chains of ideals in coordinates

The lattice of an ideal of the twist is the kernel of a matrix of constant rank that is rational
in the coordinates of the ideal, and the ideal is a projection of its lattice, so passing to the
chains keeps constructibility and the Euler characteristic.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_image_idealChain`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {L n l D : ℕ}

/-- The equations of the lattice of a subspace of the coordinates of the twist: the coordinates
outside the lattice, and those of the twist moved by the complementary projector. -/
def untwistMatrix (hL : l + n < L)
    (x : (Fin (l + 1) × Fin n) × (Fin (l + 1) × Fin n) × Bool → ℝ) :
    Matrix ((Fin L × Fin n) ⊕ (Fin (l + 1) × Fin n)) (Fin L × Fin n) ℂ :=
  Matrix.fromRows
    (Matrix.diagonal fun q : Fin L × Fin n => if (q.1 : ℕ) < q.2 then (1 : ℂ) else 0)
    ((1 - toMatrix x) * selectMatrix (twistIndex hL))

/-- The kernel of the equations is the lattice. -/
theorem ker_untwistMatrix (hL : l + n < L) (W : Submodule ℂ (Fin (l + 1) × Fin n → ℂ)) :
    LinearMap.ker (untwistMatrix hL (subspaceCoord W)).toLin' = untwist hL W := by
  ext v
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, untwistMatrix, Matrix.fromRows_mulVec, mem_untwist,
    mem_admissible, funext_iff, Sum.forall, ← toMatrix_subspaceCoord_mulVec_eq_self_iff W]
  refine and_congr ?_ ?_
  · exact forall_congr' fun q => by simp [Matrix.mulVec_diagonal]
  · rw [show LinearMap.funLeft ℂ ℂ (twistIndex hL) v = selectMatrix (twistIndex hL) *ᵥ v from
      (selectMatrix_mulVec v).symm, eq_comm, ← sub_eq_zero (b := toMatrix _ *ᵥ _), funext_iff]
    simp only [Sum.elim_inr, Pi.zero_apply, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec]

/-- The equations are rational in the coordinates of the subspace. -/
theorem isRationalOn_untwistMatrix (hL : l + n < L)
    (X : Set ((Fin (l + 1) × Fin n) × (Fin (l + 1) × Fin n) × Bool → ℝ))
    (i : (Fin L × Fin n) ⊕ (Fin (l + 1) × Fin n)) (k : Fin L × Fin n) :
    IsRationalOn (fun x => untwistMatrix hL x i k) X := by
  rcases i with i | i
  · exact IsRationalOn.const _ X
  · exact IsRationalOn.matrix_mul (A := fun x => 1 - toMatrix x)
      (B := fun _ => selectMatrix (twistIndex hL))
      (fun a b => by
        simp only [Matrix.sub_apply]
        exact (IsRationalOn.const _ X).sub (isRationalOn_toMatrix id X a b))
      (fun a b => IsRationalOn.const _ X) i k

/-- **Passing to chains.** Sets of ideals of the twist keep constructibility and the Euler
characteristic. -/
theorem subspaceChi_image_idealChain (hL : l + n < L) (hD : 0 < D)
    (f g : Polynomial (PowerSeries ℂ))
    (hg : ∀ i < n, g.coeff i = PowerSeries.X ^ (n - i) * f.coeff i)
    {S : Set (Submodule ℂ (Fin (l + 1) × Fin n → ℂ))}
    (hS : IsConstructible (subspaceCoord '' S))
    (hI : ∀ W ∈ S, W ≤ W.comap (mulX (l + 1) n) ∧ W ≤ W.comap (mulY g (l + 1) n) ∧
      finrank ℂ W + l = (l + 1) * n) :
    IsConstructible (subspaceCoord '' (idealChain D hL '' S)) ∧
      subspaceChi (idealChain D hL '' S) = subspaceChi S := by
  set X := subspaceCoord '' S
  let X' : Matrix (Fin L × Fin n) (Fin L × Fin n) ℂ := LinearMap.toMatrix' (mulX L n)
  let K := fun x => kernelProjector (untwistMatrix hL x)
  have hK : ∀ W, toMatrix (subspaceCoord (untwist hL W)) = K (subspaceCoord W) := fun W => by
    rw [← ker_untwistMatrix hL W, subspaceCoord_ker, toMatrix_matrixCoord]
  have hr : ∀ x ∈ X, (untwistMatrix hL x).rank = l + n.choose 2 := by
    rintro _ ⟨W, hW, rfl⟩
    have h := LinearMap.finrank_range_add_finrank_ker (untwistMatrix hL (subspaceCoord W)).toLin'
    rw [ker_untwistMatrix, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at h
    have := finrank_untwist_add hL (hI W hW).2.2
    change finrank ℂ (LinearMap.range (untwistMatrix hL (subspaceCoord W)).toLin') = _
    omega
  have hKr : ∀ a b, IsRationalOn (fun x => K x a b) X :=
    isRationalOn_kernelProjector (isRationalOn_untwistMatrix hL X) hr
  have hXr : ∀ x ∈ X, (X' * K x).rank = L * n - l - n.choose 2 - n := by
    rintro _ ⟨W, hW, rfl⟩
    rw [← hK, rank_mul_subspaceCoord, Matrix.toLin'_toMatrix']
    have := finrank_untwist_add hL (hI W hW).2.2
    have := finrank_map_mulX_untwist (hL := hL) f g hg (hI W hW).1 (hI W hW).2.1 (hI W hW).2.2
    omega
  have hA : (selectMatrix (twistIndex hL)).toLin' = LinearMap.funLeft ℂ ℂ (twistIndex hL) :=
    LinearMap.ext fun v => selectMatrix_mulVec v
  let F : Submodule ℂ (Fin (l + 1) × Fin n → ℂ) → Fin D → Submodule ℂ (Fin L × Fin n → ℂ) :=
    fun W u => if (u : ℕ) = 0 then untwist hL W else (untwist hL W).map (mulX L n)
  let φ : ((Fin (l + 1) × Fin n) × (Fin (l + 1) × Fin n) × Bool → ℝ) → Fin D →
      Matrix (Fin L × Fin n) (Fin L × Fin n) ℂ :=
    fun x u => if (u : ℕ) = 0 then K x else rangeProjector (X' * K x)
  have hφ : ∀ u a b, IsRationalOn (fun x => φ x u a b) X := fun u a b => by
    by_cases h : (u : ℕ) = 0
    · simpa only [φ, h, if_true] using hKr a b
    · simpa only [φ, h, if_false] using isRationalOn_rangeProjector
        (M := fun x => X' * K x)
        (IsRationalOn.matrix_mul (A := fun _ => X') (fun i k => IsRationalOn.const _ X) hKr)
        hXr a b
  have hF : ∀ W ∈ S, ∀ u,
      toMatrix (subspaceCoord (F W u)) = φ (subspaceCoord W) u := fun W _ u => by
    by_cases h : (u : ℕ) = 0
    · simpa only [F, φ, h, if_true] using hK W
    · simp only [F, φ, h, if_false]
      rw [← hK, show mulX L n = X'.toLin' from (Matrix.toLin'_toMatrix' _).symm,
        subspaceCoord_map_eq_rangeProjector, toMatrix_matrixCoord]
  have hback : ∀ W ∈ S, (F W ⟨0, hD⟩).map (selectMatrix (twistIndex hL)).toLin' = W :=
    fun W _ => by
      rw [show F W ⟨0, hD⟩ = untwist hL W from if_pos rfl, hA]
      exact untwist_map_funLeft hL W
  exact subspaceChi_image_tupleSubspace hS hφ hF hback
    (c := (l + 1) * n - l) fun W hW => by have := (hI W hW).2.2; omega

end SkeinStructure.PlaneCurve

end
