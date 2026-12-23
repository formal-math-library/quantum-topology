import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# First facts on the singular simplicial set

Lemmas on Mathlib's singular simplicial set `TopCat.toSSet.obj (TopCat.of X)` of a topological
space `X`, and one identity valid in every simplicial set.  The singular simplices of maps, of
points and of paths are those of `Canon.Lemmas.SingularCohomology.Simplex`.

* `SSet.sum_sum_neg_one_pow_smul_δ_δ`: the alternating sum over the faces of the faces of a
  simplex vanishes; this is the identity behind `d ∘ d = 0`.
* `TopCat.subsingleton_toSSet_obj`: a space with at most one point has at most one singular
  simplex in each dimension.
* `SingularSimplex.const x n`: the constant singular `n`-simplex at a point `x`, with its faces
  (`SingularSimplex.δ_const`).
* `SingularSimplex.vertexAt_eq`: the singular `0`-simplex at a point is the one given by
  Mathlib's `TopCat.toSSetObj₀Equiv`.
* `SingularSimplex.exists_path_δ`: every singular `1`-simplex is the simplex of a path, which
  joins its two vertices.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace SSet

/-- The alternating sum over the faces of the faces of a simplex vanishes: the combinatorial
identity behind `d ∘ d = 0`, for an arbitrary function `φ` on the simplices of a simplicial set
with values in an abelian group. -/
theorem sum_sum_neg_one_pow_smul_δ_δ {S : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (φ : S _⦋n⦌ → A) (σ : S _⦋n + 2⦌) :
    ∑ j : Fin (n + 3), ((-1) ^ (j : ℕ) : ℤ) •
      ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) • φ (S.δ i (S.δ j σ)) = 0 := by
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_product']
  let P := Fin (n + 3) × Fin (n + 2)
  let T : Finset P := Finset.univ.filter fun p : P => (p.1 : ℕ) ≤ (p.2 : ℕ)
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl T, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let ψ : ∀ p : P, p ∈ T → P := fun p hp =>
    (p.2.succ, Fin.castLT p.1 (lt_of_le_of_lt (Finset.mem_filter.mp hp).right (Fin.is_lt p.2)))
  apply Finset.sum_bij ψ
  · intro p hp
    simp_rw [T, ψ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hp ⊢
    exact (Nat.lt_succ_of_le hp).not_ge
  · rintro ⟨j, i⟩ hp ⟨j', i'⟩ hp' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [ψ, Fin.castSucc_castLT] using congr_arg Fin.castSucc (congr_arg Prod.snd h),
      by simpa [ψ] using congr_arg Prod.fst h⟩
  · rintro ⟨j', i'⟩ hp'
    simp_rw [T, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hp'
    refine ⟨(Fin.castSucc i', j'.pred <| ?_), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hp'
    · simpa [T] using Nat.le_sub_one_of_lt hp'
    · simp only [ψ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨j, i⟩ hp
    have hji : (j : ℕ) ≤ (i : ℕ) := by simpa [T] using hp
    dsimp only [ψ]
    rw [← neg_smul]
    congr 1
    · simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, mul_one]
      ring
    · congr 1
      have := SSet.δ_comp_δ_apply (S := S) (i := Fin.castLT j (lt_of_le_of_lt hji i.is_lt))
        (j := i) (by simpa [Fin.le_iff_val_le_val] using hji) σ
      rw [this]
      simp

end SSet

namespace TopCat

variable {X : Type u} [TopologicalSpace X]

/-- A space with at most one point has at most one singular simplex in each dimension. -/
theorem subsingleton_toSSet_obj [Subsingleton X] (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((toSSet.obj (TopCat.of X)).obj n) :=
  (toSSetObjEquiv (TopCat.of X) n).subsingleton

end TopCat

namespace SingularSimplex

variable {X : Type u} [TopologicalSpace X]

/-- The constant singular `n`-simplex at the point `x`. -/
noncomputable def const (x : X) (n : ℕ) : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  ofMap (ContinuousMap.const _ x)

/-- Every face of a constant singular simplex is constant. -/
theorem δ_const (x : X) (n : ℕ) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (const x (n + 1)) = const x n :=
  rfl

/-- The constant singular `0`-simplex at `x` is the simplex at the point `x`. -/
theorem const_zero (x : X) : const x 0 = vertexAt x :=
  rfl

/-- The singular `0`-simplex at a point is the one that Mathlib's bijection between the
`0`-simplices and the points assigns to it. -/
theorem vertexAt_eq (x : X) :
    vertexAt x = (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm x :=
  rfl

/-- The point of the singular `0`-simplex at `x` is `x`. -/
theorem toSSetObj₀Equiv_vertexAt (x : X) :
    TopCat.toSSetObj₀Equiv (X := TopCat.of X) (vertexAt x) = x :=
  rfl

/-- A singular `0`-simplex is the simplex at its point. -/
theorem vertexAt_toSSetObj₀Equiv (v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    vertexAt (TopCat.toSSetObj₀Equiv (X := TopCat.of X) v) = v :=
  (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm_apply_apply v

/-- Every singular `1`-simplex is the simplex of a path from its vertex `0`, the face opposite
to the last vertex, to its vertex `1`, the face opposite to the first vertex. -/
theorem exists_path_δ (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    ∃ (a b : X) (γ : Path a b), ofPath γ = e ∧
      (TopCat.toSSet.obj (TopCat.of X)).δ 1 e = vertexAt a ∧
        (TopCat.toSSet.obj (TopCat.of X)).δ 0 e = vertexAt b := by
  refine ⟨_, _, edgePath e, ofPath_edgePath e, ?_, ?_⟩
  · conv_lhs => rw [← ofPath_edgePath e]
    exact δ_one_ofPath _
  · conv_lhs => rw [← ofPath_edgePath e]
    exact δ_zero_ofPath _

end SingularSimplex
