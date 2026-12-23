/-
Functions as fields on a manifold that is cut at a point.
-/
import Canon.Lemmas.StatementNotions.PLBlobCategory.SumZero
import Canon.Lemmas.StatementNotions.PLBlobTensorProduct.Points
import Canon.Lemmas.StatementNotions.PLFields.Functions
import Canon.Lemmas.StatementNotions.PLUnion.Cylinders

/-!
# Functions on a manifold that is cut

Let all functions with the same boundary value be identified.  A sum over several functions on a
closed manifold `Y` of tensor products of the blob complexes of two pieces, with these functions on
`Y`, does not have one-dimensional homology of degree `0`.

## Main results

* `PLBlob.functions_bd_surjective`: every function on a boundary extends.
* `PLBlob.finrank_homology_sum_ne_one`: sums over functions on `Y`.
* `PLBlob.exists_modules`: an interval that is cut at a point.
-/

open CategoryTheory MonoidalCategory Limits

universe w

noncomputable section

namespace PLBlob

open LocalRelations SystemOfFields BlobCategory

variable {n : ℕ} {T : Type} [Inhabited T]

/-- Every function on a boundary extends. -/
theorem functions_bd_surjective (X : Manifold (n + 1)) : Function.Surjective
    ((functions (n + 1) T).bd : (functions (n + 1) T).Field X → _) := fun c =>
  ⟨⟨Function.extend X.incl c.1 default, le_rfl⟩, (functions (n + 1) T).restricts_incl_iff.1
    (funext fun p => (X.incl_injective.extend_apply c.1 default p).symm)⟩

variable {K : Type w} [Field K] {M M' : Manifold (n + 1)} {Y : Manifold n}

variable (K) in
/-- The blob complex has a point if there are boundary values. -/
theorem exists_point {X : Manifold (n + 1)} {C : Set ((functions (n + 1) T).Field X.boundary)}
    (hC : ∃! c, c ∈ C) : ∃ (p : 𝟙_ _ ⟶ (sumZero (functions (n + 1) T) K).blobComplex C)
      (φ : (sumZero (functions (n + 1) T) K).blobComplex C ⟶ 𝟙_ _), p ≫ φ = 𝟙 _ := by
  obtain ⟨c, hc, -⟩ := hC
  obtain ⟨x, rfl⟩ := functions_bd_surjective X c
  obtain ⟨φ, hφ⟩ := exists_coefficientSum K C
  exact ⟨_, φ, hφ x hc⟩

/-- **Sums over functions on `Y`** of tensor products of the blob complexes of two pieces; the
functions `f` and `g` say which functions on `Y` are prescribed. -/
theorem finrank_homology_sum_ne_one [IsEmpty Y.bdry] {d : (functions (n + 1) T).Field Y.bdry}
    (p : BoundaryPart M Y) (p' : BoundaryPart M' Y) (r r') (J J' : OneBall) {ι : Type}
    [Nontrivial ι] (f g : ι → {x // (functions (n + 1) T).Restricts Y.bdryIncl x d}) :
    Module.finrank K ((∐ fun i => (rightComplex (sumZero _ K) d p r (f i)).obj J ⊗
      (leftComplex (sumZero _ K) d p' r' (g i)).obj J').homology 0) ≠ 1 := by
  choose u φ h using fun i => exists_point K (existsUnique_collar_right (ι := isEmptyElim) (J := J)
    (r := r) p isEmptyElim (funext isEmptyElim) (f i).2 (by omega))
  choose v ψ h' using fun i => exists_point K (existsUnique_collar_left (ι := isEmptyElim) (J := J')
    (r := r') p' isEmptyElim (funext isEmptyElim) (g i).2 (by omega))
  exact finrank_homology_sigma_ne_one fun i => tensor_point (h i) (h' i)

instance : IsEmpty point.bdry := ⟨fun ⟨_, _, h, _⟩ => h⟩

instance [Nontrivial T] (d : (functions (0 + 1) T).Field point.bdry) : Nontrivial
    {x // (functions (0 + 1) T).Restricts point.bdryIncl x d} := by
  obtain ⟨s, t, h⟩ := exists_pair_ne T
  exact ⟨⟨⟨fun _ => s, by omega⟩, funext isEmptyElim⟩, ⟨⟨fun _ => t, by omega⟩, funext isEmptyElim⟩,
    fun h' => h (congrFun (congrArg (fun x => x.1.1) h') point.mk)⟩

variable (T K) in
/-- **An interval that is cut at a point**, with a category and modules. -/
theorem exists_modules : ∃ (M M' W : Manifold (0 + 1)) (G : GluedAlong M M' point W) (d : _)
    (r : _) (r' : _) (A : (sumZero (functions (0 + 1) T) K).BlobCategory d),
      W.IsBall ∧ (G.left.collar .unit 0 (.inl rfl)).IsBall ∧
        (G.right.collar .unit 1 (.inr rfl)).IsBall ∧
          Nonempty (A.RightModule G.left r) ∧ Nonempty (A.LeftModule G.right r') := by
  obtain ⟨G, h, h'⟩ := point.exists_gluedAlong_cylinder zero_lt_one one_lt_two
  have hY : point.IsBall := ⟨.refl _⟩
  have hM := BoundaryPart.isBall_collar_end hY h .unit
  have hM' := BoundaryPart.isBall_collar_start hY h' .unit
  obtain ⟨A⟩ := nonempty_blobCategory_sumZero (S := functions (0 + 1) T) K ⟨default, by omega⟩ hY
  exact ⟨_, _, _, G, _, ⟨default, by omega⟩, ⟨default, by omega⟩, A, hY.cylinder _, hM, hM',
    nonempty_rightModule_sumZero _ A hM, nonempty_leftModule_sumZero _ A hM'⟩

end PLBlob

end
