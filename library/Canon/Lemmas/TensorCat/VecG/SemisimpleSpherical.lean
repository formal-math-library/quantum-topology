/-
Graded vector spaces as a finite semisimple spherical category.
-/
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.TensorCat.SemisimpleSpherical

/-!
# `Vec_G^ω` is a finite semisimple spherical category

For a finite group `G`, a field `k` and a 3-cocycle `ω`, the category `TensorCat.VecG k ω` of
graded vector spaces with its pivotal structure is a finite semisimple spherical category in the
sense of Barrett and Westbury, whose simple objects are the objects `δ_g`, and its dimension is
the order of `G`.

* `TensorCat.VecG.isSimpleObject_single`: the endomorphisms of `δ_g` are the scalars.
* `TensorCat.VecG.isSplittingFamily_single`: the objects `δ_g` split the category.
* `TensorCat.VecG.existsUnique_iso_single`: every simple object is isomorphic to exactly one
  `δ_g`.
* `TensorCat.VecG.isFiniteSemisimpleSpherical`, `TensorCat.VecG.additiveCategoryDim_eq_card`.

No declaration of this file is a notion of a source.
-/

open CategoryTheory MonoidalCategory

universe u v

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The endomorphisms of `δ_g` are the scalars. -/
theorem isSimpleObject_single (g : G) : IsSimpleObject k (single k ω g) :=
  (isSimpleObject_iff_finrank (single k ω g)).2
    ((singleEndEquiv (k := k) (ω := ω) g).finrank_eq.trans (Module.finrank_self k))

/-- The family of the objects `δ_g` splits `Vec_G^ω`. -/
theorem isSplittingFamily_single : IsSplittingFamily k (fun g : G => single k ω g) := by
  refine isSplittingFamily_iff.2 ⟨isSimpleObject_single, fun g h hgh f => single_hom_eq_zero hgh f,
    fun X => ?_⟩
  refine ⟨Fintype.card X.ι, fun m => ⟨X.deg ((Fintype.equivFin X.ι).symm m),
    proj X ((Fintype.equivFin X.ι).symm m), incl X ((Fintype.equivFin X.ι).symm m)⟩, ?_⟩
  rw [← proj_incl_total X]
  exact (Fintype.equivFin X.ι).symm.sum_comp fun i => proj X i ≫ incl X i

/-- A simple object of `Vec_G^ω`, one whose endomorphisms are the scalars, is isomorphic to
`δ_g` for exactly one `g`. -/
theorem existsUnique_iso_single {X : VecG k ω} (hX : IsSimpleObject k X) :
    ∃! g : G, Nonempty (X ≅ single k ω g) :=
  isSplittingFamily_single.existsUnique_iso hX

/-- `Vec_G^ω` is non-degenerate: the trace pairing of the morphisms `X ⟶ Y` with the morphisms
`Y ⟶ X` is the trace of the product of the matrices. -/
theorem isNonDegenerate : IsNonDegenerate (VecG k ω) := by
  classical
  have key : ∀ (X Y : VecG k ω) (f : X ⟶ Y),
      (∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) → f = 0 := by
    intro X Y f hf
    refine hom_ext fun i j => ?_
    rw [mat_zero]
    by_cases h : X.deg i = Y.deg j
    · have hg : PreservesDeg Y.deg X.deg
          (Matrix.of fun a b => if a = j ∧ b = i then (1 : k) else 0) := by
        intro a b hab
        simp only [Matrix.of_apply]
        rw [if_neg]
        rintro ⟨rfl, rfl⟩
        exact hab h.symm
      have h1 := hf (ofMat _ hg)
      rw [leftTrace_eq] at h1
      have h2 : (mat (f ≫ (ofMat _ hg : Y ⟶ X))).trace = 0 := by
        by_contra hne
        exact id_unit_ne_zero ω ((smul_eq_zero.1 h1).resolve_left hne)
      rw [mat_comp, mat_ofMat, Matrix.trace, Finset.sum_eq_single i] at h2
      · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single j] at h2
        · simpa using h2
        · intro b _ hb
          simp [hb]
        · intro hj
          exact absurd (Finset.mem_univ _) hj
      · intro a _ ha
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [ha]
      · intro hi
        exact absurd (Finset.mem_univ _) hi
    · exact mat_eq_zero f h
  intro X Y
  refine ⟨key X Y, fun g hg => key Y X g fun f => ?_⟩
  rw [leftTrace_eq, mat_comp, Matrix.trace_mul_comm, ← mat_comp, ← leftTrace_eq]
  exact hg f

/-- For a finite group `G` and a field `k`, the category `Vec_G^ω` with its pivotal structure is
an additive spherical category. -/
instance isAdditiveSpherical [Finite G] : IsAdditiveSpherical k (VecG k ω) :=
  IsAdditiveSpherical.of_isFusion k

/-- For a finite group `G` and a field `k`, the category `Vec_G^ω` is a finite semisimple
spherical category in the sense of Barrett and Westbury. -/
theorem isFiniteSemisimpleSpherical [Finite G] : IsFiniteSemisimpleSpherical k (VecG k ω) :=
  ⟨⟨isAdditiveSpherical, isNonDegenerate, Set.range fun g : G => single k ω g,
    isSplittingFamily_single.of_complete (fun a => by
        obtain ⟨g, hg⟩ := a.2
        rw [← hg]
        exact isSimpleObject_single g)
      (fun a b ⟨e⟩ => by
        obtain ⟨g, hg⟩ := a.2
        obtain ⟨h, hh⟩ := b.2
        refine Subtype.ext ?_
        rw [← hg, ← hh] at e ⊢
        rw [single_iso_iff.1 ⟨e⟩])
      (fun X hX => by
        obtain ⟨g, ⟨e⟩, -⟩ := existsUnique_iso_single hX
        exact ⟨⟨single k ω g, g, rfl⟩, ⟨e⟩⟩)⟩,
    (finite_image_quotient_iff (P := IsSimpleObject k) (S := fun g : G => single k ω g)
      isSimpleObject_single (fun g h e => single_iso_iff.1 e)
      (fun X hX => (existsUnique_iso_single hX).exists)).2 inferInstance⟩

/-- The dimension of the category `Vec_G^ω` of a finite group is the order of the group. -/
theorem additiveCategoryDim_eq_card [Finite G] :
    IsAdditiveSpherical.categoryDim k (VecG k ω) = (Nat.card G : k) := by
  have := Fintype.ofFinite G
  rw [IsAdditiveSpherical.categoryDim_eq_finsum (S := fun g : G => single k ω g)
    isSimpleObject_single (fun g h e => single_iso_iff.1 e)
    (fun X hX => (existsUnique_iso_single hX).exists), finsum_eq_sum_of_fintype]
  simp only [scalarDim_eq, Fintype.card_unique, Nat.cast_one, one_pow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]

end VecG

end TensorCat
