/-
Graded vector spaces in the matrix model: the homogeneous parts of an object, and the grading
by the degree with its decomposition indexed by the group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.Lemmas.TensorCat.VecG.Grading

/-!
# The homogeneous parts of a graded vector space

For an object `X` of the matrix model of `Vec_G^ω` and `g : G`, the basis vectors of degree `g`
span the part `TensorCat.VecG.part X g`, and `X` is the biproduct of its parts
(`TensorCat.VecG.partBicone`, `TensorCat.VecG.partIsBilimit`). For a finite group this gives the
grading of `Vec_G^ω` by the degree as a `CategoryTheory.MonoidalCategory.Grading`,
`TensorCat.VecG.degreeGrading`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

attribute [local ext (iff := false)] hom_ext

section Part

variable [DecidableEq G] (X : VecG k ω)

/-- The part of degree `g` of an object: its basis vectors of degree `g`. -/
abbrev part (g : G) : VecG k ω :=
  Obj.of k ω {i : X.ι // X.deg i = g} fun _ => g

/-- The inclusion of the part of degree `g`. -/
def partι (g : G) : part X g ⟶ X :=
  ofMat (Matrix.of fun (i : {i : X.ι // X.deg i = g}) (j : X.ι) => if i.1 = j then 1 else 0) (by
    intro i j h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h i.2.symm)

/-- The projection onto the part of degree `g`. -/
def partπ (g : G) : X ⟶ part X g :=
  ofMat (Matrix.of fun (j : X.ι) (i : {i : X.ι // X.deg i = g}) => if j = i.1 then 1 else 0) (by
    intro j i h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h i.2)

/-- The matrix of the inclusion of the part of degree `g` has the entry `1` at a basis vector of the
part and the same basis vector of the object, and `0` elsewhere. -/
theorem mat_partι (g : G) (i : {i : X.ι // X.deg i = g}) (j : X.ι) :
    mat (partι X g) i j = if i.1 = j then 1 else 0 := rfl

/-- The matrix of the projection onto the part of degree `g` has the entry `1` at a basis vector of
the object and the same basis vector of the part, and `0` elsewhere. -/
theorem mat_partπ (g : G) (j : X.ι) (i : {i : X.ι // X.deg i = g}) :
    mat (partπ X g) j i = if j = i.1 then 1 else 0 := rfl

/-- The inclusion of the part of degree `g` followed by the projection onto it is the identity. -/
theorem partι_partπ_self (g : G) : partι X g ≫ partπ X g = 𝟙 (part X g) := by
  ext i i'
  rw [mat_comp_apply, Finset.sum_eq_single i.1, mat_id_apply]
  · rw [mat_partι, if_pos rfl, one_mul, mat_partπ]
    by_cases h : i = i'
    · rw [if_pos (congrArg Subtype.val h), if_pos h]
    · rw [if_neg fun h' => h (Subtype.ext h'), if_neg h]
  · intro j _ hj
    rw [mat_partι, if_neg (Ne.symm hj), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The inclusion of the part of degree `g` followed by the projection onto the part of another
degree is zero. -/
theorem partι_partπ_of_ne {g h : G} (hgh : g ≠ h) : partι X g ≫ partπ X h = 0 :=
  eq_zero_of_fibre_ne (MonoidHom.id G) hgh (fun _ => rfl) (fun _ => rfl) _

/-- For a finite group the projections onto the parts followed by the inclusions of the parts have
the identity as their sum. -/
theorem part_total [Fintype G] : ∑ g, partπ X g ≫ partι X g = 𝟙 X := by
  ext j j'
  rw [mat_sum_apply, mat_id_apply, Finset.sum_eq_single (X.deg j)]
  · rw [mat_comp_apply, Finset.sum_eq_single (⟨j, rfl⟩ : {i : X.ι // X.deg i = X.deg j})]
    · simp [mat_partι, mat_partπ]
    · intro i _ hi
      have : j ≠ i.1 := fun h => hi (Subtype.ext h.symm)
      simp [mat_partπ, this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro g _ hg
    rw [mat_comp_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : j ≠ i.1 := fun h => hg (by rw [h]; exact i.2.symm)
    simp [mat_partπ, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An object with its homogeneous parts, their inclusions and the projections onto them. -/
def partBicone : Bicone (part X) where
  pt := X
  π := partπ X
  ι := partι X
  ι_π g h := by
    by_cases hgh : g = h
    · subst hgh
      simp [partι_partπ_self]
    · rw [dif_neg hgh]
      exact partι_partπ_of_ne X hgh

/-- An object is the biproduct of its homogeneous parts. -/
def partIsBilimit [Fintype G] : (partBicone X).IsBilimit :=
  isBilimitOfTotal _ (part_total X)

end Part

/-- The grading of the graded vector spaces over a finite group by the degree: an object is
homogeneous of degree `g` when all its basis vectors have degree `g`. -/
noncomputable def degreeGrading (k : Type u) [CommRing k] [Nontrivial k] {G : Type v} [Group G]
    [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    MonoidalCategory.Grading (VecG k ω) G where
  component := fibre (MonoidHom.id G)
  isClosedUnderIsomorphisms g := ⟨fun {X Y} e hX j => by
    obtain ⟨i, hi⟩ := exists_deg_eq_of_iso e j
    exact hi ▸ hX i⟩
  hom_eq_zero hgh := eq_zero_of_fibre_ne (MonoidHom.id G) hgh
  exists_iso_biproduct X := by
    classical
    have := Fintype.ofFinite G
    exact ⟨part X, fun g _ => rfl, ⟨biproduct.uniqueUpToIso _ (partIsBilimit X)⟩⟩
  tensor_mem hX hY := fibre_tensor (MonoidHom.id G) hX hY
  exists_not_isZero g := ⟨single k ω g, fun _ => rfl, not_isZero_single g⟩

/-- An object is homogeneous of degree `g` for `degreeGrading` when all its basis vectors have
degree `g`. -/
theorem degreeGrading_component_iff [Nontrivial k] [Finite G] (g : G) (X : VecG k ω) :
    (degreeGrading k ω).component g X ↔ ∀ i, X.deg i = g :=
  Iff.rfl

end VecG

end TensorCat
