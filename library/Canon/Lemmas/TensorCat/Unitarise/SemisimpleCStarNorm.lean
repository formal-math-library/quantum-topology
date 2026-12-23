import Canon.Lemmas.TensorCat.CStar.Polar
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The C*-norm of a semisimple C*-category

Let `D` be a semisimple locally finite `ℂ`-linear category whose dagger satisfies the two
positivity laws (`TensorCat.IsCStarCat`). With an isometric decomposition chosen for each
object, a morphism becomes the matrix of its coefficients between the summands; composition
becomes the product of matrices and the dagger the conjugate transpose. The operator norms of
these matrices make the morphism spaces Banach spaces with `‖f ≫ g‖ ≤ ‖f‖ ‖g‖` and the
C*-identity `‖f ≫ f†‖ = ‖f‖²`.

## Main results

* `TensorCat.IsometricDecomposition.coeffMatrix`: the matrix of a morphism.
* `TensorCat.exists_cstarNorm`: the C*-norm.
-/

universe v u

open CategoryTheory
open scoped Matrix.Norms.L2Operator

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [DaggerCategory D]

open Classical in
/-- The scalar of a morphism between two chosen simple objects, zero between different
classes. -/
noncomputable def homOutScalar {i j : SimpleClass D} (m : i.out ⟶ j.out) : ℂ :=
  if h : j = i then endScalar ℂ (m ≫ eqToHom (congrArg SimpleClass.out h)) else 0

omit [IsLocallyFinite ℂ D] [DaggerCategory D] in
/-- The scalar of an endomorphism of a chosen simple object is its `endScalar`. -/
theorem homOutScalar_self {i : SimpleClass D} (m : i.out ⟶ i.out) :
    homOutScalar m = endScalar ℂ m := by
  rw [homOutScalar, dif_pos rfl, eqToHom_refl, Category.comp_id]

omit [IsLocallyFinite ℂ D] [DaggerCategory D] in
/-- Between different classes the scalar is zero. -/
theorem homOutScalar_of_ne {i j : SimpleClass D} (h : i ≠ j) (m : i.out ⟶ j.out) :
    homOutScalar m = 0 :=
  dif_neg h.symm

omit [DaggerCategory D] in
/-- The scalar is additive. -/
theorem homOutScalar_add {i j : SimpleClass D} (m m' : i.out ⟶ j.out) :
    homOutScalar (m + m') = homOutScalar m + homOutScalar m' := by
  by_cases h : i = j
  · subst h
    simp only [homOutScalar_self, endScalar_add (bijective_algebraMap_end_of_simple' i.out)]
  · simp only [homOutScalar_of_ne h, add_zero]

omit [DaggerCategory D] in
/-- The scalar is homogeneous. -/
theorem homOutScalar_smul {i j : SimpleClass D} (c : ℂ) (m : i.out ⟶ j.out) :
    homOutScalar (c • m) = c * homOutScalar m := by
  by_cases h : i = j
  · subst h
    simp only [homOutScalar_self, endScalar_smul (bijective_algebraMap_end_of_simple' i.out)]
  · simp only [homOutScalar_of_ne h, mul_zero]

omit [DaggerCategory D] in
/-- The scalar of a composite is the product of the scalars. -/
theorem homOutScalar_comp {i j l : SimpleClass D} (m : i.out ⟶ j.out) (n : j.out ⟶ l.out) :
    homOutScalar (m ≫ n) = homOutScalar m * homOutScalar n := by
  by_cases hij : i = j
  · subst hij
    by_cases hil : i = l
    · subst hil
      simp only [homOutScalar_self, endScalar_comp (bijective_algebraMap_end_of_simple' i.out)]
    · simp only [homOutScalar_of_ne hil, mul_zero]
  · rw [SimpleClass.hom_out_eq_zero_of_ne hij m, Limits.zero_comp,
      homOutScalar_of_ne hij, zero_mul]
    by_cases hil : i = l
    · subst hil
      rw [homOutScalar_self, endScalar_zero]
    · rw [homOutScalar_of_ne hil]

omit [DaggerCategory D] in
/-- The scalar determines the morphism. -/
theorem eq_zero_of_homOutScalar_eq_zero {i j : SimpleClass D} (m : i.out ⟶ j.out)
    (hm : homOutScalar m = 0) : m = 0 := by
  by_cases h : i = j
  · subst h
    rwa [homOutScalar_self, endScalar_eq_zero_iff (bijective_algebraMap_end_of_simple' i.out)]
      at hm
  · exact SimpleClass.hom_out_eq_zero_of_ne h m

/-- The scalar of the dagger is the conjugate scalar. -/
theorem homOutScalar_dagger {i j : SimpleClass D} (m : i.out ⟶ j.out) :
    homOutScalar (dagger m) = starRingEnd ℂ (homOutScalar m) := by
  by_cases h : i = j
  · subst h
    obtain ⟨c, rfl⟩ := exists_smul_id_eq (bijective_algebraMap_end_of_simple' i.out) m
    rw [dagger_smul, dagger_id, homOutScalar_self, homOutScalar_self,
      endScalar_smul_id ℂ (id_nonzero i.out), endScalar_smul_id ℂ (id_nonzero i.out)]
  · rw [homOutScalar_of_ne h, homOutScalar_of_ne (Ne.symm h), map_zero]

namespace IsometricDecomposition

variable {X Y Z : D}

/-- The matrix of the coefficients of a morphism between the summands of two isometric
decompositions. -/
noncomputable def coeffMatrix (d : IsometricDecomposition X) (d' : IsometricDecomposition Y) :
    (X ⟶ Y) →ₗ[ℂ] Matrix d.J d'.J ℂ where
  toFun f := Matrix.of fun a b => homOutScalar (d.v a ≫ f ≫ dagger (d'.v b))
  map_add' f g := by
    ext a b
    rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, ← homOutScalar_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    ext a b
    rw [RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul,
      ← homOutScalar_smul]
    simp only [Linear.smul_comp, Linear.comp_smul]

/-- The matrix determines the morphism. -/
theorem coeffMatrix_injective (d : IsometricDecomposition X) (d' : IsometricDecomposition Y) :
    Function.Injective (d.coeffMatrix d') := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  rw [d.eq_sum_sum d' f]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rw [eq_zero_of_homOutScalar_eq_zero _ (congrFun (congrFun hf a) b), Limits.zero_comp,
    Limits.comp_zero]

/-- The matrix of a composite is the product of the matrices. -/
theorem coeffMatrix_comp (d : IsometricDecomposition X) (d' : IsometricDecomposition Y)
    (d'' : IsometricDecomposition Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    d.coeffMatrix d'' (f ≫ g) = d.coeffMatrix d' f * d'.coeffMatrix d'' g := by
  ext a c
  rw [Matrix.mul_apply]
  show homOutScalar (d.v a ≫ (f ≫ g) ≫ dagger (d''.v c)) = ∑ b,
    homOutScalar (d.v a ≫ f ≫ dagger (d'.v b)) * homOutScalar (d'.v b ≫ g ≫ dagger (d''.v c))
  let φ : ((d.cls a).out ⟶ (d''.cls c).out) →+ ℂ := AddMonoidHom.mk' homOutScalar homOutScalar_add
  have h : d.v a ≫ (f ≫ g) ≫ dagger (d''.v c) =
      ∑ b, (d.v a ≫ f ≫ dagger (d'.v b)) ≫ (d'.v b ≫ g ≫ dagger (d''.v c)) :=
    calc d.v a ≫ (f ≫ g) ≫ dagger (d''.v c)
        = (d.v a ≫ f) ≫ (∑ b, dagger (d'.v b) ≫ d'.v b) ≫ g ≫ dagger (d''.v c) := by
          rw [d'.sum_dagger_comp, Category.id_comp, Category.assoc, Category.assoc]
      _ = _ := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun b _ => by simp only [Category.assoc]
  rw [h]
  show φ _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => homOutScalar_comp _ _

/-- The matrix of the dagger is the conjugate transpose. -/
theorem coeffMatrix_dagger (d : IsometricDecomposition X) (d' : IsometricDecomposition Y)
    (f : X ⟶ Y) : d'.coeffMatrix d (dagger f) = (d.coeffMatrix d' f).conjTranspose := by
  ext b a
  show homOutScalar (d'.v b ≫ dagger f ≫ dagger (d.v a)) =
    starRingEnd ℂ (homOutScalar (d.v a ≫ f ≫ dagger (d'.v b)))
  rw [← homOutScalar_dagger, dagger_comp, dagger_comp, dagger_dagger, Category.assoc]

end IsometricDecomposition

variable [IsSemisimple D] [IsCStarCat D]

/-- A semisimple locally finite category with the two positivity laws has norms on its morphism
spaces that make it a C*-category: complete, submultiplicative, invariant under the dagger and
satisfying the C*-identity. -/
theorem exists_cstarNorm : ∃ N : ∀ X Y : D, (X ⟶ Y) → ℝ,
    (∀ X Y (f : X ⟶ Y), 0 ≤ N X Y f) ∧
    (∀ X Y (f : X ⟶ Y), N X Y f = 0 ↔ f = 0) ∧
    (∀ X Y (f g : X ⟶ Y), N X Y (f + g) ≤ N X Y f + N X Y g) ∧
    (∀ X Y (c : ℂ) (f : X ⟶ Y), N X Y (c • f) = ‖c‖ * N X Y f) ∧
    (∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
    (∀ X Y (f : X ⟶ Y), N Y X (dagger f) = N X Y f) ∧
    (∀ X Y (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2) ∧
    (∀ X Y (u : ℕ → (X ⟶ Y)), (∀ ε > 0, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, N X Y (u m - u n) < ε) →
      ∃ f : X ⟶ Y, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, N X Y (u n - f) < ε) := by
  let d : ∀ X : D, IsometricDecomposition X := fun X => (nonempty_isometricDecomposition X).some
  refine ⟨fun X Y f => ‖(d X).coeffMatrix (d Y) f‖, fun X Y f => norm_nonneg _, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro X Y f
    dsimp only
    rw [norm_eq_zero, map_eq_zero_iff _ ((d X).coeffMatrix_injective (d Y))]
  · intro X Y f g
    dsimp only
    rw [map_add]
    exact norm_add_le _ _
  · intro X Y c f
    dsimp only
    rw [map_smul, norm_smul]
  · intro X Y Z f g
    dsimp only
    rw [(d X).coeffMatrix_comp (d Y)]
    exact Matrix.l2_opNorm_mul _ _
  · intro X Y f
    dsimp only
    rw [(d X).coeffMatrix_dagger, Matrix.l2_opNorm_conjTranspose]
  · intro X Y f
    dsimp only
    have h := Matrix.l2_opNorm_conjTranspose_mul_self ((d X).coeffMatrix (d Y) f).conjTranspose
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
    rw [(d X).coeffMatrix_comp (d Y), (d X).coeffMatrix_dagger, h, sq]
  · intro X Y u hu
    let L := (d X).coeffMatrix (d Y)
    have hc : CauchySeq fun n => L (u n) := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨n₀, h⟩ := hu ε hε
      exact ⟨n₀, fun m hm n hn => by
        rw [dist_eq_norm, ← map_sub]
        exact h m hm n hn⟩
    have : CompleteSpace (Matrix (d X).J (d Y).J ℂ) := FiniteDimensional.complete ℂ _
    obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hc
    obtain ⟨f, rfl⟩ : A ∈ LinearMap.range L :=
      (LinearMap.range L).closed_of_finiteDimensional.mem_of_tendsto hA
        (Filter.Eventually.of_forall fun n => ⟨u n, rfl⟩)
    refine ⟨f, fun ε hε => ?_⟩
    obtain ⟨n₀, h⟩ := Metric.tendsto_atTop.1 hA ε hε
    exact ⟨n₀, fun n hn => by
      have := h n hn
      rw [dist_eq_norm, ← map_sub] at this
      exact this⟩

end TensorCat
