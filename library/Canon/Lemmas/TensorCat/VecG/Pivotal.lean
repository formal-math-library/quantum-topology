/-
The pivotal structure of graded vector spaces: isomorphisms, traces, dimensions, twist.
-/
import Canon.TensorCat.VecG.Pivotal
import Canon.TensorCat.PivotalTwist
import Canon.Lemmas.TensorCat.VecG.Ribbon

/-!
# The pivotal structure of `Vec_G^ω`: traces and the twist

Values of the canonical pivotal structure `TensorCat.VecG.pivotalCategory` of the category
`TensorCat.VecG k ω` of graded vector spaces, for every group, every commutative ring of
scalars and every 3-cocycle.

* `TensorCat.VecG.pivotalIso_hom_eq`, `TensorCat.VecG.mat_pivotalIso_hom`: the pivotal
  isomorphism `X ≅ X**` is diagonal, with entry the inverse of the scalar of the evaluation at
  degree `g⁻¹` on a basis vector of degree `g`.
* `TensorCat.VecG.rightTrace_eq`, `TensorCat.VecG.leftTrace_eq`: both traces of an
  endomorphism are the trace of its matrix; so the pivotal structure is spherical
  (`TensorCat.VecG.instIsSpherical`), the dimension of an object is the number of its basis
  vectors (`TensorCat.VecG.dim_eq`) and every `δ_g` has dimension `1`
  (`TensorCat.VecG.dim_single`).
* `TensorCat.VecG.scalarTrace_eq`, `TensorCat.VecG.scalarDim_eq`: the same values as scalars,
  over a field.
* `TensorCat.VecG.pivotalTwist_eq_twist`: for an abelian 3-cocycle `(ω, c)` on an abelian
  group, the twist that the pivotal structure determines in the braided category
  `Vec_G^(ω,c)` is the twist `TensorCat.VecG.twist` by the scalars `c g g`.

No declaration of this file is a notion of a source.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

section Iso

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The double dual of an object has the basis of the object, with the same degrees. -/
theorem degPreserving_doubleDual (X : VecG k ω) :
    Obj.DegPreserving X ((Xᘁ : VecG k ω)ᘁ : VecG k ω) (Equiv.refl X.ι) :=
  fun i => inv_inv (X.deg i)

/-- The pivotal isomorphism followed by the evaluation `X** ⊗ X* ⟶ 𝟙` is the pairing of the
basis of `X` with the dual basis. -/
theorem pivotalIso_hom_whiskerRight_comp_evaluation (X : VecG k ω) :
    (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : VecG k ω) ≫
        ε_ (Xᘁ : VecG k ω) ((Xᘁ : VecG k ω)ᘁ : VecG k ω) = pivotalEv X :=
  PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation (pivotalPairing X)

/-- The pivotal isomorphism `X ≅ X**` is diagonal: it multiplies a basis vector of degree `g`
by the inverse of the scalar of the evaluation at degree `g⁻¹`. -/
theorem pivotalIso_hom_eq (X : VecG k ω) :
    (PivotalCategoryB.pivotalIso X).hom =
      mono (Y := ((Xᘁ : VecG k ω)ᘁ : VecG k ω)) (Equiv.refl X.ι) (degPreserving_doubleDual X)
        (fun i => (((evScalar ω (X.deg i)⁻¹)⁻¹ : kˣ) : k)) := by
  refine PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : VecG k ω))
    (B' := ((Xᘁ : VecG k ω)ᘁ : VecG k ω)) ?_
  rw [pivotalIso_hom_whiskerRight_comp_evaluation, mono_whiskerRight]
  apply hom_ext
  rintro ⟨i, j⟩ ⟨⟩
  rw [mat_mono_comp, mat_pivotalEv]
  change _ = (((evScalar ω (X.deg i)⁻¹)⁻¹ : kˣ) : k) *
    mat (ε_ (Xᘁ : VecG k ω) ((Xᘁ : VecG k ω)ᘁ : VecG k ω)) (i, j) PUnit.unit
  rw [mat_rightEv]
  by_cases h : i = j
  · rw [if_pos h, if_pos h]
    change _ = (((evScalar ω (X.deg i)⁻¹)⁻¹ : kˣ) : k) * ((evScalar ω (X.deg i)⁻¹ : kˣ) : k)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- The entries of the pivotal isomorphism. -/
theorem mat_pivotalIso_hom (X : VecG k ω) (i j : X.ι) :
    mat (PivotalCategoryB.pivotalIso X).hom i j =
      if i = j then (((evScalar ω (X.deg i)⁻¹)⁻¹ : kˣ) : k) else 0 := by
  rw [pivotalIso_hom_eq]
  rfl

end Iso

section Traces

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The scalars of the evaluations of the two dualities of `Vec_G^ω` are inverse to each
other. -/
theorem evLScalar_mul_evScalar (g : G) : evLScalar ω g * evScalar ω g = 1 := by
  have h1 := mul_evScalar (ω := ω) g
  have h2 := inv_mul_evLScalar (ω := ω) g
  apply Additive.ofMul.injective
  have h1 := congrArg Additive.ofMul h1
  have h2 := congrArg Additive.ofMul h2
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at h1 h2 ⊢
  linear_combination (norm := abel) h1 + h2

/-- The right trace of the pivotal structure closes the loop with the coevaluation of `X` and
the pairing of the basis of `X` with the dual basis. -/
theorem rightTrace_eq_coevaluation_comp_pivotalEv {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f = η_ X (Xᘁ : VecG k ω) ≫ f ▷ (Xᘁ : VecG k ω) ≫ pivotalEv X :=
  PivotalCategoryB.rightTrace_ofLeftDualPairings pivotalPairing
    (fun f => whiskerRight_comp_pivotalEv f)
    whiskerLeft_rightDualTensorIso_inv_comp_pivotalEv f

/-- The left trace of the pivotal structure closes the loop with the coevaluation of the
pivotal duality and the evaluation of `X`. -/
theorem leftTrace_eq_pivotalCoev_comp_evaluation {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f = pivotalCoev X ≫ (Xᘁ : VecG k ω) ◁ f ≫ ε_ X (Xᘁ : VecG k ω) :=
  PivotalCategoryB.leftTrace_ofLeftDualPairings pivotalPairing
    (fun f => whiskerRight_comp_pivotalEv f)
    whiskerLeft_rightDualTensorIso_inv_comp_pivotalEv f

/-- The entry of the right trace of an endomorphism is the trace of its matrix. -/
theorem mat_rightTrace {X : VecG k ω} (f : X ⟶ X) (u v : PUnit) :
    mat (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) (PivotalCategoryB.rightTrace f) u v =
      (mat f).trace := by
  rw [rightTrace_eq_coevaluation_comp_pivotalEv, mat_comp_apply]
  have h : ∀ p : X.ι × X.ι,
      mat (η_ X (Xᘁ : VecG k ω)) u p * mat (f ▷ (Xᘁ : VecG k ω) ≫ pivotalEv X) p v =
        if p.1 = p.2 then mat f p.1 p.1 else 0 := by
    intro p
    rw [mat_rightCoev, mat_whiskerRight_comp]
    simp only [mat_pivotalEv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    by_cases hp : p.1 = p.2
    · rw [if_pos hp, if_pos hp, one_mul, hp]
    · rw [if_neg hp, if_neg hp, zero_mul]
  refine (Finset.sum_congr rfl fun p _ => h p).trans ?_
  change ∑ p : X.ι × X.ι, (if p.1 = p.2 then mat f p.1 p.1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The entry of the left trace of an endomorphism is the trace of its matrix. -/
theorem mat_leftTrace {X : VecG k ω} (f : X ⟶ X) (u v : PUnit) :
    mat (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) (PivotalCategoryB.leftTrace f) u v =
      (mat f).trace := by
  rw [leftTrace_eq_pivotalCoev_comp_evaluation, mat_comp_apply]
  have h : ∀ p : X.ι × X.ι,
      mat (pivotalCoev X) u p * mat ((Xᘁ : VecG k ω) ◁ f ≫ ε_ X (Xᘁ : VecG k ω)) p v =
        if p.1 = p.2 then mat f p.1 p.1 else 0 := by
    intro p
    rw [mat_pivotalCoev, mat_whiskerLeft_comp]
    simp only [mat_rightEv, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hp : p.1 = p.2
    · have he := congrArg Units.val (evLScalar_mul_evScalar (ω := ω) (X.deg p.1))
      rw [Units.val_mul, Units.val_one] at he
      rw [if_pos hp, if_pos hp, ← hp, mul_left_comm, he, mul_one]
    · rw [if_neg hp, if_neg hp, zero_mul]
  refine (Finset.sum_congr rfl fun p _ => h p).trans ?_
  change ∑ p : X.ι × X.ι, (if p.1 = p.2 then mat f p.1 p.1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The right trace of an endomorphism is the trace of its matrix, as a multiple of the
identity of the unit object. -/
theorem rightTrace_eq {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f = (mat f).trace • 𝟙 (𝟙_ (VecG k ω)) := by
  refine hom_ext (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) ?_
  rintro ⟨⟩ ⟨⟩
  rw [mat_rightTrace, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]

/-- The left trace of an endomorphism is the trace of its matrix, as a multiple of the
identity of the unit object. -/
theorem leftTrace_eq {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f = (mat f).trace • 𝟙 (𝟙_ (VecG k ω)) := by
  refine hom_ext (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) ?_
  rintro ⟨⟩ ⟨⟩
  rw [mat_leftTrace, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]

/-- The pivotal structure of `Vec_G^ω` is spherical: both traces are the trace of the
matrix. -/
instance instIsSpherical : IsSpherical (VecG k ω) where
  leftTrace_eq_rightTrace f := (leftTrace_eq f).trans (rightTrace_eq f).symm

/-- The dimension of an object is the number of its basis vectors. -/
theorem dim_eq (X : VecG k ω) :
    PivotalCategoryB.dim X = (Fintype.card X.ι : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  rw [PivotalCategoryB.dim, leftTrace_eq, mat_id, Matrix.trace_one]

/-- Every one-dimensional object `δ_g` has dimension `1`. -/
theorem dim_single (g : G) : PivotalCategoryB.dim (single k ω g) = 𝟙 (𝟙_ (VecG k ω)) := by
  rw [dim_eq, Fintype.card_unique, Nat.cast_one, one_smul]

end Traces

section Scalars

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Over a field, the scalar trace of an endomorphism is the trace of its matrix. -/
theorem scalarTrace_eq {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.scalarTrace k f = (mat f).trace := by
  rw [PivotalCategoryB.scalarTrace, leftTrace_eq]
  exact endScalar_smul_id k (id_unit_ne_zero ω) _

/-- Over a field, the scalar dimension of an object is the number of its basis vectors. -/
theorem scalarDim_eq (X : VecG k ω) :
    PivotalCategoryB.scalarDim k X = (Fintype.card X.ι : k) := by
  rw [PivotalCategoryB.scalarDim, dim_eq]
  exact endScalar_smul_id k (id_unit_ne_zero ω) _

end Scalars

section Twist

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- In the braided category `Vec_G^(ω,c)`, the pivotal isomorphism is the twist by the
scalars `c g g` followed by the Drinfeld morphism. -/
theorem pivotalIso_hom_eq_twist_comp_drinfeldMorphism
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (PivotalCategoryB.pivotalIso X).hom = (twist ζ).hom.app X ≫ drinfeldMorphism X := by
  refine PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
    (B := (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)))
    (B' := ((Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ :
      VecG k (mulAbelianCocycles₃.toCocycle ζ))) ?_
  have h : drinfeldMorphism X ▷ (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≫
      ε_ (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))
        ((Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ :
          VecG k (mulAbelianCocycles₃.toCocycle ζ)) =
      (β_ X (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))).hom ≫
        ε_ X (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)) := by
    rw [drinfeldMorphism_eq_isoOfLeftDualPairing_hom]
    exact PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation
      (BraidedCategory.exactPairing_swap X (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)))
  rw [pivotalIso_hom_whiskerRight_comp_evaluation, comp_whiskerRight, Category.assoc]
  refine Eq.trans ?_ (congrArg (fun t =>
    (twist ζ).hom.app X ▷ (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≫ t) h.symm)
  apply hom_ext
  rintro ⟨i, j⟩ ⟨⟩
  refine Eq.trans ?_
    (mat_whiskerRight_comp_braiding_comp_ev ζ ((twist ζ).hom.app X) (i, j) PUnit.unit).symm
  rw [mat_pivotalEv, mat_twist_hom_app]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    exact (quad_mul_braid_mul_evScalar ζ (X.deg i)).symm
  · rw [if_neg hij, if_neg hij, zero_mul]

/-- The twist of the pivotal structure of the braided category `Vec_G^(ω,c)` is the twist by
the scalars `c g g`. -/
theorem pivotalTwist_eq_twist :
    pivotalTwist (VecG k (mulAbelianCocycles₃.toCocycle ζ))
      pivotalIso pivotalIso_naturality = twist ζ := by
  ext X
  change (PivotalCategoryB.pivotalIso X).hom ≫ inv (drinfeldMorphism X) = _
  rw [pivotalIso_hom_eq_twist_comp_drinfeldMorphism, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

end Twist

end VecG

end TensorCat
