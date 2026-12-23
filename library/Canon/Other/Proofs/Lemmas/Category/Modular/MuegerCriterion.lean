import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency

/-!
# The S-matrix and the Müger centre

For a braided spherical fusion category with split simple objects, the square of the S-matrix is the
sum of the squared dimensions times a matrix of fusion multiplicities into the Müger centre. It
follows that the S-matrix is invertible exactly when the Müger centre is trivial and that sum is
non-zero.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [PivotalCategory C] [IsSpherical C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

omit [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)] [IsSpherical C] in
/-- The row of an object of the Müger centre is its dimension times the row of dimensions. -/
theorem sMatrix_apply_of_muegerCentre (s t : SimpleClass C) (h : muegerCentre C s.rep) :
    sMatrix k C s t = qdim k s.rep * qdim k t.rep :=
  hopfLinkScalar_of_centralizes k (muegerCentre_iff.1 h t.rep)

omit [∀ (s : SimpleClass C), HasScalarEnd_o k s.rep] [IsSpherical C] in
/-- An invertible S-matrix forces a trivial Müger centre. -/
theorem hasTrivialMuegerCentre_of_isUnit_sMatrix (h : IsUnit (sMatrix k C)) :
    HasTrivialMuegerCentre C := by
  classical
  have := simple_unit k (C := C)
  refine hasTrivialMuegerCentre_of_simple fun X _ hX => ?_
  obtain ⟨e⟩ := SimpleClass.rep_mk X
  obtain ⟨e₁⟩ := SimpleClass.rep_mk (𝟙_ C)
  by_contra hne
  have hst : SimpleClass.mk X ≠ SimpleClass.mk (𝟙_ C) := fun he =>
    hne (SimpleClass.mk_eq_mk_iff.1 he)
  have hX' : muegerCentre C (SimpleClass.mk X).rep := (muegerCentre C).prop_of_iso e.symm hX
  have hu : muegerCentre C (SimpleClass.mk (𝟙_ C)).rep :=
    (muegerCentre C).prop_of_iso e₁.symm (muegerCentre C).prop_unit
  set v : SimpleClass C → k :=
    Pi.single (SimpleClass.mk X) 1 -
      Pi.single (SimpleClass.mk (𝟙_ C)) (qdim k (SimpleClass.mk X).rep)
  have hv : Matrix.vecMul v (sMatrix k C) = Matrix.vecMul 0 (sMatrix k C) := by
    ext j
    simp [v, Matrix.sub_vecMul, sMatrix_apply_of_muegerCentre k _ j hX',
      sMatrix_apply_of_muegerCentre k _ j hu, qdim_congr (k := k) e₁, qdim_tensorUnit]
  have := congrFun (Matrix.vecMul_injective_of_isUnit h hv) (SimpleClass.mk X)
  simp [v, hst] at this

include k in
omit [Finite (SimpleClass C)] [BraidedCategory C] [IsSpherical C] in
/-- The dual of a representative represents a simple class. -/
theorem exists_dualClass (s : SimpleClass C) :
    ∃ t : SimpleClass C, Nonempty (t.rep ≅ (s.repᘁ : C)) :=
  have := hasScalarEnd_rightDual k s.rep
  have := simple_of_hasScalarEnd k (s.repᘁ : C)
  ⟨_, SimpleClass.rep_mk _⟩

omit [BraidedCategory C] [PivotalCategory C] [IsSpherical C] [Finite (SimpleClass C)] in
/-- The unit occurs in a product of two representatives once if they are dual, and otherwise
not at all. -/
theorem finrank_unit_tensor_rep (σ : SimpleClass C → SimpleClass C)
    (hσ : ∀ s, Nonempty ((σ s).rep ≅ (s.repᘁ : C))) [DecidableEq (SimpleClass C)]
    (r s : SimpleClass C) :
    Module.finrank k (𝟙_ C ⟶ r.rep ⊗ s.rep) = if σ r = s then 1 else 0 := by
  obtain ⟨e⟩ := hσ r
  rw [HomFinrank.finrank_hom_unit_tensor r.rep (r.repᘁ : C) s.rep,
    HomFinrank.finrank_hom_congr e.symm (Iso.refl s.rep)]
  split_ifs with hrs
  · subst hrs
    exact (isSplittingFamily_simpleRep k).finrank_end_eq_one _
  · have : Subsingleton ((σ r).rep ⟶ s.rep) :=
      ⟨fun f g => ((isSplittingFamily_simpleRep k).eq_zero _ _ hrs f).trans
        ((isSplittingFamily_simpleRep k).eq_zero _ _ hrs g).symm⟩
    exact Module.finrank_zero_of_subsingleton

/-- With a trivial Müger centre the square of the S-matrix is the sum of the squared dimensions
times the matrix of the duality permutation. -/
theorem sMatrix_mul_self [DecidableEq (SimpleClass C)] (hC : HasTrivialMuegerCentre C)
    (σ : SimpleClass C → SimpleClass C) (hσ : ∀ s, Nonempty ((σ s).rep ≅ (s.repᘁ : C))) :
    sMatrix k C * sMatrix k C =
      (∑ s : SimpleClass C, qdim k s.rep ^ 2) •
        Matrix.of fun r s => if σ r = s then (1 : k) else 0 := by
  classical
  have := simple_unit k (C := C)
  obtain ⟨e₁⟩ := SimpleClass.rep_mk (𝟙_ C)
  set u := SimpleClass.mk (𝟙_ C)
  have hu : muegerCentre C u.rep :=
    (muegerCentre C).prop_of_iso e₁.symm (muegerCentre C).prop_unit
  have horth : ∀ i : SimpleClass C, (∑ t : SimpleClass C, qdim k t.rep * sMatrix k C i t) =
      if i = u then ∑ s : SimpleClass C, qdim k s.rep ^ 2 else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sMatrix_apply_of_muegerCentre k u t hu, qdim_congr (k := k) e₁, qdim_tensorUnit, one_mul,
        sq]
    · by_contra hne
      rw [Finset.sum_congr rfl fun t _ => by rw [sMatrix_comm i t]] at hne
      obtain ⟨e⟩ := (hasTrivialMuegerCentre_iff_simple.1 hC) i.rep inferInstance
        (muegerCentre_of_sum_qdim_mul_sMatrix_ne_zero k i hne)
      exact hi (SimpleClass.eq_of_iso (e ≪≫ e₁.symm))
  ext r s
  calc (sMatrix k C * sMatrix k C) r s
      = ∑ t : SimpleClass C, qdim k t.rep * ∑ i : SimpleClass C,
          (Module.finrank k (i.rep ⟶ r.rep ⊗ s.rep) : k) * sMatrix k C i t := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun t _ => by
          rw [sMatrix_comm t s, sMatrix_mul_sMatrix]
    _ = ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ r.rep ⊗ s.rep) : k) *
          ∑ t : SimpleClass C, qdim k t.rep * sMatrix k C i t := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by
        simp only [horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [HomFinrank.finrank_hom_congr e₁ (Iso.refl _), finrank_unit_tensor_rep k σ hσ]
        simp

omit [MonoidalPreadditive C] [Finite (SimpleClass C)] [BraidedCategory C] [IsSpherical C] in
/-- A map sending each class to the class of the dual is injective. -/
theorem dualClass_map_injective (σ : SimpleClass C → SimpleClass C)
    (hσ : ∀ s, Nonempty ((σ s).rep ≅ (s.repᘁ : C))) : Function.Injective σ := by
  intro r s h
  obtain ⟨e⟩ := hσ r
  obtain ⟨e'⟩ := hσ s
  rw [h] at e
  exact SimpleClass.eq_of_iso (PivotalCategory.pivotalIso r.rep ≪≫
    (rightDualMapIso (e.symm ≪≫ e')).symm ≪≫ (PivotalCategory.pivotalIso s.rep).symm)

/-- The S-matrix is invertible exactly when the Müger centre is trivial and the sum of the
squared dimensions is non-zero. -/
theorem isUnit_sMatrix_iff :
    IsUnit (sMatrix k C) ↔
      (∑ s : SimpleClass C, qdim k s.rep ^ 2) ≠ 0 ∧ HasTrivialMuegerCentre C := by
  classical
  choose σ hσ using exists_dualClass k (C := C)
  have hbij := Finite.injective_iff_bijective.1 (dualClass_map_injective σ hσ)
  refine ⟨fun h => ?_, fun ⟨hd, hC⟩ => ?_⟩
  · have hC := hasTrivialMuegerCentre_of_isUnit_sMatrix k h
    refine ⟨fun hd => ?_, hC⟩
    have hsq := h.mul h
    rw [sMatrix_mul_self k hC σ hσ, hd, zero_smul] at hsq
    have := simple_unit k (C := C)
    have : Nonempty (SimpleClass C) := ⟨SimpleClass.mk (𝟙_ C)⟩
    exact not_isUnit_zero hsq
  · have h2 := sMatrix_mul_self k hC σ hσ
    refine IsUnit.of_mul_eq_one (sMatrix k C * ((∑ s : SimpleClass C, qdim k s.rep ^ 2)⁻¹ •
      (Matrix.of fun r s => if σ r = s then (1 : k) else 0).transpose)) ?_
    rw [← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hd,
      one_smul]
    ext r s
    simp [Matrix.mul_apply, Matrix.one_apply, hbij.1.eq_iff]

end Canon
