/-
The data of a pre-modular category under braided equivalences that preserve the twists.
-/
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.IsModular
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.GaussSum
import Canon.TensorCat.RibbonEquivalence

/-!
# Modular data under equivalences that preserve the twists

Let `F : C ⥤ D` be a braided monoidal linear functor between braided linear categories with
duals that is an equivalence of categories, and let `θ`, `θ'` be automorphisms of the
identity functors with `F (θ_X) = θ'_{F X}` (`TensorCat.PreservesTwist F θ θ'`).  Write
`φ = TensorCat.SimpleClass.map F` for the induced bijection `[X] ↦ [F X]` of the classes
of simple objects.

* The twists and dimensions of the chosen representatives agree along `φ`
  (`TensorCat.twistScalar_out_map`, `TensorCat.ribbonScalarDim_out_map`), and so do the
  entries of the S-matrix and of the T-matrix (`TensorCat.sMatrix_map`,
  `TensorCat.tMatrix_map`); the S-matrix of `D` is the S-matrix of `C` reindexed by `φ`
  (`TensorCat.sMatrix_reindex`).
* The sums over simple classes agree: the dimension of the category
  (`TensorCat.premodularDim_map`), the Gauss sums (`TensorCat.gaussSum_map`) and, over `ℂ`,
  positivity of the twist and the central charges (`TensorCat.isPositiveTwist_map_iff`,
  `TensorCat.centralCharge_map`, `TensorCat.additiveCentralCharge_map`).
* `θ` is pre-modular, respectively modular, if and only if `θ'` is
  (`TensorCat.isPremodular_iff_of_preservesTwist`,
  `TensorCat.isModular_iff_of_preservesTwist`).

The last section restates these facts for the relation `TensorCat.IsRibbonEquivalent`,
which is reflexive, symmetric and transitive.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v v₁ v₂ u₁ u₂ u₃

section Data

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- Under a linear braided equivalence that preserves the twists, the twist scalar of the
representative of the class `[F X]` is that of the representative of `[X]`. -/
theorem twistScalar_out_map (h : PreservesTwist F θ θ') (a : SimpleClass C) :
    twistScalar k θ' (SimpleClass.map F a).out = twistScalar k θ a.out := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_map_iso F a
  rw [twistScalar_eq_of_iso k θ' e, twistScalar_map k F h]

/-- Under a linear braided equivalence that preserves the twists, the dimension of the
representative of the class `[F X]` is that of the representative of `[X]`. -/
theorem ribbonScalarDim_out_map (h : PreservesTwist F θ θ') (a : SimpleClass C) :
    ribbonScalarDim k θ' (SimpleClass.map F a).out = ribbonScalarDim k θ a.out := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_map_iso F a
  rw [ribbonScalarDim_eq_of_iso k θ' e, ribbonScalarDim_map k F h]

/-- Under a linear braided equivalence that preserves the twists, the S-matrix entry of the
classes `[F X]`, `[F Y]` is the S-matrix entry of `[X]`, `[Y]`. -/
theorem sMatrix_map (h : PreservesTwist F θ θ') (a b : SimpleClass C) :
    sMatrix k θ' (SimpleClass.map F a) (SimpleClass.map F b) = sMatrix k θ a b := by
  obtain ⟨ea⟩ := SimpleClass.nonempty_out_map_iso F a
  obtain ⟨eb⟩ := SimpleClass.nonempty_out_map_iso F b
  unfold sMatrix
  rw [sPairing_congr θ' ea eb, endScalar_sPairing_map k F h]

/-- Under a linear braided equivalence that preserves the twists, the S-matrix of the
target is the S-matrix of the source, reindexed along the bijection of simple classes. -/
theorem sMatrix_reindex (h : PreservesTwist F θ θ') :
    Matrix.reindex (SimpleClass.equivOfEquivalence F.asEquivalence)
      (SimpleClass.equivOfEquivalence F.asEquivalence) (sMatrix k θ) = sMatrix k θ' := by
  ext a b
  obtain ⟨a, rfl⟩ := (SimpleClass.equivOfEquivalence F.asEquivalence).surjective a
  obtain ⟨b, rfl⟩ := (SimpleClass.equivOfEquivalence F.asEquivalence).surjective b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  exact (sMatrix_map k F h a b).symm

/-- Under a linear braided equivalence that preserves the twists, the T-matrix entry of the
classes `[F X]`, `[F Y]` is the T-matrix entry of `[X]`, `[Y]`. -/
theorem tMatrix_map [DecidableEq (SimpleClass C)] [DecidableEq (SimpleClass D)]
    (h : PreservesTwist F θ θ') (a b : SimpleClass C) :
    tMatrix k θ' (SimpleClass.map F a) (SimpleClass.map F b) = tMatrix k θ a b := by
  unfold tMatrix
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply, twistScalar_out_map k F h]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos (congrArg (SimpleClass.map F) hab)]
  · rw [if_neg hab, if_neg fun h' => hab (SimpleClass.map_injective F h')]

/-- Under a linear braided equivalence that preserves the twists, a sum over the simple
classes of an expression in the twist and the dimension of a class is the same in both
categories. -/
theorem finsum_twistScalar_ribbonScalarDim_map {M : Type*} [AddCommMonoid M]
    (h : PreservesTwist F θ θ') (G : k → k → M) :
    ∑ᶠ a : SimpleClass D, G (twistScalar k θ' a.out) (ribbonScalarDim k θ' a.out) =
      ∑ᶠ a : SimpleClass C, G (twistScalar k θ a.out) (ribbonScalarDim k θ a.out) := by
  rw [← finsum_comp_equiv (SimpleClass.equivOfEquivalence F.asEquivalence)]
  refine finsum_congr fun a => ?_
  rw [SimpleClass.equivOfEquivalence_apply]
  exact congrArg₂ G (twistScalar_out_map k F h a) (ribbonScalarDim_out_map k F h a)

/-- Under a linear braided equivalence that preserves the twists, `θ` is a pre-modular
structure if and only if `θ'` is. -/
theorem isPremodular_iff_of_preservesTwist (h : PreservesTwist F θ θ') :
    IsPremodular k θ ↔ IsPremodular k θ' := by
  have hT : IsTensorEquivalent k C D :=
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  unfold IsPremodular
  rw [hT.isFusion_iff, isRibbon_iff_of_preservesTwist F h]

/-- Under a linear braided equivalence that preserves the twists, the two categories have
the same dimension `∑ dim(X)^2`. -/
theorem premodularDim_map (h : PreservesTwist F θ θ') :
    premodularDim k θ' = premodularDim k θ := by
  have hA : premodularDimAux k θ' = premodularDimAux k θ :=
    finsum_twistScalar_ribbonScalarDim_map k F h fun _ d => d ^ 2
  by_cases hθ : IsPremodular k θ
  · rw [premodularDim, premodularDim, if_pos hθ,
      if_pos ((isPremodular_iff_of_preservesTwist k F h).1 hθ), hA]
  · rw [premodularDim, premodularDim, if_neg hθ,
      if_neg fun h' => hθ ((isPremodular_iff_of_preservesTwist k F h).2 h')]

/-- Under a linear braided equivalence that preserves the twists, the two categories have
the same Gauss sums. -/
theorem gaussSum_map (h : PreservesTwist F θ θ') (ε : ℤˣ) :
    gaussSum k θ' ε = gaussSum k θ ε := by
  have hA : gaussSumAux k θ' ε = gaussSumAux k θ ε :=
    finsum_twistScalar_ribbonScalarDim_map k F h fun t d => t ^ (ε : ℤ) * d ^ 2
  by_cases hθ : IsPremodular k θ
  · rw [gaussSum, gaussSum, if_pos hθ,
      if_pos ((isPremodular_iff_of_preservesTwist k F h).1 hθ), hA]
  · rw [gaussSum, gaussSum, if_neg hθ,
      if_neg fun h' => hθ ((isPremodular_iff_of_preservesTwist k F h).2 h')]

/-- Under a linear braided equivalence that preserves the twists, the S-matrices of the two
categories are non-degenerate together. -/
theorem nondegenerate_sMatrix_iff_of_preservesTwist [Finite (SimpleClass C)]
    [Finite (SimpleClass D)] (h : PreservesTwist F θ θ') :
    (sMatrix k θ).Nondegenerate ↔ (sMatrix k θ').Nondegenerate := by
  classical
  have := Fintype.ofFinite (SimpleClass C)
  have := Fintype.ofFinite (SimpleClass D)
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.nondegenerate_iff_det_ne_zero,
    ← sMatrix_reindex k F h, Matrix.det_reindex_self]

/-- Under a linear braided equivalence that preserves the twists, `θ` is a modular
structure if and only if `θ'` is. -/
theorem isModular_iff_of_preservesTwist (h : PreservesTwist F θ θ') :
    IsModular k θ ↔ IsModular k θ' := by
  unfold IsModular
  rw [isPremodular_iff_of_preservesTwist k F h]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite (SimpleClass D) :=
      Finite.of_equiv _ (SimpleClass.equivOfEquivalence F.asEquivalence)
    exact ⟨hfin', (nondegenerate_sMatrix_iff_of_preservesTwist k F h).1 hnd⟩
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite (SimpleClass C) :=
      Finite.of_equiv _ (SimpleClass.equivOfEquivalence F.asEquivalence).symm
    exact ⟨hfin', (nondegenerate_sMatrix_iff_of_preservesTwist k F h).2 hnd⟩

end Data

section Complex

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ] [F.IsEquivalence]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- Under a linear braided equivalence that preserves the twists, `θ` is positive if and
only if `θ'` is. -/
theorem isPositiveTwist_map_iff (h : PreservesTwist F θ θ') :
    IsPositiveTwist (RingHom.id ℂ) θ ↔ IsPositiveTwist (RingHom.id ℂ) θ' := by
  unfold IsPositiveTwist
  rw [isPremodular_iff_of_preservesTwist ℂ F h]
  refine and_congr_right fun _ => ⟨fun hθ b => ?_, fun hθ' a => ?_⟩
  · obtain ⟨a, rfl⟩ := (SimpleClass.map_bijective F).2 b
    rw [ribbonScalarDim_out_map ℂ F h]
    exact hθ a
  · rw [← ribbonScalarDim_out_map ℂ F h]
    exact hθ' (SimpleClass.map F a)

/-- Under a linear braided equivalence that preserves the twists, the two categories have
the same multiplicative central charge. -/
theorem centralCharge_map (h : PreservesTwist F θ θ') :
    centralCharge (RingHom.id ℂ) θ' = centralCharge (RingHom.id ℂ) θ := by
  rw [centralCharge_eq, centralCharge_eq, gaussSum_map ℂ F h, premodularDim_map ℂ F h]

/-- Under a linear braided equivalence that preserves the twists, the two categories have
the same additive central charge. -/
theorem additiveCentralCharge_map (h : PreservesTwist F θ θ') :
    additiveCentralCharge θ' = additiveCentralCharge θ := by
  rw [additiveCentralCharge_eq, additiveCentralCharge_eq, centralCharge_map F h]

end Complex

section Relation

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- Ribbon equivalence in terms of `TensorCat.PreservesTwist`: both automorphisms are
ribbon structures, and some braided tensor functor that is an equivalence preserves them. -/
theorem isRibbonEquivalent_iff :
    IsRibbonEquivalent k θ θ' ↔
      IsRibbon θ ∧ IsRibbon θ' ∧
        ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor k F ∧ F.IsEquivalence ∧
          PreservesTwist F θ θ' :=
  Iff.rfl

/-- A braided tensor functor that is an equivalence and carries a ribbon
structure `θ` to an automorphism `θ'` of the identity functor gives a ribbon equivalence: `θ'` is
then a ribbon structure as well. -/
theorem IsRibbonEquivalent.of_preservesTwist (F : C ⥤ D) [F.Braided] (hF : IsTensorFunctor k F)
    [hE : F.IsEquivalence] (hθ : IsRibbon θ) (h : PreservesTwist F θ θ') :
    IsRibbonEquivalent k θ θ' :=
  ⟨hθ, (isRibbon_iff_of_preservesTwist F h).1 hθ, F, inferInstance, hF, hE, h⟩

/-- Ribbon equivalence in terms of equivalences of categories: both automorphisms are ribbon
structures, and some equivalence has a braided monoidal, additive and linear functor that preserves
them. -/
theorem isRibbonEquivalent_iff_exists_equivalence :
    IsRibbonEquivalent k θ θ' ↔
      IsRibbon θ ∧ IsRibbon θ' ∧
        ∃ (e : C ≌ D) (_ : e.functor.Braided), e.functor.Additive ∧ e.functor.Linear k ∧
          PreservesTwist e.functor θ θ' := by
  constructor
  · rintro ⟨h, h', F, hB, hF, hE, hθ⟩
    exact ⟨h, h', F.asEquivalence, hB, hF.additive, hF.linear, hθ⟩
  · rintro ⟨h, h', e, hB, hA, hL, hθ⟩
    exact ⟨h, h', e.functor, hB, IsTensorFunctor.of_isEquivalence e.functor, inferInstance, hθ⟩

namespace IsRibbonEquivalent

variable (k) in
/-- Every linear ribbon category is ribbon equivalent to itself. -/
theorem refl {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) : IsRibbonEquivalent k θ θ :=
  ⟨hθ, hθ, 𝟭 C, inferInstance, IsTensorFunctor.id k C, inferInstance, PreservesTwist.id θ⟩

/-- Ribbon equivalence is symmetric. -/
theorem symm (h : IsRibbonEquivalent k θ θ') : IsRibbonEquivalent k θ' θ := by
  obtain ⟨ht, ht', e, hB, hA, hL, hθ⟩ := isRibbonEquivalent_iff_exists_equivalence.1 h
  let _ := inverseBraided e
  exact ⟨ht', ht, e.inverse, inferInstance, IsTensorFunctor.of_isEquivalence e.inverse,
    inferInstance, PreservesTwist.inverse e hθ⟩

/-- Ribbon equivalent categories are braided equivalent. -/
theorem isBraidedEquivalent (h : IsRibbonEquivalent k θ θ') : IsBraidedEquivalent k C D := by
  obtain ⟨-, -, F, hB, hF, hE, -⟩ := h
  exact ⟨F, hB, hF, hE⟩

/-- Ribbon equivalent categories are tensor equivalent. -/
theorem isTensorEquivalent (h : IsRibbonEquivalent k θ θ') : IsTensorEquivalent k C D :=
  h.isBraidedEquivalent.isTensorEquivalent

/-- Ribbon equivalent categories have the same rank. -/
theorem rank_eq (h : IsRibbonEquivalent k θ θ') : rank C = rank D :=
  h.isTensorEquivalent.rank_eq

/-- The first of two ribbon equivalent automorphisms is a ribbon structure. -/
theorem isRibbon_left (h : IsRibbonEquivalent k θ θ') : IsRibbon θ :=
  h.1

/-- The second of two ribbon equivalent automorphisms is a ribbon structure. -/
theorem isRibbon_right (h : IsRibbonEquivalent k θ θ') : IsRibbon θ' :=
  h.2.1

/-- For ribbon equivalent categories, `θ` is a pre-modular structure if and only if `θ'`
is. -/
theorem isPremodular_iff (h : IsRibbonEquivalent k θ θ') :
    IsPremodular k θ ↔ IsPremodular k θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact isPremodular_iff_of_preservesTwist k F hθ

/-- For ribbon equivalent categories, `θ` is a modular structure if and only if `θ'` is. -/
theorem isModular_iff (h : IsRibbonEquivalent k θ θ') : IsModular k θ ↔ IsModular k θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact isModular_iff_of_preservesTwist k F hθ

/-- Ribbon equivalent categories have the same dimension `∑ dim(X)^2`. -/
theorem premodularDim_eq (h : IsRibbonEquivalent k θ θ') :
    premodularDim k θ = premodularDim k θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact (premodularDim_map k F hθ).symm

/-- Ribbon equivalent categories have the same Gauss sums. -/
theorem gaussSum_eq (h : IsRibbonEquivalent k θ θ') (ε : ℤˣ) :
    gaussSum k θ ε = gaussSum k θ' ε := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact (gaussSum_map k F hθ ε).symm

/-- Ribbon equivalent categories have the same modular data: some bijection between their
simple classes preserves the entries of the S-matrix, the twists and dimensions of the
chosen representatives, and the fusion multiplicities. -/
theorem exists_simpleClass_equiv (h : IsRibbonEquivalent k θ θ') :
    ∃ φ : SimpleClass C ≃ SimpleClass D,
      (∀ a b : SimpleClass C, sMatrix k θ' (φ a) (φ b) = sMatrix k θ a b) ∧
      (∀ a : SimpleClass C, twistScalar k θ' (φ a).out = twistScalar k θ a.out) ∧
      (∀ a : SimpleClass C, ribbonScalarDim k θ' (φ a).out = ribbonScalarDim k θ a.out) ∧
      ∀ a b c : SimpleClass C,
        fusionCoeff k (φ a).out (φ b).out (φ c).out = fusionCoeff k a.out b.out c.out := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact ⟨SimpleClass.equivOfEquivalence F.asEquivalence, sMatrix_map k F hθ,
    twistScalar_out_map k F hθ, ribbonScalarDim_out_map k F hθ,
    SimpleClass.fusionCoeff_out_map k F⟩

/-- Ribbon equivalent categories have the same T-matrix, up to the bijection of simple
classes of `TensorCat.IsRibbonEquivalent.exists_simpleClass_equiv`: some bijection
preserves the entries of the S-matrix and of the T-matrix. -/
theorem exists_simpleClass_equiv_matrices [DecidableEq (SimpleClass C)]
    [DecidableEq (SimpleClass D)] (h : IsRibbonEquivalent k θ θ') :
    ∃ φ : SimpleClass C ≃ SimpleClass D,
      (∀ a b : SimpleClass C, sMatrix k θ' (φ a) (φ b) = sMatrix k θ a b) ∧
      ∀ a b : SimpleClass C, tMatrix k θ' (φ a) (φ b) = tMatrix k θ a b := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact ⟨SimpleClass.equivOfEquivalence F.asEquivalence, sMatrix_map k F hθ,
    tMatrix_map k F hθ⟩

end IsRibbonEquivalent

end Relation

section RelationComplex

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- For ribbon equivalent categories over `ℂ`, `θ` is positive if and only if `θ'` is. -/
theorem IsRibbonEquivalent.isPositiveTwist_iff (h : IsRibbonEquivalent ℂ θ θ') :
    IsPositiveTwist (RingHom.id ℂ) θ ↔ IsPositiveTwist (RingHom.id ℂ) θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact isPositiveTwist_map_iff F hθ

/-- Ribbon equivalent categories over `ℂ` have the same multiplicative central charge. -/
theorem IsRibbonEquivalent.centralCharge_eq (h : IsRibbonEquivalent ℂ θ θ') :
    centralCharge (RingHom.id ℂ) θ = centralCharge (RingHom.id ℂ) θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact (centralCharge_map F hθ).symm

/-- Ribbon equivalent categories over `ℂ` have the same additive central charge. -/
theorem IsRibbonEquivalent.additiveCentralCharge_eq (h : IsRibbonEquivalent ℂ θ θ') :
    additiveCentralCharge θ = additiveCentralCharge θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact (additiveCentralCharge_map F hθ).symm

end RelationComplex

section Trans

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θ'' : 𝟭 E ≅ 𝟭 E}

/-- Ribbon equivalence is transitive. -/
theorem IsRibbonEquivalent.trans (h₁ : IsRibbonEquivalent k θ θ')
    (h₂ : IsRibbonEquivalent k θ' θ'') : IsRibbonEquivalent k θ θ'' := by
  obtain ⟨ht, -, F, hB, hF, hE, hθ⟩ := h₁
  obtain ⟨-, ht'', G, hB', hG, hE', hθ'⟩ := h₂
  exact ⟨ht, ht'', F ⋙ G, inferInstance, hF.comp hG, inferInstance,
    PreservesTwist.comp hθ hθ'⟩

end Trans

end TensorCat
