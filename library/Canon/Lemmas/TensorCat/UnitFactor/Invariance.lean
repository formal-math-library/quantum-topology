/-
Modularity factor by factor and freedom from anomaly under braided equivalences that preserve
the twists.
-/
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.UnitFactor.Equivalence

/-!
# Modular categories with non-simple unit under equivalences that preserve the twists

Let `F : C ⥤ D` be a braided monoidal linear functor that is an equivalence of categories, and
let `θ`, `θ'` be automorphisms of the identity functors with `F (θ_X) = θ'_{F X}`.

* `TensorCat.UnitFactor.map_surjective`: every factor of `D` is the image of a factor of `C`,
  when the unit object of `D` is a direct sum of finitely many simple objects.
* `TensorCat.UnitFactor.exists_finite_nondegenerate_sMatrix_map`: the S-matrix of the image of
  a factor is the S-matrix of the factor, reindexed along the bijection of the classes of
  simple objects; the one is non-degenerate when the other is.
* `TensorCat.isMultimodular_iff_of_preservesTwist`, `TensorCat.isAnomalyFree_iff_of_preservesTwist`:
  `C` with `θ` is a modular category whose unit object need not be simple, respectively an
  anomaly-free one, exactly when `D` with `θ'` is; `TensorCat.IsRibbonEquivalent.isMultimodular_iff`
  and `TensorCat.IsRibbonEquivalent.isAnomalyFree_iff` say so for ribbon equivalent categories.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section FullyFaithful

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- A fully faithful linear functor maps an object whose endomorphisms are the scalars to an
object whose endomorphisms are the scalars. -/
theorem bijective_algebraMap_end_obj {X : C} (h : Function.Bijective (algebraMap k (End X))) :
    Function.Bijective (algebraMap k (End (F.obj X))) := by
  refine bijective_algebraMap_end_of_forall_exists_smul
    (fun h0 => id_ne_zero_of_bijective_algebraMap h (F.map_injective ?_)) fun f => ?_
  · rw [F.map_id, h0, F.map_zero]
  · obtain ⟨a, ha⟩ := exists_smul_id_eq h (F.preimage f)
    exact ⟨a, by rw [← F.map_id, ← F.map_smul, ha, F.map_preimage]⟩

end FullyFaithful

namespace UnitFactor

section Surjective

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasKernels D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]

/-- When the unit object of the target of a monoidal equivalence is a direct sum of finitely
many simple objects, every factor of the target is the image of a factor of the source. -/
theorem map_surjective
    (h : ∃ (n : ℕ) (T : Fin n → D) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ D ≅ b.pt)) :
    Function.Surjective (map F) := by
  intro s'
  let e := F.asEquivalence
  let _ : e.functor.Monoidal := ‹F.Monoidal›
  let _ : e.inverse.Monoidal := e.inverseMonoidal
  exact ⟨map e.inverse s',
    (eq_map_of_iso F h _ (F.mapIso (mapIso e.inverse s') ≪≫ e.counitIso.app _)).symm⟩

end Surjective

section SMatrix

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

omit [F.Additive] in
/-- Under a linear braided equivalence `F` that preserves the twists, the image of a factor
with finitely many classes of simple objects and a non-degenerate S-matrix has finitely many
classes of simple objects and a non-degenerate S-matrix: its S-matrix is that of the factor,
reindexed along the bijection `[X] ↦ [F X]`. -/
theorem exists_finite_nondegenerate_sMatrix_map (h : PreservesTwist F θ θ') (s : UnitFactor C)
    [Finite s.simples] (hnd : (s.sMatrix k θ).Nondegenerate) :
    ∃ _ : Finite (map F s).simples, ((map F s).sMatrix k θ').Nondegenerate := by
  classical
  let e : s.simples ≃ (map F s).simples := (bijOn_map_simples F s).equiv _
  have hfin : Finite (map F s).simples := Finite.of_equiv _ e
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite s.simples
  have := Fintype.ofFinite (map F s).simples
  have hS : (map F s).sMatrix k θ' = Matrix.reindex e e (s.sMatrix k θ) := by
    ext a' b'
    obtain ⟨a, rfl⟩ := e.surjective a'
    obtain ⟨b, rfl⟩ := e.surjective b'
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact scalar_sPairing_out_map k F h s a b
  rw [Matrix.nondegenerate_iff_det_ne_zero] at hnd ⊢
  rw [hS, Matrix.det_reindex_self]
  exact hnd

end SMatrix

end UnitFactor

section Multimodular

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- A linear braided equivalence that preserves the twists carries a modular category whose
unit object need not be simple to such a category. -/
theorem IsMultimodular.of_preservesTwist (h : PreservesTwist F θ θ') (hm : IsMultimodular k θ) :
    IsMultimodular k θ' := by
  obtain ⟨hmf, hrib, hfac⟩ := hm
  have hT : IsTensorEquivalent k C D :=
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  have hmf' : IsMultifusion k D := hT.isMultifusion
  refine ⟨hmf', (isRibbon_iff_of_preservesTwist F h).1 hrib, fun s' => ?_⟩
  have := IsLocallyFinite.hasKernels k D
  obtain ⟨s, rfl⟩ := UnitFactor.map_surjective F (exists_bicone_simple k (𝟙_ D)) s'
  obtain ⟨hend, hfin, hnd⟩ := hfac s
  exact ⟨bijective_algebraMap_end_of_iso (bijective_algebraMap_end_obj k F hend)
    (UnitFactor.mapIso F s).symm, UnitFactor.exists_finite_nondegenerate_sMatrix_map k F h s hnd⟩

/-- A linear braided equivalence that preserves the twists carries an anomaly-free modular
category to an anomaly-free modular category. -/
theorem IsAnomalyFree.of_preservesTwist (h : PreservesTwist F θ θ') (ha : IsAnomalyFree k θ) :
    IsAnomalyFree k θ' := by
  obtain ⟨hm, hg⟩ := ha
  have hm' := hm.of_preservesTwist k F h
  refine ⟨hm', fun s' => ?_⟩
  have := hm'.1
  have := IsLocallyFinite.hasKernels k D
  obtain ⟨s, rfl⟩ := UnitFactor.map_surjective F (exists_bicone_simple k (𝟙_ D)) s'
  rw [UnitFactor.gaussSum_map k F h, UnitFactor.gaussSum_map k F h, hg s]

/-- Under a linear braided equivalence that preserves the twists, `C` with `θ` is a modular
category whose unit object need not be simple exactly when `D` with `θ'` is. -/
theorem isMultimodular_iff_of_preservesTwist (h : PreservesTwist F θ θ') :
    IsMultimodular k θ ↔ IsMultimodular k θ' := by
  refine ⟨IsMultimodular.of_preservesTwist k F h, fun hm' => ?_⟩
  let e := F.asEquivalence
  have : e.functor.Additive := ‹F.Additive›
  have : e.functor.Linear k := ‹F.Linear k›
  let _ : e.functor.Braided := ‹F.Braided›
  let _ := inverseBraided e
  exact hm'.of_preservesTwist k e.inverse (PreservesTwist.inverse e h)

/-- Under a linear braided equivalence that preserves the twists, `C` with `θ` is an
anomaly-free modular category exactly when `D` with `θ'` is. -/
theorem isAnomalyFree_iff_of_preservesTwist (h : PreservesTwist F θ θ') :
    IsAnomalyFree k θ ↔ IsAnomalyFree k θ' := by
  refine ⟨IsAnomalyFree.of_preservesTwist k F h, fun ha' => ?_⟩
  let e := F.asEquivalence
  have : e.functor.Additive := ‹F.Additive›
  have : e.functor.Linear k := ‹F.Linear k›
  let _ : e.functor.Braided := ‹F.Braided›
  let _ := inverseBraided e
  exact ha'.of_preservesTwist k e.inverse (PreservesTwist.inverse e h)

variable {k}

/-- Ribbon equivalent categories are modular, their unit objects not necessarily simple,
together. -/
theorem IsRibbonEquivalent.isMultimodular_iff (h : IsRibbonEquivalent k θ θ') :
    IsMultimodular k θ ↔ IsMultimodular k θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact isMultimodular_iff_of_preservesTwist k F hθ

/-- Ribbon equivalent categories are anomaly-free modular categories together. -/
theorem IsRibbonEquivalent.isAnomalyFree_iff (h : IsRibbonEquivalent k θ θ') :
    IsAnomalyFree k θ ↔ IsAnomalyFree k θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact isAnomalyFree_iff_of_preservesTwist k F hθ

end Multimodular

end TensorCat
