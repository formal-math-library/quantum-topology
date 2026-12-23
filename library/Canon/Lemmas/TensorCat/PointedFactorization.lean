/-
The factorisation of a modular category over a complement of its pointed part.
-/
import Canon.Lemmas.DeligneProduct.ProductFunctor
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.MugerFactorization
import Canon.Lemmas.TensorCat.NormalisedModularRelation
import Canon.Lemmas.TensorCat.Subcategory
import Canon.TensorCat.MaximalPointed
import Canon.TensorCat.ModularDeligneProduct

/-!
# Factorisation over a complement of the pointed part

* `TensorCat.isModularSubcategory_of_centralizer_simple_iso_unit`: in a modular category over
  `ℂ` a fusion subcategory without non-trivial transparent simple objects is modular.
* `TensorCat.centralizer_eq_maximalPointedSubcategory_of_forall_simple`: a centralizer whose
  simple objects are the invertible ones is the maximal pointed subcategory.
* `TensorCat.exists_isModularDeligneProduct_of_isModularSubcategory`: Müger's factorisation, as
  a Deligne product of modular categories.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
/-- In a modular category over `ℂ` a fusion subcategory closed under duals, in which only the
unit object is a transparent simple object, is modular. -/
theorem isModularSubcategory_of_centralizer_simple_iso_unit {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsModular ℂ θ) (D : ObjectProperty C) [IsThickMonoidal D]
    (hD : ∀ X : C, D X → D Xᘁ)
    (h : ∀ X : C, Simple X → D X → centralizer D X → Nonempty (X ≅ 𝟙_ C)) :
    IsModularSubcategory ℂ θ D := by
  have hF : IsFusion ℂ C := hθ.1.1
  refine (isModularSubcategory_iff_isThickMonoidal ℂ θ D).2 ⟨inferInstance, hD, ?_⟩
  let _ := D.rightRigidFullSubcategory hD
  have hpre := isPremodular_restrictTwist ℂ θ D hD hθ.1
  have hF' : IsFusion ℂ D.FullSubcategory := hpre.1
  have : Simple (𝟙_ D.FullSubcategory) := simple_unit_of_isSemisimple ℂ
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ _ hpre
    fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).2
    ⟨fun h0 => ?_, (hasTrivialMugerCenter_iff_forall_simple ℂ).2 fun X hX hmu => ?_⟩
  · obtain ⟨h1, -⟩ := hpre.exists_pos_sqrt_premodularDim
    simp [h0] at h1
  obtain ⟨e⟩ := h X.obj ((SemisimpleAbelian.simple_fullSubcategory_iff ℂ _ X).1 hX) X.property
    fun Y hY => by
      have h' := centralize_iff.1 (hmu ⟨Y, hY⟩ trivial)
      exact congrArg (fun f => f.hom) h' 
  exact ⟨D.isoMk e⟩

end Complex

section Field

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [IsFusion k C]

/-- A centralizer whose simple objects are the invertible ones is the maximal pointed
subcategory. -/
theorem centralizer_eq_maximalPointedSubcategory_of_forall_simple (D : ObjectProperty C)
    (h : ∀ X : C, Simple X → (centralizer D X ↔ IsInvertible X)) :
    maximalPointedSubcategory k C = centralizer D := by
  funext X
  refine propext ⟨fun hX => hX _ (IsThickMonoidal.isFusionSubcategory k _) fun Y hY => ?_,
    fun hX P hP hinv => ?_⟩
  · have : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
    have := hY.simple_tensor_left k (𝟙_ C)
    exact (h Y (Simple.of_iso (ρ_ Y).symm)).2 hY
  · have : IsThickMonoidal P := IsFusionSubcategory.isThickMonoidal k P
    have := IsLocallyFinite.hasFiniteBiproducts k C
    obtain ⟨Dec⟩ := nonempty_decomposition_out k X
    exact IsThickMonoidal.prop_of_decomposition P Dec fun j =>
      hinv _ ((h _ inferInstance).1 (centralizer_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩ hX))

omit [IsFusion k C] [MonoidalPreadditive C] in
/-- **Müger's factorisation**: a modular category is the Deligne product of a modular
subcategory and its centralizer, with their twists. -/
theorem exists_isModularDeligneProduct_of_isModularSubcategory [RightRigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ)
    {D Q : ObjectProperty C} (hQ : Q = centralizer D) (hD : IsModularSubcategory k θ D) :
    ∃ (_ : D.IsMonoidal) (_ : RightRigidCategory D.FullSubcategory)
      (_ : Q.IsMonoidal) (_ : RightRigidCategory Q.FullSubcategory)
      (_ : HasFiniteBiproducts D.FullSubcategory) (_ : Finite (SimpleClass D.FullSubcategory))
      (T : D.FullSubcategory × Q.FullSubcategory ⥤ C) (_ : T.Monoidal),
      IsModularDeligneProduct k T (restrictTwist D θ) (restrictTwist Q θ) θ := by
  subst hQ
  have hF : IsFusion k C := hθ.1.1
  have hQ := hD.centralizer k θ hθ
    (fun X _ => IsLocallyFinite.bijective_algebraMap_end k X) D
  obtain ⟨hDt, hDd, hDm⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hD
  obtain ⟨hQt, hQd, hQm⟩ := (isModularSubcategory_iff_isThickMonoidal k θ (centralizer D)).1 hQ
  let _ := D.rightRigidFullSubcategory hDd
  let _ := (centralizer D).rightRigidFullSubcategory hQd
  have hFD : IsFusion k D.FullSubcategory := hDm.1.1
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    IsLocallyFinite.hasFiniteBiproducts k D.FullSubcategory, hDm.2.1,
    (D.ι.prod (centralizer D).ι) ⋙ tensor C, inferInstance, hDm, hQm,
    hD.isDeligneProduct_tensor_centralizer hθ, isProdBraided_tensor_centralizer D,
    fun X Y => ?_⟩
  change θ.hom.app (X.obj ⊗ Y.obj) = (θ.hom.app X.obj ⊗ₘ θ.hom.app Y.obj)
  rw [hθ.1.2.1 X.obj Y.obj, ← Category.assoc, show (β_ X.obj Y.obj).hom ≫ (β_ Y.obj X.obj).hom =
    𝟙 _ from (Y.property X.obj X.property).symm, Category.id_comp]

end Field

end TensorCat
