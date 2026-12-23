import Canon.Lemmas.TensorCat.UniversalGrading.PointedSimple
import Canon.Lemmas.TensorCat.WittGroup.Superization
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.Subcategory

/-!
# Fusion subcategories of a product with a pointed category

Let `T : C × D ⥤ P` exhibit the fusion category `P` as the Deligne product of two fusion
categories over an algebraically closed field, let `D` be pointed and let `e : D ⥤ P` be
isomorphic to `Y ↦ T (𝟙, Y)`.

* `TensorCat.IsDeligneProduct.isInvertible_of_obj_unit`: `X` is invertible when `T (X, 𝟙)` is.
* `TensorCat.IsDeligneProduct.not_isPointed`: `P` is not pointed when `C` is not.
* `TensorCat.IsDeligneProduct.eq_essImage_or_eq_top`: when every simple object of `C` is `𝟙` or
  `τ`, a fusion subcategory containing the image of `e` is that image or the whole of `P`.
* `TensorCat.IsDeligneProduct.exists_isFusionSubcategory_between`: when `C` is not pointed and
  has an invertible simple object other than `𝟙`, there is a fusion subcategory strictly
  between the image of `e` and `P`.
-/

universe w v u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  {T : C × D ⥤ P} [T.Monoidal]

/-- An object `X` of the first factor of a Deligne product is invertible when `T (X, 𝟙)` is. -/
theorem IsDeligneProduct.isInvertible_of_obj_unit (hT : IsDeligneProduct k T) {X : C}
    (h : IsInvertible (T.obj (X, 𝟙_ D))) : IsInvertible X := by
  have : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have : (fstFunctor T).Full := hT.full_prod'_const_comp (𝟭 C) (𝟙_ D)
    fun f => IsLocallyFinite.exists_eq_smul_id_of_simple k (𝟙_ D) inferInstance f
  have : (fstFunctor T).Faithful :=
    hT.faithful_prod'_const_comp (𝟭 C) (𝟙_ D) (id_nonzero (𝟙_ D))
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  obtain ⟨Z, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff (T.obj (X, 𝟙_ D))).1 h
  exact ⟨Xᘁ, inferInstance, ExactPairing.isIso_of_map_tensorIso (fstFunctor T) e₁ e₂⟩

/-- A Deligne product with a non-pointed factor is not pointed. -/
theorem IsDeligneProduct.not_isPointed (hT : IsDeligneProduct k T) (hC : ¬ IsPointed C) :
    ¬ IsPointed P := fun h => hC fun _ hX =>
  hT.isInvertible_of_obj_unit (h _ (hT.simple_obj hX (IsFusion.simple_unit k D)))

omit [IsAlgClosed k] [IsFusion k D] [MonoidalCategory D] [MonoidalCategory P] [T.Monoidal] in
/-- For a simple object `X` of the first factor other than the unit, `T (X, Y)` is not
isomorphic to an object `T (𝟙, Y')` unless it is zero. -/
theorem IsDeligneProduct.isEmpty_obj_iso_obj_unit (hT : IsDeligneProduct k T) {X : C}
    [Simple X] (hX : IsEmpty (X ≅ 𝟙_ C)) {Y : D} (h0 : 𝟙 (T.obj (X, Y)) ≠ 0) (Y' : D) :
    IsEmpty (T.obj (X, Y) ≅ T.obj (𝟙_ C, Y')) := by
  refine ⟨fun i => h0 ?_⟩
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨l, hl⟩ := hT.exists_homEquiv X (𝟙_ C) Y Y'
  have hzero : ∀ t : (X ⟶ 𝟙_ C) ⊗[k] (Y ⟶ Y'), t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul f g =>
      by_cases hf : f = 0
      · rw [hf, TensorProduct.zero_tmul]
      · have := isIso_of_hom_simple hf
        exact hX.elim (asIso f)
    | add a b ha hb => rw [ha, hb, add_zero]
  have hi : i.hom = 0 := by
    rw [← l.apply_symm_apply i.hom, hzero (l.symm i.hom), map_zero]
  rw [← i.hom_inv_id, hi, zero_comp]

variable [IsFusion k P] {e : D ⥤ P}

omit [MonoidalCategory P] [T.Monoidal] [IsFusion k P] in
/-- Every simple object of a Deligne product is isomorphic to some `T (X, Y)` with `X` and `Y`
simple; no braiding is needed. -/
theorem IsDeligneProduct.exists_iso_obj_of_simple [HasKernels P] (hT : IsDeligneProduct k T)
    (Z : P) [Simple Z] :
    ∃ (X : C) (Y : D), Simple X ∧ Simple Y ∧ Nonempty (Z ≅ T.obj (X, Y)) := by
  obtain ⟨X, Y, g, p, hX, hY, hgp⟩ := hT.exists_simple_retract (id_nonzero Z)
  have hS : Simple (T.obj (X, Y)) := hT.simple_obj hX hY
  have hg : g ≠ 0 := fun h0 => id_nonzero (T.obj (X, Y)) (by rw [← hgp, h0, zero_comp])
  have := isIso_of_hom_simple hg
  exact ⟨X, Y, hX, hY, ⟨(asIso g).symm⟩⟩

/-- **Two simple objects.** Suppose that every simple object of `C` is `𝟙` or `τ` and that `D`
is pointed. A fusion subcategory of `P` containing the image of `D` is this image or all of
`P`. -/
theorem IsDeligneProduct.eq_essImage_or_eq_top [e.Additive] [HasFiniteBiproducts D]
    (hT : IsDeligneProduct k T) (he : e ≅ Prod.sectR (𝟙_ C) D ⋙ T) (hD : IsPointed D) {τ : C}
    (hC : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ τ))
    (K : ObjectProperty P) [IsFusionSubcategory k K] (hK : e.essImage ≤ K) :
    K = e.essImage ∨ K = ⊤ := by
  have := IsFusionSubcategory.isThickMonoidal k K
  have := IsLocallyFinite.hasKernels k P
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have hmem : ∀ {X : C} (_ : Nonempty (X ≅ 𝟙_ C)) (Y : D), e.essImage (T.obj (X, Y)) :=
    fun ⟨i⟩ Y => ⟨Y, ⟨he.app Y ≪≫ (T.mapIso (i.prod (Iso.refl Y))).symm⟩⟩
  by_cases hτ : K (T.obj (τ, 𝟙_ D))
  · right
    refine top_le_iff.1 fun Z _ => IsThickMonoidal.prop_of_forall_out k K fun a _ => ?_
    obtain ⟨X, Y, hX, -, ⟨l⟩⟩ := hT.exists_iso_obj_of_simple a.out
    refine K.prop_of_iso l.symm ?_
    rcases hC X hX with h1 | ⟨⟨i⟩⟩
    · exact hK _ (hmem h1 Y)
    · exact K.prop_of_iso (Functor.Monoidal.μIso T (τ, 𝟙_ D) (𝟙_ C, Y) ≪≫
          T.mapIso ((ρ_ τ ≪≫ i.symm).prod (λ_ Y)))
        (K.prop_tensor hτ (hK _ (hmem ⟨Iso.refl _⟩ Y)))
  · left
    refine le_antisymm (fun Z hZ => ?_) hK
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k Z
    suffices h : e.essImage b.pt from e.essImage.prop_of_iso i.symm h
    refine essImage_of_isBilimit e hb fun j => ?_
    have hSj : K (S j) := K.prop_of_retract ⟨b.ι j ≫ i.inv, i.hom ≫ b.π j, by simp⟩ hZ
    have := hS j
    obtain ⟨X, Y, hX, hY, ⟨l⟩⟩ := hT.exists_iso_obj_of_simple (S j)
    rcases hC X hX with h1 | ⟨⟨t⟩⟩
    · exact e.essImage.prop_of_iso l.symm (hmem h1 Y)
    · exfalso
      obtain ⟨Y', ⟨f⟩, -⟩ := (exists_exactPairing_isIso_iff Y).1 (hD Y hY)
      exact hτ (K.prop_of_iso (Functor.Monoidal.μIso T (X, Y) (𝟙_ C, Y') ≪≫
          T.mapIso ((ρ_ X ≪≫ t).prod f))
        (K.prop_tensor (K.prop_of_iso l hSj) (hK _ (hmem ⟨Iso.refl _⟩ Y'))))

/-- **An invertible simple object.** Suppose that `C` is not pointed and has an invertible
simple object other than `𝟙`, and that `D` is pointed. The maximal pointed subcategory of `P`
lies strictly between the image of `D` and `P`. -/
theorem IsDeligneProduct.exists_isFusionSubcategory_between [e.Additive]
    (hT : IsDeligneProduct k T) (he : e ≅ Prod.sectR (𝟙_ C) D ⋙ T) (hD : IsPointed D)
    (hC : ¬ IsPointed C) {ψ : C} [Simple ψ] (hψ : IsInvertible ψ)
    (hψ1 : IsEmpty (ψ ≅ 𝟙_ C)) :
    ∃ K : ObjectProperty P, IsFusionSubcategory k K ∧ e.essImage ≤ K ∧
      ¬ (K = e.essImage ∨ K = ⊤) := by
  let K := maximalPointedSubcategory k P
  have : IsThickMonoidal K := by
    show IsThickMonoidal (fusionClosure k _)
    rw [fusionClosure_eq_thickClosure]
    infer_instance
  have hle : ∀ {Z : P}, IsInvertible Z → K Z := fun h Q _ hQ => hQ _ h
  refine ⟨K, IsThickMonoidal.isFusionSubcategory k K, ?_, ?_⟩
  · have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
    have := IsLocallyFinite.hasFiniteBiproducts k P
    rintro Z ⟨Y, ⟨i⟩⟩
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨j⟩⟩ := exists_bicone_simple k Y
    refine K.prop_of_iso ((e.mapIso j).symm ≪≫ i) ?_
    refine IsThickMonoidal.prop_of_bicone K (e.mapBicone b) (isBilimitOfPreserves e hb) fun l => ?_
    refine hle ((IsInvertible.map (sndFunctor T) (hD (S l) (hS l))).of_iso ?_)
    exact (he.app (S l)).symm
  · have : Simple (𝟙_ D) := IsFusion.simple_unit k D
    have hs : Simple (T.obj (ψ, 𝟙_ D)) := hT.simple_obj inferInstance inferInstance
    rintro (h | h)
    · have hψK : K (T.obj (ψ, 𝟙_ D)) :=
        hle (IsInvertible.map (fstFunctor T) hψ)
      rw [h] at hψK
      obtain ⟨Y, ⟨i⟩⟩ := hψK
      exact (hT.isEmpty_obj_iso_obj_unit hψ1 (id_nonzero _) Y).false (i.symm ≪≫ he.app Y)
    · refine hT.not_isPointed hC fun Z hZ => ?_
      exact (maximalPointedSubcategory_iff_isInvertible k Z).1
        (show K Z by rw [h]; trivial)

end TensorCat
