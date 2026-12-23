/-
The functor on the Deligne square into the centre exists, and transparent objects are unit sums
when it is full.
-/
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.Shimizu.CentralLifts
import Canon.Lemmas.TensorCat.Shimizu.TransparentPairing
import Canon.TensorCat.Factorizable

/-!
# The functor from the Deligne square to the Drinfeld centre

Let `C` be a braided finite linear rigid category.

* `TensorCat.isRightExactBilinear_factorizationBifunctor`: `(X, Y) ↦ (X ⊗ Y, σ)` is right exact
  linear in each variable, as the forgetful functor of the centre creates finite colimits.
* `TensorCat.exists_isFactorizationFunctor`: hence the functor `G : C ⊠ C^rev ⥤ Z(C)` exists.
* `TensorCat.IsFactorizationFunctor.isFactorizable_iff`: `C` is factorizable exactly when `G`
  is an equivalence, for any presentation of `G`.
* `TensorCat.IsFactorizationFunctor.hasTrivialMugerCenter_of_full`: if `G` is full, the Müger
  centre is trivial.  The identity of a transparent object `X` is a morphism
  `(X ⊗ 𝟙, σ) ⟶ (𝟙 ⊗ X, σ)` of the centre, so the image of a sum of pure tensors `f ⊠ g`
  with `f : X ⟶ 𝟙` and `g : 𝟙 ⟶ X`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

/-- The functor of two variables `(X, Y) ↦ (X ⊗ Y, σ)` is right exact linear in each variable. -/
theorem isRightExactBilinear_factorizationBifunctor {k : Type w} [Field k] {C : Type (v + 1)}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] :
    IsRightExactBilinear k (factorizationBifunctor C) :=
  isRightExactBilinear_centralLifts

variable {k : Type w} [Field k]

section Finite

variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- For a braided finite linear rigid category the functor `G : C ⊠ C^rev ⥤ Z(C)` exists. -/
theorem exists_isFactorizationFunctor (hrig : Nonempty (RigidCategory C)) :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G := by
  obtain ⟨_⟩ := hrig
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨P, _, _, _, T, -, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨G, ⟨h₁, h₂, h₃⟩, hiso⟩ := hT.exists_postcomp_iso
    (DrinfeldCenter.exists_abelian_and_exact_forget C).1
    (isRightExactBilinear_factorizationBifunctor (k := k) (C := C))
  exact ⟨P, inferInstance, inferInstance, inferInstance, T, G, ⟨hT, h₁, h₂, h₃, hiso⟩⟩

variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {T : C ⥤ C ⥤ P} {G : P ⥤ DrinfeldCenter C}

namespace IsFactorizationFunctor

/-- Any two presentations of the functor `C ⊠ C^rev ⥤ Z(C)` are equivalences together. -/
theorem isEquivalence_iff (h : IsFactorizationFunctor k T G)
    (hrig : Nonempty (RigidCategory C)) {P' : Type (v + 1)} [Category.{v} P'] [Preadditive P']
    [Linear k P'] {T' : C ⥤ C ⥤ P'} {G' : P' ⥤ DrinfeldCenter C}
    (h' : IsFactorizationFunctor k T' G') : G.IsEquivalence ↔ G'.IsEquivalence := by
  obtain ⟨_⟩ := hrig
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨e, he, ⟨φ⟩⟩ := h.isDeligneTensorProduct.exists_equivalence h'.isDeligneTensorProduct
  obtain ⟨ν⟩ := h.nonempty_iso
  obtain ⟨ν'⟩ := h'.nonempty_iso
  obtain ⟨i⟩ := h.isDeligneTensorProduct.nonempty_iso_of_postcomp_iso
    (DrinfeldCenter.exists_abelian_and_exact_forget C).1
    ⟨h.additive, h.linear, h.preservesFiniteColimits⟩
    (he.comp ⟨h'.additive, h'.linear, h'.preservesFiniteColimits⟩)
    (ν ≪≫ ν'.symm ≪≫
      (Functor.isoWhiskerRight φ ((Functor.whiskeringRight C P' _).obj G')).symm)
  refine ⟨fun hG => ?_, fun hG' => Functor.isEquivalence_of_iso i.symm⟩
  have : (e.functor ⋙ G').IsEquivalence := Functor.isEquivalence_of_iso i
  exact Functor.isEquivalence_of_comp_left e.functor G'

/-- `C` is factorizable exactly when the functor `C ⊠ C^rev ⥤ Z(C)` of any given presentation
is an equivalence. -/
theorem isFactorizable_iff (h : IsFactorizationFunctor k T G)
    (hrig : Nonempty (RigidCategory C)) : IsFactorizable k C ↔ G.IsEquivalence :=
  ⟨fun ⟨_, _, _, _, _, _, h', hG'⟩ => (h.isEquivalence_iff hrig h').2 hG',
    fun hG => ⟨P, inferInstance, inferInstance, inferInstance, T, G, h, hG⟩⟩

/-- If the functor `C ⊠ C^rev ⥤ Z(C)` is full, every transparent object is a finite direct sum
of copies of the unit object. -/
theorem hasTrivialMugerCenter_of_full (h : IsFactorizationFunctor k T G) [G.Full]
    (hend : ∀ e : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, e = c • 𝟙 _) : HasTrivialMugerCenter C := by
  intro X hX
  have : Module.Finite k (𝟙_ C ⟶ X) := IsLocallyFinite.finite_hom _ _
  have hadd := h.additive
  obtain ⟨ν⟩ := h.nonempty_iso
  suffices hsum : ∃ (r : ℕ) (b : Fin r → (X ⟶ 𝟙_ C)) (a : Fin r → (𝟙_ C ⟶ X)),
      ∑ t, b t ≫ a t = 𝟙 X by
    obtain ⟨r, b, a, hba⟩ := hsum
    exact exists_bicone_unit_of_sum_comp_eq_id k hend b a hba
  -- the identity of `X` as a morphism of the centre from `X ⊗ 𝟙` to `𝟙 ⊗ X`
  let φ : (DrinfeldCenter.ofBraided C).obj X ⟶ (DrinfeldCenter.ofReverseBraided C).obj X :=
    DrinfeldCenter.homMk (𝟙 X) fun U => by
      change 𝟙 X ▷ U ≫ (β_ U X).inv = (β_ X U).hom ≫ U ◁ 𝟙 X
      rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id, ← Category.id_comp (β_ U X).inv, Iso.comp_inv_eq]
      exact Eq.symm (hX U trivial)
  let ψ : ((factorizationBifunctor C).obj X).obj (𝟙_ C) ⟶
      ((factorizationBifunctor C).obj (𝟙_ C)).obj X :=
    (DrinfeldCenter.ofBraided C).obj X ◁
        (Functor.Monoidal.εIso (DrinfeldCenter.ofReverseBraided C)).inv ≫
      (ρ_ _).hom ≫ φ ≫ (λ_ _).inv ≫
        (Functor.Monoidal.εIso (DrinfeldCenter.ofBraided C)).hom ▷ _
  let Φ : ((T.obj X).obj (𝟙_ C) ⟶ (T.obj (𝟙_ C)).obj X) → (X ⟶ X) := fun u =>
    (ρ_ X).inv ≫ (DrinfeldCenter.forget C).map
      ((ν.app X).inv.app (𝟙_ C) ≫ G.map u ≫ (ν.app (𝟙_ C)).hom.app X) ≫ (λ_ X).hom
  have hplus : ∀ u u', Φ (u + u') = Φ u + Φ u' := fun u u' => by
    simp only [Φ, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact (congrArg (fun t => (ρ_ X).inv ≫ t) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  have hzero : Φ 0 = 0 := by simpa using hplus 0 0
  have hpure : ∀ (f : X ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ X),
      Φ ((T.map f).app (𝟙_ C) ≫ (T.obj (𝟙_ C)).map g) = f ≫ g := fun f g => by
    have h₁ : G.map ((T.map f).app (𝟙_ C)) ≫ (ν.app (𝟙_ C)).hom.app (𝟙_ C) =
        (ν.app X).hom.app (𝟙_ C) ≫ ((factorizationBifunctor C).map f).app (𝟙_ C) :=
      congrArg (fun t => t.app (𝟙_ C)) (ν.hom.naturality f)
    have h₂ : G.map ((T.obj (𝟙_ C)).map g) ≫ (ν.app (𝟙_ C)).hom.app X =
        (ν.app (𝟙_ C)).hom.app (𝟙_ C) ≫ ((factorizationBifunctor C).obj (𝟙_ C)).map g :=
      (ν.app (𝟙_ C)).hom.naturality g
    have h₃ : (ν.app X).inv.app (𝟙_ C) ≫
        G.map ((T.map f).app (𝟙_ C) ≫ (T.obj (𝟙_ C)).map g) ≫ (ν.app (𝟙_ C)).hom.app X =
          ((factorizationBifunctor C).map f).app (𝟙_ C) ≫
            ((factorizationBifunctor C).obj (𝟙_ C)).map g := by
      rw [G.map_comp, Category.assoc, h₂, ← Category.assoc (G.map _), h₁, Category.assoc,
        Iso.inv_hom_id_app_assoc]
    dsimp only [Φ]
    rw [h₃]
    change (ρ_ X).inv ≫ (f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g) ≫ (λ_ X).hom = f ≫ g
    rw [Category.assoc, ← rightUnitor_inv_naturality_assoc, leftUnitor_naturality,
      unitors_equal, Iso.inv_hom_id_assoc]
  have hid : Φ (G.preimage ((ν.app X).hom.app (𝟙_ C) ≫ ψ ≫ (ν.app (𝟙_ C)).inv.app X)) = 𝟙 X := by
    have h₁ : (ν.app X).inv.app (𝟙_ C) ≫ ((ν.app X).hom.app (𝟙_ C) ≫ ψ ≫
        (ν.app (𝟙_ C)).inv.app X) ≫ (ν.app (𝟙_ C)).hom.app X = ψ := by
      simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
        Iso.inv_hom_id_app_assoc]
    dsimp only [Φ]
    rw [G.map_preimage, h₁]
    have hl : (DrinfeldCenter.forget C).map
        (λ_ ((DrinfeldCenter.ofReverseBraided C).obj X)).inv = (λ_ X).inv :=
      congrArg Iso.inv (Iso.ext rfl : (DrinfeldCenter.forget C).mapIso
        (λ_ ((DrinfeldCenter.ofReverseBraided C).obj X)) = λ_ X)
    change (ρ_ X).inv ≫ (X ◁ 𝟙 (𝟙_ C) ≫ (ρ_ X).hom ≫ 𝟙 X ≫ (DrinfeldCenter.forget C).map
      (λ_ ((DrinfeldCenter.ofReverseBraided C).obj X)).inv ≫ 𝟙 (𝟙_ C) ▷ X) ≫ (λ_ X).hom = 𝟙 X
    erw [hl]
    simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg (fun t => t ≫ (λ_ X).hom) (Category.comp_id (λ_ X).inv)).trans (λ_ X).inv_hom_id
  rw [← hid]
  generalize G.preimage ((ν.app X).hom.app (𝟙_ C) ≫ ψ ≫ (ν.app (𝟙_ C)).inv.app X) = u
  induction u using h.isDeligneTensorProduct.hom_induction with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by rw [hzero]; simp⟩
  | pure f g => exact ⟨1, fun _ => f, fun _ => g, by rw [hpure]; simp⟩
  | add u u' hu hu' =>
    obtain ⟨r, b, a, hba⟩ := hu
    obtain ⟨r', b', a', hba'⟩ := hu'
    exact ⟨r + r', Fin.append b b', Fin.append a a', by
      rw [hplus, Fin.sum_univ_add, ← hba, ← hba']; simp⟩

end IsFactorizationFunctor

end Finite

end TensorCat
