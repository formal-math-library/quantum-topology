/-
Comparison isomorphisms for the functor between Drinfeld centres induced by a bimodule category.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.BrauerPicard
import Canon.Published5.CentreEquivalence

/-!
# The functor between Drinfeld centres that turns the left action into the right one

Let `M` be a bimodule category over `C` and `D`, and let `F` be a monoidal functor from the Drinfeld
centre of `C` to that of `D`. A comparison for `F` consists of isomorphisms `z ⊙ₗ m ≅ m ⊙ᵣ F z`
compatible with all the structure (`Published5.CentreComparison`).

If `C`, `D` and `M` are finite and `M` is invertible, then the functor that `M` induces has a
comparison, and every monoidal functor with a comparison is isomorphic to it.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open Functor.LaxMonoidal (ε μ)

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- An isomorphism of monoidal functors that respects the tensor products respects the units. -/
theorem isMonoidal_of_tensor {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ≅ G)
    (h : ∀ X Y, μ F X Y ≫ α.hom.app (X ⊗ Y) = (α.hom.app X ⊗ₘ α.hom.app Y) ≫ μ G X Y) :
    NatTrans.IsMonoidal α.hom where
  tensor := h
  unit := by
    have e : (ε F ≫ α.hom.app (𝟙_ C)) ▷ G.obj (𝟙_ C) = ε G ▷ G.obj (𝟙_ C) := by
      rw [← cancel_epi (𝟙_ D ◁ α.hom.app (𝟙_ C)),
        ← cancel_mono (μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom), Category.assoc, Category.assoc,
        ← Functor.LaxMonoidal.left_unitality G, leftUnitor_naturality,
        Functor.LaxMonoidal.left_unitality F, comp_whiskerRight,
        Category.assoc, whisker_exchange_assoc, ← tensorHom_def'_assoc, ← reassoc_of% h,
        Category.assoc, Category.assoc, α.hom.naturality]
    have e' := congrArg (𝟙_ D ◁ ε G ≫ ·) e
    simp only [whisker_exchange] at e'
    exact (whiskerRight_iff _ _).1 ((cancel_mono (G.obj (𝟙_ C) ◁ ε G)).1 e')

section Comparison

variable {C D : Type u} (M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- Isomorphisms `z ⊙ₗ m ≅ m ⊙ᵣ F z` that compare the two actions on `M` along a monoidal functor
`F` between the Drinfeld centres. -/
structure CentreComparison (F : Center C ⥤ Center D) [F.Monoidal] where
  /-- The isomorphisms `z ⊙ₗ m ≅ m ⊙ᵣ F z`. -/
  iso (z : Center C) (m : M) : z.1 ⊙ₗ m ≅ m ⊙ᵣ (F.obj z).1
  /-- The isomorphisms are natural in `z` and `m`. -/
  naturality {z z' : Center C} {m m' : M} (f : z ⟶ z') (g : m ⟶ m') :
    (f.f ⊙ₗₘ g) ≫ (iso z' m').hom = (iso z m).hom ≫ (g ⊙ᵣₘ (F.map f).f)
  /-- The isomorphisms are compatible with the left action, which `z` passes by its
  half-braiding. -/
  left (z : Center C) (c : C) (m : M) : (iso z (c ⊙ₗ m)).hom =
    (αₗ z.1 c m).inv ≫ ((z.2.β c).hom ⊵ₗ m) ≫ (αₗ c z.1 m).hom ≫ (c ⊴ₗ (iso z m).hom) ≫
      (BimoduleCategory.middleAssocIso c m (F.obj z).1).inv
  /-- The isomorphisms are compatible with the right action, which `F z` passes by its
  half-braiding. -/
  right (z : Center C) (m : M) (d : D) : (iso z (m ⊙ᵣ d)).hom =
    (BimoduleCategory.middleAssocIso z.1 m d).inv ≫ ((iso z m).hom ⊵ᵣ d) ≫
      (αᵣ m (F.obj z).1 d).inv ≫ (m ⊴ᵣ ((F.obj z).2.β d).hom) ≫ (αᵣ m d (F.obj z).1).hom
  /-- The isomorphisms are compatible with the monoidal structure of `F`. -/
  tensor (z z' : Center C) (m : M) : (iso (z ⊗ z') m).hom =
    (αₗ z.1 z'.1 m).hom ≫ (z.1 ⊴ₗ (iso z' m).hom) ≫
      (BimoduleCategory.middleAssocIso z.1 m (F.obj z').1).inv ≫
        ((iso z m).hom ⊵ᵣ (F.obj z').1) ≫
          (αᵣ m (F.obj z).1 (F.obj z').1).inv ≫ (m ⊴ᵣ (μ F z z').f)

variable {M}

/-- The isomorphisms are natural in the object of the centre. -/
theorem CentreComparison.naturality_left {F : Center C ⥤ Center D} [F.Monoidal]
    (T : CentreComparison M F) {z z' : Center C} (f : z ⟶ z') (m : M) :
    f.f ⊵ₗ m ≫ (T.iso z' m).hom = (T.iso z m).hom ≫ m ⊴ᵣ (F.map f).f := by
  have h := T.naturality f (𝟙 m)
  rwa [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h

/-- The isomorphisms are natural in the object of the bimodule category. -/
theorem CentreComparison.naturality_right {F : Center C ⥤ Center D} [F.Monoidal]
    (T : CentreComparison M F) (z : Center C) {m m' : M} (g : m ⟶ m') :
    z.1 ⊴ₗ g ≫ (T.iso z m').hom = (T.iso z m).hom ≫ g ⊵ᵣ (F.obj z).1 := by
  simpa using T.naturality (𝟙 z) g

/-- A transformation from `z ⊙ₗ -` to `- ⊙ᵣ w` commutes with the left lineators exactly when it is
compatible with the left action. -/
theorem comparison_left_iff {z : Center C} {w : Center D} (η : ∀ m : M, z.1 ⊙ₗ m ⟶ m ⊙ᵣ w.1) (c : C)
    (m : M) : ((αₗ z.1 c m).inv ≫ (z.2.β c).hom ⊵ₗ m ≫ (αₗ c z.1 m).hom) ≫ c ⊴ₗ η m =
      η (c ⊙ₗ m) ≫ (BimoduleCategory.middleAssocIso c m w.1).hom ↔
    η (c ⊙ₗ m) = (αₗ z.1 c m).inv ≫ (z.2.β c).hom ⊵ₗ m ≫ (αₗ c z.1 m).hom ≫ c ⊴ₗ η m ≫
      (BimoduleCategory.middleAssocIso c m w.1).inv := by
  rw [← Iso.comp_inv_eq, eq_comm]
  simp only [Category.assoc]

/-- A transformation from `z ⊙ₗ -` to `- ⊙ᵣ w` commutes with the right lineators exactly when it is
compatible with the right action. -/
theorem comparison_right_iff {z : Center C} {w : Center D} (η : ∀ m : M, z.1 ⊙ₗ m ⟶ m ⊙ᵣ w.1)
    (m : M) (d : D) : (BimoduleCategory.middleAssocIso z.1 m d).inv ≫ η m ⊵ᵣ d =
      η (m ⊙ᵣ d) ≫ (αᵣ m d w.1).inv ≫ m ⊴ᵣ (w.2.β d).inv ≫ (αᵣ m w.1 d).hom ↔
    η (m ⊙ᵣ d) = (BimoduleCategory.middleAssocIso z.1 m d).inv ≫ η m ⊵ᵣ d ≫
      (αᵣ m w.1 d).inv ≫ m ⊴ᵣ (w.2.β d).hom ≫ (αᵣ m d w.1).hom := by
  refine ⟨fun h => by simp [reassoc_of% h], fun h => by simp [h]⟩

/-- Transformations from `z ⊙ₗ -` to `- ⊙ᵣ w` for three objects are compatible with the tensor
products of the bimodule functors exactly when they are compatible with those of the central
objects. -/
theorem comparison_tensor_iff {a b : Center C} {u v w : Center D} {f : u.1 ⊗ v.1 ⟶ w.1}
    (α : ∀ m : M, a.1 ⊙ₗ m ⟶ m ⊙ᵣ u.1) {β : ∀ m : M, b.1 ⊙ₗ m ⟶ m ⊙ᵣ v.1}
    (γ : ∀ m : M, (a.1 ⊗ b.1) ⊙ₗ m ⟶ m ⊙ᵣ w.1) (m : M)
    (hβ : ∀ {m m' : M} (g : m ⟶ m'), b.1 ⊴ₗ g ≫ β m' = β m ≫ g ⊵ᵣ v.1)
    (hl : β (a.1 ⊙ₗ m) = (αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m ≫ (αₗ a.1 b.1 m).hom ≫
      a.1 ⊴ₗ β m ≫ (BimoduleCategory.middleAssocIso a.1 m v.1).inv) :
    ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m) ≫ γ m =
      (b.1 ⊴ₗ α m ≫ β (m ⊙ᵣ u.1)) ≫ (αᵣ m u.1 v.1).inv ≫ m ⊴ᵣ f ↔
    γ m = (αₗ a.1 b.1 m).hom ≫ a.1 ⊴ₗ β m ≫ (BimoduleCategory.middleAssocIso a.1 m v.1).inv ≫
      α m ⊵ᵣ v.1 ≫ (αᵣ m u.1 v.1).inv ≫ m ⊴ᵣ f := by
  rw [hβ, hl, ← cancel_epi ((αₗ b.1 a.1 m).inv ≫ (b.2.β a.1).hom ⊵ₗ m)]
  simp only [Category.assoc]

end Comparison

section Finite

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)
  (F : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier) [F.Monoidal]

/-- A functor between the Drinfeld centres, read between Mathlib's centres. -/
def centerFunctor : Center C.carrier ⥤ Center D.carrier := F

/-- Its monoidal structure is that of the functor. -/
instance : (centerFunctor F).Monoidal := ‹F.Monoidal›

variable {F}

/-- Monoidal isomorphisms of the bimodule functors `- ⊙ᵣ F z` and `z ⊙ₗ -` are a comparison. -/
def centreComparisonOfIso
    (φ : F ⋙ M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
      M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat) [NatTrans.IsMonoidal φ.hom] :
    CentreComparison M.carrier (centerFunctor F) where
  iso z m :=
    { hom := (φ.inv.app z).1.app m
      inv := (φ.hom.app z).1.app m
      hom_inv_id := congrArg (fun η => η.1.app m) (φ.inv_hom_id_app z)
      inv_hom_id := congrArg (fun η => η.1.app m) (φ.hom_inv_id_app z) }
  naturality {z z' m m'} f g := by
    have h₁ : f.f ⊵ₗ m' ≫ (φ.inv.app z').1.app m' =
        (φ.inv.app z).1.app m' ≫ m' ⊴ᵣ ((centerFunctor F).map f).f :=
      congrArg (fun η => η.1.app m') (φ.inv.naturality f)
    have h₂ : z.1 ⊴ₗ g ≫ (φ.inv.app z).1.app m' =
        (φ.inv.app z).1.app m ≫ g ⊵ᵣ ((centerFunctor F).obj z).1 :=
      (φ.inv.app z).1.naturality g
    rw [MonoidalLeftAction.actionHom_def', MonoidalRightAction.actionHom_def, Category.assoc]
    exact (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _)))
  left z c m := (comparison_left_iff (fun m => (φ.inv.app z).1.app m) c m).1 ((φ.inv.app z).2.1 c m)
  right z m d := (comparison_right_iff (fun m => (φ.inv.app z).1.app m) m d).1
    ((φ.inv.app z).2.2 m d)
  tensor z z' m := by
    have h := congrArg (fun η => η.1.app m) (NatTrans.IsMonoidal.tensor (τ := φ.inv) z z')
    refine (comparison_tensor_iff (fun m => (φ.inv.app z).1.app m)
      (β := fun m => (φ.inv.app z').1.app m) (fun m => (φ.inv.app (z ⊗ z')).1.app m) m
      (fun g => (φ.inv.app z').1.naturality g)
      ((comparison_left_iff (fun m => (φ.inv.app z').1.app m) z.1 m).1
        ((φ.inv.app z').2.1 z.1 m))).1 ?_
    exact (congrArg (· ≫ _) (Category.id_comp _).symm).trans
      (h.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.id_comp _))))

variable {M}

/-- A comparison gives monoidal isomorphisms of the bimodule functors `- ⊙ᵣ F z` and `z ⊙ₗ -`. -/
theorem CentreComparison.exists_iso (T : CentreComparison M.carrier (centerFunctor F)) :
    ∃ φ : F ⋙ M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
      M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat, NatTrans.IsMonoidal φ.hom := by
  let ψ : M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat ≅
      F ⋙ M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat :=
    NatIso.ofComponents (fun z => FinBimodCat.isoMk₂ (T.iso z) (T.naturality_right z)
      (fun c m => (comparison_left_iff (fun m => (T.iso z m).hom) c m).2 (T.left z c m))
      (fun m d => (comparison_right_iff (fun m => (T.iso z m).hom) m d).2 (T.right z m d)))
      fun f => TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext (funext (T.naturality_left f)))
  have hψ : NatTrans.IsMonoidal ψ.hom := isMonoidal_of_tensor ψ fun z z' => by
    refine TensorCat.BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
    have h := (comparison_tensor_iff (fun m => (T.iso z m).hom) (β := fun m => (T.iso z' m).hom)
      (fun m => (T.iso (z ⊗ z') m).hom) m (T.naturality_right z') (T.left z' z.1 m)).2
      (T.tensor z z' m)
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans
      (h.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.id_comp _).symm)))
  exact ⟨ψ.symm, inferInstanceAs (NatTrans.IsMonoidal ψ.inv)⟩

end Finite

section Invertible

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C D}

/-- For the functor that an invertible bimodule category induces, `- ⊙ᵣ F z` and `z ⊙ₗ -` are
isomorphic bimodule functors, monoidally in `z`. -/
theorem exists_centreEquivalence_comparison (hM : IsInvertibleBimodule M) :
    ∃ φ : (centreEquivalence hM).functor ⋙ M.rightCentreFunctor ⋙
        DrinfeldCenter.forget M.oppositeEndCat ≅
      M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat, NatTrans.IsMonoidal φ.hom :=
  have := hM.isEquivalence_right
  exists_comp_inverse_iso (M.leftCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat)
    (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat)

/-- The functor that an invertible bimodule category induces has a comparison. -/
theorem nonempty_centreComparison (hM : IsInvertibleBimodule M) :
    Nonempty (CentreComparison M.carrier (centerFunctor (centreEquivalence hM).functor)) :=
  let ⟨φ, _⟩ := exists_centreEquivalence_comparison hM
  ⟨centreComparisonOfIso M φ⟩

/-- Every monoidal functor between the Drinfeld centres that has a comparison is isomorphic to the
functor that the invertible bimodule category induces. -/
theorem CentreComparison.exists_centreEquivalence_iso (hM : IsInvertibleBimodule M)
    {F : DrinfeldCenter C.carrier ⥤ DrinfeldCenter D.carrier} [F.Monoidal]
    (T : CentreComparison M.carrier (centerFunctor F)) :
    ∃ α : (centreEquivalence hM).functor ≅ F, NatTrans.IsMonoidal α.hom := by
  obtain ⟨φ, _⟩ := exists_centreEquivalence_comparison hM
  obtain ⟨ψ, _⟩ := T.exists_iso
  have := hM.isEquivalence_right
  have : NatTrans.IsMonoidal (φ ≪≫ ψ.symm).hom :=
    (inferInstance : NatTrans.IsMonoidal (φ.hom ≫ ψ.inv))
  exact FurtherTheory.CentreAutoequivalence.exists_iso_of_comp_iso
    (M.rightCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat) (φ ≪≫ ψ.symm)

end Invertible

end Published5
