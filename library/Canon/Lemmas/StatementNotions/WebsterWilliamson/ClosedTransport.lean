import Canon.Lemmas.MicrolocalSheaf.Derived.BaseChange
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SupportPlus

/-!
# Functors that respect closed subsets

A functor between bounded below derived categories of sheaves respects two closed subsets when it
takes objects supported in the first to objects supported in the second, and maps that are
invertible on the stalks in the first to maps that are invertible on the stalks in the second.
Such a functor commutes with restriction to the closed subsets, and if its left adjoint is of this
kind it commutes with the sections supported in the closed subsets.  Examples are the inverse
image and the derived direct image along a proper map.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The identification of the closed cut of `T` turns the map to the closed cut into the given
map. -/
theorem cutClosedPlusMap_isoOfStalk (C : Closeds X) {D : Type*} [Category* D]
    {S T : D ⥤ DPlus R X} (α : T ⟶ S) (hS : ∀ d, HasStalksInPlus (C : Set X) (S.obj d))
    (hα : ∀ d, ∀ x ∈ C, IsIso ((stalkPlus R x).map (α.app d))) (d : D) :
    (cutClosedPlusMap R C).app (T.obj d) ≫ (cutClosedPlusIsoOfStalk C α hS hα).hom.app d =
      α.app d := by
  have := isIso_cutClosedPlusMap C (hS d)
  have h : (cutClosedPlusIsoOfStalk C α hS hα).hom.app d =
      (cutClosedPlus R C).map (α.app d) ≫ inv ((cutClosedPlusMap R C).app (S.obj d)) := by
    simp [cutClosedPlusIsoOfStalk]
  rw [h, ← Category.assoc, IsIso.comp_inv_eq]
  exact ((cutClosedPlusMap R C).naturality (α.app d)).symm

/-- The functor `P` respects the closed subsets `C` and `D`. -/
structure RespectsClosed (P : DPlus R X ⥤ DPlus R Y) (C : Closeds X) (D : Closeds Y) : Prop where
  hasStalksIn : ∀ {E : DPlus R X}, HasStalksInPlus (C : Set X) E →
    HasStalksInPlus (D : Set Y) (P.obj E)
  isIso : ∀ {E F : DPlus R X} (φ : E ⟶ F), (∀ x ∈ C, IsIso ((stalkPlus R x).map φ)) →
    ∀ y ∈ D, IsIso ((stalkPlus R y).map (P.map φ))

namespace RespectsClosed

variable {P : DPlus R X ⥤ DPlus R Y} {C : Closeds X} {D : Closeds Y} (h : RespectsClosed P C D)

/-- A functor that respects closed subsets commutes with the restriction to them. -/
def cutIso : P ⋙ cutClosedPlus R D ≅ cutClosedPlus R C ⋙ P :=
  cutClosedPlusIsoOfStalk D (T := P) (S := cutClosedPlus R C ⋙ P)
    ((Functor.leftUnitor P).inv ≫ Functor.whiskerRight (cutClosedPlusMap R C) P)
    (fun E => h.hasStalksIn (hasStalksIn_cutClosedPlus C E)) fun E x hx => by
      rw [NatTrans.comp_app, Functor.leftUnitor_inv_app, Category.id_comp]
      exact h.isIso _ (fun x hx => isIso_stalk_cutClosedPlusMap C hx E) x hx

theorem cutClosedPlusMap_cutIso (E : DPlus R X) :
    (cutClosedPlusMap R D).app (P.obj E) ≫ h.cutIso.hom.app E =
      P.map ((cutClosedPlusMap R C).app E) :=
  (cutClosedPlusMap_isoOfStalk D _ _ _ E).trans (by simp)

variable {G : DPlus R Y ⥤ DPlus R X} (adj : G ⊣ P) (hG : RespectsClosed G D C)

/-- A functor whose left adjoint respects closed subsets commutes with the sections supported in
them. -/
def supportIso : supportPlus R C ⋙ P ≅ P ⋙ supportPlus R D :=
  conjugateIsoEquiv (adj.comp (supportPlusAdjunction C)) ((supportPlusAdjunction D).comp adj)
    hG.cutIso.symm

theorem supportIso_supportPlusMap (E : DPlus R X) :
    (supportIso adj hG).hom.app E ≫ (supportPlusMap R D).app (P.obj E) =
      P.map ((supportPlusMap R C).app E) := by
  have h₁ := conjugateEquiv_whiskerRight (supportPlusAdjunction D) Adjunction.id adj
    (cutClosedPlusMap R D)
  have h₂ := conjugateEquiv_whiskerLeft (supportPlusAdjunction C) Adjunction.id adj
    (cutClosedPlusMap R C)
  have h₃ : Functor.whiskerRight (cutClosedPlusMap R D) G ≫ hG.cutIso.inv =
      (Functor.leftUnitor G).hom ≫ (Functor.rightUnitor G).inv ≫
        Functor.whiskerLeft G (cutClosedPlusMap R C) := by
    rw [Iso.comp_inv_eq]
    ext B
    simp [hG.cutClosedPlusMap_cutIso]
  have h₄ := conjugateEquiv_comp (adj.comp (supportPlusAdjunction C))
    ((supportPlusAdjunction D).comp adj) (Adjunction.id.comp adj) hG.cutIso.inv
    (Functor.whiskerRight (cutClosedPlusMap R D) G)
  have h₅ : conjugateEquiv (adj.comp Adjunction.id) adj (Functor.rightUnitor G).inv =
      (Functor.leftUnitor P).hom := by
    ext F
    simp
  rw [h₁, h₃, ← Category.assoc, ← conjugateEquiv_comp _ (adj.comp Adjunction.id), h₂,
    ← conjugateEquiv_comp _ adj, h₅, conjugateEquiv_leftUnitor_hom] at h₄
  have h₆ := congr_app h₄ E
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app] at h₆
  exact h₆.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _))

end RespectsClosed

/-- The inverse image respects a closed subset and its preimage. -/
theorem respectsClosed_inverseImagePlus (f : X ⟶ Y) (D : Closeds Y) :
    RespectsClosed (inverseImagePlus R f) D (D.preimage f.hom.continuous) where
  hasStalksIn h := h.inverseImage f
  isIso φ hφ x hx := by
    have := hφ (f x) hx
    exact (NatIso.isIso_map_iff (inverseImageStalkPlusIso (R := R) f x) φ).2 this

/-- **Proper base change for maps.**  If a map is invertible on the stalks in a fibre of a closed
map with compact fibres, its derived direct image is invertible on the stalk in the point below. -/
theorem isIso_stalkPlus_directImagePlus_map [T2Space X] {f : X ⟶ Y} (hf : IsClosedMap f)
    (hc : ∀ y, IsCompact (f ⁻¹' {y})) {E F : DPlus R X} (φ : E ⟶ F) (y : Y)
    (hφ : ∀ x, f x = y → IsIso ((stalkPlus R x).map φ)) :
    IsIso ((stalkPlus R y).map ((directImagePlus R f).map φ)) := by
  let g : TopCat.of PUnit.{u + 1} ⟶ Y := TopCat.ofHom ⟨fun _ => y, continuous_const⟩
  let g' : TopCat.of (f ⁻¹' {y}) ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q' : TopCat.of (f ⁻¹' {y}) ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  have w : q' ≫ g = g' ≫ f := by
    ext x
    exact x.2.symm
  have hbc : ∀ G : DPlus R X, IsIso ((baseChange R w).app G) := fun G => by
    have : CompactSpace (f ⁻¹' {y}) := isCompact_iff_compactSpace.1 (hc y)
    refine isIso_baseChange_app w (S := Set.univ) G isClosed_univ
      (fun n z hz => (hz (Set.mem_univ z)).elim) (hf.comp isClosed_univ.isClosedMap_subtype_val)
      (fun _ _ => isClosed_discrete _) (fun y' => ?_) (fun _ => Subtype.val_injective.injOn) ?_
    · convert isCompact_univ (X := f ⁻¹' {y})
      exact Set.eq_univ_of_forall fun _ => ⟨rfl, Set.mem_univ _⟩
    · exact fun y' x hx => ⟨⟨x, hx.1⟩, ⟨rfl, Set.mem_univ _⟩, rfl⟩
  have h₁ : IsIso ((inverseImagePlus R g').map φ) := (isIso_iff_stalkPlus _).2 fun x =>
    (NatIso.isIso_map_iff (inverseImageStalkPlusIso (R := R) g' x) φ).2 (hφ x.1 x.2)
  have h₂ : IsIso ((inverseImagePlus R g).map ((directImagePlus R f).map φ)) := by
    have := hbc E
    have := hbc F
    have h := (baseChange R w).naturality φ
    have : IsIso ((inverseImagePlus R g).map ((directImagePlus R f).map φ) ≫
        (baseChange R w).app F) :=
      h ▸ IsIso.comp_isIso' inferInstance (Functor.map_isIso (directImagePlus R q') _)
    exact IsIso.of_isIso_comp_right _ ((baseChange R w).app F)
  exact (NatIso.isIso_map_iff (inverseImageStalkPlusIso (R := R) g PUnit.unit)
    ((directImagePlus R f).map φ)).1 (Functor.map_isIso (stalkPlus R _) _)

/-- The derived direct image along a proper map respects a closed subset and its preimage. -/
theorem respectsClosed_directImagePlus [T2Space X] {f : X ⟶ Y} (hf : IsClosedMap f)
    (hc : ∀ y, IsCompact (f ⁻¹' {y})) (D : Closeds Y) :
    RespectsClosed (directImagePlus R f) (D.preimage f.hom.continuous) D where
  hasStalksIn {E} h y hy := by
    have h₁ := isIso_stalkPlus_directImagePlus_map hf hc (0 : E ⟶ E) y fun x hx => by
      have hx' : IsZero ((stalkPlus R x).obj E) := h x fun (hx' : f x ∈ D) => hy (hx ▸ hx')
      exact ⟨0, hx'.eq_of_src _ _, hx'.eq_of_src _ _⟩
    rw [Functor.map_zero, Functor.map_zero] at h₁
    exact ((isIsoZero_iff_source_target_isZero _ _).1 h₁).1
  isIso φ hφ y hy :=
    isIso_stalkPlus_directImagePlus_map hf hc φ y fun x hx => hφ x (show f x ∈ D from hx ▸ hy)

end StatementNotions.WebsterWilliamson
