import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicLine
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.LanglandsSatake.DirectImageSmoothLowest
import Canon.Lemmas.LanglandsSatake.Fibre.PointCorepresentability
import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation
import Canon.Lemmas.SatakeTheory.DModuleFunctors.InverseImage

/-!
# The direct image of the functions of the line to the point

The direct image of the functions of the affine line along the projection to the point is the
de Rham cohomology of the line: the ground field in degree `-1`, and nothing else.

## Main results

* `SatakeTheory.DModuleFunctors.nonempty_homology_directImage_line_iso`
* `SatakeTheory.DModuleFunctors.isZero_homology_directImage_line`
* `SatakeTheory.DModuleFunctors.nonempty_directImage_line_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsSatake

namespace SatakeTheory.DModuleFunctors

/-- If `F ⊣ G` with `F` linear, `F A ≅ B` and the endomorphisms of `B` are scalars, the maps
`A ⟶ G B` are the multiples of the one that corresponds to the isomorphism. -/
theorem exists_smul_eq_homEquiv {k : Type*} [CommSemiring k] {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D} {G : D ⥤ C}
    [F.Additive] [F.Linear k] (adj : F ⊣ G) {A : C} {B : D} (x : F.obj A ≅ B)
    (hB : ∀ y : B ⟶ B, ∃ c : k, c • 𝟙 B = y) (ψ : A ⟶ G.obj B) :
    ∃ c : k, ψ = c • adj.homEquiv A B x.hom := by
  obtain ⟨c, hc⟩ := hB (x.inv ≫ (adj.homEquiv A B).symm ψ)
  rw [Iso.eq_inv_comp, Linear.comp_smul, Category.comp_id] at hc
  refine ⟨c, (adj.homEquiv A B).symm.injective (hc.symm.trans ?_)⟩
  have h : c • adj.homEquiv A B x.hom = (c • 𝟙 A) ≫ adj.homEquiv A B x.hom := by
    rw [Linear.smul_comp, Category.id_comp]
  rw [h, adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Functor.map_smul,
    CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp]

/-- The map that corresponds to an isomorphism under an adjunction is not zero if the object is
not. -/
theorem homEquiv_ne_zero {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] (adj : F ⊣ G) {A : C} {B : D} (x : F.obj A ≅ B)
    (hB : ¬ IsZero B) : adj.homEquiv A B x.hom ≠ 0 := fun h => hB ((IsZero.iff_id_eq_zero _).2 (by
  have h' : x.hom = 0 := by
    rw [← (adj.homEquiv A B).symm_apply_apply x.hom, h, adj.homEquiv_counit, Functor.map_zero,
      zero_comp]
  rw [← x.inv_hom_id, h', comp_zero]))

variable {k : Type u} [Field k]

/-- A D-module on the point with a non-zero map from the structure module of which every other is a
multiple is the structure module. -/
theorem isIso_of_exists_smul {M : SheafOfModules.{u} (differentialOperatorSheaf (Point.point k))}
    (φ : structureModule (Point.point k) ⟶ M) (h0 : φ ≠ 0)
    (h : ∀ ψ : structureModule (Point.point k) ⟶ M, ∃ c : k, ψ = c • φ) : IsIso φ := by
  have hm : Mono φ := by
    have := Point.mono_homOfSection (m := Point.homEquiv M φ) fun h' =>
      h0 (Point.hom_ext h')
    rwa [show Point.homOfSection (Point.homEquiv M φ) = φ from
      (Point.homEquiv M).symm_apply_apply φ] at this
  have he : Epi φ := by
    refine Preadditive.epi_of_isZero_cokernel _ (Point.isZero_of_subsingleton
      (subsingleton_of_forall_eq 0 fun q => ?_))
    obtain ⟨x, rfl⟩ := Point.surjective_app_top (cokernel.π φ) q
    obtain ⟨c, hc⟩ := h (Point.homOfSection x)
    have h1 : Point.homOfSection x ≫ cokernel.π φ = 0 := by
      rw [hc, Linear.smul_comp, cokernel.condition, smul_zero]
    exact (congrArg (fun y => (cokernel.π φ).val.app (op ⊤) y)
      (Point.sectionOfHom_homOfSection x)).symm.trans (congrArg Point.sectionOfHom h1)
  exact isIso_of_mono_of_epi φ

/-- The projection of the affine line to the point. -/
def lineProjection (k : Type u) [Field k] : affineLineOver k ⟶ Point.point k :=
  Over.homMk (affineLineOver k).hom (Category.comp_id _)

instance : SmoothOfRelativeDimension 1 (lineProjection k).left :=
  smoothOfRelativeDimension_affineLineOver

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **`H⁻¹` of the direct image of the functions of the line to the point is the ground field.** -/
theorem nonempty_homology_directImage_line_iso :
    Nonempty ((homologyFunctor _ (-1)).obj ((directImage (lineProjection k)).obj
      ((singleFunctor _ 0).obj (structureModule (affineLineOver k)))) ≅
        structureModule (Point.point k)) := by
  obtain ⟨e⟩ := nonempty_lowest_directImage_iso (lineProjection k) 1
  have := linear_transferPullback (lineProjection k)
  let adj : (transferBimodule (lineProjection k)).sheafTensorOnSheaves ⊣
      (transferBimodule (lineProjection k)).sheafHom :=
    (transferBimodule (lineProjection k)).sheafTensorAdjunction
  let x := Point.sheafTensorStructureIso (lineProjection k)
  have := isIso_of_exists_smul (adj.homEquiv _ _ x.hom) (homEquiv_ne_zero adj x fun h =>
    zero_ne_one ((SixOperations.AffineLineExt.bijective_smul_id k).1 (h.eq_of_src _ _)))
    (exists_smul_eq_homEquiv adj x (SixOperations.AffineLineExt.bijective_smul_id k).2)
  exact ⟨e.app _ ≪≫ (asIso (adj.homEquiv _ _ x.hom)).symm⟩

omit [IsAlgClosed k] in
/-- The functions of the line have only zero maps between different shifts. -/
theorem eq_zero_shift_line {m n : ℤ} (h : m ≠ n)
    (f : ((singleFunctor _ 0).obj (structureModule (affineLineOver k)))⟦m⟧ ⟶
      ((singleFunctor _ 0).obj (structureModule (affineLineOver k)))⟦n⟧) : f = 0 := by
  let S := (singleFunctor _ 0).obj (structureModule (affineLineOver k))
  let c : (S⟦m - n⟧)⟦n⟧ ≅ S⟦m⟧ := ((shiftFunctorAdd' _ (m - n) n m (by lia)).app S).symm
  obtain ⟨g, hg⟩ := (shiftFunctor _ n).map_surjective (c.hom ≫ f)
  rw [ProperComparison.eq_zero_of_shift_lineFunctions rfl _ (sub_ne_zero.2 h) g, Functor.map_zero]
    at hg
  rw [← cancel_epi c.hom, ← hg, comp_zero]

/-- **The direct image of the functions of the line to the point has no other cohomology.** -/
theorem isZero_homology_directImage_line (n : ℤ) (hn : n ≠ -1) :
    IsZero ((homologyFunctor _ n).obj ((directImage (lineProjection k)).obj
      ((singleFunctor _ 0).obj (structureModule (affineLineOver k))))) := by
  let S := (singleFunctor _ 0).obj (structureModule (affineLineOver k))
  let K := (directImage (lineProjection k)).obj S
  obtain ⟨E, -⟩ := exists_pointHomEquiv_of_pure 1 (lineProjection k)
  have h1 : Subsingleton ((singleFunctor _ 0).obj (structureModule (Point.point k)) ⟶ K⟦n⟧) := by
    have : Subsingleton (S⟦-((1 : ℕ) : ℤ)⟧ ⟶ S⟦n⟧) :=
      subsingleton_of_forall_eq 0 (eq_zero_shift_line hn.symm)
    have hS : TStructure.t.minus (S⟦n⟧) := ⟨-n, TStructure.t.isLE_shift S 0 n (-n) (by lia)⟩
    exact ((Iso.refl _).homCongr (((directImage (lineProjection k)).commShiftIso n).app S).symm
      |>.trans (E _ hS)).injective.subsingleton
  have h2 : Subsingleton (structureModule (Point.point k) ⟶ (homologyFunctor _ 0).obj (K⟦n⟧)) :=
    ⟨fun φ ψ => by
      obtain ⟨f, rfl, -⟩ := existsUnique_map_homologyFunctor φ
      obtain ⟨g, rfl, -⟩ := existsUnique_map_homologyFunctor ψ
      rw [Subsingleton.elim f g]⟩
  have h3 : IsZero ((homologyFunctor _ 0).obj (K⟦n⟧)) :=
    Point.isZero_of_subsingleton (Point.homEquiv _).symm.injective.subsingleton
  exact h3.of_iso (((homologyFunctor _ 0).shiftIso n 0 n (by lia)).app K).symm

/-- **The direct image of the functions of the line to the point is the ground field in degree
`-1`.** -/
theorem nonempty_directImage_line_iso :
    Nonempty ((directImage (lineProjection k)).obj
        ((singleFunctor _ 0).obj (structureModule (affineLineOver k))) ≅
      (singleFunctor _ (-1)).obj (structureModule (Point.point k))) := by
  let K := (directImage (lineProjection k)).obj
    ((singleFunctor _ 0).obj (structureModule (affineLineOver k)))
  have : K.IsGE (-1) := (isGE_iff _ _).2 fun i hi => isZero_homology_directImage_line i hi.ne
  have : K.IsLE (-1) := (isLE_iff _ _).2 fun i hi => isZero_homology_directImage_line i hi.ne'
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K (-1)
  obtain ⟨e'⟩ := nonempty_homology_directImage_line_iso.{w} (k := k)
  exact ⟨e ≪≫ (singleFunctor _ (-1)).mapIso
    (((singleFunctorCompHomologyFunctorIso _ (-1)).app A).symm ≪≫
      (homologyFunctor _ (-1)).mapIso e.symm ≪≫ e')⟩

end SatakeTheory.DModuleFunctors

end
