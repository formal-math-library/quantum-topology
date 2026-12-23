import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.IdealBaseChange
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection
import Canon.Lemmas.StatementNotions.DerivedGeometry.BaseChange.ProjectionTransport

/-!
# The cones of the units of an affine map

Let `i` be an affine map and `r` its base change along a map `f`.  The cone of `N ⟶ r_* r^* N` is
the product of `N` with the inverse image along `f` of the cone of `𝒪 ⟶ i_* i^* 𝒪`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main definitions and results

* `SatakeTheory.MainEquivalence.productWith c`: the product with a class of sheaves, as a functor on
  the triangulated category of sheaves.
* `SatakeTheory.MainEquivalence.trW_unit_fst`: what the cones are built from.
-/

universe v u v' u' v₁ u₁ v₂ u₂

open CategoryTheory Limits Pretriangulated Triangulated MonoidalCategory Simplicial SSet
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

section Cones

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The cone of a unit goes along equivalences. -/
theorem exists_triangle_unit_of_equivalences {C' : Type u₁} [Category.{v₁} C'] [Preadditive C']
    [HasZeroObject C'] [HasShift C' ℤ] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
    {D' : Type u₂} [Category.{v₂} D'] {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : F' ⊣ G') {W : C ⥤ C'}
    [W.IsEquivalence] [W.CommShift ℤ] [W.IsTriangulated] {W' : D ⥤ D'} [W'.IsEquivalence]
    (e : W ⋙ F' ≅ F ⋙ W') {X Z : C} {q δ}
    (h : Triangle.mk (Z := Z) (adj.unit.app X) q δ ∈ distTriang C) :
    ∃ q' δ', Triangle.mk (Z := W.obj Z) (adj'.unit.app (W.obj X)) q' δ' ∈ distTriang C' := by
  have he := StatementNotions.isIso_exchangeMap_of_equivalences adj adj' e (F.obj X)
  refine exists_triangle_of_iso (W.map_distinguished _ h) (Iso.refl _)
    (@asIso _ _ _ _ _ he ≪≫ G'.mapIso (e.app X).symm) (Iso.refl _) ?_
  change W.map (adj.unit.app X) ≫ adj.exchangeMap adj' e.hom (F.obj X) ≫ G'.map (e.inv.app X) = _
  rw [reassoc_of% adj.map_unit_exchangeMap adj' e X, ← G'.map_comp, Iso.hom_inv_id_app]
  exact (congrArg (adj'.unit.app (W.obj X) ≫ ·) (G'.map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The cone of a unit is known from that at the unit object**, by the projection formula. -/
theorem exists_triangle_unit_tensor [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] (A : C)
    [(tensorLeft A).CommShift ℤ] [(tensorLeft A).IsTriangulated]
    (hA : IsIso (adj.projectionMap A (F.obj (𝟙_ C)))) {Z : C} {q δ}
    (h : Triangle.mk (Z := Z) (adj.unit.app (𝟙_ C)) q δ ∈ distTriang C) :
    ∃ q' δ', Triangle.mk (Z := A ⊗ Z) (adj.unit.app A) q' δ' ∈ distTriang C := by
  refine exists_triangle_of_iso ((tensorLeft A).map_distinguished _ h) (ρ_ A)
    (@asIso _ _ _ _ _ hA ≪≫ G.mapIso (Functor.Monoidal.μIso F A (𝟙_ C) ≪≫ F.mapIso (ρ_ A)))
      (Iso.refl _) ?_
  have h₁ := adj.unit.naturality (ρ_ A).hom
  simp only [Functor.id_map, Functor.comp_map] at h₁
  change A ◁ adj.unit.app (𝟙_ C) ≫ adj.projectionMap A (F.obj (𝟙_ C)) ≫
    G.map (Functor.LaxMonoidal.μ F A (𝟙_ C) ≫ F.map (ρ_ A).hom) = (ρ_ A).hom ≫ adj.unit.app A
  rw [reassoc_of% (adj.whiskerLeft_unit_projectionMap A (𝟙_ C)), ← G.map_comp,
    Functor.Monoidal.δ_μ_assoc, ← h₁]

end Cones

variable {k : Type u} [Field k] [CharZero k]

/-- The product with a class of sheaves, on the triangulated category of sheaves. -/
abbrev productWith {Y : Prestack k} (c : SheafClasses Y) :
    StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y) :=
  tensorClass c

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  commShiftLeftColours isTriangulatedLeftColours

/-- **The cones of the units of an affine map**: if the cone of the unit of `i` at the structure
sheaf is built from the classes `c j`, the cone of the unit of the base change at `N` is built from
the products of `N` with their inverse images. -/
theorem trW_unit_fst {Y Z Z' : Prestack k} (f : Y ⟶ Z) {i : Z' ⟶ Z}
    (hi : IsAffineMorphism (Hom.points i)) {J : Type u} {c : J → SheafClasses Z} {R}
    (a : inverseImage i ⊣ R) (h : (localizing fun j => (productWith (c j)).obj
      (hoObj (structureSheaf Z))).trW (a.unit.app (hoObj (structureSheaf Z)))) :
    ∃ (R' : _) (a' : inverseImage (fibreProduct.fst f i) ⊣ R'), ∀ N,
      (localizing fun j => (productWith (pullbackClass f (c j))).obj N).trW (a'.unit.app N) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨C, p, δ, hT, hC⟩ := h
  let K (T : Prestack k) : StableHomotopy (isStableCategory_qcoh T) ⥤ ColoursQCoh hm T :=
    hoToColours hm T
  let (T : Prestack k) : (K T).CommShift ℤ := (chosenColours hm T).commShift
  have (T : Prestack k) : (K T).IsTriangulated := (chosenColours hm T).isTriangulated
  have (T : Prestack k) : (K T).IsEquivalence := inferInstanceAs (hoToColours hm T).IsEquivalence
  let κ {S T : Prestack k} (g : S ⟶ T) : K T ⋙ pullbackColourMap hm g ≅ inverseImage g ⋙ K S :=
    (hoToColoursSquare hm g).symm
  -- the cone of the unit of `i`, in the monoidal homotopy category
  have := isLeftAdjoint_pullbackColourMap (hm := hm) hi
  let b := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hm i)
  obtain ⟨q, ε, h₁⟩ := exists_triangle_unit_of_equivalences a b (κ i) hT
  let u : 𝟙_ _ ≅ (K Z).obj (hoObj (structureSheaf Z)) := colourUnit hm Z
  let s : (((K Z).obj C)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧ ≅ (K Z).obj C :=
    (shiftFunctorCompIsoId (ColoursQCoh hm Z) (-1 : ℤ) 1 (by norm_num)).app _
  have h₂ : IsUnitFibre (pullbackColourMap hm i) (((K Z).obj C)⟦(-1 : ℤ)⟧) :=
    ⟨_, b, exists_triangle_of_iso h₁ u.symm ((pullbackColourMap hm i ⋙ _).mapIso u.symm) s.symm
      (b.unit.naturality u.inv).symm⟩
  -- base change
  let r := fibreProduct.fst f i
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z
  have sq := isPullback_points_toPathReplacement f i
  have hr := pathReplacement.leftFibrations_points i
  have hrl : SSet.leftFibrations (Hom.points r) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq hr
  have hra : IsAffineMorphism (Hom.points r) := (isAffineMorphism_points_of_dgPointsMap _
    ((isAffineMorphism_pathReplacement_iff i).2 hi)).of_isPullback_over hr Z.property
      (by rw [Hom.points_proj f]; exact Y.property) sq
  obtain ⟨Γ, b', hΓ⟩ := exists_affineProjection hm r hrl hra
  obtain ⟨q', ε', h₃⟩ := (isUnitFibre_fst hi f h₂).exists_triangle b'
  let a' : inverseImage r ⊣ _ := hoAdjunction b'
  refine ⟨_, a', fun N => ?_⟩
  obtain ⟨C', p', δ', hT'⟩ := distinguished_cocone_triangle (a'.unit.app N)
  obtain ⟨_, _, h₄⟩ := exists_triangle_unit_of_equivalences a' b' (κ r) hT'
  -- the projection formula
  obtain ⟨_, _, h₅⟩ := exists_triangle_unit_tensor b' ((K Y).obj N) (hΓ _ _) h₃
  let e := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ h₄ h₅ (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm))
  let d := ((pullbackColourMap hm f).commShiftIso (1 : ℤ)).symm.app (((K Z).obj C)⟦(-1 : ℤ)⟧) ≪≫
    (pullbackColourMap hm f).mapIso s ≪≫ (κ f).app C
  let n := toSkeleton ((K Y).obj N)
  obtain ⟨t⟩ := nonempty_toSheafColours_comp_tensorRight_iso ((K Y).obj N)
  let e' : C' ≅ (tensorClass n).obj ((inverseImage f).obj C) := (K Y).preimageIso
    (e ≪≫ whiskerLeftIso _ d ≪≫ β_ _ _ ≪≫ t.app ((inverseImage f).obj C))
  -- inverse images and products are exact and keep coproducts
  obtain ⟨U, hU, hn⟩ := exists_tensorClass_eq_map n
  have hΘ := InfinityCat.PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field f) hU
  let F := StableHomotopy.map (isStableCategory_qcoh Z) (isStableCategory_qcoh Y)
    (underlyingPullback f ≫ U)
  have hF (M) : F.obj M = (tensorClass n).obj ((inverseImage f).obj M) := by
    rw [hn]
    exact Functor.congr_obj (StableHomotopy.map_comp (hD := isStableCategory_qcoh Y) _ _) M
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Y) hΘ
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) F :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) hΘ J
  let Q := localizing fun j => (productWith (pullbackClass f (c j))).obj N
  refine ⟨C', p', δ', hT', Q.prop_of_iso e'.symm (hF C ▸ localizing_le _ (Q.inverseImage F)
    (fun j => ?_) _ hC)⟩
  obtain ⟨x, hx⟩ := exists_sheafClass_eq (c j)
  obtain ⟨w, hw⟩ := exists_sheafClass_eq (pullbackClass f (c j) * n)
  obtain ⟨i₁⟩ := nonempty_tensorClass_obj_iso (c := c j) (a := structureSheaf Z) (x := x)
    (by rw [hx, sheafClass_structureSheaf, one_mul])
  obtain ⟨i₂⟩ := nonempty_tensorClass_obj_iso (c := n) (a := (underlyingPullback f).app _ x)
    (x := w) (by rw [hw, ← hx, pullbackClass_sheafClass])
  obtain ⟨i₃⟩ := nonempty_tensorClass_obj_iso (c := pullbackClass f (c j)) (a := N.as.as)
    (x := w) (hw.trans (mul_comm _ _))
  exact Q.prop_of_iso (i₃ ≪≫ i₂.symm ≪≫ eqToIso (hF (hoObj x)).symm ≪≫ F.mapIso i₁.symm)
    (localizing_mem _ j)

end SatakeTheory.MainEquivalence
