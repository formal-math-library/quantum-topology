import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.DerivedCategory.KInjectiveMate
import Canon.Lemmas.LanglandsSatake.SmoothProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductBounds
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ConvolutionSatake

/-!
# Bounds along the composites of the compositions of graphs

For `g : X ⟶ Y` smooth the cohomology of `(g × 1)_* (N ⊠ C)` is `H^m g_* N ⊠ C` as soon as this
is so of the right adjoints of the inverse images on the parts of relative dimension, which is
what an invertible derived comparison gives. So, as the direct images of products of two lifts
along the compositions of graphs have lifts for their cohomology and are bounded below, the direct
images along the second composition of the cohomology of the first, times a third lift, are
bounded below.

## Main results

* `LanglandsSatake.nonempty_homology_directImage_iso_of_parts`
* `LanglandsSatake.nonempty_homology_kInjectiveDerived_iso_of_isIso_mate`
* `LanglandsSatake.nonempty_homology_directImage_map_id_iso`,
  `LanglandsSatake.nonempty_homology_directImage_id_map_iso`
* `LanglandsSatake.isGE_directImage_homology_composite_left`,
  `LanglandsSatake.isGE_directImage_homology_composite_right`: the bounds.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift smooth_prod smooth_graphComp
  HasFiniteBiproducts.of_hasFiniteProducts

section Transport

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y X' Y' : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth X'.hom]
  [Smooth Y'.hom] [CompactSpace X.left] (g : X ⟶ Y) [Smooth g.left] (g' : X' ⟶ Y')
  [Smooth g'.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X'))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y'))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X'))).IsLeftAdjoint]
  (a : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y')) [a.Additive]
  (b : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X')) [b.Additive]

/-- **Comparisons on the parts give the comparison of the cohomology of direct images.** -/
theorem nonempty_homology_directImage_iso_of_parts
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) (V : ℤ → X'.left.Opens)
    (hV : ∀ r, IsClosed (V r : Set X'.left)) (hle : ∀ r, V r ≤ relativeDimensionPart g' r)
    (hfix : ∀ r, (clopenProjection (differentialOperatorSheaf X') (hV r)).app
      (b.obj ((extendFromOpen (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)) =
        𝟙 (b.obj ((extendFromOpen (relativeDimensionPart g r)
          (differentialOperatorSheaf X)).obj N)))
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g').sheafHom).obj ((singleFunctor _ 0).obj
          (b.obj ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N)))) ≅
      a.obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N))))))
    (m : ℤ) :
    Nonempty ((homologyFunctor _ m).obj ((directImage g').obj ((singleFunctor _ 0).obj (b.obj N))) ≅
      a.obj ((homologyFunctor _ m).obj ((directImage g).obj ((singleFunctor _ 0).obj N)))) := by
  let : Fintype (PartIndex g) := (finite_relativeDimensionPart_ne_bot g).fintype
  let e (r : PartIndex g) :=
    (extendFromOpen (relativeDimensionPart g r.1) (differentialOperatorSheaf X)).obj N
  have hc : ⨆ r : PartIndex g, relativeDimensionPart g r.1 = ⊤ := eq_top_iff.2 fun x hx => by
    obtain ⟨r, hr⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart g).ge hx)
    exact Opens.mem_iSup.2 ⟨⟨r, (Opens.ne_bot_iff_nonempty _).2 ⟨x, hr⟩⟩, hr⟩
  let P (r : PartIndex g) : X.left.Opens := relativeDimensionPart g r.1
  have hP : ∀ r, IsClosed (P r : Set X.left) := fun r => isClosed_relativeDimensionPart g r.1
  have hd : Pairwise fun r t => P r ⊓ P t = ⊥ := fun r t h =>
    pairwise_disjoint_relativeDimensionPart g fun h' => h (Subtype.ext h')
  obtain ⟨s⟩ := nonempty_parts_biproduct_iso hP hd hc N
  let G := singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0 ⋙ directImage g ⋙
    homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) m
  let G' := singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X')) 0 ⋙ directImage g' ⋙
    homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y')) m
  have hpart : ∀ r : PartIndex g, Nonempty (G'.obj (b.obj (e r)) ≅ a.obj (G.obj (e r))) :=
    fun r => by
    let i := (singleFunctor _ 0).mapIso (isoExtendFromOpenOfFixed (hV r.1) (hfix r.1))
    obtain ⟨p'⟩ := nonempty_kInjectiveDerived_subpart_iso g' (hV r.1) (hle r.1) (b.obj (e r))
    obtain ⟨p⟩ := nonempty_kInjectiveDerived_subpart_iso g
      (isClosed_relativeDimensionPart g r.1) le_rfl N
    obtain ⟨K⟩ := hK r.1 (m + r.1)
    exact ⟨(homologyFunctor _ m).mapIso ((directImage g').mapIso i) ≪≫
      (((homologyFunctor _ 0).shiftIso (-r.1) (m + r.1) m (by omega)).app _).symm ≪≫
      (homologyFunctor _ (m + r.1)).mapIso (p'.symm ≪≫
        (kInjectiveDerived (transferBimodule g').sheafHom).mapIso i.symm) ≪≫ K ≪≫
      a.mapIso ((homologyFunctor _ (m + r.1)).mapIso p ≪≫
        ((homologyFunctor _ 0).shiftIso (-r.1) (m + r.1) m (by omega)).app _)⟩
  exact ⟨(b ⋙ G').mapIso s.symm ≪≫ (b ⋙ G').mapBiproduct e ≪≫
    biproduct.mapIso (fun r => (hpart r).some) ≪≫ ((G ⋙ a).mapBiproduct e).symm ≪≫
    (G ⋙ a).mapIso s⟩

end Transport

section Mate

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasDerivedCategory.{w₃} A']
  {B' : Type u₄} [Category.{v₄} B'] [Abelian B'] [HasDerivedCategory.{w₄} B']
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
  {F' : A' ⥤ B'} {G' : B' ⥤ A'} [F'.Additive] [G'.Additive]
  (adj : F ⊣ G) (adj' : F' ⊣ G')
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [(Qh (C := B)).IsLeftAdjoint] [(Qh (C := B')).IsLeftAdjoint]
  {a : A ⥤ A'} [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : B ⥤ B'} [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ F' ⟶ F ⋙ b)

/-- An invertible derived mate at an object gives the comparison of the cohomology of the right
derived functors at it. -/
theorem nonempty_homology_kInjectiveDerived_iso_of_isIso_mate (M : B)
    [IsIso ((derivedMate adj adj' θ).app ((singleFunctor _ 0).obj M))] (j : ℤ) :
    Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived G').obj ((singleFunctor _ 0).obj (b.obj M))) ≅
      a.obj ((homologyFunctor _ j).obj ((kInjectiveDerived G).obj ((singleFunctor _ 0).obj M)))) :=
  ⟨(homologyFunctor _ j).mapIso ((kInjectiveDerived G').mapIso
      ((b.mapDerivedCategorySingleFunctor 0).app M).symm ≪≫
      (asIso ((derivedMate adj adj' θ).app ((singleFunctor _ 0).obj M))).symm) ≪≫
    (a.mapDerivedHomologyIso j).app _⟩

end Mate

section Spelling

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]
  {F : A ⥤ B} {G : B ⥤ C} {H : C ⥤ D} {U U' : A} {V V' : D}

/-- Isomorphic values, for the objects in another spelling. -/
private theorem nonempty_iso_of_eq_of_eq (hU : U = U') (hV : V = V')
    (h : Nonempty (H.obj (G.obj (F.obj U)) ≅ V)) : Nonempty (H.obj (G.obj (F.obj U')) ≅ V') := by
  subst hU hV
  exact h

private theorem isZeroOn_of_eq {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (h : M = M') {V : X.left.Opens}
    (hM : IsZeroOn M V) : IsZeroOn M' V :=
  h ▸ hM

private theorem externalProduct_flip_obj_obj {k : Type u} [Field k]
    {X Z : Over (Spec (CommRingCat.of k))} (C : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((externalProduct X Z).flip.obj C).obj N = ((externalProduct X Z).obj N).obj C :=
  Functor.flip_obj_obj _ _ _

end Spelling

section Products

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom]
  [CompactSpace X.left] (g : X ⟶ Y) [Smooth g.left]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]
  (N : SheafOfModules.{u} (differentialOperatorSheaf X))
  (C : SheafOfModules.{u} (differentialOperatorSheaf Z))

/-- **The cohomology of `(g × 1)_* (N ⊠ C)`.** -/
theorem nonempty_homology_directImage_map_id_iso [Smooth (prod.map g (𝟙 Z)).left]
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map g (𝟙 Z))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct X Z).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)).obj C))) ≅
      ((externalProduct Y Z).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))).obj C))
    (m : ℤ) :
    Nonempty ((homologyFunctor _ m).obj ((directImage (prod.map g (𝟙 Z))).obj
        ((singleFunctor _ 0).obj (((externalProduct X Z).obj N).obj C))) ≅
      ((externalProduct Y Z).obj ((homologyFunctor _ m).obj
        ((directImage g).obj ((singleFunctor _ 0).obj N)))).obj C) := by
  have hc := fun r => (isClosed_relativeDimensionPart g r).preimage
    (prod.fst : X ⨯ Z ⟶ X).left.continuous
  refine nonempty_iso_of_eq_of_eq (externalProduct_flip_obj_obj C _)
    (externalProduct_flip_obj_obj C _)
    (nonempty_homology_directImage_iso_of_parts g (prod.map g (𝟙 Z))
      ((externalProduct Y Z).flip.obj C) ((externalProduct X Z).flip.obj C) N
      (fun r => (prod.fst : X ⨯ Z ⟶ X).left ⁻¹ᵁ relativeDimensionPart g r) hc
      (fun r => (relativeDimensionPart_prod_map_id g r).ge) (fun r => ?_)
      (fun r j => nonempty_iso_of_eq_of_eq (externalProduct_flip_obj_obj C _).symm
        (externalProduct_flip_obj_obj C _).symm (hK r j)) m)
  exact clopenProjection_app_eq_id_of_isZeroOn_compl (hc r) (isZeroOn_of_eq
    (externalProduct_flip_obj_obj C _).symm
    (isZeroOn_externalProduct (isClosed_relativeDimensionPart g r) isClosed_univ
      (fun W hW O hO => ⟨fun _ _ => dSections_ext_nhds (M := N)
          (V := relativeDimensionPart g r ⊓ O) fun _ hx =>
        (Set.disjoint_left.1 hW (hO hx.2) hx.1).elim⟩)
      (fun W hW O hO => ⟨fun _ _ => dSections_ext_nhds fun x hx =>
        (Set.disjoint_left.1 hW (hO hx) trivial).elim⟩)
      _ (Set.disjoint_left.2 fun _ hx hx' => hx hx'.1)))

/-- **The cohomology of `(1 × g)_* (C ⊠ N)`.** -/
theorem nonempty_homology_directImage_id_map_iso [Smooth (prod.map (𝟙 Z) g).left]
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map (𝟙 Z) g)).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct Z X).obj C).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)))) ≅
      ((externalProduct Z Y).obj C).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))))
    (m : ℤ) :
    Nonempty ((homologyFunctor _ m).obj ((directImage (prod.map (𝟙 Z) g)).obj
        ((singleFunctor _ 0).obj (((externalProduct Z X).obj C).obj N))) ≅
      ((externalProduct Z Y).obj C).obj ((homologyFunctor _ m).obj
        ((directImage g).obj ((singleFunctor _ 0).obj N)))) := by
  have hc := fun r => (isClosed_relativeDimensionPart g r).preimage
    (prod.snd : Z ⨯ X ⟶ X).left.continuous
  refine nonempty_homology_directImage_iso_of_parts g (prod.map (𝟙 Z) g)
    ((externalProduct Z Y).obj C) ((externalProduct Z X).obj C) N
    (fun r => (prod.snd : Z ⨯ X ⟶ X).left ⁻¹ᵁ relativeDimensionPart g r) hc
    (fun r => (relativeDimensionPart_prod_map_id_left g r).ge) (fun r => ?_) hK m
  exact clopenProjection_app_eq_id_of_isZeroOn_compl (hc r)
    (isZeroOn_externalProduct isClosed_univ (isClosed_relativeDimensionPart g r)
      (fun W hW O hO => ⟨fun _ _ => dSections_ext_nhds fun x hx =>
        (Set.disjoint_left.1 hW (hO hx) trivial).elim⟩)
      (fun W hW O hO => ⟨fun _ _ => dSections_ext_nhds (M := N)
          (V := relativeDimensionPart g r ⊓ O) fun _ hx =>
        (Set.disjoint_left.1 hW (hO hx.2) hx.1).elim⟩)
      _ (Set.disjoint_left.2 fun _ hx hx' => hx hx'.2))

end Products

section Graphs

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H Λ) {a b c d : ℕ}
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [∀ T : Over (Spec (CommRingCat.of k)),
    (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]

/-- **The bound along `graphComp a b d` of the cohomology along `graphComp b c d × 1`**, from the
comparison for the product with the third lift, lifts for the cohomology of the first direct
image and the bound on direct images of products of two lifts. -/
theorem isGE_directImage_homology_composite_left
    (N : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c d ⨯ graphAmbient ρ b c)))
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hC : windowModules ρ P a b C)
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule
            (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct _ (graphAmbient ρ a b)).obj ((extendFromOpen
            (relativeDimensionPart (graphComp ρ b c d) r) (differentialOperatorSheaf _)).obj
              N)).obj ((graphLift ρ a b).obj C)))) ≅
      ((externalProduct _ (graphAmbient ρ a b)).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (graphComp ρ b c d)).sheafHom).obj
          ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart (graphComp ρ b c d) r)
            (differentialOperatorSheaf _)).obj N))))).obj ((graphLift ρ a b).obj C)))
    (himage : ∀ m, ∃ T, windowModules ρ P b d T ∧ Nonempty ((homologyFunctor _ m).obj
        ((directImage (graphComp ρ b c d)).obj ((singleFunctor _ 0).obj N)) ≅
      (graphLift ρ b d).obj T))
    (hbound : ∀ T T', windowModules ρ P b d T → windowModules ρ P a b T' →
      ((directImage (graphComp ρ a b d)).obj ((singleFunctor _ 0).obj
        (((externalProduct _ _).obj ((graphLift ρ b d).obj T)).obj
          ((graphLift ρ a b).obj T')))).IsGE (-(jetsDimension k H (2 * b) : ℤ)))
    (m : ℤ) :
    ((directImage (graphComp ρ a b d)).obj ((singleFunctor _ 0).obj ((homologyFunctor _ m).obj
      ((directImage (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)))).obj
        ((singleFunctor _ 0).obj
          (((externalProduct _ _).obj N).obj ((graphLift ρ a b).obj C))))))).IsGE
      (-(jetsDimension k H (2 * b) : ℤ)) := by
  have := compactSpace_prod (graphAmbient ρ c d) (graphAmbient ρ b c)
  have : Smooth (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b))).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_id_right _ _).map (Over.forget _)).flip (smooth_graphComp ρ b c d)
  obtain ⟨K⟩ := nonempty_homology_directImage_map_id_iso (graphComp ρ b c d) N
    ((graphLift ρ a b).obj C) hK m
  obtain ⟨T, hT, ⟨e⟩⟩ := himage m
  have := hbound T C hT hC
  exact TStructure.t.isGE_of_iso ((directImage (graphComp ρ a b d)).mapIso
    ((singleFunctor _ 0).mapIso
      (K ≪≫ ((externalProduct _ (graphAmbient ρ a b)).mapIso e).app _).symm)) _

/-- **The bound along `graphComp a c d` of the cohomology along `1 × graphComp a b c`**, from
the same inputs for the first lift. -/
theorem isGE_directImage_homology_composite_right
    (N : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b)))
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient d k))}
    (hA : windowModules ρ P c d A)
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule
            (prod.map (𝟙 (graphAmbient ρ c d)) (graphComp ρ a b c))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct (graphAmbient ρ c d) _).obj
            ((graphLift ρ c d).obj A)).obj ((extendFromOpen
              (relativeDimensionPart (graphComp ρ a b c) r) (differentialOperatorSheaf _)).obj
                N)))) ≅
      ((externalProduct (graphAmbient ρ c d) _).obj ((graphLift ρ c d).obj A)).obj
        ((homologyFunctor _ j).obj
          ((kInjectiveDerived (transferBimodule (graphComp ρ a b c)).sheafHom).obj
            ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart (graphComp ρ a b c) r)
              (differentialOperatorSheaf _)).obj N))))))
    (himage : ∀ m, ∃ T, windowModules ρ P a c T ∧ Nonempty ((homologyFunctor _ m).obj
        ((directImage (graphComp ρ a b c)).obj ((singleFunctor _ 0).obj N)) ≅
      (graphLift ρ a c).obj T))
    (hbound : ∀ T T', windowModules ρ P c d T → windowModules ρ P a c T' →
      ((directImage (graphComp ρ a c d)).obj ((singleFunctor _ 0).obj
        (((externalProduct _ _).obj ((graphLift ρ c d).obj T)).obj
          ((graphLift ρ a c).obj T')))).IsGE (-(jetsDimension k H (2 * c) : ℤ)))
    (m : ℤ) :
    ((directImage (graphComp ρ a c d)).obj ((singleFunctor _ 0).obj ((homologyFunctor _ m).obj
      ((directImage (prod.map (𝟙 (graphAmbient ρ c d)) (graphComp ρ a b c))).obj
        ((singleFunctor _ 0).obj
          (((externalProduct _ _).obj ((graphLift ρ c d).obj A)).obj N)))))).IsGE
      (-(jetsDimension k H (2 * c) : ℤ)) := by
  have := compactSpace_prod (graphAmbient ρ b c) (graphAmbient ρ a b)
  have : Smooth (prod.map (𝟙 (graphAmbient ρ c d)) (graphComp ρ a b c)).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_id _ _).map (Over.forget _)).flip (smooth_graphComp ρ a b c)
  obtain ⟨K⟩ := nonempty_homology_directImage_id_map_iso (graphComp ρ a b c) N
    ((graphLift ρ c d).obj A) hK m
  obtain ⟨T, hT, ⟨e⟩⟩ := himage m
  have := hbound A T hA hT
  exact TStructure.t.isGE_of_iso ((directImage (graphComp ρ a c d)).mapIso
    ((singleFunctor _ 0).mapIso
      (K ≪≫ ((externalProduct (graphAmbient ρ c d) _).obj _).mapIso e).symm)) _

end Graphs

end SatakePackage.LanglandsSatake

end
