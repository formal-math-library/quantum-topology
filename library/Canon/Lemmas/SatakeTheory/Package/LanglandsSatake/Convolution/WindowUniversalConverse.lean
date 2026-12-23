import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositeWindowBounds
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ImageUniversalClasses

/-!
# Classes universal on windows are universal for all modules

The lowest cohomology of the image of two windows is the lift of a window and represents the
classes by codimension for all modules on the graphs between their ends. As lifting is fully
faithful, a class representing them on windows differs from that one by an isomorphism of lifts,
so it represents them for all modules.

## Main results

* `LanglandsSatake.exists_isLE_directImage_liftProduct`
* `LanglandsSatake.bijOn_gradedPre_codimensionClasses_of_windows`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory Opposite
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section General

variable {𝒲 ℳ 𝒩 : Type*} [Category* 𝒲] [Category* ℳ] [Category* 𝒩] [Abelian 𝒩] [HasExt.{u} 𝒩]
  {L : 𝒲 ⥤ ℳ} {μ : ℳ ⥤ 𝒩} {N : 𝒩} {K : ∀ W, AddSubgroup (∀ n, Abelian.Ext (μ.obj W) N n)}
  {K' : ∀ Z, AddSubgroup (∀ n, Abelian.Ext (μ.obj (L.obj Z)) N n)} {T T' : 𝒲}
  {ψ : ∀ n, Abelian.Ext (μ.obj (L.obj T)) N n} {ψ₀ : ∀ n, Abelian.Ext (μ.obj (L.obj T')) N n}

/-- A family of classes that is universal for the objects `L Z` is universal for all objects when
one universal for all objects lies over an `L T'`. -/
theorem bijOn_gradedPre_of_surjective
    (huniv : ∀ Z, Set.BijOn (fun f : Z ⟶ T => gradedPre (μ.map (L.map f)) ψ) Set.univ
        (K' Z : Set _))
    (hψ : ψ ∈ K' T) (hK : ∀ Z x, x ∈ K' Z ↔ x ∈ K (L.obj Z)) (hψ₀ : ψ₀ ∈ K (L.obj T'))
    (hu : ∀ W, Set.BijOn (fun h : W ⟶ L.obj T' => gradedPre (μ.map h) ψ₀) Set.univ (K W : Set _))
    (hL : Function.Surjective (L.map : (T ⟶ T') → (L.obj T ⟶ L.obj T'))) (W : ℳ) :
    Set.BijOn (fun h : W ⟶ L.obj T => gradedPre (μ.map h) ψ) Set.univ (K W : Set _) := by
  obtain ⟨h, -, hh : gradedPre (μ.map h) ψ₀ = ψ⟩ := (hu (L.obj T)).surjOn ((hK T ψ).1 hψ)
  obtain ⟨g, -, hg : gradedPre (μ.map (L.map g)) ψ = ψ₀⟩ := (huniv T').surjOn ((hK T' ψ₀).2 hψ₀)
  have h₁ : L.map g ≫ h = 𝟙 (L.obj T') := (hu (L.obj T')).injOn trivial trivial <| by
    change gradedPre (μ.map (L.map g ≫ h)) ψ₀ = gradedPre (μ.map (𝟙 (L.obj T'))) ψ₀
    rw [Functor.map_comp, ← gradedPre_gradedPre, hh, hg, μ.map_id, gradedPre_id]
  obtain ⟨f, rfl⟩ := hL h
  have h₂ : f ≫ g = 𝟙 T := (huniv T).injOn trivial trivial <| by
    change gradedPre (μ.map (L.map (f ≫ g))) ψ = gradedPre (μ.map (L.map (𝟙 T))) ψ
    rw [L.map_comp, μ.map_comp, ← gradedPre_gradedPre, hg, hh, L.map_id, μ.map_id, gradedPre_id]
  have h₃ : L.map f ≫ L.map g = 𝟙 (L.obj T) := by rw [← L.map_comp, h₂, L.map_id]
  have hx : ∀ x : W ⟶ L.obj T,
      gradedPre (μ.map (x ≫ L.map f)) ψ₀ = gradedPre (μ.map x) ψ := fun x => by
    rw [μ.map_comp, ← gradedPre_gradedPre, hh]
  refine ⟨fun x _ => ?_, fun x _ y _ hxy => ?_, fun z hz => ?_⟩
  · change gradedPre (μ.map x) ψ ∈ K W
    rw [← hx x]
    exact (hu W).mapsTo trivial
  · have hxy' : x ≫ L.map f = y ≫ L.map f :=
      (hu W).injOn trivial trivial ((hx x).trans (Eq.trans hxy (hx y).symm))
    calc x = (x ≫ L.map f) ≫ L.map g := by rw [Category.assoc, h₃, Category.comp_id]
      _ = (y ≫ L.map f) ≫ L.map g := by rw [hxy']
      _ = y := by rw [Category.assoc, h₃, Category.comp_id]
  · obtain ⟨x, -, hxz⟩ := (hu W).surjOn hz
    refine ⟨x ≫ L.map g, trivial, (hx (x ≫ L.map g)).symm.trans ?_⟩
    rw [Category.assoc, h₁, Category.comp_id]
    exact hxz

variable {𝒟 ℰ ℱ : Type*} [Category* 𝒟] [Category* ℰ] [Category* ℱ] {P : ObjectProperty ℳ}
  {Q : ObjectProperty 𝒟}

omit [Abelian 𝒩] [HasExt.{u} 𝒩] in
/-- A functor bijective on morphisms stays surjective on a full subcategory. -/
theorem surjective_map_of_eq {F : ℳ ⥤ 𝒩} {L : P.FullSubcategory ⥤ 𝒩} (hL : L = P.ι ⋙ F)
    {X Y : P.FullSubcategory} (hF : Function.Bijective (F.map : (X.obj ⟶ Y.obj) → _)) :
    Function.Surjective (L.map : (X ⟶ Y) → _) := by
  subst hL
  exact fun h => let ⟨f, hf⟩ := hF.2 h; ⟨ObjectProperty.homMk f, hf⟩

omit [Abelian 𝒩] [HasExt.{u} 𝒩] in
/-- The values of a functor on a full subcategory. -/
theorem obj_eq_of_eq {F : ℳ ⥤ 𝒩} {L : P.FullSubcategory ⥤ 𝒩} (hL : L = P.ι ⋙ F) {X : ℳ}
    (hX : P X) : F.obj X = L.obj ⟨X, hX⟩ := by
  subst hL
  rfl

omit [Abelian 𝒩] [HasExt.{u} 𝒩] in
/-- The values of a functor of two variables on full subcategories. -/
theorem obj_obj_eq_of_eq {E : ℰ ⥤ ℱ ⥤ 𝒩} {F : ℳ ⥤ ℰ} {L : P.FullSubcategory ⥤ ℰ}
    {G : 𝒟 ⥤ ℱ} {M : Q.FullSubcategory ⥤ ℱ} (hL : L = P.ι ⋙ F) (hM : M = Q.ι ⋙ G)
    (X : P.FullSubcategory) (Y : Q.FullSubcategory) :
    (E.obj (F.obj X.obj)).obj (G.obj Y.obj) = (E.obj (L.obj X)).obj (M.obj Y) := by
  subst hL hM
  rfl

end General

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt smooth_prod
  smooth_graphComp

/-- `exists_universal_codimensionClasses` for modules in another spelling. -/
theorem exists_universal_codimensionClasses_of_eq {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
    [CompactSpace X.left]
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    (f : X ⟶ Y) [Smooth f.left] (δ : ℕ)
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {V V' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hge : ((directImage f).obj ((singleFunctor _ 0).obj N)).IsGE (-(δ : ℤ)))
    (hle : ∃ b : ℤ, ((directImage f).obj ((singleFunctor _ 0).obj N)).IsLE b)
    (e : Nonempty ((homologyFunctor _ (-(δ : ℤ))).obj
      ((directImage f).obj ((singleFunctor _ 0).obj N)) ≅ V)) (hN : N = N') (hV : V = V') :
    ∃ ψ ∈ codimensionClasses f δ V' N', ∀ W,
      Set.BijOn (fun g : W ⟶ V' => gradedPre ((modulePullback f).map g) ψ) Set.univ
        (codimensionClasses f δ W N' : Set _) := by
  subst hN hV
  obtain ⟨b, hb⟩ := hle
  obtain ⟨e⟩ := e
  exact exists_universal_codimensionClasses f δ N V (b := b) e.symm

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H Λ} (hG : HopfAlgebra.IsReductive k H)
  [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {a b c : ℕ}

set_option maxHeartbeats 800000 in
-- the pairs of graphs as a variety and as a product are compared by unfolding
omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The image of two holonomic lifts is bounded above. -/
theorem exists_isLE_directImage_liftProduct
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B) :
    ∃ m : ℤ, ((directImage (graphComp ρ a b c)).obj
      ((singleFunctor _ 0).obj (liftProduct ρ a b c A B))).IsLE m :=
  exists_isLE_directImage_single (graphComp ρ a b c) (compositionPairs ρ a b c).property
    (smoothSeparated_graphAmbient ρ a c)
    (isHolonomicDModule_liftProduct ρ hA hB)

set_option maxHeartbeats 800000 in
-- products of lifts are compared by unfolding
include hG in
/-- **A class universal on windows represents the classes by codimension for all modules.** -/
theorem bijOn_gradedPre_codimensionClasses_of_windows (hab : a ≤ b) (hbc : b ≤ c)
    (A : (windowModules ρ P b c).FullSubcategory) (B : (windowModules ρ P a b).FullSubcategory)
    (T : (windowModules ρ P a c).FullSubcategory)
    {ψ : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((moduleWindowLift ρ P a c).obj T))
        (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj A)).obj ((moduleWindowLift ρ P a b).obj B)) n}
    (hψ : ψ ∈ windowKinds ρ P T A B)
    (huniv : ∀ Z : (windowModules ρ P a c).FullSubcategory, Set.BijOn
      (fun f : Z ⟶ T => gradedPre
        ((modulePullback (graphComp ρ a b c)).map ((moduleWindowLift ρ P a c).map f)) ψ)
      Set.univ (windowKinds ρ P Z A B : Set _))
    (W : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c))) :
    Set.BijOn (fun h : W ⟶ (moduleWindowLift ρ P a c).obj T =>
        gradedPre ((modulePullback (graphComp ρ a b c)).map h) ψ) Set.univ
      (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b)) W
        (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj A)).obj ((moduleWindowLift ρ P a b).obj B)) : Set _) := by
  have hac : a ≤ c := hab.trans hbc
  obtain ⟨T₀, hT₀, ⟨e⟩⟩ := exists_windowModules_graphLift_iso_productImage hG hab hbc A.property
    B.property (-(jetsDimension k H (2 * b) : ℤ))
  have := compactSpace_prod (graphAmbient ρ b c) (graphAmbient ρ a b)
  obtain ⟨ψ₀, hψ₀, hu⟩ := exists_universal_codimensionClasses_of_eq (graphComp ρ a b c)
    (jetsDimension k H (2 * b)) (N := liftProduct ρ a b c A.obj B.obj)
    (V := (graphLift ρ a c).obj T₀) (V' := (moduleWindowLift ρ P a c).obj ⟨T₀, hT₀⟩)
    (N' := ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
      ((moduleWindowLift ρ P b c).obj A)).obj ((moduleWindowLift ρ P a b).obj B))
    (isGE_directImage_graphComp_windows hG hab hbc A.property B.property)
    (exists_isLE_directImage_liftProduct A.property.1.1 B.property.1.1) ⟨e⟩
    (obj_obj_eq_of_eq rfl rfl A B) (obj_eq_of_eq rfl hT₀)
  have hL : Function.Surjective ((moduleWindowLift ρ P a c).map : (T ⟶ ⟨T₀, hT₀⟩) → _) := by
    clear hψ₀ hu huniv e
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
    have hz := T.property.2.1.isZeroOn_boundedPoints_compl
    rw [Nat.add_sub_cancel_left] at hz
    have hz' := hT₀.2.1.isZeroOn_boundedPoints_compl
    rw [Nat.add_sub_cancel_left] at hz'
    exact surjective_map_of_eq rfl
        (bijective_graphLift_map hG P ρ ⟨T.property.1.1, hz⟩ ⟨hT₀.1.1, hz'⟩)
  exact bijOn_gradedPre_of_surjective (L := moduleWindowLift ρ P a c)
    (μ := modulePullback (graphComp ρ a b c))
    (N := ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
      ((moduleWindowLift ρ P b c).obj A)).obj ((moduleWindowLift ρ P a b).obj B))
    (K := fun W => codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b)) W _)
    (K' := fun Z => windowKinds ρ P Z A B) (T := T) (T' := ⟨T₀, hT₀⟩) (ψ := ψ) (ψ₀ := ψ₀)
    huniv hψ (fun _ _ => mem_windowKinds_iff) hψ₀ hu hL W

end SatakePackage.LanglandsSatake

end
