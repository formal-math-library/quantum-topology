import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.HorizontalSectionsAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.UnderlyingSheaves
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.UnitImages
import Canon.Lemmas.MainEquivalence.HorizontalSections.StructureMapIso

/-!
# Functions on horizontal sections

Let `X` be a smooth proper connected curve, `S` a prestack and `q` an affine left fibration over
`S × X_dR`.  The functions on horizontal sections of `q` are the homology, over the Ran space of
`X`, of the functions on sections of `q` near finite subsets.  The universal arrow is the
restriction of functions: pulled back to the horizontal sections and evaluated there, it is the
value of functions at the restricted section.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `MainEquivalence.exists_isUniversalArrowTo_of_bijective_lifts`: a left fibration over `S` with the
  lifts of an affine family over `S × Ran X`.
* `MainEquivalence.exists_isUniversalArrowTo_restriction`: horizontal sections.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory Simplicial SSet Opposite
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open InfinityCat.sectionsAt (cylinder cylinder_map homMk_comp_eqToHom_of_prism)
open SatakeTheory.CoarseFunctor (couniversal_iff_of_equivalences)
open SatakeTheory.MainEquivalence (pullImage restrictImage exists_isUniversalArrowTo_of_isDirectImage)
open SSet.Truncated (HomotopyCategory)

noncomputable section

/-- An equation with identifications of objects only depends on the arrows up to such. -/
theorem CategoryTheory.comp_eqToHom_congr {D : Type*} [Category* D]
    {x₁ x₂ x₃ x₄ y₁ y₂ x₁' x₂' x₃' x₄' y₁' y₂' : D} {f : x₁ ⟶ x₂} {g : x₃ ⟶ x₄} {h : y₁ ⟶ y₂}
    {f' : x₁' ⟶ x₂'} {g' : x₃' ⟶ x₄'} {h' : y₁' ⟶ y₂'} (e₁ : x₁ = x₁') (e₂ : x₂ = x₂')
    (e₃ : x₃ = x₃') (e₄ : x₄ = x₄') (e₅ : y₁ = y₁') (e₆ : y₂ = y₂') (hf : HEq f f') (hg : HEq g g')
    (hh : HEq h h') {h₁ : x₂' = x₃'} {h₂ : x₄' = y₂'} {h₃ : x₁' = y₁'}
    (H : f' ≫ eqToHom h₁ ≫ g' ≫ eqToHom h₂ = eqToHom h₃ ≫ h') :
    f ≫ eqToHom (e₂.trans (h₁.trans e₃.symm)) ≫ g ≫ eqToHom (e₄.trans (h₂.trans e₆.symm)) =
      eqToHom (e₁.trans (h₃.trans e₅.symm)) ≫ h := by
  subst e₁ e₂ e₃ e₄ e₅ e₆ hf hg hh
  exact H

namespace MainEquivalence

section

variable {k : Type u} [Field k] [CharZero k]

/-- Sheaves as objects of the monoidal homotopy category. -/
abbrev toColours (Y : Prestack k) : sheafCat Y ⥤ sheafColours Y :=
  underlyingToColours (sheafTensor Y)

variable {S S' Y Y' Z : Prestack k} {p : S' ⟶ S} {p' : Y' ⟶ Y} {π : Y ⟶ S} {g : Y' ⟶ S'}
  (w : p' ≫ π = g ≫ p) {r : Z ⟶ S'} {c : Y' ⟶ Z} (hc : c ≫ r = g)

/-- Restriction of functions as a universal arrow, from homotopy categories of sheaves. -/
theorem exists_isUniversalArrowTo_of_couniversal [(colourPullback p').Full]
    [(colourPullback p').Faithful] {B : sheafCat S'} {C : sheafCat S}
    {N : sheafCat Y} {N' : sheafCat Z} {b : (sheafFunctor r).obj B ⟶ N'}
    (hb : ∀ L, Function.Bijective fun f : L ⟶ B => (sheafFunctor r).map f ≫ b)
    {a : (sheafFunctor π).obj C ⟶ N}
    (ha : ∀ L, Function.Bijective fun f : L ⟶ C => (sheafFunctor π).map f ≫ a)
    {e : B ⟶ (sheafFunctor p).obj C} (he : (sheafFunctor p).IsUniversalArrowTo e)
    (i : Nonempty ((toColours Z).obj N' ≅ 𝟙_ (sheafColours Z)))
    (h₁ : (sheafFunctor g).obj ((sheafFunctor p).obj C) =
      (sheafFunctor p').obj ((sheafFunctor π).obj C))
    (h₂ : (sheafFunctor p').obj N = (sheafFunctor c).obj N')
    (h₃ : (sheafFunctor g).obj B = (sheafFunctor c).obj ((sheafFunctor r).obj B))
    (H : (sheafFunctor g).map e ≫ eqToHom h₁ ≫ (sheafFunctor p').map a ≫ eqToHom h₂ =
      eqToHom h₃ ≫ (sheafFunctor c).map b)
    {R : sheafColours Z ⥤ sheafColours S'} (adj : colourPullback r ⊣ R)
    {Q : sheafColours Y ⥤ sheafColours S} (adjq : colourPullback π ⊣ Q) :
    ∃ η : R.obj (𝟙_ _) ⟶ (colourPullback p).obj (Q.obj (𝟙_ _)),
      (colourPullback p).IsUniversalArrowTo η ∧
        (colourPullback g).map η ≫ pullImage w (adjq.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback p') =
          restrictImage hc (adj.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback c) := by
  obtain ⟨i⟩ := i
  have hT (Y : Prestack k) : (toColours Y).IsEquivalence := isEquivalence_underlyingToColours _
  have := hT Y
  have := hT S
  have := hT S'
  have := hT Z
  let κ {U V : Prestack k} (φ : U ⟶ V) :
      toColours V ⋙ colourPullback φ ≅ sheafFunctor φ ⋙ toColours U :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  have hκ {U V : Prestack k} (φ : U ⟶ V) (M : sheafCat V) :
    (colourPullback φ).obj ((toColours V).obj M) =
      (toColours U).obj ((sheafFunctor φ).obj M) := rfl
  have hκ₁ {U V : Prestack k} (φ : U ⟶ V) (M : sheafCat V) : (κ φ).hom.app M = eqToHom (hκ φ M) :=
    rfl
  have hκ₂ {U V : Prestack k} (φ : U ⟶ V) (M : sheafCat V) :
      (κ φ).inv.app M = eqToHom (hκ φ M).symm :=
    rfl
  have hκ₃ {U V : Prestack k} (φ : U ⟶ V) {M N : sheafCat V} (f : M ⟶ N) :
      (colourPullback φ).map ((toColours V).map f) = eqToHom (hκ φ M) ≫
        (toColours U).map ((sheafFunctor φ).map f) ≫ eqToHom (hκ φ N).symm := by
    rw [← hκ₂, ← hκ₁]
    exact (cancel_mono ((κ φ).hom.app N)).1 (((κ φ).hom.naturality f).trans (by simp))
  have h : (colourPullback p').obj ((toColours Y).obj N) =
    (colourPullback c).obj ((toColours Z).obj N') :=
      (hκ p' N).trans ((congrArg (toColours Y').obj h₂).trans (hκ c N').symm)
  refine exists_isUniversalArrowTo_of_isDirectImage w hc
    ((couniversal_iff_of_equivalences (κ r) b).2 hb)
    ((couniversal_iff_of_equivalences (κ π) a).2 ha)
    ((Functor.IsUniversalArrowTo.map_equivalence_iff (κ p).symm e).2 he) i h ?_ adj adjq
  have H' := congrArg (eqToHom (hκ g B) ≫ (toColours Y').map · ≫ eqToHom (hκ c N').symm) H
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_trans_assoc] at H'
  simp only [Iso.symm_hom, hκ₁, hκ₂, hκ₃, pullImage, restrictImage, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact H'

/-- **Restriction of functions as a universal arrow**, from a prism of algebras. -/
theorem exists_isUniversalArrowTo_of_algebras [(colourPullback p').Full]
    [(colourPullback p').Faithful] {b : (algebraSections S') _⦋0⦌} {C : (algebraSections S) _⦋0⦌}
    {N : (algebraSections Y) _⦋0⦌} {N' : (algebraSections Z) _⦋0⦌}
    (hN : (restrictAlgebras p').app _ N = (restrictAlgebras c).app _ N')
    (i : Nonempty (colourAt (sheafTensor Z) ((familySheaf Z).app _ N') ≅ 𝟙_ (sheafColours Z)))
    {e : Edge b ((restrictAlgebras p).app _ C)}
    (he : (sheafFunctor p).IsUniversalArrowTo (N := sheafObject ((familySheaf S).app _ C))
      (sheafHom (sheafTo e)))
    {εC : Edge ((restrictAlgebras π).app _ C) N}
    (hC : ∀ L, Function.Bijective fun f : L ⟶ sheafObject ((familySheaf S).app _ C) =>
      (sheafFunctor π).map f ≫ sheafHom (sheafFrom εC))
    {εB : Edge ((restrictAlgebras r).app _ b) N'}
    (hB : ∀ L, Function.Bijective fun f : L ⟶ sheafObject ((familySheaf S').app _ b) =>
      (sheafFunctor r).map f ≫ sheafHom (sheafFrom εB))
    (P : (dgPoints Y' : SSet.{u + 1}) ⊗ Δ[2] ⟶ (algebraFamily k : SSet.{u + 1}))
    (hP : P ≫ algebraFamilyProj k = CartesianMonoidalCategory.fst _ _ ≫ dgPoints.algebra _)
    (hP₂ : _ ◁ stdSimplex.δ 2 ≫ P = dgPointsMap g ▷ Δ[1] ≫ cylinder e)
    (hP₀ : _ ◁ stdSimplex.δ 0 ≫ P = dgPointsMap p' ▷ Δ[1] ≫ cylinder εC)
    (hP₁ : _ ◁ stdSimplex.δ 1 ≫ P = dgPointsMap c ▷ Δ[1] ≫ cylinder εB)
    {R : sheafColours Z ⥤ sheafColours S'} (adj : colourPullback r ⊣ R)
    {Q : sheafColours Y ⥤ sheafColours S} (adjq : colourPullback π ⊣ Q) :
    ∃ η : R.obj (𝟙_ _) ⟶ (colourPullback p).obj (Q.obj (𝟙_ _)),
      (colourPullback p).IsUniversalArrowTo η ∧
        (colourPullback g).map η ≫ pullImage w (adjq.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback p') =
          restrictImage hc (adj.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback c) := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Y' ▷ NFin.{u + 1})
      (NFin.pt 1) : SSet.{u + 1}) := (underlyingQCat (sheafTensor Y')).property
  have h₁ : (sheafMap g).app _ ((sheafMap p).app _ ((familySheaf S).app _ C)) =
      (sheafMap p').app _ ((sheafMap π).app _ ((familySheaf S).app _ C)) :=
    (underlyingPullback_app_of_eq w _).symm
  have h₂ : (sheafMap p').app _ ((familySheaf Y).app _ N) =
      (sheafMap c).app _ ((familySheaf Z).app _ N') :=
    (app_square (restrictAlgebras_familySheaf p') N).symm.trans
      ((congrArg _ hN).trans (app_square (restrictAlgebras_familySheaf c) N'))
  have h₃ : (sheafMap g).app _ ((familySheaf S').app _ b) =
      (sheafMap c).app _ ((sheafMap r).app _ ((familySheaf S').app _ b)) := by
    subst hc
    exact app_comp (DerivedGeometry.Prestack.underlyingPullback_comp c r) _
  have hcyl {U V : Prestack k} (φ : U ⟶ V)
      {x y : (underlying (sheafTensor V).proj : SSet.{u + 1}) _⦋0⦌} (d : Edge x y) :
      cylinder (q := moduleFamilyProj k) (G := dgPoints.algebra U ▷ NFin.{u + 1}) (t := NFin.pt 1)
        (d.map (sheafMap φ)) = dgPointsMap φ ▷ Δ[1] ≫ cylinder (q := moduleFamilyProj k)
          (G := dgPoints.algebra V ▷ NFin.{u + 1}) (t := NFin.pt 1) d :=
    cylinder_map (RanContractible.whiskerLeft_underlyingPullback_family φ) d
  have key {A B D M M' : SSet.{u + 1}} {d : A ⟶ B} {P : B ⟶ M} {f : M ⟶ M'} {x : A ⟶ D}
      {y : D ⟶ M} {z : A ⟶ M'} (h : d ≫ P = x ≫ y) (h' : z = x ≫ y ≫ f) : d ≫ P ≫ f = z := by
    rw [reassoc_of% h, h']
  have H := homMk_comp_eqToHom_of_prism (q := moduleFamilyProj k)
    (G := dgPoints.algebra Y' ▷ NFin.{u + 1}) (t := NFin.pt 1)
    ((sheafTo e).map (sheafMap g)) ((sheafFrom εC).map (sheafMap p'))
    ((sheafFrom εB).map (sheafMap c)) h₁ h₂ h₃ (P ≫ algebraFamilyForget k)
    ((Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (algebraFamilyForget_comp k)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hP).trans ((Category.assoc _ _ _).trans
        (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (sectionsAtBase_eq Y').symm))))))
    (key hP₂ ((hcyl _ _).trans (congrArg (_ ≫ ·) (cylinder_familySheaf e (sheafTo e) rfl))))
    (key hP₀ ((hcyl _ _).trans (congrArg (_ ≫ ·) (cylinder_familySheaf εC (sheafFrom εC) rfl))))
    (key hP₁ ((hcyl _ _).trans (congrArg (_ ≫ ·) (cylinder_familySheaf εB (sheafFrom εB) rfl))))
  have hm {U V : Prestack k} (φ : U ⟶ V)
      {x y : (underlying (sheafTensor V).proj : SSet.{u + 1}) _⦋0⦌} (d : Edge x y) :
      HEq ((sheafFunctor φ).map (sheafHom d)) (sheafHom (d.map (sheafMap φ))) := HEq.rfl
  have ho {U V : Prestack k} (φ : U ⟶ V)
      (x : (underlying (sheafTensor V).proj : SSet.{u + 1}) _⦋0⦌) :
      (sheafFunctor φ).obj (sheafObject x) = sheafObject ((sheafMap φ).app _ x) := rfl
  exact exists_isUniversalArrowTo_of_couniversal w hc hB hC he i _ _ _
    (comp_eqToHom_congr (ho g _) (ho g _) (ho p' _) (ho p' _) (ho c _) (ho c _) (hm g _) (hm p' _)
      (hm c _) H) adj adjq

end

section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {S Y Z : Prestack k} {π : Y ⟶ S}
  (hπ : SSet.leftFibrations (Hom.points π)) {r : Z ⟶ Prestack.prod S (ranSpace X)}
  (hr : SSet.leftFibrations (Hom.points r)) (ha : IsAffineMorphism (Hom.points r))
  {c : Prestack.prod Y (ranSpace X) ⟶ Z} (hc : c ≫ r = ranChange X π)
  (sq : IsPullback (dgPointsMap (ranBase X Y)) (dgPointsMap (ranChange X π)) (dgPointsMap π)
    (dgPointsMap (ranBase X S)))
  (hl : ∀ {A : SSet.{u + 1}} (z : A ⟶ (dgPoints S : SSet.{u + 1})), SSet.leftFibrations z →
    Function.Bijective (SSet.mapπ₀ (liftsAlong sq (dgPointsMap c)
      ((dgPointsMap_comp c r).symm.trans (congrArg dgPointsMap hc))
      (z' := pullback.snd z (dgPointsMap (ranBase X S)))
      (g := pullback.fst z _) pullback.condition.symm)))
  {R : sheafColours Z ⥤ sheafColours (Prestack.prod S (ranSpace X))} (adj : colourPullback r ⊣ R)
  (hR : IsExtendableSheaf (ranEnlargements S X) (R.obj (𝟙_ _)))

include hπ hr ha hl hR in
/-- **Functions on the family of universal lifts are the homology of the functions**, by
restriction. -/
theorem exists_isUniversalArrowTo_of_bijective_lifts {Q} (adjq : colourPullback π ⊣ Q) :
    ∃ η : R.obj (𝟙_ _) ⟶ (colourPullback (ranBase X S)).obj (Q.obj (𝟙_ _)),
      (colourPullback (ranBase X S)).IsUniversalArrowTo η ∧
        (colourPullback (ranChange X π)).map η ≫
            pullImage (ranChange_fst X π).symm (adjq.counit.app (𝟙_ _)) ≫
              Functor.OplaxMonoidal.η (colourPullback (ranBase X _)) =
          restrictImage hc (adj.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback c) := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFibration_algebraFamilyProj k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgPoints S
  have hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e) :=
    fun _ he => isCartesianEdge_algebraFamilyForget k he
  obtain ⟨a, mA, hmA, hyA, hyA'⟩ := exists_affineDictionary
    (fun _ hB => exists_affine_of_connective hB)
    (fun g => isInvertibleEdge_of_isCartesianEdge_unitAlgebras g) π hπ
    (isAffineMorphism_of_bijective_lifts X hπ hr ha c sq _ hl adj hR)
  obtain ⟨b, mB, hmB, hyB, hyB'⟩ := exists_affineDictionary
    (fun _ hB => exists_affine_of_connective hB)
    (fun g => isInvertibleEdge_of_isCartesianEdge_unitAlgebras g) r hr ha
  obtain ⟨C, e, η, he, hη⟩ := exists_homology_algebra X S r mB hmB hyB hcart adj hR
  have hC := mem_connectiveAlgebras_of_isUniversalArrowTo
    (isUniversallyLeftAdjointable_prodFst_ranSpace X _)
    (connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace X) r mB hmB hyB hcart adj C η hη
  obtain ⟨iB⟩ := nonempty_iso_pushforward_unit r (universalSectionValue_comp b) mB hmB hyB
    hcart adj _ (value_forget_inv _ b)
  have hb := hR.of_iso _ iB.symm
  obtain ⟨m, hm, ⟨P, hP, hP₂, hP₀, hP₁⟩, hbij⟩ :=
    exists_structureMap_bijective_lifts X hπ hr c sq _ hl mB hmB hyB' hb he
  obtain ⟨N, hN, -⟩ := exists_scalars k Y
  obtain ⟨N', hN', i⟩ := exists_scalars k Z
  obtain ⟨εA, hεA⟩ := exists_structureEdge mA hmA (dgPointsMap_algebra π) hN
  obtain ⟨εC, hεC⟩ := exists_structureEdge m hm (dgPointsMap_algebra π) hN
  obtain ⟨εB, hεB⟩ := exists_structureEdge mB hmB (dgPointsMap_algebra r) hN'
  obtain ⟨f, hf, hfε⟩ := exists_isIso_of_bijective_postcomp hp (unitAlgebras_comp_proj k)
    isCoCartesianEdge_unitAlgebras (leftFibrations_dgPointsAlgebra S)
    (leftFibrations_dgPointsMap _ hπ) mA hmA hyA hyA' m hm
    (exists_point_connectiveFamily (fun _ hB => exists_affine_of_connective hB) S C hC) hbij
    (dgPointsMap_algebra π) hN εA hεA εC hεC
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodFst_ranSpace X Y
  have := full_colourPullback (ranBase X Y)
  have := faithful_colourPullback (ranBase X Y)
  exact exists_isUniversalArrowTo_of_algebras (ranChange_fst X π).symm hc
    (sectionsAt.vertex_eq_of_value_eq ((universalSectionValue_restrictAlgebras _ hN).trans
      (universalSectionValue_restrictAlgebras _ hN').symm)) i (isUniversalArrowTo_sheafTo X hb he)
    (bijective_map_comp_sheafFrom_of_isIso (bijective_map_comp_sheafFrom mA hmA hyA hN εA hεA) hf
      hfε)
    (bijective_map_comp_sheafFrom mB hmB hyB hN' εB hεB) P hP hP₂
    (hP₀.trans (congrArg (_ ≫ ·) hεC.symm)) (hP₁.trans (congrArg (_ ≫ ·) hεB.symm)) adj adjq

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {S E : Prestack k} {q : E ⟶ Prestack.prod S (schemeDeRham X)}
  (hq : SSet.leftFibrations (Hom.points q)) (ha : IsAffineMorphism (Hom.points q))

include ha in
/-- **Functions on horizontal sections** are the homology, over the finite subsets of the curve, of
the functions on sections near finite subsets, by restriction. -/
theorem exists_isUniversalArrowTo_restriction {R}
    (adj : colourPullback (ranSectionsBase X q hq) ⊣ R) {Q}
    (adjq : colourPullback (horizontalBase X q hq) ⊣ Q) :
    ∃ η : R.obj (𝟙_ _) ⟶ (colourPullback (ranBase X S)).obj (Q.obj (𝟙_ _)),
      (colourPullback (ranBase X S)).IsUniversalArrowTo η ∧
        (colourPullback (ranChange X (horizontalBase X q hq))).map η ≫
            pullImage (ranChange_fst X (horizontalBase X q hq)).symm (adjq.counit.app (𝟙_ _)) ≫
              Functor.OplaxMonoidal.η (colourPullback (ranBase X _)) =
          restrictImage (ranRestriction_base X q hq) (adj.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback (ranRestriction X q hq)) :=
  have hr := isAffineMorphism_ranSectionsBase hq ha
  exists_isUniversalArrowTo_of_bijective_lifts X (leftFibrations_sectionsBase _ _ q hq)
    (leftFibrations_sectionsBase _ _ q hq) hr (ranRestriction_base X q hq)
    (isPullback_horizontalSections X q hq) (bijective_mapπ₀_liftsAlong_ranRestriction X q hq ha)
    adj (isExtendableSheaf_ranSections X q hq hr adj) adjq

end MainEquivalence

end
