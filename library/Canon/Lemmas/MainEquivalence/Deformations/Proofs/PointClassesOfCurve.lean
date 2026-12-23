import Canon.Lemmas.MainEquivalence.Deformations.Proofs.CurveFunctionals
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinProperties

/-!
# Classes of degree two of a curve come from one point

Let `S` be a prestack that is contractible over all algebras, `X` a smooth projective curve and `z`
a point of `X`.  By duality the maps from a vector bundle on `S × X_dR` to the sheaf `k[2]` are
functionals on its sections, which are determined at `z`.  So all these maps come from the Gysin map
at `z`.  Over a first-order thickening of `S` in degree two, this map gives the classes of all
representations.

## Main results

* `SatakeTheory.MainEquivalence.IsPointGysin.exists_comp_eq`: maps to `k[2]`.
* `SatakeTheory.MainEquivalence.IsPointGysin.exists_forall_givesClassOver`: classes of
  representations.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
  AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  SatakeTheory.Tori
open SatakeTheory.CoarseFunctor hiding toColours
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

namespace CategoryTheory

/-- **Duality gives all maps**: if the functionals on the maps `E ⟶ L` are given by sections of `E`,
and the values of sections have retractions, all these maps factor through `γ`. -/
theorem exists_comp_map_eq_of_functionals {k : Type*} [Field k] {C D : Type*} [Category* C]
    [Category* D] [MonoidalCategory C] [MonoidalCategory D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] (a : C ⥤ D) [a.Additive] [a.Linear k] {E : D} {W ℓ L : C}
    {γ : E ⟶ a.obj (W ⊗ ℓ)} {t : (𝟙_ D ⟶ E) → (𝟙_ C ⟶ W)} {c : 𝟙_ D ⟶ a.obj ℓ}
    (hγ : ∀ s, s ≫ γ = c ≫ a.map ((λ_ ℓ).inv ≫ t s ▷ ℓ))
    (ht : ∀ s, s ≠ 0 → ∃ r, t s ≫ r = 𝟙 _) {φ : ℓ ⟶ L}
    {ν : Module.Dual k (𝟙_ D ⟶ a.obj L)} (hc : ν (c ≫ a.map φ) ≠ 0)
    (hν : ∀ A : Module.Dual k (E ⟶ a.obj L), ∃ s, ∀ κ, A κ = ν (s ≫ κ)) (κ : E ⟶ a.obj L) :
    ∃ e, γ ≫ a.map e = κ := by
  by_contra h
  obtain ⟨A, hA, hA'⟩ := Submodule.exists_le_ker_of_notMem (p := LinearMap.range
    (Linear.leftComp k (a.obj L) γ ∘ₗ a.mapLinearMap k (X := W ⊗ ℓ) (Y := L))) (v := κ) h
  obtain ⟨s, hs⟩ := hν A
  have hs₀ : s ≠ 0 := fun h₀ => hA (by rw [hs, h₀, Limits.zero_comp, map_zero])
  obtain ⟨r, hr⟩ := ht s hs₀
  refine hc ?_
  have h₁ : A (γ ≫ a.map (r ▷ ℓ ≫ (λ_ ℓ).hom ≫ φ)) = 0 := hA' ⟨_, rfl⟩
  rw [hs, ← Category.assoc, hγ, Category.assoc, ← a.map_comp] at h₁
  refine Eq.trans ?_ h₁
  congr 3
  rw [Category.assoc, ← comp_whiskerRight_assoc, hr, id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id_assoc]

/-- Maps that factor through the image of `γ` along a composite. -/
theorem exists_map_comp_eq_of_comp {A A' B B' D D' : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] [Category* D] [Category* D'] {K : A ⥤ A'} {K' : B ⥤ B'}
    {K'' : D ⥤ D'} {F : A ⥤ B} {F' : B ⥤ D} {J : A' ⥤ B'} {I : B' ⥤ D'} {G : A ⥤ D} {P : A' ⥤ D'}
    (hG : F ⋙ F' = G) (hP : J ⋙ I = P) {M : A'} {t : A} {t' L : D} {γ : M ⟶ K.obj t}
    {s : J.obj (K.obj t) ⟶ K'.obj (F.obj t)} (hs : ∃ h, s = eqToHom h)
    {s' : I.obj (K'.obj (F.obj t)) ⟶ K''.obj (F'.obj (F.obj t))} (hs' : ∃ h, s' = eqToHom h)
    {h : P.obj (K.obj t) = K''.obj (G.obj t)} {p : G.obj t ⟶ t'}
    (H : ∀ κ : P.obj M ⟶ K''.obj L, ∃ e : t' ⟶ L,
      (P.map γ ≫ eqToHom h ≫ K''.map p) ≫ K''.map e = κ) (a : (J ⋙ I).obj M ⟶ K''.obj L) :
    ∃ κ : (F ⋙ F').obj t ⟶ L, (J ⋙ I).map γ ≫ I.map s ≫ s' ≫ K''.map κ = a := by
  subst hG hP
  obtain ⟨_, rfl⟩ := hs
  obtain ⟨_, rfl⟩ := hs'
  obtain ⟨e, he⟩ := H a
  exact ⟨p ≫ e, by simp [← he, eqToHom_map]⟩

end CategoryTheory

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours linear_pullbackColourMap commShiftToColours
  SplitThickening.pushLax SplitThickening.pushProdLax

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section Thickenings

variable {O Z Y : Prestack k} (D : SplitThickening hm O) (f : O ⟶ Z)

/-- Maps to the degree of a product come from maps of coefficients if they factor through the
inverse image of `γ` to the closed subspace. -/
theorem SplitThickening.exists_coefficients_of_forall {M : ColoursQCoh hm (prod Z Y)}
    {t : ColoursQCoh hm Z} {γ : M ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj t}
    {t' : ColoursQCoh hm D.closed} {p : (pullbackColourMap hm (D.incl ≫ f)).obj t ⟶ t'}
    {h : (pullbackColourMap hm (prod.map (D.incl ≫ f) (𝟙 Y))).obj
      ((pullbackColourMap hm (prod.fst Z Y)).obj t) = (pullbackColourMap hm
        (prod.fst D.closed Y)).obj ((pullbackColourMap hm (D.incl ≫ f)).obj t)}
    (H : ∀ κ : (pullbackColourMap hm (prod.map (D.incl ≫ f) (𝟙 Y))).obj M ⟶
      (pullbackColourMap hm (prod.fst D.closed Y)).obj D.triangle.degree,
        ∃ e : t' ⟶ D.triangle.degree, ((pullbackColourMap hm (prod.map (D.incl ≫ f) (𝟙 Y))).map γ ≫
          eqToHom h ≫ (pullbackColourMap hm (prod.fst D.closed Y)).map p) ≫
            (pullbackColourMap hm (prod.fst D.closed Y)).map e = κ)
    (a : (pullbackColourMap hm (prod.map f (𝟙 Y)) ⋙ pullbackColourMap hm (D.inclProd Y)).obj M ⟶
      (D.triangleProd Y).degree) :
    ∃ κ, (pullbackColourMap hm (prod.map f (𝟙 Y)) ⋙ pullbackColourMap hm (D.inclProd Y)).map γ ≫
      D.coefficients f κ Y = a := by
  have hP : D.inclProd Y ≫ prod.map f (𝟙 Y) = prod.map (D.incl ≫ f) (𝟙 Y) := by
    rw [prodMap_comp_prodMap, Category.id_comp]
  obtain ⟨κ, hκ⟩ := exists_map_comp_eq_of_comp (K := pullbackColourMap hm (prod.fst Z Y))
    (K' := pullbackColourMap hm (prod.fst O Y)) (K'' := pullbackColourMap hm (prod.fst D.closed Y))
    (F := pullbackColourMap hm f) (F' := pullbackColourMap hm D.incl)
    (J := pullbackColourMap hm (prod.map f (𝟙 Y))) (I := pullbackColourMap hm (D.inclProd Y))
    (pullbackColourMap_comp hm rfl) (pullbackColourMap_comp hm hP)
    (s := (pullbackSquare hm (prod.map_fst f (𝟙 Y)).symm).hom.app t)
    (s' := (D.square Y).hom.app ((pullbackColourMap hm f).obj t))
    (pullbackSquare_hom_app hm (prod.map_fst f (𝟙 Y)).symm t)
    (pullbackSquare_hom_app hm (prod.map_fst D.incl (𝟙 Y)).symm ((pullbackColourMap hm f).obj t))
    H (a ≫ (D.degreeIso Y).inv)
  refine ⟨κ, ?_⟩
  rw [← cancel_mono (D.degreeIso Y).inv, ← hκ]
  simp [SplitThickening.coefficients]

/-- **One map of coefficients gives the classes of all representations**, if all maps to the degree
factor through the inverse image of `γ`. -/
theorem SplitThickening.exists_givesClassOver_of_forall [IsAlgClosed k] {B : Type*} [Category* B]
    [Abelian B] [Linear k B] [TensorCat.IsSemisimple B] [∀ M N : B, Module.Finite k (M ⟶ N)]
    [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
    (hB : ∀ M : B, ∃ M', Nonempty (ExactPairing M M')) {V : B ⥤ ColoursQCoh hm (prod Z Y)}
    [V.Braided] [V.Additive] {Q V₀ V₀' : B} [ExactPairing V₀ V₀'] {w : ∀ U, U ⟶ U ⊗ Q}
    {j : Q ⟶ V₀' ⊗ V₀} (h : ∀ (S : B) (θ : NaturalDerivation (𝟭 B) S) (U : B),
      θ.app U = w U ≫ U ◁ (j ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀)))
    {t : ColoursQCoh hm Z} {γ : V.obj Q ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj t}
    (hγ : ∀ a, ∃ κ, (pullbackColourMap hm (prod.map f (𝟙 Y)) ⋙
      pullbackColourMap hm (D.inclProd Y)).map γ ≫ D.coefficients f κ Y = a) :
    ∃ κ, ∀ U, D.GivesClassOver f κ Y (withCoefficients V (w U) γ) := by
  have := fun B A => D.isIso_projectionMap_prod Y B A
  obtain ⟨a, ha⟩ := exists_givesClass (T := D.triangleProd Y) (R := D.constants Y)
    (J := pullbackColourMap hm (prod.map f (𝟙 Y))) (D.isDerivation_triangleProd Y) (k := k) hB h
    (W := V)
  obtain ⟨κ, hκ⟩ := hγ a
  exact ⟨κ, fun U => ha hκ U⟩

end Thickenings

variable {X : Over (Spec (CommRingCat.of k))} {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
  {G : sheafColours (tuplesDeRham X PUnit.{u + 1})} {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G}
  {χ : G ⟶ (constantColour _).obj ℓ}

variable (hz : IsPointClass z τ χ)

include hz

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **The Gysin map at a point of a curve gives all maps** of degree two from a vector bundle to the
base, over a contractible prestack. -/
theorem IsPointGysin.exists_comp_eq {S : Prestack k} (hS : IsPointwiseEquivalence (toPoint S))
    {E : ColoursQCoh hm (prod S (tuplesDeRham X PUnit.{u + 1}))}
    (hE : toSkeleton E ∈ bundleClasses (prod S (tuplesDeRham X PUnit.{u + 1})))
    {γ : E ⟶ (LanglandsSpectral.colourPullback (prod.fst S _)).obj (pointCoefficients z ℓ E)}
    (hγ : IsPointGysin z τ χ γ) {L : ColoursQCoh hm S}
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))
    (i : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧)) (κ : E ⟶ (pullbackColourMap hm (prod.fst S _)).obj L) :
    ∃ e : pointCoefficients z ℓ E ⟶ L, γ ≫ (pullbackColourMap hm (prod.fst S _)).map e = κ := by
  obtain ⟨ν, hν₀, hν⟩ := exists_curveFunctional X hS i
  obtain ⟨i⟩ := i
  obtain ⟨φ⟩ := nonempty_constantColour_iso_shift (hm := hm) S hℓ
  let a : ColoursQCoh hm S ⥤ ColoursQCoh hm (prod S (tuplesDeRham X PUnit.{u + 1})) :=
    pullbackColourMap hm (prod.fst S _)
  have hc : ν (pointClass hm S τ χ ≫ a.map (φ ≪≫ i.symm).hom) ≠ 0 := fun h =>
    hz.pointClass_ne_zero hS (Limits.zero_of_comp_mono (a.map (φ ≪≫ i.symm).hom) (hν₀ _ h))
  have hν' (A : Module.Dual k (E ⟶ a.obj L)) : ∃ s, ∀ κ, A κ = ν (s ≫ κ) := by
    obtain ⟨-, o, o', ⟨_⟩, ho, -⟩ := hE
    obtain ⟨e⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ho
    have : ExactPairing E o' := exactPairingCongrLeft e.symm
    exact hν E o' A
  let P := pullbackColourMap hm (pointSection S z)
  refine exists_comp_map_eq_of_functionals a (γ := γ) (φ := (φ ≪≫ i.symm).hom)
    (t := fun s => Functor.LaxMonoidal.ε P ≫ P.map s)
    (fun s => (hγ.comp_section hz s).trans (Category.assoc _ _ _).symm) (fun s hs => ?_) hc hν' κ
  have := isSplitMono_of_isPointwiseEquivalence hS (f := Functor.LaxMonoidal.ε P ≫ P.map s)
    fun h => hs (eq_of_colourPullback_pointSection hS z hE
      ((Limits.zero_of_epi_comp (Functor.LaxMonoidal.ε P) h).trans (P.map_zero _ _).symm))
  exact ⟨retraction _, IsSplitMono.id _⟩

/-- **The classes of all representations** over a first-order thickening of a contractible prestack
in degree two come from the Gysin map at a point of the curve. -/
theorem IsPointGysin.exists_forall_givesClassOver {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] [TensorCat.IsSemisimple (FDComod.{u, u} k Hd)] {W : Prestack k}
    (V : FDComod.{u, u} k Hd ⥤ ColoursQCoh hm W) [V.Braided] [V.Additive]
    (hV : ∀ U, toSkeleton (V.obj U) ∈ bundleClasses W)
    {Q : FDComod.{u, u} k Hd} {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q}
    (hw : w.ReachesLieAlgebra) {γ : (ColourProduct.pointValues X V).obj Q ⟶
      (LanglandsSpectral.colourPullback (forgetTuple X W PUnit)).obj
        (pointCoefficients z ℓ ((ColourProduct.pointValues X V).obj Q))}
    (hγ : IsPointGysin z τ χ γ) {O : Prestack k} (D : SplitThickening hm O)
    (hD : IsPointwiseEquivalence (toPoint D.closed))
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))
    (i : Nonempty (D.triangle.degree ≅ (𝟙_ _)⟦(2 : ℤ)⟧)) (f : O ⟶ localSystems X W) :
    ∃ κ : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj _ ⟶ D.triangle.degree,
      ∀ U, D.GivesClassOver f κ (tuplesDeRham X PUnit)
        (withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) := by
  obtain ⟨V₀, V₀', _, j, hj⟩ := hw.exists_eq_comp_contract
  have : (V ⋙ pullbackColourMap hm
      (restrictToTuple X W PUnit ≫ entryValue X W PUnit.unit)).Additive := inferInstance
  have (M N : FDComod.{u, u} k Hd) : Module.Finite k (M ⟶ N) :=
    inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
  refine D.exists_givesClassOver_of_forall f (Y := tuplesDeRham X PUnit)
    (V := V ⋙ pullbackColourMap hm (restrictToTuple X W PUnit ≫ entryValue X W PUnit.unit))
    (w := w.app) (j := j)
    (fun M => (exists_exactPairing_dual (k := k) (H := Hd) M).imp fun _ h => ⟨h.choose⟩) hj
    (γ := γ) fun a => ?_
  have H := (hγ.baseChange (D.incl ≫ f)).exists_comp_eq (hm := hm) hz hD
    (toSkeleton_mem_bundleClasses _ (toSkeleton_mem_bundleClasses _ (hV Q))) hℓ i
  exact D.exists_coefficients_of_forall f H a

end SatakeTheory.MainEquivalence

end
