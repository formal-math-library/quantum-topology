import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.StrictSwap
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.InvertiblePart
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FunctionImages

/-!
# Local systems of the general linear group and matrices

Let `L` be the classifying stack of the general linear group and `Z ⟶ L × L` the quotient of the
matrices by pairs of invertible matrices.  The local systems with values in `L` are the part of the
local systems with values in `Z` where the determinant at a point of the curve is invertible.  So
the functions along the diagonal of these local systems are a telescope of multiples of the
functions on the local systems with values in `Z`, and all sheaves are telescopes of direct images.

## Main results

* `MainEquivalence.exists_telescope_of_section`: sheaves as telescopes, for a section.
* `MainEquivalence.IsGeneralLinear.exists_telescope`: the general linear group.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SSet Simplicial InfinityCat MonoidalCategory Pretriangulated Functor.LaxMonoidal
  Functor.OplaxMonoidal HopfAlgebra SatakeTheory Triangulated.CompactThick FDComod BraidRep
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.Tori SatakeTheory.MainEquivalence
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : point k ⟶ schemeDeRham X)
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {L Z : Prestack k} {η : classifyingPoints k H ⟶ L.obj}
  {n : ℕ} {u : Fin n → Fin n → H} {f : Z ⟶ prod L L}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

omit [IsAlgClosed k] in
/-- **Sheaves as telescopes of direct images**, if the functions along a section `i` of two maps `g`
and `g'` are a telescope. -/
theorem exists_telescope_of_section {V Y Z : Prestack k} {i : V ⟶ Z} (hi : HasPerfectFibres i)
    {𝓡 : ColoursQCoh hm Z} {γ : (pullbackColourMap hm i).obj 𝓡 ⟶ 𝟙_ _}
    (hγ : ∀ N, Function.Bijective fun φ : N ⟶ 𝓡 => (pullbackColourMap hm i).map φ ≫ γ)
    {E : ℕ → ColoursQCoh hm Z} {s : ∀ n, E n ⟶ E (n + 1)} {a : _ ⟶ 𝓡} {b : 𝓡 ⟶ _}
    (hE : Triangle.mk (telescopeMap.{u} E s) a b ∈ distTriang (ColoursQCoh hm Z)) {g g' : Z ⟶ Y}
    {r : V ⟶ Y} (hg : i ≫ g = r) (hg' : i ≫ g' = r) (hr : (pullbackColourMap hm r).IsEquivalence)
    {P : ColoursQCoh hm Z ⥤ ColoursQCoh hm Y} (aP : pullbackColourMap hm g ⊣ P)
    (hP : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) P) (N : ColoursQCoh hm Y) :
    ∃ (s' : ∀ n, P.obj (E n ⊗ (pullbackColourMap hm g').obj N) ⟶
        P.obj (E (n + 1) ⊗ (pullbackColourMap hm g').obj N)) (a' : _ ⟶ N) (b' : _ ⟶ _),
      Triangle.mk (telescopeMap.{u} (fun n => P.obj (E n ⊗ (pullbackColourMap hm g').obj N)) s') a'
        b' ∈ distTriang (ColoursQCoh hm Y) := by
  let e := (pullbackColourMap hm r).asEquivalence
  obtain ⟨c, -, hc⟩ := exists_telescope_directImages hi hγ hE aP hP hg e.toAdjunction
  obtain ⟨b', hb⟩ := hc ((pullbackColourMap hm g').obj N)
  let z := (pullbackColourMapOfEq hm hg').symm.app N
  exact ⟨_, _, exists_telescope_of_iso hb (fun n => Iso.refl _)
    (fun n => (Category.comp_id _).trans (Category.id_comp _).symm)
      (e.inverse.mapIso z ≪≫ e.unitIso.symm.app N)⟩

/-- **Sheaves on the local systems of the general linear group** are telescopes of direct images. -/
theorem IsGeneralLinear.exists_telescope (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η) (hu : IsGeneralLinear (k := k) u)
    {ζ : (ClassicalPrestack.quotient (affineAction hu.coaction)).animatedPoints ⟶ Z.obj}
    (h : IsAffineQuotient (productClassifyingMap η η) hu.coaction ζ f)
    {O : ColoursQCoh hm (prod L L)} (hO : IsRepresentationClass (productClassifyingMap η η)
      (degreeZero (characterComodule _ hu.isGroupLikeElem_determinantRatio)) (toSkeleton O))
    {𝓜 : ColoursQCoh hm (localSystems X (prod L L))}
    {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
    {P : ColoursQCoh hm (localSystems X (prod L L)) ⥤ ColoursQCoh hm (localSystems X L)}
    (aP : pullbackColourMap hm (localSystemsMap X (prod.fst L L)) ⊣ P)
    (hP : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) P)
    (W : ColoursQCoh hm (localSystems X L)) :
    let E (n : ℕ) := P.obj
      ((𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod L L))).obj (tensorPow O n)) ⊗
        (pullbackColourMap hm (localSystemsMap X (prod.snd L L))).obj W)
    ∃ (s : ∀ n, E n ⟶ E (n + 1)) (a : _ ⟶ W) (b : _ ⟶ _),
      Triangle.mk (telescopeMap.{u} E s) a b ∈
        distTriang (ColoursQCoh hm (localSystems X L)) := by
  intro E
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  have hη' := isClassifyingStack_productClassifyingMap hη hη
  obtain ⟨κ, J, S, hS, t, T, a, b, β, hJ, hSJ, ht, htj, hb, hC, hβ⟩ :=
    hu.exists_invertiblePart hH hη h hO
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have ha := isAffineMorphism_localSystemsMap (X := X) h.leftFibrations_points
    (h.isAffineMorphism hη')
  let i : reducedSystems x (𝟙 L) ⟶ localSystems X (prod L L) :=
    fibreProduct.fst _ _ ≫ localSystemsMap X (prod.lift (𝟙 L) (𝟙 L))
  have hq : fibreProduct.fst _ _ ≫ localSystemsMap X (t ≫ subprestackMap Z hS ≫ f) = i :=
    congrArg (fibreProduct.fst _ _ ≫ localSystemsMap X ·) htj
  have hi : HasPerfectFibres i := hasPerfectFibres_of_isAffineMorphism
    (hq ▸ isAffineMorphism_reducedSystems_comp x hJ hS hSJ ht hb ha)
  obtain ⟨R, aR, -⟩ := exists_colourPullback_adjunction i hi
  let aR : pullbackColourMap hm i ⊣ R := aR
  have hγ (N) : Function.Bijective fun φ : N ⟶ R.obj (𝟙_ _) =>
      (pullbackColourMap hm i).map φ ≫ aR.counit.app _ := (aR.homEquiv N (𝟙_ _)).symm.bijective
  obtain ⟨v, hv, -⟩ := (bijective_functionsMap (hasPerfectFibres_of_isAffineMorphism ha) hα
    ((pullbackColourMap hm (evaluationAt x _)).obj O) 𝓜).existsUnique (α ≫ valueVector x κ)
  obtain ⟨a', b', hT⟩ := exists_triangle_functions x hJ hS hSJ ht hb hβ hC ha hα hv hq hγ
  have hr : (pullbackColourMap hm (fibreProduct.fst (evaluationAt x L) (𝟙 L))).IsEquivalence := by
    have : InnerFibration (moduleFamilyProj k) := hm.1.1
    have := quasicategory_moduleFamily k
    have := isEquivalence_sheafPullback_fst_id (evaluationAt x L)
    exact isEquivalence_colourPullback hm _
  have hi' {p : prod L L ⟶ L} (hp : prod.lift (𝟙 L) (𝟙 L) ≫ p = 𝟙 L) :
      i ≫ localSystemsMap X p = fibreProduct.fst _ _ := (Category.assoc _ _ _).trans
    ((congrArg (fibreProduct.fst _ _ ≫ ·) ((localSystemsMap_comp _ _ _).symm.trans
      ((congrArg (localSystemsMap X) hp).trans (localSystemsMap_id X)))).trans (Category.comp_id _))
  exact exists_telescope_of_section hi hγ hT (hi' (Prestack.prod.lift_fst _ _))
    (hi' (Prestack.prod.lift_snd _ _)) hr aP hP W

end MainEquivalence
