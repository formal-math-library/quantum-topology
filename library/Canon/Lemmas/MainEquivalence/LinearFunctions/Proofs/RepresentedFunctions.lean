import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationColours
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SubgroupFunctions
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.MatrixFunctions
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.BaseChangedCounits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineSections

/-!
# Functions on the base change of a map of classifying stacks

A homomorphism `M ⟶ G` of connected reductive groups gives a map `BM ⟶ BG`.  The direct image of the
structure sheaf of `BM` is a summand of a sum of representations.  If the map is affine, every
function on its base change to an affine prestack `T` is a section of the direct image on `T`.  This
section comes from one representation, so the function is a matrix function.

## Main results

* `MainEquivalence.exists_section_comp_map`: sections of sums of representations.
* `MainEquivalence.exists_eq_matrixFunction_symm`: functions are matrix functions.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne HopfAlgebra SatakeTheory
  SatakeTheory.CoarseFunctor Functor.LaxMonoidal

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {R W Z T : Prestack k} {r : R ⟶ W} {v : W ⟶ Z}
  {s : R ⟶ T} {q : T ⟶ Z}

/-- A map of sheaves moves from the covector to the vector. -/
theorem matrixFunction_comp (h : r ≫ v = s ≫ q) {E E' : sheafColours Z}
    (u : 𝟙_ _ ⟶ (colourPullback v).obj E) (g : E ⟶ E')
    (w : (colourPullback q).obj E' ⟶ 𝟙_ _) :
    matrixFunction h u ((colourPullback q).map g ≫ w) =
      matrixFunction h (u ≫ (colourPullback v).map g) w := by
  have e : colourPullback v ⋙ colourPullback r = colourPullback q ⋙ colourPullback s :=
    (SatakeTheory.MainEquivalence.colourPullback_eq_comp h).symm.trans
      (SatakeTheory.MainEquivalence.colourPullback_eq_comp rfl)
  have h₁ := (eqToHom e).naturality g
  rw [eqToHom_app, eqToHom_app] at h₁
  simp only [matrixFunction, restrictFunctions, Functor.map_comp, Category.assoc]
  exact congrArg (ε (colourPullback r) ≫ (colourPullback r).map u ≫ ·)
    ((reassoc_of% h₁) ((colourPullback s).map w ≫ Functor.OplaxMonoidal.η (colourPullback s))).symm

/-- Functions on the base change of an affine map are matrix functions of the direct image. -/
theorem exists_matrixFunction_eq_of_isCounit (hv : SSet.leftFibrations (Hom.points v))
    (ha : IsAffineMorphism (Hom.points v))
    (sq : IsPullback (Hom.points r) (Hom.points s) (Hom.points v) (Hom.points q))
    (h : r ≫ v = s ≫ q) {F : sheafColours Z} {β : (colourPullback v).obj F ⟶ 𝟙_ _}
    (hβ : IsCounit (colourPullback v) β) (a : 𝟙_ (sheafColours R) ⟶ 𝟙_ _) :
    ∃ u : 𝟙_ _ ⟶ (colourPullback q).obj F, matrixFunction h.symm u β = a := by
  obtain ⟨u, hu⟩ := (SatakeTheory.MainEquivalence.isCounit_baseChange hv ha h sq hβ (𝟙_ _)).2
    (Functor.OplaxMonoidal.η (colourPullback s) ≫ a ≫ ε (colourPullback r))
  refine ⟨u, ?_⟩
  have h₁ : ε (colourPullback s) ≫ ((colourPullback s).map u ≫ pulledArrow h β) ≫
      Functor.OplaxMonoidal.η (colourPullback r) = a := by
    refine (congrArg (ε (colourPullback s) ≫ · ≫ Functor.OplaxMonoidal.η (colourPullback r))
      hu).trans ?_
    simp
  simpa [matrixFunction, restrictFunctions, pulledArrow] using h₁

variable {C : Type u} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C]
  {η : classifyingPoints k C ⟶ Z.obj}

/-- Finite sums of sheaves of representations are sheaves of representations. -/
theorem exists_representation_sum (hη : IsClassifyingStack k C η) {J : Type u} [Finite J]
    (V : J → FDComod.{u, u} k C) (x : J → sheafColours Z)
    (hx : ∀ j, IsRepresentationClass η (degreeZero (V j)) (toSkeleton (x j))) :
    ∃ (V' : FDComod.{u, u} k C) (E : sheafColours Z)
      (_ : IsRepresentationClass η (degreeZero V') (toSkeleton E)) (i : ∀ j, x j ⟶ E),
      ∀ (y : sheafColours Z) (f : ∀ j, x j ⟶ y), ∃ g : E ⟶ y, ∀ j, i j ≫ g = f j := by
  have : HasFiniteBiproducts (FDComod.{u, u} k C) := Abelian.hasFiniteBiproducts
  have : (toComod k C).Additive := { }
  obtain ⟨Ψ, hΨ, hΨ'⟩ : ∃ Ψ : Comod.{u, u, u} k C ⥤ sheafColours Z,
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) Ψ) ∧ ∀ V (E : sheafColours Z),
        IsRepresentationClass η (inDegreeZero V) (toSkeleton E) → Nonempty (Ψ.obj V ≅ E) := by
    have := quasicategory_dgAlgebra k
    obtain ⟨Ψ, -, -, -, h⟩ :=
      exists_representationColours (hm := isCoCartesianFamily_moduleFamilyProj k) hη
    exact ⟨Ψ, h⟩
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  obtain ⟨E, hE⟩ : ∃ E : sheafColours Z, toSkeleton E = c (degreeZero (⨁ V)) :=
    Quotient.exists_rep _
  obtain ⟨e⟩ := hΨ' ((toComod k C).obj (⨁ V)) E (hE ▸ hc _)
  let e' (j : J) : Ψ.obj ((toComod k C).obj (V j)) ≅ x j := (hΨ' _ (x j) (hx j)).some
  have hs : IsColimit ((toComod k C ⋙ Ψ).mapCocone (biproduct.bicone V).toCocone) :=
    isColimitOfPreserves Ψ (isColimitOfPreserves (toComod k C) (biproduct.isColimit V))
  refine ⟨⨁ V, E, hE ▸ hc _, fun j => (e' j).inv ≫ Ψ.map ((toComod k C).map (biproduct.ι V j)) ≫
    e.hom, fun y f => ?_⟩
  let t : Cocone (Discrete.functor V ⋙ toComod k C ⋙ Ψ) :=
    ⟨y, Discrete.natTrans fun j => (e' j.as).hom ≫ f j.as⟩
  obtain ⟨d, hd⟩ : ∃ d : Ψ.obj ((toComod k C).obj (⨁ V)) ⟶ y,
      ∀ j, Ψ.map ((toComod k C).map (biproduct.ι V j)) ≫ d = (e' j).hom ≫ f j :=
    ⟨hs.desc t, fun j => hs.fac t ⟨j⟩⟩
  exact ⟨e.inv ≫ d, fun j => by simp [hd]⟩

/-- **Sections of sums of representations** on an affine prestack come from one representation. -/
theorem exists_section_comp_map (hη : IsClassifyingStack k C η) {J : Type u}
    (V : J → FDComod.{u, u} k C) {x : J → sheafColours Z} {c : Cofan x} (hc : IsColimit c)
    (hx : ∀ j, IsRepresentationClass η (degreeZero (V j)) (toSkeleton (x j)))
    {y : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (s : 𝟙_ _ ⟶ (colourPullback q).obj c.pt) :
    ∃ (V' : FDComod.{u, u} k C) (E : sheafColours Z)
      (_ : IsRepresentationClass η (degreeZero V') (toSkeleton E))
      (s' : 𝟙_ _ ⟶ (colourPullback q).obj E) (g : E ⟶ c.pt),
      s' ≫ (colourPullback q).map g = s := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have := hasCoproductsColours hm T
  have := hasCoproductsColours hm Z
  have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) q J
  let := preadditiveColours hm T
  let P : ColoursQCoh hm Z ⥤ ColoursQCoh hm T := pullbackColourMap hm q
  let i : (∐ x : ColoursQCoh hm Z) ≅ c.pt := (coproductIsCoproduct x).coconePointUniqueUpToIso hc
  obtain ⟨t, a, ha⟩ := exists_sum_comp_sigma (F := P) (factorsFiniteSums_unit (hm := hm)
    (isPerfectArtinStack_of_isStronglyInitial hy)).2 x (s ≫ P.map i.inv)
  obtain ⟨V', E, hE, e, he⟩ := exists_representation_sum hη (fun j : t => V j) (fun j => x j)
    fun j => hx j
  obtain ⟨g, hg⟩ := he (∐ x : ColoursQCoh hm Z) fun j => Sigma.ι x j.1
  let s' : 𝟙_ (ColoursQCoh hm T) ⟶ P.obj E := ∑ j : t, a j ≫ P.map (e j)
  have h₁ : s' ≫ P.map g = s ≫ P.map i.inv := by
    rw [ha, Preadditive.sum_comp, ← Finset.sum_coe_sort t]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, ← P.map_comp, hg]
  have h₂ : s' ≫ P.map (g ≫ i.hom) = s := by
    rw [P.map_comp, reassoc_of% h₁, ← P.map_comp, i.inv_hom_id, P.map_id, Category.comp_id]
  exact ⟨V', E, hE, s', g ≫ i.hom, h₂⟩

/-- **Functions on the base change of `BM ⟶ BG`** to an affine scheme are matrix functions, with the
vector on the scheme. -/
theorem exists_eq_matrixFunction_symm [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum C)]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {η' : classifyingPoints k H ⟶ W.obj} {φ : C →ₐc[k] H}
    (hC : IsReductive k C) (hH : IsReductive k H) (hη : IsClassifyingStack k C η)
    (hη' : IsClassifyingStack k H η') (hφ : IsInducedClassifyingMap φ η' η v)
    (hv : SSet.leftFibrations (Hom.points v)) (ha : IsAffineMorphism (Hom.points v))
    (sq : IsPullback (Hom.points r) (Hom.points s) (Hom.points v) (Hom.points q))
    (h : r ≫ v = s ≫ q) {y : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (a : 𝟙_ (sheafColours R) ⟶ 𝟙_ _) :
    ∃ (V : FDComod.{u, u} k C) (E : sheafColours Z)
      (_ : IsRepresentationClass η (degreeZero V) (toSkeleton E))
      (u : 𝟙_ _ ⟶ (colourPullback q).obj E) (w : (colourPullback v).obj E ⟶ 𝟙_ _),
      matrixFunction h.symm u w = a := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨S, adj, -⟩ := exists_affineProjection hm v hv ha
  have hβ : IsCounit (colourPullback v) (adj.counit.app (𝟙_ _)) := fun b =>
    (adj.homEquiv b (𝟙_ _)).symm.bijective
  obtain ⟨u, rfl⟩ := exists_matrixFunction_eq_of_isCounit hv ha sq h hβ a
  obtain ⟨J, V, x, c, hx, ⟨hc⟩, ⟨ρ⟩⟩ := exists_retract_representations hC hH hη hη' hφ adj
  obtain ⟨V', E, hE, u', g, hg⟩ := exists_section_comp_map hη V hc hx hy
    (u ≫ (colourPullback q).map ρ.i)
  refine ⟨V', E, hE, u', (colourPullback v).map (g ≫ ρ.r) ≫ adj.counit.app (𝟙_ _), ?_⟩
  have h₁ : u' ≫ (colourPullback q).map (g ≫ ρ.r) = u := by
    rw [Functor.map_comp, reassoc_of% hg, ← Functor.map_comp, ρ.retract,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [matrixFunction_comp, h₁]

end MainEquivalence

end
