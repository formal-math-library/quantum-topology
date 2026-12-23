import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartWindows
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.OpenLabels
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.WindowProducts

/-!
# Products of crystals at disjoint labels

Crystals on the Grassmannian with one label that are D-modules on its windows have a product on
families of points with disjoint labels.  Its perverse degree is the number of labels.

## Main results

* `SatakeTheory.IsApart.hasChartBound`: bounds at charts of products, and their maps.
-/

noncomputable section

universe u w

open CategoryTheory Limits Simplicial SSet InfinityCat AlgebraicGeometry HopfAlgebra
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsTheory
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback restrictPoints restrictPointsι)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open SatakeTheory.OpenWindow

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type}
  {Q : ClassicalPrestack k}
  {T : ι → (Q.toBasedCategory ⥤ᵇ (grassmannianGerbe k H X 0).toBasedCategory)}

/-- The images of the points whose images have two properties. -/
theorem toPart_toPart_comp {k : Type u} [CommRing k] {ι : Type*} {Q : ClassicalPrestack k}
    {P : ι → ClassicalPrestack k} (T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory)
    {L : ∀ i, ObjectProperty (P i).obj} (hL : ∀ i {a b : (P i).obj}, (a ⟶ b) → L i a → L i b)
    {L' : ∀ i, ObjectProperty (restrictPoints (P i) (L i) (hL i)).obj}
    (hL' : ∀ i {a b : (restrictPoints (P i) (L i) (hL i)).obj}, (a ⟶ b) → L' i a → L' i b) (i : ι) :
    ((restrictPointsι (jointPart T hL) (jointProperty (toPart T hL) L')
      (jointProperty_of_hom _ hL')).comp (restrictPointsι Q (jointProperty T L)
        (jointProperty_of_hom T hL))).comp (T i) =
      (toPart (toPart T hL) hL' i).comp ((restrictPointsι _ (L' i) (hL' i)).comp
        (restrictPointsι (P i) (L i) (hL i))) :=
  rfl

omit [IsAlgClosed k] [CharZero k] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- The labels of the images lie in opens exactly when the images do. -/
theorem openLocus_imageLabels_eq (V : ι → X.left.Opens) :
    (· ∈ (imageLabels T).openLocus V) = jointProperty T fun i a => IsLabelIn (V i) a.obj := by
  refine funext fun a => propext (forall_congr' fun i => ⟨fun h l => ?_, fun h =>
    le_preimage_comp _ (h _)⟩)
  have : Subsingleton (FactorisationOperation.Label ((T i).obj a).obj.point.chain.operation) :=
    subsingleton_label ((grassmannianChains k H X).obj ((T i).obj a))
  have e : testHom (eqToHom ((T i).w_obj a).symm) ≫ (imageLabels T).point i a =
      (grassmannianLabels k H X 0).point (0 : Fin 1) ((T i).obj a) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    rw [← PuncturedDiscData.testHom_comp, eqToHom_trans, eqToHom_refl, PuncturedDiscData.testHom_id]
  have h' := le_preimage_comp (eqToHom ((T i).w_obj a).symm) h
  rw [e] at h'
  exact (congrArg (fun l => ⊤ ≤ (((T i).obj a).obj.point.chain.points l).left ⁻¹ᵁ V i)
    (Subsingleton.elim _ l)).mp h'

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ) (hT : IsApart T)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hp : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hprod : TakesExternalProducts E)

include hT hE hloc hp hprod

/-- **Products of crystals at disjoint labels** that are D-modules on windows have perverse degree
the number of labels. -/
theorem IsApart.hasChartBound [Nonempty ι] [Fintype ι]
    {J : ι → (QCoh (grassmannianGerbe k H X 0).deRham : SSet.{u + 1}) _⦋0⦌}
    (hJ : ∀ i, IsModuleInWindows hH 𝒜 F P hρ E (hoObj (J i)))
    {K : (QCoh Q.deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K = ∏ i, pullbackClass (deRhamMap (T i)) (sheafClass (J i))) :
    HasChartBound Q (Fintype.card ι) K ∧ ∀ N, HasChartBound Q (Fintype.card ι - 1) N →
      Subsingleton (hoObj K ⟶ hoObj N) := by
  refine (imageLabels T).hasChartBound_of_openLocus fun V hV => ?_
  have key : ∀ {L : ObjectProperty Q.obj} (hL : ∀ {a b}, (a ⟶ b) → L a → L b)
      (_ : L = jointProperty T fun i a => IsLabelIn (V i) a.obj),
      HasChartBound (restrictPoints Q L hL) (Fintype.card ι)
          ((dmodPullback (restrictPointsι Q L hL)).app _ K) ∧
        ∀ N, HasChartBound (restrictPoints Q L hL) (Fintype.card ι - 1) N →
          Subsingleton (hoObj ((dmodPullback (restrictPointsι Q L hL)).app _ K) ⟶ hoObj N) := by
    rintro _ hL rfl
    choose hVa s hs using hV
    choose N hN using fun i => hJ i (hVa i) (hs i)
    let hZ := productIsProduct fun i => openAmbient (V i) ρ (N i)
    obtain ⟨W, j, hj, hW⟩ := hT.exists_isGluedWindow hH 𝒜 F P hρ hVa hs N ⟨hZ⟩
    have hZs := smoothSeparatedFiniteType_of_isLimit hZ fun i =>
      (openAmbientSmooth (V i) ρ (N i) (hVa i)).property
    have hc : OneLabel.HoldsSmoothLocally (X := openPoints T V)
        (jointProperty (toOpen T V) fun i => isChartedIn (V i) 𝒜 F) :=
      .forall (fun i => (holdsSmoothLocally_isChartedIn hH).comp (toOpen T V i)
        (isChartedIn.map hH)) fun i _ _ f => isChartedIn.map hH ((toOpen T V i).map f)
    let q := restrictPointsι (openPoints T V) (jointProperty (toOpen T V) fun i =>
      isChartedIn (V i) 𝒜 F) (jointProperty_of_hom _ fun _ => isChartedIn.map hH)
    have hq : (hoPullback q).IsEquivalence :=
      isEquivalence_hoFunctor_map (OneLabel.isEquivalence_dmodPullback_restrictPointsι _ hc)
    let W' : (smoothSeparatedFiniteType k).FullSubcategory :=
      ⟨W, smoothSeparatedFiniteType_of_isOpenImmersion hZs j⟩
    have h := IsGluedWindow.hasChartBound_of_reads (W := W') ((hT.isJoint.restrict _).restrict _)
      (fun i => ?_) hE hloc hp hprod hZ j hW hN (q := q)
      (J := fun i => (dmodPullback (chartedOpenι hH 𝒜 F (V i))).app _ (J i))
      (K := (dmodPullback (restrictPointsι Q _ hL)).app _ K) ?_
      ⟨fun _ _ => trivial, fun a _ _ p => ?_⟩ (fun _ => (hoPullback q).map_injective)
      fun a b _ ⟨e⟩ => ⟨ObjectProperty.isoMk _ e⟩
    · have hsum : ∑ i, (((openSchemeWindow (hVa i) (hs i) hH 𝒜 F P hρ (N i)).dim : ℤ) -
          (openDim ρ (N i) - 1)) = Fintype.card ι := by
        refine (Finset.sum_congr rfl fun i _ => sub_sub_cancel _ _).trans ?_
        simp
      rwa [hsum] at h
    · have e : openSign H (V i) * openSign H (V i) = 1 := by
        rw [openSign, ← map_mul, grassmannianSign_mul_self, map_one]
      exact (map_mul _ _ _).symm.trans ((congrArg _ e).trans (map_one _))
    · exact pullbackClass_eq_prod (fun i => toPart_toPart_comp T _ _ i) hK
    · obtain ⟨y, m, hy, hm⟩ := hc a p
      exact ⟨⟨y, hy⟩, m, hm⟩
  exact key _ (openLocus_imageLabels_eq V)

end SatakeTheory

end
