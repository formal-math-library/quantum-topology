import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.AffineBound
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses

/-!
# Connective sheaves and affine maps

Pushforward along an affine map keeps connective sheaves connective and detects them.

## Main definitions and results

* `SatakeTheory.MainEquivalence.isConnective hm Y`: the connective sheaves.
* `SatakeTheory.MainEquivalence.isConnective_pushforward`,
  `SatakeTheory.MainEquivalence.isConnective_of_pushforward`: affine maps.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A right adjoint that respects two coreflective properties and detects isomorphisms detects the
first property. -/
theorem prop_of_rightAdjoint {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B} {S : B ⥤ A}
    (a : F ⊣ S) [S.ReflectsIsomorphisms] {P : ObjectProperty A} {Q : ObjectProperty B}
    [Q.IsClosedUnderIsomorphisms] (hF : ∀ K, P K → Q (F.obj K)) (hS : ∀ E, Q E → P (S.obj E))
    {E y : B} (hy : Q y) {f : y ⟶ E} (hf : ∀ z, Q z → Function.Bijective fun g : z ⟶ y => g ≫ f)
    (h : P (S.obj E)) : Q E := by
  have hb (K : A) (hK : P K) : Function.Bijective fun φ : K ⟶ S.obj y => φ ≫ S.map f := by
    have e := ((a.homEquiv K E).bijective.comp (hf _ (hF K hK))).comp
      (a.homEquiv K y).symm.bijective
    have h' : (fun φ : K ⟶ S.obj y => φ ≫ S.map f) =
        (a.homEquiv K E ∘ fun g => g ≫ f) ∘ (a.homEquiv K y).symm := funext fun φ => by
      simp [a.homEquiv_naturality_right]
    exact h' ▸ e
  obtain ⟨s, hs⟩ := (hb _ h).2 (𝟙 _)
  dsimp only at hs
  have hs' : S.map f ≫ s = 𝟙 _ := (hb _ (hS y hy)).1 (by simp [hs])
  have : IsIso (S.map f) := ⟨s, hs', hs⟩
  have : IsIso f := isIso_of_reflects_iso f S
  exact Q.prop_of_iso (asIso f) hy

variable {k : Type u} [Field k] [CharZero k] {T Y : Prestack k}

/-- A sheaf is connective if its pushforward along an affine map is. -/
theorem connectiveHo_of_pushforward (hT : IsArtinStack T) {g : T ⟶ Y}
    (hg : IsAffineMorphism (Hom.points g)) {R : qcohHo.obj (op T) ⥤ qcohHo.obj (op Y)}
    (adj : sheafPullback g ⊣ R) {E : qcohHo.obj (op T)} (h : connectiveHo Y (R.obj E)) :
    connectiveHo T E := by
  obtain ⟨S, a, hr, hS⟩ := exists_adjunction_of_isAffineMorphism hg
  have := (isStableCategory_qcoh T).quasicategory
  have hc {Z : Prestack k} (F : qcohHo.obj (op Z)) : F.as.as ∈
      connectiveFrom (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z) 0 ↔ connectiveHo Z F :=
    mem_connectiveFrom_connectiveSheaves_iff
  obtain ⟨y, hy, f, hf⟩ :=
    FurtherTheory.exists_coreflection (isTStructure_connectiveSheaves hT) 0 E.as.as
  exact prop_of_rightAdjoint a (fun K => connectiveHo_pullback g) (fun K hK => (hc _).1
    (hS 0 K.as.as ((hc K).2 hK))) (y := hoObj y) ((hc _).1 hy) (f := f)
      (fun z hz => hf z.as.as ((hc z).2 hz))
      ((connectiveHo Y).prop_of_iso ((adj.rightAdjointUniq a).app E) h)

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

instance (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
  isEquivalence_underlyingToColours (qcohMonoidal hm Y)

/-- The connective sheaves, in the monoidal homotopy category. -/
def isConnective (Y : Prestack k) : ObjectProperty (ColoursQCoh hm Y) :=
  (connectiveHo Y).inverseImage (hoToColours hm Y).inv

variable {hm}

theorem isConnective_obj_iff {F : qcohHo.obj (op Y)} :
    isConnective hm Y ((hoToColours hm Y).obj F) ↔ connectiveHo Y F :=
  (connectiveHo Y).prop_iff_of_iso ((hoToColours hm Y).asEquivalence.unitIso.app F).symm

theorem exists_iso_of_isConnective {N : ColoursQCoh hm Y} (hN : isConnective hm Y N) :
    ∃ F, connectiveHo Y F ∧ Nonempty ((hoToColours hm Y).obj F ≅ N) :=
  ⟨_, hN, ⟨(hoToColours hm Y).asEquivalence.counitIso.app N⟩⟩

instance : (isConnective hm Y).IsStableUnderRetracts where
  of_retract r h := (connectiveHo Y).prop_of_retract (r.map _) h

/-- The structure sheaf is connective. -/
theorem isConnective_unit (Y : Prestack k) : isConnective hm Y (𝟙_ _) := by
  obtain ⟨i⟩ := nonempty_objColour_iso_unit (C := qcohMonoidal hm Y)
    (IsUnitVertex.isUnitObject _ (isUnitVertex_structureSheaf Y))
  exact (isConnective hm Y).prop_of_iso i (isConnective_obj_iff.2 (connectiveHo_unitSheaf Y))

/-- Pullbacks of connective sheaves are connective. -/
theorem isConnective_pullback (g : T ⟶ Y) {N : ColoursQCoh hm Y} (hN : isConnective hm Y N) :
    isConnective hm T ((pullbackColourMap hm g).obj N) := by
  obtain ⟨F, hF, ⟨i⟩⟩ := exists_iso_of_isConnective hN
  exact (isConnective hm T).prop_of_iso ((hoToColoursSquare hm g).app F ≪≫
    (pullbackColourMap hm g).mapIso i) (isConnective_obj_iff.2 (connectiveHo_pullback g hF))

/-- Tensor products of connective sheaves are connective. -/
theorem isConnective_tensor {N N' : ColoursQCoh hm Y} (hN : isConnective hm Y N)
    (hN' : isConnective hm Y N') : isConnective hm Y (N ⊗ N') := by
  obtain ⟨F, hF, ⟨i⟩⟩ := exists_iso_of_isConnective hN
  obtain ⟨F', hF', ⟨i'⟩⟩ := exists_iso_of_isConnective hN'
  let E := hoToColours hm Y
  let j : E.obj (E.objPreimage (N ⊗ N')) ≅ N ⊗ N' := E.objObjPreimageIso (N ⊗ N')
  have h : connectiveHo Y (E.objPreimage (N ⊗ N')) :=
    isConnectiveSheaf_of_iso_tensor (isSymmetricMonoidal_qcoh Y) hF hF'
      (j ≪≫ (i ⊗ᵢ i').symm)
  exact (isConnective hm Y).prop_of_iso j (isConnective_obj_iff.2 h)

/-- Pushforward along a map, in the homotopy category. -/
def hoAdjunction {g : T ⟶ Y} {R : ColoursQCoh hm T ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm g ⊣ R) :
    sheafPullback g ⊣ hoToColours hm T ⋙ R ⋙ (hoToColours hm Y).inv :=
  (((hoToColours hm Y).asEquivalence.toAdjunction.comp adj).comp
    (hoToColours hm T).asEquivalence.symm.toAdjunction).ofNatIsoLeft
      (Functor.isoWhiskerRight (hoToColoursSquare hm g).symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (hoToColours hm T).asEquivalence.unitIso.symm ≪≫
          Functor.rightUnitor _)

/-- **Pushforward along an affine map** keeps connective sheaves connective. -/
theorem isConnective_pushforward {g : T ⟶ Y} (hg : IsAffineMorphism (Hom.points g))
    {R : ColoursQCoh hm T ⥤ ColoursQCoh hm Y} (adj : pullbackColourMap hm g ⊣ R)
    {N : ColoursQCoh hm T} (hN : isConnective hm T N) : isConnective hm Y (R.obj N) := by
  obtain ⟨F, hF, ⟨i⟩⟩ := exists_iso_of_isConnective hN
  obtain ⟨S, a, -, hS⟩ := exists_adjunction_of_isAffineMorphism hg
  have h : connectiveHo Y (S.obj F) := mem_connectiveFrom_connectiveSheaves_iff.1
    (hS 0 F.as.as (mem_connectiveFrom_connectiveSheaves_iff.2 hF))
  exact (connectiveHo Y).prop_of_iso ((a.rightAdjointUniq (hoAdjunction adj)).app F ≪≫
    (R ⋙ (hoToColours hm Y).inv).mapIso i) h

/-- **Pushforward along an affine map** detects connective sheaves. -/
theorem isConnective_of_pushforward (hT : IsArtinStack T) {g : T ⟶ Y}
    (hg : IsAffineMorphism (Hom.points g)) {R : ColoursQCoh hm T ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm g ⊣ R) {N : ColoursQCoh hm T} (h : isConnective hm Y (R.obj N)) :
    isConnective hm T N := by
  refine connectiveHo_of_pushforward hT hg (hoAdjunction adj) ?_
  exact (connectiveHo Y).prop_of_iso ((R ⋙ (hoToColours hm Y).inv).mapIso
    ((hoToColours hm T).asEquivalence.counitIso.app N).symm) h

end SatakeTheory.MainEquivalence
