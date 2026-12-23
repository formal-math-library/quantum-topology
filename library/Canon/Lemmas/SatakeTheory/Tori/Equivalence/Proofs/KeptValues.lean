import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.PointTriangle
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ProductUnit
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusImage

/-!
# Restrictions of characters under a map of families

A map of the automorphic family to the spectral one that is compatible with the colours and keeps
the structure sheaf of the local systems with tuples keeps the restrictions of all characters, and
it is bijective on the morphisms out of them.

The two functors on the parts with scalars agree with functors on the modules with labels, where
both orbits of the structure sheaf have values. By the comparison of the values at two embeddings
of colours, they agree on all sheaves on the spread prestack as soon as they agree on one invertible
sheaf whose endomorphisms commute.

## Main results

* `SatakeTheory.areNaturallyEquivalent_relabelledMap`: functors on modules with labels are those on
  the modules with new labels.
* `SatakeTheory.exists_newColours_pair`: two new colours, the second one of which is forgotten or acts
  on the first one.
* `SatakeTheory.Tori.nonempty_iso_and_bijective_of_unit`: the restrictions of characters are kept as
  soon as the structure sheaf is.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral DerivedGeometry.Prestack
  LanglandsTheory.ModuleLabels SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace CategoryTheory

/-- Bijectivity on the morphisms out of an object, along a square of functors with fully faithful
sides. -/
theorem Functor.bijective_map_of_square {A A' B B' : Type*} [Category* A] [Category* A']
    [Category* B] [Category* B'] {E : A ⥤ A'} [E.Full] [E.Faithful] {E' : B ⥤ B'} [E'.Full]
    [E'.Faithful] {R : A ⥤ B} {G : A' ⥤ B'} (θ : E ⋙ G ≅ R ⋙ E') {z : A} {z' : A'}
    (i : z' ≅ E.obj z) (h : ∀ v, Function.Bijective fun m : z' ⟶ v => G.map m) (v : A) :
    Function.Bijective fun m : z ⟶ v => R.map m := by
  let φ := (FullyFaithful.ofFullyFaithful E).homEquiv.trans (i.symm.homCongr (Iso.refl (E.obj v)))
  let ψ := ((θ.app z).symm ≪≫ G.mapIso i.symm).homCongr (θ.app v).symm
  refine (Function.Bijective.of_comp_iff' (FullyFaithful.ofFullyFaithful E').homEquiv.bijective
    _).1 ?_
  have e : (FullyFaithful.ofFullyFaithful E').homEquiv ∘ (fun m : z ⟶ v => R.map m) =
      ψ.symm ∘ (fun m => G.map m) ∘ φ := funext fun m => by
    have hm : θ.hom.app z ≫ E'.map (R.map m) = G.map (E.map m) ≫ θ.hom.app _ :=
      (θ.hom.naturality m).symm
    simp [φ, ψ, Iso.homCongr, FullyFaithful.homEquiv, ← hm]
  exact e ▸ ψ.symm.bijective.comp ((h _).comp φ.bijective)

/-- Functors that agree after another one agree on its values. -/
theorem Functor.nonempty_obj_iso {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {c : A ⥤ B} {G G' : B ⥤ C} (h : Nonempty (c ⋙ G ≅ c ⋙ G')) {V : A} {W : B} (e : W ≅ c.obj V) :
    Nonempty (G.obj W ≅ G'.obj W) :=
  h.map fun i => G.mapIso e ≪≫ i.app V ≪≫ G'.mapIso e.symm

/-- Endomorphisms of the value of a full functor commute if those of the object do. -/
theorem Functor.comp_comm_of_iso {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B} [F.Full]
    {a : A} {b : B} (e : b ≅ F.obj a) (h : ∀ f g : a ⟶ a, f ≫ g = g ≫ f) (f g : b ⟶ b) :
    f ≫ g = g ≫ f := by
  obtain ⟨f', hf⟩ := F.map_surjective (e.inv ≫ f ≫ e.hom)
  obtain ⟨g', hg⟩ := F.map_surjective (e.inv ≫ g ≫ e.hom)
  have := congrArg F.map (h f' g')
  simpa [hf, hg] using this

end CategoryTheory

namespace LanglandsSpectral

/-- Endomorphisms of the structure sheaf commute. -/
theorem comp_comm_unitSheaf {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    (f g : unitSheaf Y ⟶ unitSheaf Y) : f ≫ g = g ≫ f := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨e⟩ := RankOne.nonempty_objColour_structureSheaf_iso hm Y
  have : (RankOne.hoToColours hm Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  refine (RankOne.hoToColours hm Y).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp]
  exact RK1.comp_comm_of_iso_unit e _ _

end LanglandsSpectral

namespace SatakeTheory

section

variable {A B K : SSet.{u + 1}} {QA : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {QB : B ⟶ nerve HeckeActionOperad.{u + 1}} {Φ : plainPart QA ⟶ plainPart QB}
  (hΦ : Φ ≫ plainProj QB = plainProj QA)

/-- A map of the parts without scalars, on modules with new labels. -/
theorem comp_fibreMap_relabelledMap (T : LabelledOperator.{u + 1})
    {M : K ⟶ fibre (pullback.snd (plainProj QA) (nerveMap LabelledOperator.relabel))
      (nerveEquiv.symm T)}
    {N : K ⟶ fibre QA (nerveEquiv.symm (LabelledOperator.relabel.obj T).operator)}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = N ≫ (fibre _ _).ι) :
    (M ≫ fibreMap (ColourEmbedding.relabelledMap Φ hΦ) (ColourEmbedding.relabelledMap_snd hΦ) _) ≫
      (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        (N ≫ plainFibreMap hΦ (LabelledOperator.relabel.obj T)) ≫ (fibre _ _).ι := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (plainProj QA) (nerveMap LabelledOperator.relabel))
    (s := nerveEquiv.symm T) (v := nerveEquiv.symm (LabelledOperator.relabel.obj T))
    (ComposableArrows.ext₀ rfl)
  obtain rfl : M ≫ e.hom ≫ (plainFibreIso QA _).hom = N := (cancel_mono (fibre _ _).ι).1 (by
    rw [← hM, Category.assoc, Category.assoc, plainFibreIso_hom_ι, reassoc_of% he])
  have h : fibreMap (ColourEmbedding.relabelledMap Φ hΦ) (ColourEmbedding.relabelledMap_snd hΦ)
      (nerveEquiv.symm T) ≫ (fibre _ _).ι = (fibre _ _).ι ≫ ColourEmbedding.relabelledMap Φ hΦ :=
    Subcomplex.lift_ι _ _
  have h' : fibreMap Φ hΦ (nerveEquiv.symm (LabelledOperator.relabel.obj T)) ≫ (fibre _ _).ι =
      (fibre _ _).ι ≫ Φ := Subcomplex.lift_ι _ _
  rw [Category.assoc, reassoc_of% h, ColourEmbedding.relabelledMap, pullback.lift_fst_assoc]
  simp only [Category.assoc]
  rw [← Category.assoc (plainFibreIso QA _).hom, plainFibreIso_hom_comp, Category.assoc,
    plainFibreIso_hom_ι, reassoc_of% h', reassoc_of% he]

/-- **Functors on modules with labels** are those on the modules with new labels. -/
theorem areNaturallyEquivalent_relabelledMap (T : LabelledOperator.{u + 1})
    {M : K ⟶ fibre (pullback.snd (plainProj QA) (nerveMap LabelledOperator.relabel))
      (nerveEquiv.symm T)}
    {N : K ⟶ fibre QA (nerveEquiv.symm (LabelledOperator.relabel.obj T).operator)}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = N ≫ (fibre _ _).ι) {K' : SSet}
    {M' : K' ⟶ fibre (pullback.snd (plainProj QB) (nerveMap LabelledOperator.relabel))
      (nerveEquiv.symm T)}
    {N' : K' ⟶ fibre QB (nerveEquiv.symm (LabelledOperator.relabel.obj T).operator)}
    (hM' : M' ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = N' ≫ (fibre _ _).ι)
    {F : K ⟶ K'} (h : AreNaturallyEquivalent
      (N ≫ plainFibreMap hΦ (LabelledOperator.relabel.obj T)) (F ≫ N')) :
    AreNaturallyEquivalent (M ≫ fibreMap (ColourEmbedding.relabelledMap Φ hΦ)
      (ColourEmbedding.relabelledMap_snd hΦ) _) (F ≫ M') := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback QB (nerveMap PlainOperator.toHecke))) (s := nerveEquiv.symm T)
    (v := nerveEquiv.symm (LabelledOperator.relabel.obj T).operator) (ComposableArrows.ext₀ rfl)
  refine areNaturallyEquivalent_of_comp_isIso e.isIso_hom ((congrArg₂ AreNaturallyEquivalent
    ((cancel_mono (fibre _ _).ι).1 ?_) ((cancel_mono (fibre _ _).ι).1 ?_)).mpr h)
  · rw [← comp_fibreMap_relabelledMap hΦ T hM, Category.assoc, he]
  · rw [Category.assoc, Category.assoc, Category.assoc, he, hM']

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

open LabelledOperator in
/-- **Two new colours**: the second one is forgotten or acts on the first one. -/
theorem exists_newColours_pair {m : ℕ}
    {E : (QCoh (spreadPrestack X W (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W) (nerveMap colours))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hE : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
    {K : SSet} {V V' N : K ⟶ (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})}
    (h : IsTensorOfSheaves ![V, V'] N) :
    ∃ a : K ⟶ fibre (pullback.snd (representationFamily.proj X W) (nerveMap colours))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)),
      Carries (pullback.snd (representationFamily.proj X W) (nerveMap colours))
        (toModuleAlone (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) a (V ≫ E) ∧
      Carries (pullback.snd (representationFamily.proj X W) (nerveMap colours))
        (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) a (N ≫ E) := by
  have sq := IsPullback.of_hasPullback (representationFamily.proj X W) (nerveMap colours.{u + 1})
  have hr := isCoCartesianFibration_representationFamily X W
  obtain ⟨θ, hθ⟩ := exists_fibre_iso_of_isPullback sq
    (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
    (v := nerveEquiv.symm (withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
    (ComposableArrows.ext₀ rfl)
  obtain ⟨ζ, hζ⟩ := exists_fibre_iso_of_isPullback sq
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (v := nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m)) (ComposableArrows.ext₀ rfl)
  obtain ⟨w, -, -, -, h₁, h₂, -⟩ := exists_twoColours_labelled (E := E ≫ ζ.hom) h
    (by rw [Category.assoc, hζ, hE])
  have e : (w ≫ θ.inv) ≫ θ.hom = w := by rw [Category.assoc, θ.inv_hom_id, Category.comp_id]
  exact ⟨w ≫ θ.inv, .of_isPullback sq hr hθ hζ ζ.isIso_hom
      ((congrArg₂ (Carries _ _) e (Category.assoc _ _ _)).mpr h₂),
    .of_isPullback sq hr hθ hζ ζ.isIso_hom
      ((congrArg₂ (Carries _ _) e (Category.assoc _ _ _)).mpr h₁)⟩

namespace Tori

open ClassicalLanglands LanglandsTheory ColourEmbedding
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SSet.Truncated (HomotopyCategory)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S)}
  {YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ spectralFamily.keepColours X BG)}

include hS hG hL hA

/-- **Values of all sheaves correspond** if that of the structure sheaf does. -/
theorem nonempty_value_iso_of_unit
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hΦY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    (hΦc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) {m : ℕ}
    {E : (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm (LabelledOperator.labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hE : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    (i : (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).obj
        ((mapHo (fibreMap YA.orbit YA.orbit_comp _)).obj (HomotopyCategory.mk (E.app _ O))) ≅
      (mapHo (fibreMap YB.orbit YB.orbit_comp _)).obj (HomotopyCategory.mk (E.app _ O)))
    (hi : ∀ f g : (mapHo (fibreMap YB.orbit YB.orbit_comp _)).obj (HomotopyCategory.mk
      (E.app _ O)) ⟶ (mapHo (fibreMap YB.orbit YB.orbit_comp _)).obj (HomotopyCategory.mk
        (E.app _ O)), f ≫ g = g ≫ f)
    (F : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) :
    Nonempty ((mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).obj
        ((mapHo (fibreMap YA.orbit YA.orbit_comp _)).obj (HomotopyCategory.mk (E.app _ F))) ≅
      (mapHo (fibreMap YB.orbit YB.orbit_comp _)).obj (HomotopyCategory.mk (E.app _ F))) ∧
    ∀ z, Function.Bijective fun g : (mapHo (fibreMap YA.orbit YA.orbit_comp _)).obj
      (HomotopyCategory.mk (E.app _ F)) ⟶ z =>
        (mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ) _)).map g := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have hp := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hcA := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have hcB := plainPart_colours (spectralFamily.keepColours_proj X BG)
  obtain ⟨a, ha, ha'⟩ := exists_newColours_pair hE (K := Δ[0])
    (isTensorOfSheaves_const (A := O) (B := F) (N := F) (by rw [hO, one_mul]))
  exact ColourEmbedding.nonempty_value_iso YA YB hr
    (.of_isPullback (IsPullback.of_hasPullback _ _) hp)
    (.of_isPullback (IsPullback.of_hasPullback _ _) hB) hcA hcB
    (isCoCartesianEdge_plainPart_colours hp
      (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
    (isCoCartesianEdge_plainPart_colours hB (isCoCartesianEdge_spectralFamily_keepColours X BG))
    (fun f hact hl => exists_value_satakeFamily hχ hS hG hL hA f hact hl hcA)
    (fun f hact hl => exists_value_spectralFamily X BG f hact hl hcB)
    (exists_isEquivalence_lift_representations X BG) hΦ hΦc hΦY ha ha'
    (congrArg (E.app _) (const_app_zero O (stdSimplex.obj₀Equiv.symm 0)))
    (congrArg (E.app _) (const_app_zero F _)) i hi

variable {Λ : Type u} [AddCommGroup Λ] {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}

/-- **The restrictions of characters are kept** by the functor on modules with labels, as soon as
the structure sheaf is, and it is bijective on the morphisms out of them. -/
theorem nonempty_iso_and_bijective_of_unit (hD : ∀ n, IsEquivalence (D n))
    (hV : HasCharacterValues ψ D YA) (hVB : HasCharacterValues ψ (fromTupleSheaves X BG) YB)
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hΦY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    (hΦc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) {m : ℕ}
    {Φ₁ : (QCoh (localSystemsWithTuples X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      QCoh (localSystemsWithTuples X BG (Labels.{u} m))}
    (h₁ : AreNaturallyEquivalent (D (m + 1) ≫ plainFibreMap hΦ (PlainOperator.moduleObject (m + 1)))
      (Φ₁ ≫ fromTupleSheaves X BG (m + 1)))
    (hO : Nonempty ((hoFunctor.map Φ₁).toFunctor.obj (unitSheaf _) ≅ unitSheaf _))
    (l : Labels.{u} m → Λ) (V : qcohHo.obj (op (tuplesDeRham X (Labels.{u} m)))) :
    Nonempty ((hoFunctor.map Φ₁).toFunctor.obj ((sheafPullback (restrictToTuple X BG _)).obj
      ((characterFunctor X ψ l).obj V)) ≅ (sheafPullback (restrictToTuple X BG _)).obj
        ((characterFunctor X ψ l).obj V)) ∧
    ∀ z, Function.Bijective fun g : (sheafPullback (restrictToTuple X BG _)).obj
      ((characterFunctor X ψ l).obj V) ⟶ z => (hoFunctor.map Φ₁).toFunctor.map g := by
  have hDB := isEquivalence_fromTupleSheaves X BG
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X BG fun i : Fin (m + 1) => i
  obtain ⟨MA, hMA, hMA'⟩ := exists_relabelled
    ⟨PlainOperator.moduleObject (m + 1), m, fun i => i⟩ (hD (m + 1))
  obtain ⟨MB, hMB, hMB'⟩ := exists_relabelled
    ⟨PlainOperator.moduleObject (m + 1), m, fun i => i⟩ (hDB (m + 1))
  have r := areNaturallyEquivalent_relabelledMap hΦ
    ⟨PlainOperator.moduleObject (m + 1), m, fun i => i⟩ hMA' hMB' h₁
  have := hMA.1
  have := hMB.2.1
  obtain ⟨θ⟩ := r.nonempty_iso_hoFunctor
  let ρ := mapHo (fibreMap (relabelledMap Φ hΦ) (relabelledMap_snd hΦ)
    (nerveEquiv.symm ⟨PlainOperator.moduleObject (m + 1), m, fun i => i⟩))
  let res := sheafPullback (restrictToTuple X BG (Labels.{u} m))
  have θ' : mapHo MA ⋙ ρ ≅ mapHo Φ₁ ⋙ mapHo MB := eqToIso (mapHo_comp _ _).symm ≪≫ θ ≪≫
    eqToIso (mapHo_comp _ _)
  have hμA : (mapHo MA).IsEquivalence := isEquivalence_hoFunctor_map hMA
  have hμB : (mapHo MB).IsEquivalence := isEquivalence_hoFunctor_map hMB
  -- a value, for a representation on which both orbits agree with the restriction
  have key (F : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
      (a : (mapHo (fibreMap YA.orbit YA.orbit_comp _)).obj (HomotopyCategory.mk (E.app _ F)) ≅
        (mapHo MA).obj (res.obj (HomotopyCategory.mk F)))
      (b : (mapHo (fibreMap YB.orbit YB.orbit_comp _)).obj (HomotopyCategory.mk (E.app _ F)) ≅
        (mapHo MB).obj (res.obj (HomotopyCategory.mk F))) :
      Nonempty (ρ.obj ((mapHo (fibreMap YA.orbit YA.orbit_comp _)).obj
          (HomotopyCategory.mk (E.app _ F))) ≅
        (mapHo (fibreMap YB.orbit YB.orbit_comp _)).obj (HomotopyCategory.mk (E.app _ F))) ↔
      Nonempty ((mapHo Φ₁).obj (res.obj (HomotopyCategory.mk F)) ≅
        res.obj (HomotopyCategory.mk F)) :=
    ⟨fun ⟨i⟩ => ⟨(Functor.FullyFaithful.ofFullyFaithful (mapHo MB)).preimageIso
      ((θ'.app _).symm ≪≫ ρ.mapIso a.symm ≪≫ i ≪≫ b)⟩, fun ⟨i⟩ =>
        ⟨ρ.mapIso a ≪≫ θ'.app _ ≪≫ (mapHo MB).mapIso i ≪≫ b.symm⟩⟩
  have a (l : Labels.{u} m → Λ) : Nonempty (characterFunctor X ψ l ⋙ mapHo E ⋙
      mapHo (fibreMap YA.orbit YA.orbit_comp _) ≅ characterFunctor X ψ l ⋙ res ⋙ mapHo MA) := by
    have h := hV.nonempty_iso hD (fun i => i) hE' hMA' l
    rw [hoFunctor.map_comp, hoFunctor.map_comp] at h
    exact h
  have b (l : Labels.{u} m → Λ) : Nonempty (characterFunctor X ψ l ⋙ mapHo E ⋙
      mapHo (fibreMap YB.orbit YB.orbit_comp _) ≅ characterFunctor X ψ l ⋙ res ⋙ mapHo MB) := by
    have h := hVB.nonempty_iso hDB (fun i => i) hE' hMB' l
    rw [hoFunctor.map_comp, hoFunctor.map_comp] at h
    exact h
  -- the structure sheaf
  have e : Nonempty (unitSheaf (spreadPrestack X BG (Labels.{u} m)) ≅
      (characterFunctor X ψ (0 : Labels.{u} m → Λ)).obj (unitSheaf (tuplesDeRham X _))) := by
    obtain ⟨i⟩ := nonempty_tensorClass_one_iso (Y := spreadPrestack X BG (Labels.{u} m))
    have h : (characterClass X ψ (Labels.{u} m) (.ofAdd 0)).val = 1 := by
      rw [ofAdd_zero, map_one, Units.val_one]
    rw [characterFunctor, h]
    exact ⟨(i.app _ ≪≫ eqToIso (hoPullback_obj_unitSheaf _)).symm⟩
  obtain ⟨e⟩ := e
  have i := (key (structureSheaf _) (Functor.nonempty_obj_iso (a 0) e).some
    (Functor.nonempty_obj_iso (b 0) e).some).2 (by
      have h : res.obj (HomotopyCategory.mk (structureSheaf _)) = unitSheaf _ :=
        hoPullback_obj_unitSheaf _
      rw [h]
      exact hO)
  obtain ⟨i⟩ := i
  have hi := Functor.comp_comm_of_iso (F := mapHo MB) ((Functor.nonempty_obj_iso (b 0) e).some ≪≫
    (mapHo MB).mapIso (eqToIso (hoPullback_obj_unitSheaf _))) comp_comm_unitSheaf
  obtain ⟨F, hF⟩ := HomotopyCategory.mk_surjective ((characterFunctor X ψ l).obj V)
  have e₁ := (Functor.nonempty_obj_iso (a l) (eqToIso hF)).some
  have e₂ := (Functor.nonempty_obj_iso (b l) (eqToIso hF)).some
  obtain ⟨h₂, h₃⟩ := nonempty_value_iso_of_unit hS hG hL hA hΦ hΦY hΦc hE'
    (sheafClass_structureSheaf _) i hi F
  have h₄ := (key F e₁ e₂).1 h₂
  rw [← hF]
  exact ⟨h₄, Functor.bijective_map_of_square θ' e₁ h₃⟩

end Tori

end SatakeTheory
