import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectsIso
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SpreadPresentable
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DistinctCharacters
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Generation
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Parts
import Canon.Lemmas.SatakeTheory.Tori.Localisation.NewColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# Isomorphisms of modules detected by parts of colours

A family that is embedded in the sections of colours has its isomorphisms detected by the values
of these sections, and so by parts of the values that detect isomorphisms of colours.  For a torus
these are the parts for the families of characters.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.ColourEmbedding.isInvertibleEdge_of_parts`
* `SatakeTheory.Tori.newLabels m`: the new labels over the module without labels.
* `SatakeTheory.Tori.exists_characterValues`: the parts for characters detect isomorphisms.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  DerivedGeometry.Prestack ClassicalLanglands InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace InfinityCat

/-- **Jointly conservative right adjoints** correspond under an equivalence. -/
theorem exists_adjunctions_comp_of_isEquivalence {C D : SSet.QCat.{w}} {E : C ⟶ D}
    (hE : IsEquivalence E.hom) {ι : Type*} {Z : ι → SSet.QCat.{w}} {L : ∀ i, Z i ⟶ C}
    {P : ∀ i, C ⟶ Z i} (hP : ∀ i, Nonempty (InfinityCat.Adjunction (L i) (P i)))
    (hP' : ∀ {x y} (f : Edge x y), (∀ i, IsInvertibleEdge (f.map (P i).hom)) → IsInvertibleEdge f) :
    ∃ P' : ∀ i, D ⟶ Z i, (∀ i, Nonempty (InfinityCat.Adjunction (L i ≫ E) (P' i))) ∧
      ∀ {x y} (f : Edge x y), (∀ i, IsInvertibleEdge (f.map (P' i).hom)) → IsInvertibleEdge f := by
  obtain ⟨hC₀, hD₀, G, hG, hG'⟩ := hE
  have : ∀ i, Quasicategory (Z i).obj := fun i => (Z i).property
  have hE' : IsEquivalence G := ⟨hD₀, hC₀, E.hom, hG'.symm, hG.symm⟩
  choose P' h h' using fun i => exists_rightAdjoint_square (L i ≫ E) (hP i).some (ΦC := 𝟙 _)
    (ΦD := ObjectProperty.homMk G) (isEquivalence_of_isIso (𝟙 (Z i).obj)) hE'
    (hG.symm.comp_left (L i).hom)
  exact ⟨P', h, fun f hf => hE'.isInvertibleEdge_of_map f (hP' _ fun i =>
    (isInvertibleEdge_map_iff_of_areNaturallyEquivalent (h' i) f).1 (hf i))⟩

end InfinityCat

namespace SatakeTheory

/-- **Isomorphisms are detected by parts of the values of colours** on a fibre where the embedding
is fully faithful. -/
theorem ColourEmbedding.isInvertibleEdge_of_parts {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}}
    [InnerFibration q] {r : R ⟶ nerve FactorisationOperad.{w}} (hr : IsCoCartesianFibration r)
    {col : E ⟶ R} (Y : ColourEmbedding q r col) {s : (nerve PlainOperator.{w}) _⦋0⦌}
    (hY : InfinityCat.IsFullyFaithful (fibreMap Y.map Y.map_proj s))
    {J : Type*} {d : J → (fibre (nerveMap LabelledOperator.proj) s : SSet.{w}) _⦋0⦌}
    (hd : Function.Surjective d) {ι : J → Type*} {Z : ∀ j, ι j → SSet.{w}}
    (P : ∀ j i, (fibre (pullback.snd r (nerveMap LabelledOperator.colours))
      ((fibre (nerveMap LabelledOperator.proj) s).ι.app _ (d j)) : SSet.{w}) ⟶ Z j i)
    (hP : ∀ j {x y} (f : Edge x y), (∀ i, IsInvertibleEdge (f.map (P j i))) → IsInvertibleEdge f)
    {x y : (fibre q s : SSet.{w}) _⦋0⦌} (f : Edge x y)
    (hf : ∀ j i, IsInvertibleEdge
      (f.map (fibreMap Y.map Y.map_proj s ≫ SectionFamily.fibreValue (d j) ≫ P j i))) :
    IsInvertibleEdge f := by
  have := hr.1
  have hr' : IsCoCartesianFibration (pullback.snd r (nerveMap LabelledOperator.colours)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hr
  have := SectionFamily.innerFibration_proj (π := LabelledOperator.proj) hr'.1
  have := quasicategory_fibre q s
  have := quasicategory_fibre (SectionFamily.proj (nerveMap LabelledOperator.proj)
    (pullback.snd r (nerveMap LabelledOperator.colours))) s
  have h := SectionFamily.isInvertibleEdge_of_fibreValue hr' (f.map (fibreMap Y.map Y.map_proj s))
    fun a => by
      obtain ⟨j, rfl⟩ := hd a
      exact hP j _ (hf j)
  obtain ⟨F⟩ := nonempty_fullyFaithful_hoFunctor hY.toQuasicategory
  exact (isInvertibleEdge_iff_isIso_class f).2 (@isIso_of_reflects_iso _ _ _ _ _ _ _ _
    ((isInvertibleEdge_iff_isIso_class _).1 h) F.reflectsIsomorphisms)

namespace Tori

/-- The module without labels with `m + 1` new ones. -/
def newLabels (m : ℕ) : (fibre (nerveMap LabelledOperator.proj.{w})
    (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{w}) _⦋0⦌ :=
  ⟨nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩,
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

theorem newLabels_surjective : Function.Surjective newLabels.{w} := by
  rintro ⟨t, ht⟩
  obtain ⟨⟨Q, m, φ⟩, rfl⟩ := nerveEquiv.symm.surjective t
  obtain rfl : Q = PlainOperator.moduleObject 0 := nerveEquiv.symm.injective
    ((ComposableArrows.ext₀ rfl).trans ((vertex_mem_fibre_iff _ _ _).1 ht))
  obtain rfl : φ = Fin.elim0 := Subsingleton.elim _ _
  exact ⟨m, rfl⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {Λ : Type u} [AddCommGroup Λ]
  {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ} {E : SSet.{u + 1}}
  {q : E ⟶ nerve PlainOperator.{u + 1}} [InnerFibration q] {col : E ⟶ representationFamily X BG}
  (Y : ColourEmbedding q (representationFamily.proj X BG) col)

/-- **The parts for families of characters detect isomorphisms** of the modules without labels of a
family that is embedded in the sections of the colours of a torus. -/
theorem exists_characterValues (hη : IsClassifyingStack k Hd η) (hHd : HopfAlgebra.IsReductive k Hd)
    (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l) : SheafClasses BG))
    (hY : InfinityCat.IsFullyFaithful
      (fibreMap Y.map Y.map_proj (nerveEquiv.symm (PlainOperator.moduleObject 0))))
    {T : ∀ m, (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⊗
      (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
        (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1})}
    (hT : ∀ m, (qcohMonoidal hq (spreadPrestack X BG (Labels m))).IsTensorProduct (T m))
    {O : ∀ m, (Labels m → Λ) → (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : ∀ m l, sheafClass (O m l) = characterClass X ψ (Labels m) (.ofAdd l))
    {F : ∀ m, (QCoh (spreadPrestack X BG (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        ((fibre (nerveMap LabelledOperator.proj) _).ι.app _ (newLabels m))}
    (hF : ∀ m, IsEquivalence (F m)) :
    ∃ P : ∀ m, (Labels m → Λ) → ((⟨_, (hF m).2.1⟩ : SSet.QCat.{u + 1}) ⟶
        underlyingQCat (qcohMonoidal hq (tuplesDeRham X (Labels m)))),
      (∀ m l, Nonempty (InfinityCat.Adjunction (twistedPullback hq (spreadProj X BG (Labels m))
        (T m) (O m l) ≫ ObjectProperty.homMk (F m)) (P m l))) ∧
      ∀ {x y} (f : Edge x y), (∀ m l, IsInvertibleEdge (f.map (fibreMap Y.map Y.map_proj _ ≫
        SectionFamily.fibreValue (newLabels m) ≫ (P m l).hom))) → IsInvertibleEdge f := by
  have (m : ℕ) : Quasicategory ((spreadSheaves X BG).obj (ULift.up ⟨Labels m⟩)) := (hF m).1
  have hI (m : ℕ) := isPresentable_spreadSheaves X hη hHd (ULift.up ⟨Labels m⟩)
  have hP (m : ℕ) := exists_characterParts hq X ψ (ι := Labels m)
    (hI m) (fun Z hZ =>
      isZero_of_characterFunctor X ψ (fun K _ G hG =>
        isZero_of_distinctCharacters X hη.2.1 ψ hψ hG) hZ) (hT m) (hO m)
  choose P hP hP' using hP
  choose P' h h' using fun m => exists_adjunctions_comp_of_isEquivalence
    (C := underlyingQCat (qcohMonoidal hq (spreadPrestack X BG (Labels m))))
    (D := ⟨_, (hF m).2.1⟩) (E := ObjectProperty.homMk (F m)) (hF m) (hP m) (hP' m)
  exact ⟨P', h, fun f hf => Y.isInvertibleEdge_of_parts
    (isCoCartesianFibration_representationFamily X BG) hY newLabels_surjective
    (fun m l => (P' m l).hom) h' f hf⟩

end Tori

end SatakeTheory
