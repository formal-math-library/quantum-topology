import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.TripleProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordsWithFactors
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedFunctors
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ShiftedActions
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointWords
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LanglandsModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Words with shifts act on half-twisted crystals

Words act on half-twisted crystals on bundles.  Constant sheaves that shift act by shifts.  So words
whose sheaves have such factors act on the shifts of these crystals, with the same values.

## Main result

* `SatakeTheory.MainEquivalence.PointWords.nonempty_valuesWith`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry DerivedGeometry.Prestack InfinityCat
  MonoidalCategory LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor Opposite _root_.MainEquivalence
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S} {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Braided] {U : 𝒱}
  {W : HoHalfTwisted L ⥤ HoHalfTwisted L} (A : PointWords hS.1 hG x V U W)
  -- the shifts
  (J : Discrete ℕ ⥤ sheafColours (point k)) [J.Monoidal]
  (hJ : ∀ (Y : Prestack k) (n : ℕ) (M N : qcohHo.obj (op Y)),
    IsShift (QCoh Y : SSet.{u + 1}) n M.as.as N.as.as →
      Nonempty ((toSheafColours Y).obj M ⊗
        (LanglandsSpectral.colourPullback (toPoint Y)).obj (J.obj ⟨n⟩) ≅ (toSheafColours Y).obj N))

include hH hJ

/-- **Words with shifts** act on the shifts of half-twisted crystals. -/
theorem PointWords.nonempty_valuesWith (m : ℕ) : Nonempty (A.words.ValuesWith J m fun w =>
    shiftFunctor _ (-(w : ℤ)) ⋙ A.embedding.functor ⋙ labelledModules hS.1 hG 1) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 hG hL hA 0
  let : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨z, p, hz, hp⟩ := exists_withConstant_entryPoint (ι := Labels.{u} 0) x
  rw [show z = A.tuple from hom_ext_entryPoint fun j => (hz ⟨j⟩).trans (A.tuple_comp ⟨j⟩).symm]
    at hp
  -- the values of sheaves
  let I := A.embedding.functor
  have key {C : sheafColours (spreadPrestack X BG (Labels.{u} 0))} {O}
      (i : (toSheafColours _).obj (hoObj O) ≅ C) {F} (j : hoActionAtPoint b p O ≅ F) :
      Nonempty (ColourValues (indexFunctor (representationFamily.proj X BG))
        (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
        ((Functor.const _).map (actAt.{u} (r := 0) id id))
        ((Functor.const _).obj (((representationColours X BG).colour ⟨0, Fin.elim0⟩).obj C))
        (I ⋙ labelledModules hS.1 hG 1) (F ⋙ I ⋙ labelledModules hS.1 hG 1)) := by
    obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
    obtain ⟨i'⟩ := A.embedding.nonempty_action_iso (hS := hS) hH hb (hp _) ha
    obtain ⟨e, he⟩ := exists_labelColour O i
    exact exists_pointValues hH ha (Functor.isoWhiskerRight j.symm _ ≪≫ i') e he
  choose O i j using fun w : ℕ => exists_actionAtPoint_iso_shift hH (hS := hS) hb p
    (E := J.obj ⟨w⟩) (n := w) fun Y => hJ Y w
  obtain ⟨O', h'⟩ := exists_sheafClass_eq (toSkeleton (LabelWord.withFactor (J.obj ⟨m⟩)
    (LabelWord.pointValue V U)))
  obtain ⟨i'⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h'
  -- crystals are modules with one label
  obtain ⟨_, _⟩ := A.embedding.full_faithful (hp _)
  have hI := isFibreEquivalence_labelledModules hS.1 hG hL hA 1
  have hP := hasTuples_representationFamily X BG
  exact LabelWord.nonempty_valuesWith (A := A.words) (K := representationColours X BG)
    ((representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)).joinsInOrder
      (hF := rfl) hP) hP (isColouring_satakeFamily hχ hS.1 hG hL hA)
    (fun f => isHomLift_labelledModules hS.1 hG (I.map f)) (fun f hf => by
      obtain ⟨g, hg, hg'⟩ := hI.existsUnique hf
      exact ⟨I.preimage g, (congrArg _ (I.map_preimage g)).trans hg, fun l hl =>
        I.map_injective ((hg' _ hl).trans (I.map_preimage g).symm)⟩)
    J (fun w => shiftEquiv (HoHalfTwisted L) (w : ℤ)) (fun w => (key (i w).some (j w).some).some)
      (key i' (Iso.refl _)).some

end SatakeTheory.MainEquivalence

end
