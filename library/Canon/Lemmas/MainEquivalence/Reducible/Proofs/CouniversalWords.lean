import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.SatakeCouniversal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.KeptActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.DualColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.SpectralActions
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.ValueComparison
import Canon.Lemmas.SatakeTheory.Tori.Mates.SpreadFamilies
import Canon.Lemmas.SatakeTheory.Tori.SpectralColours.KeptEdges
import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions

/-!
# Colours with dualisable labels keep couniversal arrows

A map from the family over the sources of a Satake map to the spectral family, on the parts without
scalars, keeps colours.  The actions of colours with dualisable labels on modules with the same
labels keep the arrows that are couniversal for it.

## Main results

* `SatakeTheory.CoarseFunctor.exists_keepsCouniversal`: words of dualisable sheaves.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral SegalAction
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

open LabelledOperator ColourEmbedding

/-- A map of families that keeps colours acts on modules with labels. -/
theorem exists_relabelledHom {E₁ E₂ R : SSet.{w}} {q₁ : E₁ ⟶ nerve PlainOperator.{w}}
    {q₂ : E₂ ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}} {col₁ : E₁ ⟶ R}
    {col₂ : E₂ ⟶ R} (hr : IsCoCartesianFibration r) (hq₁ : IsCoCartesianFibration q₁)
    (hq₂ : IsCoCartesianFibration q₂) (hcol₁ : col₁ ≫ r = q₁ ≫ nerveMap PlainOperator.colours)
    (hcol₂ : col₂ ≫ r = q₂ ≫ nerveMap PlainOperator.colours) {Φ : E₁ ⟶ E₂} (hΦ : Φ ≫ q₂ = q₁)
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (hΦc : AreNaturallyEquivalentOver r (Φ ≫ col₂) col₁) :
    ∃ F : LinearHom (indexFunctor (relabelledProj r)) (mapHo (moduleColours hcol₁))
      (mapHo (moduleColours hcol₂)), F.toFunctor = mapHo (relabelledMap Φ hΦ) := by
  have sC := IsPullback.of_hasPullback r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))
  have h₁ : IsCoCartesianFibration (pullback.snd q₁ (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq₁
  have h₂ : IsCoCartesianFibration (pullback.snd q₂ (nerveMap relabel)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hq₂
  have b₁ := moduleColours_comp hcol₁
  have b₂ := moduleColours_comp hcol₂
  refine exists_linearHom (hr.of_isPullback sC) (b₁.symm ▸ h₁) (b₂.symm ▸ h₂) (relabelledMap Φ hΦ)
    (areNaturallyEquivalentOver_of_isPullback sC hr
      (by rw [Category.assoc, b₂, b₁, relabelledMap, pullback.lift_snd]) (by
        have h := CatTransfer.areNaturallyEquivalentOver_comp_left
          (pullback.fst q₁ (nerveMap relabel)) hΦc
        simpa only [moduleColours, relabelledMap, Category.assoc, pullback.lift_fst,
          pullback.lift_fst_assoc] using h)) fun e he => ?_
  rw [b₁] at he
  rw [b₂]
  exact isCoCartesianEdge_relabelledMap hq₁ hΦ hc he

namespace CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **Words of dualisable sheaves keep couniversal arrows** under a map of families. -/
theorem exists_keepsCouniversal (hG : HopfAlgebra.IsReductive k H) (hS : IsSatakeMap P Pd η S)
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcc : ∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
      IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e))
    (hcol : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
      (pullback.fst _ _ ≫ pullback.snd _ S)) (m : ℕ) :
    ∃ (hcol₁ : (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke) ≫
          pullback.snd _ S) ≫ representationFamily.proj X BG =
        plainProj (satakeFamily.proj hχ S) ≫ nerveMap PlainOperator.colours)
      (hcol₂ : (pullback.fst (spectralFamily.proj X BG) (nerveMap PlainOperator.toHecke) ≫
          spectralFamily.keepColours X BG) ≫ representationFamily.proj X BG =
        plainProj (spectralFamily.proj X BG) ≫ nerveMap PlainOperator.colours)
      (F : LinearHom (indexFunctor (relabelledProj (representationFamily.proj X BG)))
        (mapHo (moduleColours hcol₁)) (mapHo (moduleColours hcol₂)))
      (hr : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X BG)))
        (mapHo (moduleColours hcol₁)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
      (hr' : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X BG)))
        (mapHo (moduleColours hcol₂)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
      (P : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (relabelledProj (representationFamily.proj X BG))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
      (ht : ForgetsColours m (toModuleAlone
        (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m))),
      F.toFunctor = mapHo (relabelledMap Φ hΦ) ∧
        P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι ∧
        ∀ {x : Labels.{u} m → sheafColours BG}, (∀ i, ∃ A, Nonempty (ExactPairing (x i) A)) →
          ∀ {O}, sheafClass O = (spreadClass X fun i => toSkeleton (x i)) →
            ∀ n, SatakeTheory.KeepsCouniversal F hr hr' (𝟭 _) (((mapHo P ⋙ fibreToFiber _ _) ⋙
              fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O)) n := by
  obtain ⟨hL, hC⟩ := leftFibrations_chains (X := X) hG
  replace hC := hC L χ hχ
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS.1 hC hL hA
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hR := isCoCartesianFibration_representationFamily X BG
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hB
  have hcol₁ := plainPart_colours (satakeFamily_colours_proj hχ hS.1)
  have hcol₂ := plainPart_colours (spectralFamily.keepColours_proj X BG)
  obtain ⟨F, hF⟩ := exists_relabelledHom hR hq₁ hq₂ hcol₁ hcol₂ hΦ hcc hcol
  have hr := isTensored_moduleColours hq₁ hR hcol₁ (isCoCartesianEdge_plainPart_colours hQ
    (isCoCartesianEdge_satakeFamily_colours hχ hS.1 hC hL hA))
      (fun f ha hl => exists_value_satakeFamily hχ hS.1 hC hL hA f ha hl hcol₁) m
  have hr' := isTensored_moduleColours hq₂ hR hcol₂ (isCoCartesianEdge_plainPart_colours hB
    (isCoCartesianEdge_spectralFamily_keepColours X BG))
      (fun f ha hl => exists_value_spectralFamily X BG f ha hl hcol₂) m
  have ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) := ⟨_, rfl⟩
  have ht₁ : ForgetsColours m (toModuleAlone (labelled (steps.{u + 1} 1) m)) := ⟨_, rfl⟩
  obtain ⟨P, -, hP⟩ := exists_spreadSheaves_of_isPullback
    (IsPullback.of_hasPullback (representationFamily.proj X BG)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
    (x := labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)
    (colours_moduleObject (Fin.elim0 : Fin 0 → _))
  obtain ⟨P₁, -, hP₁⟩ := exists_spreadSheaves_of_isPullback
    (IsPullback.of_hasPullback (representationFamily.proj X BG)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
    (x := labelled (steps 1) m) rfl
  have h₀ {O} (hO : sheafClass O = 1) := isEquivalence_act_satakeFamily hG hS.1 hC hr hP ht
    (fun hg => carries_colourAction_of_isPair hS.1 hC hL hA (fun e _ hO N =>
      isAction_of_sheafClass_eq_one hC hL hG hS hA e N hO) (sheafClass_structureSheaf _) hg)
        (O := O) (hO ▸ isUnit_one)
  have h₀' {O} (hO : sheafClass O = 1) :=
    isEquivalence_act_spectralFamily hr' hP ht (O := O) (hO ▸ isUnit_one)
  refine ⟨hcol₁, hcol₂, F, hr, hr', P, ht, hF, hP, fun {x} hx {O} hO => ?_⟩
  refine of_steps (s := fun j => actUpTo j (Fin.last 1)) (fun _ => rfl)
    (fun j => act_actUpTo j (Fin.last 1) 0) hP hP₁ ht ht₁ (v := fun i => toSkeleton (x i))
    (R := fun W => ∀ n, SatakeTheory.KeepsCouniversal F hr hr' (𝟭 _) W n) (fun O hO n _ _ hc V => ?_)
    (fun j D hD U V ⟨Q⟩ hU => keepsCouniversal_of_product Q (fun n _ _ hc V => ?_) hU) hO
  · have := h₀ hO
    have := h₀' hO
    exact bijective_actHom_of_isEquivalence _ hr hr' _ hc V
  · exact bijective_actHom_step _ hr hr' hP hP₁ ht ht₁ (fun _ => h₀) (fun _ => h₀') j (hx ⟨j⟩) hD
      hc V

end CoarseFunctor

end SatakeTheory
