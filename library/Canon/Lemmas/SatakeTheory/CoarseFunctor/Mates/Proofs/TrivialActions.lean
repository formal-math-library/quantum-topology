import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedSection
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.SourceColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ConstantTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeColours
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewLabelledCrystals
import Canon.Lemmas.SatakeTheory.Tori.Mates.LabelledIteration
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ActedObjects
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Structure sheaves as colours act trivially

A structure sheaf, as a Hecke colour, acts trivially on every module of the spectral family, at all
labels.  In the family over the sources of a Satake map this holds if structure sheaves with one
label act trivially.  So every object is the value of one colour that acts at all labels of the
module.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.isAction_trivial`: the action of structure sheaves on half-twisted
  crystals.
* `SatakeTheory.exists_edge_actOn_spectralFamily`,
  `SatakeTheory.CoarseFunctor.exists_edge_actOn_satakeFamily`: objects of the two families as values
  of one colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel moduleObject heckeObject)

noncomputable section

namespace SatakeTheory

open LabelledOperator

section Spectral

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Structure sheaves act trivially** on families of modules in the spectral family. -/
theorem exists_isPair_carries_spectralFamily {n : ℕ} {K : SSet.{u + 1}}
    {O : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    (N : K ⟶ (fibre (spectralFamily.proj X W) (nerveEquiv.symm (moduleObject (n + 1))) :
      SSet.{u + 1})) :
    ∃ g, IsPair (spectralFamily.keepColours_proj X W) (forgetColours (wholeObj n) (n + 1))
        (SSet.const O ≫ fromSpreadSheaves X W n) N g ∧
      Carries (spectralFamily.proj X W) (colourAction n id) g N := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have := hQ.1
  have := quasicategory_qcoh (localSystemsWithTuples X W (Labels.{u} n))
  obtain ⟨-, -, G, -, hG⟩ := isEquivalence_fromTupleSheaves X W (n + 1)
  have h := hG.comp_left N
  rw [← Category.assoc, Category.comp_id] at h
  obtain ⟨g, hg⟩ := exists_isPair (spectralFamily.keepColours_proj X W) hQ
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
    (identifiesFibre_spectralFamily X W (forgetColours (wholeObj n) (n + 1)) rfl (fun _ => rfl)
      Function.bijective_id) (SSet.const O ≫ fromSpreadSheaves X W n)
    ((N ≫ G) ≫ fromTupleSheaves X W (n + 1))
  obtain ⟨T, hT⟩ := exists_tensorProduct
    (qcohMonoidal hq (localSystemsWithTuples X W (Labels.{u} n)))
  have h₁ := (LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_eq_one hq
    ((pullbackClass_sheafClass (restrictToPoints X W (id : Fin (n + 1) → _)) O).symm.trans
      ((congrArg _ hO).trans (map_one _))) hT).comp_left (N ≫ G)
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id] at h₁
  obtain ⟨x, pr, t, ht⟩ := exists_isPointwiseTensorOf_pair hT
    ((areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hq _) hT _ _).trans h₁)
  exact ⟨g, ⟨hg.1, hg.2.of_target h⟩, (carries_colourAction (e := id) hg (x := x) (pr := pr)
    (u := t) ((SSet.const_comp _ _).symm ▸ ht)).of_target h⟩

/-- **Every object of the spectral family is the value of one colour.** -/
theorem exists_edge_actOn_spectralFamily (P : FactorisationOperad.{u + 1}) (m : ℕ)
    (x : (relabelled (plainProj (spectralFamily.proj X W))) _⦋0⦌)
    (hx : (pullback.snd (plainProj (spectralFamily.proj X W))
      (nerveMap LabelledOperator.relabel)).app _ x = nerveEquiv.symm (labelled P m)) :
    ∃ e : (relabelled (plainProj (spectralFamily.proj X W))) _⦋1⦌,
      IsCoCartesianEdge (pullback.snd _ _) e ∧
        (relabelled (plainProj (spectralFamily.proj X W))).δ 0 e = x ∧
        (pullback.snd _ (nerveMap LabelledOperator.relabel)).app _ e =
          ComposableArrows.mk₁ (actOn P m) :=
  exists_edge_actOn (hc := spectralFamily.keepColours_proj X W)
    (SpectralFibration.isCoCartesianFibration_spectralFamily X W)
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X W)
    (isCoCartesianEdge_spectralFamily_keepColours X W)
    (fun _ _ => identifiesFibre_spectralFamily X W _ rfl (fun _ => rfl) Function.bijective_id)
    (exists_isEquivalence_lift_representations X W) (fun {n} N => by
      obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X W (Labels.{u} n)))
      obtain ⟨g, -, hg⟩ := exists_isPair_carries_spectralFamily hO N
      exact ⟨g, hg⟩) P m x hx

end Spectral

namespace CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
      ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
          (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)

include hG hL hA hone

/-- **Structure sheaves act trivially** on all modules, at all labels, if those with one label do
so. -/
theorem isAction_trivial {n s : ℕ} (e : Fin (n + 1) → Fin s)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    (N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1})) :
    IsAction χ hχ e (SSet.const O ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) N N := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have hSe (e) (he : IsCoCartesianEdge (representationFamily.proj X BG) e) :
      IsCoCartesianEdge (automorphicFamily.proj k H X) (S.app _ e) :=
    (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hR _).2 (hS.choose_spec.1 e
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
        (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG) _).1 he))
  induction n with
  | zero => exact hone e hO N
  | succ n ih =>
    obtain ⟨P, hP⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} n)))
    obtain ⟨P', hP'⟩ := exists_sheafClass_eq
      (1 : SheafClasses (spreadPrestack X BG (Labels.{u} 0)))
    obtain ⟨d, h₂, h₃, h₄⟩ := exists_exteriorColours (X := X) (W := BG) (K := Δ[0]) (n := n)
      (r := 0) (V := SSet.const P) (V' := SSet.const P') (N := SSet.const O) (by
        rw [SSet.const_comp, SSet.const_comp]
        refine isTensorOfSheaves_const ?_
        rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass, hP, hP', hO, map_one, map_one,
          one_mul])
    obtain ⟨a, ha⟩ := exists_isAction hG hL hA e
      (SSet.const O ≫ fromSpreadSheaves X BG (n + 1) ≫ fibreMap S hS.choose _) N
    exact ha.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _) (IsAction.iterate_at hG hL hA (h₂.map hS.choose hSe)
        (h₃.map hS.choose hSe) (h₄.map hS.choose hSe) (ih (e ∘ leftLabel n 0) hP)
        (hone (e ∘ rightLabel n 0) hP' N) ha)

/-- **Structure sheaves act trivially** on modules over the sources of a Satake map. -/
theorem carries_colourAction_of_isPair {n : ℕ}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    {N : Δ[0] ⟶ (fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (moduleObject (n + 1))) : SSet.{u + 1})}
    {g : Δ[0] ⟶ (fibre (satakeFamily.proj hχ S)
      (nerveEquiv.symm (ModuleFibre.withModule (wholeObj n) (n + 1))) : SSet.{u + 1})}
    (hg : IsPair (satakeFamily_colours_proj hχ hS) (forgetColours (wholeObj n) (n + 1))
      (SSet.const O ≫ fromSpreadSheaves X BG n) N g) :
    Carries (satakeFamily.proj hχ S) (colourAction n id) g N := by
  have hfst := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have hg' : IsColoured χ hχ (SSet.const O ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _)
      (N ≫ forgetSource hχ S _) (g ≫ forgetSource hχ S _) := by
    refine ⟨?_, hg.2.map rfl hfst⟩
    have e := hg.1.comp_right (fibreMap S hS.choose _)
    rwa [Category.assoc, ← forgetSource_coloursAt hS, ← Category.assoc, Category.assoc] at e
  exact carries_of_forgetSource hS hG hL hA rfl
    ((isAction_trivial hS hG hL hA hone id hO _).carries hG hL hA hg')

/-- **Every object of the family over the sources is the value of one colour.** -/
theorem exists_edge_actOn_satakeFamily (P : FactorisationOperad.{u + 1}) (m : ℕ)
    (x : (relabelled (plainProj (satakeFamily.proj hχ S))) _⦋0⦌)
    (hx : (pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel)).app _ x = nerveEquiv.symm (labelled P m)) :
    ∃ e : (relabelled (plainProj (satakeFamily.proj hχ S))) _⦋1⦌,
      IsCoCartesianEdge (pullback.snd _ _) e ∧
        (relabelled (plainProj (satakeFamily.proj hχ S))).δ 0 e = x ∧
        (pullback.snd _ (nerveMap LabelledOperator.relabel)).app _ e =
          ComposableArrows.mk₁ (actOn P m) :=
  exists_edge_actOn (hc := satakeFamily_colours_proj hχ hS)
    (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
    (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG)
    (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA)
    (fun P s => identifiesFibre_satakeFamily hχ hS hG hL hA
      (identifiesFibre_forgetColours hG hL hA P s)) (exists_isEquivalence_lift_representations X BG)
    (fun {n} N => by
      obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} n)))
      obtain ⟨g, hg⟩ := exists_isPair (satakeFamily_colours_proj hχ hS)
        (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
        (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
        (identifiesFibre_satakeFamily hχ hS hG hL hA (identifiesFibre_forgetColours hG hL hA
          (wholeObj n) (n + 1))) (SSet.const O ≫ fromSpreadSheaves X BG n) N
      exact ⟨g, carries_colourAction_of_isPair hS hG hL hA hone hO hg⟩) P m x hx

end CoarseFunctor

end SatakeTheory

end
