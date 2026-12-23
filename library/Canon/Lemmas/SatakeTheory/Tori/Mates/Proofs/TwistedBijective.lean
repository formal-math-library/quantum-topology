import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.CrystalWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.NaturalProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.TwistedWords

/-!
# Twisted crystals keep couniversal arrows

For the classifying stack of a torus let a functor commute with the action of colours.  If crystals
send the arrows that are couniversal for it to arrows that are couniversal among those out of values
of crystals, then crystals that are twisted by characters keep couniversal arrows.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.bijective_actHom_of_crystals`
-/

universe v u' u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory.Tori

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {m : ℕ} {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X B} (Y : ColourEmbedding q (representationFamily.proj X B) col)
  (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X B)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo Y.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (Y.keptMap ≫ pullback.snd (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η) {Λ : Type u}
  [AddCommGroup Λ] (χ : Multiplicative Λ →* (SheafClasses B)ˣ)
  (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B))
  -- the functor
  {𝒩 : Type u'} [Category.{v} 𝒩]
  {r' : 𝒩 ⥤
    ((truncation 2).obj (relabelledColours (representationFamily.proj X B))).HomotopyCategory}
  (F : LinearHom (indexFunctor (pullback.snd (representationFamily.proj X B)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo Y.keptMap) r')
  (hten' : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X B)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) r'
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))

include hP hJ hη hχ

/-- **Twisted crystals keep couniversal arrows** if crystals keep them among the arrows out of
values of crystals. -/
theorem bijective_actHom_of_crystals
    {R : (r' ⋙ indexFunctor _).Fiber (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) ⥤ _}
    (adj : F.fibreFunctor ⊣ R)
    (hu : ∀ {O : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌},
      IsUnit (sheafClass O) → (act hten' (((mapHo P ⋙ fibreToFiber _ _) ⋙
        fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))).IsEquivalence) :
    let w := (mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let w' := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let t := wordValues hten w' ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∀ {N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
      (_ : ∀ {U M} {c : F.fibreFunctor.obj U ⟶ M},
        (∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ c) → ∀ G,
          Function.Bijective fun d : t.obj G ⟶ hten.valueFiber (w'.obj (hoObj N)) U =>
            F.fibreFunctor.map d ≫ actHom F hten hten' (w'.obj (hoObj N)) c)
      {A : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌} {l : Labels.{u} m → Λ}
      (_ : sheafClass A = pullbackClass (spreadProj X B (Labels.{u} m)) (sheafClass N) *
        characterClass X χ (Labels.{u} m) (.ofAdd l))
      {U M} {c : F.fibreFunctor.obj U ⟶ M}
      (_ : ∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ c) (V),
        Function.Bijective fun d : V ⟶ hten.valueFiber (w.obj (hoObj A)) U =>
          F.fibreFunctor.map d ≫ actHom F hten hten' (w.obj (hoObj A)) c := by
  intro w w' t N hN A l hA U M c hc V
  choose O hO using fun l : Labels.{u} m → Λ =>
    exists_sheafClass_eq (Y := spreadPrestack X B (Labels.{u} m))
      (characterClass X χ (Labels.{u} m) (.ofAdd l))
  choose C hC using fun l : Labels.{u} m → Λ =>
    exists_sheafClass_eq (Y := spreadPrestack X B (Labels.{u} m))
      (characterClass X χ (Labels.{u} m) (.ofAdd l) *
        pullbackClass (spreadProj X B (Labels.{u} m)) (sheafClass N))
  have hu' (l) : IsUnit (sheafClass (O l)) := (hO l).symm ▸ Units.isUnit _
  let N' := (underlyingPullback (spreadProj X B (Labels.{u} m))).app (op ⦋0⦌) N
  have hN' : sheafClass N' = pullbackClass (spreadProj X B (Labels.{u} m)) (sheafClass N) :=
    (pullbackClass_sheafClass _ N).symm
  have hA₁ (l) := isEquivalence_act_colours Y hten ht hP hJ (hu' l)
  have hA₂ (l) := hu (hu' l)
  have hB := bijective_actHom_of_twists F hten hten' adj t (W := w.obj (hoObj N'))
    (O := fun l => w.obj (hoObj (O l))) (A := fun l => w.obj (hoObj (C l)))
    (fun l => (nonempty_wordProduct hP ht (by rw [hC, hO, hN'])).some)
    (fun l => (nonempty_wordProduct hP ht (by rw [hC, hO, hN', mul_comm])).some)
    (fun l _ _ _ hc V => bijective_actHom_of_isEquivalence F hten hten' (w.obj (hoObj (O l))) hc V)
    (fun _ => isIso_of_isColocal_characters Y hten ht hP hJ hη χ hχ hO) hN hc
  obtain ⟨Q⟩ := nonempty_wordProduct hP ht (A := A) (B := O l) (C := N')
    (by rw [hA, hO, hN', mul_comm])
  exact Q.bijective_actHom F hten hten' (bijective_actHom_of_isEquivalence F hten hten' _ hB V)

end SatakeTheory.Tori
