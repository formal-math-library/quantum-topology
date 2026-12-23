import Canon.Lemmas.LanglandsTheory.Tori.Relative.Correspondence
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalMorphisms
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Orbit.LocalEdges

/-!
# The universal colours when new labels are identified

Let a family over the operators of Hecke actions be embedded in the sections of colours.  Suppose
that its modules are the sheaves on local systems with tuples of points, compatibly with maps of
labels, and that the values of colours with a character are their restrictions to tuples.  Then the
universal colours keep coCartesian edges along maps that identify new labels of a module.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.exists_relabelled`, `SatakeTheory.Carries.relabelled`: modules with new labels.
* `SatakeTheory.Tori.isCoCartesianEdge_adjoint_of_labels`: the universal colours.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
  MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
  LanglandsStatement LanglandsSpectral
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)
open Limits (IsZero pullback pullback.snd pullback.fst)

noncomputable section

namespace SatakeTheory

section

variable {A K : SSet.{u}} {Q : A ⟶ nerve HeckeActionOperad.{u}}

/-- A family of modules with as many labels as `T` has new ones, as modules with new labels. -/
theorem exists_relabelled (T : LabelledOperator.{u}) {v' : K ⟶ fibre Q
      (nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.relabel.obj T)))}
    (hv : IsEquivalence v') :
    ∃ v : K ⟶ fibre (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
        (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm T), IsEquivalence v ∧
      v ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = v' ≫ (fibre _ _).ι := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke))) (s := nerveEquiv.symm T)
    (v := nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.relabel.obj T)))
    (ComposableArrows.ext₀ rfl)
  have := hv.2.1
  exact ⟨_, hv.comp (isEquivalence_of_isIso e.inv), (Category.assoc _ _ _).trans
    (congrArg (v' ≫ ·) ((Iso.inv_comp_eq e).2 he.symm))⟩

/-- What is carried in a family is carried among the modules with new labels. -/
theorem Carries.relabelled (hQ : IsCoCartesianFibration Q) {S T : LabelledOperator.{u}} {f : S ⟶ T}
    {v : K ⟶ fibre (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm S)}
    {v' : K ⟶ fibre Q
      (nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.relabel.obj S)))}
    (hv : v ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = v' ≫ (fibre _ _).ι)
    {w : K ⟶ fibre (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm T)}
    {w' : K ⟶ fibre Q
      (nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.relabel.obj T)))}
    (hw : w ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = w' ≫ (fibre _ _).ι)
    (h : Carries Q (PlainOperator.toHecke.map (LabelledOperator.relabel.map f)) v' w') :
    Carries (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveMap LabelledOperator.relabel)) f v w :=
  .of_isPullback_of_heq (F := LabelledOperator.relabel ⋙ PlainOperator.toHecke)
    ((IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)) hQ rfl rfl HEq.rfl
    hv hw h

end

namespace Tori

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {B : Prestack k} {Λ : Type u} [AddCommGroup Λ] (χ : Multiplicative Λ →* (SheafClasses B)ˣ)
  {s t m n : ℕ} {a : Fin s → Fin (m + 1)} {b : Fin t → Fin (n + 1)}
  (f : (⟨PlainOperator.moduleObject s, m, a⟩ : LabelledOperator.{u + 1}) ⟶
    ⟨PlainOperator.moduleObject t, n, b⟩)
  (h : ∀ Z : qcohHo.obj (op (spreadPrestack X B (Labels n))),
    (∀ l N, Subsingleton ((characterFunctor X χ l).obj N ⟶ Z)) → IsZero Z)
  {V : (QCoh (spreadPrestack X B (Labels m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X B) (nerveMap LabelledOperator.colours))
      (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, a⟩)} (hV : IsEquivalence V)
  (hVs : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)

include h hV hVs

/-- **The universal colours keep coCartesian edges that identify new labels**, if the values of
colours with a character are restrictions to tuples, up to equivalences `D` and `D'` of the modules
with sheaves on local systems with tuples. -/
theorem isCoCartesianEdge_adjoint_of_labels {A : SSet.{u + 1}}
    {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} (hQ : IsCoCartesianFibration Q)
    {col : pullback Q (nerveMap PlainOperator.toHecke) ⟶ representationFamily X B}
    (Y : ColourEmbedding (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (representationFamily.proj X B) col)
    {D : (QCoh (localSystemsWithTuples X B (Labels m)) : SSet.{u + 1}) ⟶
      fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1)))}
    {D' : (QCoh (localSystemsWithTuples X B (Labels n)) : SSet.{u + 1}) ⟶
      fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject (n + 1)))} (hD' : IsEquivalence D')
    (hDD' : Carries Q (PlainOperator.toHecke.map (LabelledOperator.relabel.map f)) D
      (underlyingPullback (tupleChange X B fun i : Labels.{u} m =>
        (⟨LabelledOperator.Hom.label f i.down⟩ : Labels.{u} n)) ≫ D'))
    {M : (QCoh (localSystemsWithTuples X B (Labels m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
        (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, a⟩)} (hM : IsEquivalence M)
    (hMD : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = D ≫ (fibre _ _).ι)
    (hY : ∀ l N, Nonempty ((mapHo (V ≫ fibreMap Y.orbit Y.orbit_comp _)).obj
      ((characterFunctor X χ l).obj N) ≅ (mapHo M).obj
        ((sheafPullback (restrictToTuple X B _)).obj ((characterFunctor X χ l).obj N))))
    {e} (he : IsCoCartesianEdge (pullback.snd _ _) e)
    (hef : (pullback.snd _ (nerveMap LabelledOperator.relabel)).app _ e =
      ComposableArrows.mk₁ f) :
    IsCoCartesianEdge (pullback.snd _ _) (Y.adjoint.app _ e) := by
  obtain ⟨V', hV', hVs'⟩ := exists_newColours_of_spreadSheaves X B b
  obtain ⟨M', hM', hMD'⟩ := exists_relabelled ⟨PlainOperator.moduleObject t, n, b⟩ hD'
  let φ : Labels.{u} m → Labels.{u} n := fun i => ⟨LabelledOperator.Hom.label f i.down⟩
  have hφ : Function.Surjective φ := fun ⟨j⟩ =>
    have ⟨i, hi⟩ := LabelledOperator.Hom.surjective f j
    ⟨⟨i⟩, congrArg ULift.up hi⟩
  refine isCoCartesianEdge_rightAdjoint_of_carries (I := { p : (Labels.{u} m → Λ) × _ //
      AcyclicOver (tuplesToPower X (Labels.{u} m)) (avoiding _ (constantOn X (Setoid.ker φ))) p.2 })
    Y.isOver (.of_isPullback (IsPullback.of_hasPullback _ _)
      (isCoCartesianFibration_representationFamily X B))
    (.of_isPullback (IsPullback.of_hasPullback _ _)
      (.of_isPullback (IsPullback.of_hasPullback _ _) hQ)) hV hV' (carries_newLabels f hVs hVs')
    hM hM' (s := underlyingPullback (tupleChange X B φ)) (.relabelled hQ hMD ?_ hDD')
    (z := fun p => (characterFunctor X χ p.1.1).obj p.1.2) (fun p => hY _ _) (fun p v => ?_)
    (fun p v => ?_) (fun t ht => ?_) he hef
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hMD').trans (Category.assoc _ _ _).symm)
  · exact (p.2.line (p := spreadProj X B (Labels.{u} m)) (cutOut_constantOn _)
      (characterClass X χ _ (.ofAdd p.1.1))).bijective_map_sheafPullback hφ
        (isPullback_spreadDiagonal X B hφ) v
  · refine AcyclicOver.bijective_map_sheafPullback hφ (isPullback_tupleChange X B φ)
      (p := prod.snd (localSystems X B) (tuplesDeRham X (Labels.{u} m)))
      (f := prod.snd (localSystems X B) (tuplesDeRham X (Labels.{u} n))) ?_ v
    have w : restrictToTuple X B (Labels.{u} m) ≫ spreadProj X B _ ≫ tuplesToPower X _ =
        prod.snd (localSystems X B) (tuplesDeRham X (Labels.{u} m)) ≫ tuplesToPower X _ :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (restrictToTuple_comp_spreadProj X B (Labels.{u} m)))
    exact w ▸ (p.2.line (p := spreadProj X B (Labels.{u} m)) (cutOut_constantOn _)
      (characterClass X χ _ (.ofAdd p.1.1))).sheafPullback_obj (restrictToTuple X B _)
  · refine isIso_of_characterFunctor X χ h t fun l' N' => ?_
    obtain ⟨l, N, hN, ⟨i⟩⟩ := exists_characterFunctor_iso hφ χ l' N'
    exact LanglandsTheory.bijective_comp_of_iso i t (ht ⟨(l, N), hN⟩)

end Tori

end SatakeTheory

end
