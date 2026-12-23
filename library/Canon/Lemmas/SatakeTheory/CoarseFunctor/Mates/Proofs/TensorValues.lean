import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Proofs.Correspondence
import Canon.Lemmas.SatakeTheory.Tori.Mates.ColourComparison
import Canon.Lemmas.SatakeTheory.Tori.Mates.FamilyMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourWords

/-!
# Values of tensor products of colours

In a family with colours that are embedded in the sections of colours, the value of a tensor product
of two colours is the value of the first one, on which the second one acts.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main result

* `SatakeTheory.CoarseFunctor.nonempty_orbit_tensor_iso`
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo fibreHoAt)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator ColourEmbedding

/-- Objects of a fibre of a map over the base, over a third family. -/
theorem exists_fibreHoAt_eq {D : Type w} [Category.{0} D] {K M C : SSet.{w}} {p : C ⟶ nerve D}
    {κ : M ⟶ C} {pM : M ⟶ nerve D} (hκ : κ ≫ p = pM) {o : D}
    (f : K ⟶ (fibre pM (nerveEquiv.symm o) : SSet.{w})) :
    ∃ f' : K ⟶ (fibre (κ ≫ p) (nerveEquiv.symm o) : SSet.{w}),
      f' ≫ (fibre _ _).ι = f ≫ (fibre _ _).ι ∧
        mapHo f' ⋙ fibreHoAt p κ (nerveEquiv.symm o) = mapHo f ⋙ hoFibre hκ o := by
  subst hκ
  exact ⟨f, rfl, rfl⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X W} (Y : ColourEmbedding q (representationFamily.proj X W) col)
  {m : ℕ} (hq : IsCoCartesianFibration q)
  (hcol : col ≫ representationFamily.proj X W = q ≫ nerveMap PlainOperator.colours)
  (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo Y.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (hten' : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol))
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  {P : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X W)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)
  {V : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X W) (nerveMap LabelledOperator.colours))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι)

include hten hP hV hq in
/-- **Values of tensor products of colours**: the second colour acts on the value of the first. -/
theorem nonempty_orbit_tensor_iso
    {Z O Z' : (QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass Z' = sheafClass Z * sheafClass O) :
    Nonempty ((hoFibre (moduleColours_comp hcol) _).obj
        (hoObj ((V ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z')) ≅
      hten'.valueFiber (((mapHo P ⋙ fibreToFiber _ _) ⋙
        fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))
          ((hoFibre (moduleColours_comp hcol) _).obj
            (hoObj ((V ≫ fibreMap Y.orbit Y.orbit_comp _).app _ Z)))) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hR := isCoCartesianFibration_representationFamily X W
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hm (spreadPrestack X W (Labels.{u} m)))
  obtain ⟨J, hJ, hJV⟩ := exists_fibreHoAt_eq Y.keptMap_comp V
  obtain ⟨i⟩ := nonempty_wordAction_colours_iso Y hten ht hP (by rw [reassoc_of% hJ, hV]) hT
  let F := Y.orbitHom hq hR hcol
  let w := ((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj
    (hoObj O)
  obtain ⟨a⟩ := sheafClass_eq_iff.1 (h.trans (sheafClass_tensorProduct hm hT Z O).symm)
  have j : (mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj Z') ≅
      hten.valueFiber w ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj Z)) :=
    (mapHo J ⋙ fibreHoAt _ _ _).mapIso a ≪≫ i.app (hoObj O, hoObj Z)
  rw [hJV] at j
  let x := (mapHo V ⋙ hoFibre Y.keptMap_comp _).obj (hoObj Z)
  have := F.isIso_comp hten hten' w x
  let c := asIso (F.comp hten hten' w x)
  exact ⟨F.fibreFunctor.mapIso j ≪≫ c⟩

end SatakeTheory.CoarseFunctor

end
