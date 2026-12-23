import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.LabelSections
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PointMaps

/-!
# Maps of spectral spaces over one operation

Over a space of tuples with one operation a map of spectral spaces is the one of families of points,
one for each label, that agree where the labels meet.

## Main results

* `SatakeTheory.IsLabelling.exists_isPullback_map`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K : SSet.{u + 1}}
  {t : K ⟶ (operationTuples X).left} {J : Type} {l : ∀ x : K _⦋0⦌, J → TupleLabel X (tupleAt t x)}

/-- **A map of spectral spaces over a labelled space** is that of linked families. -/
theorem IsLabelling.exists_isPullback_map (hl : IsLabelling t l) {P Y : Prestack k} (φ : P ⟶ Y) :
    ∃ (e : (linkedFamilies P.proj (t ≫ operationTuples.toAlgebras X) (meetingLocus t l) :
        SSet.{u + 1}) ⟶ (spectralSpace X P).left)
      (e' : (linkedFamilies Y.proj (t ≫ operationTuples.toAlgebras X) (meetingLocus t l) :
        SSet.{u + 1}) ⟶ (spectralSpace X Y).left),
      IsPullback e (linkedFamilies.proj P.proj (t ≫ operationTuples.toAlgebras X)
        (meetingLocus t l)) (spectralSpace X P).hom t ∧
      IsPullback e' (linkedFamilies.proj Y.proj (t ≫ operationTuples.toAlgebras X)
        (meetingLocus t l)) (spectralSpace X Y).hom t ∧
      e ≫ spectralSpace.map X φ =
        linkedFamilies.map (Prestack.Hom.points_proj φ) _ (meetingLocus t l) ≫ e' := by
  obtain ⟨s, hs, hsurj, hW⟩ := hl.exists_isPullback_labels
  obtain ⟨e, he, hv⟩ := hW P
  obtain ⟨e', he', hv'⟩ := hW Y
  let m := linkedFamilies.map (Prestack.Hom.points_proj φ) (t ≫ operationTuples.toAlgebras X)
    (meetingLocus t l)
  refine ⟨e, e', he, he', variablePower.hom_ext (f := e ≫ spectralSpace.map X φ) (f' := m ≫ e')
    (he.w.trans (congrArg (m ≫ ·) he'.w).symm) fun {n} x z h h' => ?_⟩
  obtain ⟨j, hj⟩ := exists_label_eq (isDiscreteRightFibration_classesOver X) hs hsurj
    ((linkedFamilies.proj P.proj (t ≫ operationTuples.toAlgebras X) (meetingLocus t l)).app n x) z
      (h.trans (ConcreteCategory.congr_hom (NatTrans.congr_app he.w n) x))
  exact (congrArg ((Prestack.Hom.points φ).app n) (hv x z h j hj)).trans
    (hv' (m.app n x) z h' j hj).symm

end SatakeTheory

end
