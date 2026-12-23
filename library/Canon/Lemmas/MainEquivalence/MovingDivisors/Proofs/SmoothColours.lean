import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothDetection
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts

/-!
# Sheaves are zero if their complexes at smooth families are

## Main results

* `SatakeTheory.MainEquivalence.isZero_hoPull_pointsTo`: restrictions of crystals to smooth points.
* `SatakeTheory.MainEquivalence.zeroColours_of_smoothPoints`: sheaves on a locally closed part.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OneLabel (zeroColours)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartComplex isZero_of_chartModule)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {W : ClassicalPrestack k}

/-- All points and the points of the zero algebra are cut out by no function. -/
theorem cutOut_univ : CutOut W Set.univ {b | Subsingleton (W.p.obj b)} := fun a _ =>
  ⟨∅, fun b φ _ => ⟨by simp, by
    rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
    exact (Submodule.subsingleton_iff _).symm.trans subsingleton_iff_bot_eq_top.symm⟩⟩

/-- The points of the zero algebra and all points are cut out by the unit. -/
theorem cutOut_subsingleton : CutOut W {b | Subsingleton (W.p.obj b)} Set.univ := fun a _ =>
  ⟨{1}, fun b φ _ => ⟨subsingleton_iff_zero_eq_one.symm.trans (by simp [eq_comm]), by simp⟩⟩

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The restriction of a crystal to a smooth point is zero if its complex is. -/
theorem isZero_hoPull_pointsTo {b : W.obj} [Algebra.Smooth k (W.p.obj b)]
    {M : StableHomotopy (isStableCategory_qcoh W.deRham)} (h : IsZero ((chartComplex b).obj M)) :
    IsZero ((hoPull (deRhamMap (pointsTo b))).obj M) := by
  let V : ClassicalPrestack k := ofFunctor (coyoneda.obj (op (W.p.obj b)))
  let x : V.obj := ⟨W.p.obj b, 𝟙 _⟩
  have : Algebra.Smooth k (V.p.obj x) := ‹Algebra.Smooth k (W.p.obj b)›
  obtain ⟨i⟩ := Joint.nonempty_hoPull_chartComplex_iso (pointsTo b) (x := x) (pointLiftHom b x)
    (φ := 𝟙 _) (hφ := (W.exists_lift b (𝟙 (W.p.obj b))).choose_spec.choose_spec)
  refine isZero_of_chartModule (X := V) (ι := PUnit) (fun _ => x) (fun y _ p => ?_) fun _ n => ?_
  · obtain ⟨y', m, -, hm⟩ := Tori.holdsSmoothLocally_true y p
    exact ⟨⟨⟩, y', m, ⟨⟨y'.2, Category.id_comp (show W.p.obj b ⟶ y'.1 from y'.2)⟩⟩, hm⟩
  · obtain ⟨e⟩ := Joint.nonempty_chartModule_shift_iso x ((hoPull (deRhamMap (pointsTo b))).obj M) n
    exact (Functor.map_isZero _ ((Functor.map_isZero _ h).of_iso (i.app M))).of_iso e

/-- **A sheaf is zero over a locally closed part** when every smooth family in the part has a
dominant smooth extension at which its complex is zero. -/
theorem zeroColours_of_smoothPoints
    (hW : ∀ a : W.obj, IsReduced (W.p.obj a) →
      ∃ x : W.obj, Algebra.FiniteType k (W.p.obj x) ∧ Nonempty (x ⟶ a))
    {S O S' O' : Set W.obj} (h : CutOut W S O) (h' : CutOut W S' O') {M : sheafColours W.deRham}
    (hM : ∀ a ∈ S ∩ O', Algebra.Smooth k (W.p.obj a) → IsDomain (W.p.obj a) →
      ∃ (b : W.obj) (m : a ⟶ b) (_ : Algebra.Smooth k (W.p.obj b)), Nontrivial (W.p.obj b) ∧
        Function.Injective (W.p.map m).hom ∧ IsZero ((colourComplex b).obj M)) :
    zeroColours (S ∩ O') M := by
  have := isEquivalence_toSheafColours W.deRham
  refine ⟨(toSheafColours W.deRham).inv.obj M, ?_,
    ⟨(toSheafColours W.deRham).asEquivalence.counitIso.app M⟩⟩
  refine zeroOver_of_smoothPoints hW h h' fun a ha hs hd => ?_
  obtain ⟨b, m, _, hn, hi, hz⟩ := hM a ha hs hd
  exact ⟨b, m, hn, hi, isZero_hoPull_pointsTo hz⟩

end SatakeTheory.MainEquivalence

end
