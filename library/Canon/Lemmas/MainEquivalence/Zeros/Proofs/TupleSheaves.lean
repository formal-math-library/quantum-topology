import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ChartInvariants
import Canon.Lemmas.MainEquivalence.Lines.Proofs.BundleCoproducts
import Canon.Lemmas.MainEquivalence.UnitCones.Proofs.EmptyElements
import Canon.Lemmas.MainEquivalence.Zeros.DivisorDegree
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Universal invariant arrows at the zeros of a section

Symmetric sheaves on tuples of points are sheaves with an action of the permutations of the points.
Universal invariant arrows from such sheaves to a sheaf on the stack of lines restrict to the scheme
of the ordered zeros of a section of a line: there the arrow of tuples with as many entries as the
degree of the line is universal among invariant arrows to sheaves from the chart of the line.

## Main definitions

* `MainEquivalence.TupleSheaf`: symmetric sheaves on tuples; `TupleSheaf.restrict`: their
  restrictions to a scheme.
* `MainEquivalence.zerosChart`: the map from the zeros of a section to the chart of the line.

## Main results

* `MainEquivalence.isUniversalInvariant_zeros`: the restriction is universal.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open HopfAlgebra ClassicalLanglands LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement
open LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.Tori
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh sheafPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- Sheaves are zero if they are in the homotopy category. -/
theorem isZero_colours [CharZero k] {A : Prestack k}
    (h : ∀ N : StableHomotopy (isStableCategory_qcoh A), Limits.IsZero N) (N : sheafColours A) :
    Limits.IsZero N :=
  have := isEquivalence_toSheafColours A
  (InfinityCat.Operators.isZero_obj_of_isEquivalence (toSheafColours A)
    (h ((toSheafColours A).objPreimage N))).of_iso ((toSheafColours A).objObjPreimageIso N).symm

section Letters

variable [CharZero k] (X : Over (Spec (CommRingCat.of k))) (ι : Type u)

/-- **Symmetric sheaves** on tuples of points: the permutations of the points act on them. -/
abbrev TupleSheaf :=
  ActedSheaf (s := fun σ : Equiv.Perm ι => tuplesDiagonal X σ) fun σ τ =>
    (tuplesDiagonal_comp X τ σ).symm

variable {X ι}

/-- The restriction to a scheme with maps to the curve that the group permutes. -/
def TupleSheaf.restrict (M : TupleSheaf X ι) {T : Over (Spec (CommRingCat.of k))}
    {y : ι → (T ⟶ X)} {a : Equiv.Perm ι → (T ⟶ T)} (ha : ∀ v w, a v ≫ a w = a (v * w))
    (hy : ∀ w i, a w ≫ y i = y (w i)) : ActedSheaf (s := fun w => (schemeDeRham k).map (a w))
      fun v w => ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (ha v w)) :=
  ActedSheaf.pullback M _ (tupleMap y) fun σ => deRhamMap_tupleMap (hy σ)

end Letters

variable {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {I : Type*} {ι : I → Type u} [∀ j, Fintype (ι j)] {j : I} {ℓ : BunPoint X (lineUnits k)}
  {T : Over (Spec (CommRingCat.of k))} {y : ι j → (T ⟶ X)}
  {κ : (schemePointsPrestack T).toBasedCategory ⥤ᵇ
    (sliceTotal (divisorMap X (ι j)) ℓ).toBasedCategory}
  (hκ : κ.comp (elementsProj _ _) = schemeTuple y)

variable (κ) in
/-- The map from a scheme with points on the curve to the chart of a line. -/
def zerosChart : (schemeDeRham k).obj T ⟶
    (elementsPrestack (bunStack X (lineUnits k)) (coyoneda.obj (op ℓ))).deRham :=
  deRhamMap (κ.comp (sliceMap (divisorMap X (ι j)) ℓ))

/-- The tuples with a map from a line to the line of the divisor. -/
theorem slice_comp_divisorOfTuple (ι : Type u) [Fintype ι] :
    (deRhamMap (elementsProj (pointsStack X ι) _) ≫ stackTuples X ι) ≫ divisorOfTuple X ι =
      deRhamMap (sliceMap (divisorMap X ι) ℓ) ≫
        deRhamMap (elementsProj (bunStack X (lineUnits k)) (coyoneda.obj (op ℓ))) := by
  have := isIso_stackTuples X ι
  have h : stackTuples X ι ≫ divisorOfTuple X ι = deRhamMap (divisorMap X ι) :=
    IsIso.hom_inv_id_assoc _ _
  exact ((Category.assoc _ _ _).trans (congrArg (deRhamMap (elementsProj _ _) ≫ ·) h)).trans
    (deRhamMap_sliceMap_comp (divisorMap X ι) ℓ).symm

include hκ

/-- The tuple of the points. -/
theorem deRhamMap_comp_stackTuples : deRhamMap κ ≫
    deRhamMap (elementsProj (pointsStack X (ι j)) _) ≫ stackTuples X (ι j) = tupleMap y :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ stackTuples X (ι j))
    ((deRhamMap_comp' _ _).symm.trans (congrArg deRhamMap hκ)))

/-- The line of the points. -/
theorem tupleMap_comp_divisorOfTuple : tupleMap y ≫ divisorOfTuple X (ι j) = zerosChart κ ≫
    deRhamMap (elementsProj (bunStack X (lineUnits k)) (coyoneda.obj (op ℓ))) := by
  have h : zerosChart κ = deRhamMap κ ≫ deRhamMap (sliceMap (divisorMap X (ι j)) ℓ) :=
    deRhamMap_comp' _ _
  rw [← deRhamMap_comp_stackTuples hκ, h, Category.assoc, slice_comp_divisorOfTuple]
  exact (Category.assoc _ _ _).symm

variable [CharZero k]

/-- The restriction of sheaves on the stack of lines to the points. -/
theorem colourPullback_zerosChart :
    colourPullback (divisorOfTuple X (ι j)) ⋙ colourPullback (tupleMap y) =
      colourPullback (deRhamMap (elementsProj (bunStack X (lineUnits k)) (coyoneda.obj (op ℓ)))) ⋙
        colourPullback (zerosChart κ) :=
  (colourPullback_comp rfl).symm.trans ((congrArg colourPullback
    (tupleMap_comp_divisorOfTuple hκ)).trans (colourPullback_comp rfl))

/-- **Universal invariant arrows restrict to the zeros of a section** of a line. -/
theorem isUniversalInvariant_zeros {M : ∀ j, TupleSheaf X (ι j)}
    {Q : sheafColours (bunStack X (lineUnits k)).deRham}
    {t : ∀ j, (M j).obj ⟶ (colourPullback (divisorOfTuple X (ι j))).obj Q}
    (ht : IsUniversalInvariant (fun j => (M j).onArrows fun σ =>
      colourPullback_of_comp (tuplesDiagonal_divisorOfTuple σ)) t)
    [Algebra.Smooth k ℓ.algebra] (hℓ : (bunStack X (lineUnits k)).HasInfinitesimalLifting ℓ)
    (hj : ∀ j', Fintype.card (ι j') = Fintype.card (ι j) → j' = j)
    (hd : HasFibreDegree (S := (algSpec (.of k)).obj (op ℓ.algebra))
      (ℓ.torsor.associatedBundle (FDComod.character k (1 : ℤ))) (Fintype.card (ι j)))
    (hf : (sheafPullback (deRhamMap κ)).Full ∧ (sheafPullback (deRhamMap κ)).Faithful)
    {a : Equiv.Perm (ι j) → (T ⟶ T)} (ha : ∀ v w, a v ≫ a w = a (v * w))
    (hay : ∀ w i, a w ≫ y i = y (w i))
    (haκ : ∀ w, (schemeDeRham k).map (a w) ≫ zerosChart κ = zerosChart κ) :
    IsUniversalInvariant
      (fun _ : Unit => ((M j).restrict ha hay).onArrows fun w => colourPullback_of_comp (haκ w))
      fun _ => squareArrow (colourPullback_zerosChart hκ) (t j) := by
  have := quasicategory_dgAlgebra k
  have : Algebra.Smooth k ((bunStack X (lineUnits k)).p.obj ℓ) := ‹Algebra.Smooth k ℓ.algebra›
  have := hf.1
  have := hf.2
  have := full_colourPullback (deRhamMap κ)
  have := faithful_colourPullback (deRhamMap κ)
  exact ht.restrictChart (leftFibrations_points_deRhamMap _
      (leftFibrations_pointsMap_elementsProj (bunStack X (lineUnits k)) (coyoneda.obj (op ℓ))))
    (hasPointwisePushforward_lines hℓ) (fun i => isPullback_divisorOfTuple X (ι i) ℓ)
    (fun i => slice_comp_divisorOfTuple (ι i)) M
    (fun i σ => tuplesDiagonal_divisorOfTuple σ) (i₀ := j)
    (fun i hi N => isZero_colours (isZero_of_isEmpty fun b _ =>
      ⟨fun f => hi (hj i (card_eq_of_hom_divisorMap hd f))⟩) N)
    (κ := deRhamMap κ) (deRhamMap_comp_stackTuples hκ) (deRhamMap_comp' _ _).symm
    (r := fun w => (schemeDeRham k).map (a w))
    (hr := fun v w => ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (ha v w)))
    (fun σ => deRhamMap_tupleMap (hay σ)) haκ _

end MainEquivalence
