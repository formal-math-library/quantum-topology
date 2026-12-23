import Canon.Lemmas.Tangle.Higher.LittleDisks.Proofs.ColouredSegal
import Canon.TangleGeneral.Assembly.Proofs.CubeBoundary

/-!
# The value of maps into iterated monoids at one point

A diagram on the multi-indices of length `d ≥ 1` is reduced when its levels with an index `0` are
weakly contractible, as in a `d`-fold iterated monoid.  A map into it from the configurations of
points is determined by its value at one point in the cell `(1, …, 1)`.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_evalAt_colouredPoint`: evaluation at the point at
  the origin is a weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat HigherCat
open CartesianMonoidalCategory (toUnit toUnit_unique)
open TangleGeneral.Local

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d : ℕ} {C : NUpleSimplicialSpace.{0} d}

/-- The coherent maps from a levelwise contractible diagram to one with contractible first level
form a contractible space. -/
theorem isWeakEquivalence_toUnit_coherentNat_of_zero (hK : ∀ K, SSet.KanComplex (C.obj K))
    (h : IsWeakEquivalence (toUnit (C.obj (op (zeroIndex d))))) {A : NUpleSimplicialSpace.{0} d}
    (hA : ∀ K, IsWeakEquivalence (toUnit (A.obj K))) :
    IsWeakEquivalence (toUnit (coherentNat A C)) := by
  have hp : ∀ K, IsWeakEquivalence ((Local.toPoint A).app K) := fun K =>
    (Local.isWeakEquivalence_toUnit_representable_zero K).of_comp_right
      ((toUnit_unique ((Local.toPoint A).app K ≫ toUnit _) (toUnit _)).symm ▸ hA K)
  exact (isWeakEquivalence_toUnit_iff (Bridge.isWeakEquivalence_precomp hp hK)).1
    ((isWeakEquivalence_toUnit_iff
      (Local.isWeakEquivalence_evalAt_representable (zeroIndex d) C)).2 h)

variable (d) in
/-- The configuration of one point, of the given colour and at the origin, in the cell
`(1, …, 1)`. -/
def colouredPoint {X : Type} [TopologicalSpace X] (a : X) :
    ((coloured X d).obj (op (cellIndex d d))) _⦋0⦌ :=
  Coloured.single (.const _ a) (curveOrigin d) (oneCell (cellIndex_len_self d))

/-- **Maps into iterated monoids have their value at one point**: for a reduced Segal space `C`
with Kan levels on the multi-indices of length `d ≥ 1`, evaluation at the point at the origin is a
weak equivalence from the coherent maps out of the configurations of points of one colour to the
level `(1, …, 1)` of `C`. -/
theorem isWeakEquivalence_evalAt_colouredPoint (hd : 1 ≤ d) (hS : IsNUpleSegal C)
    (hK : ∀ K, SSet.KanComplex (C.obj K))
    (h : ∀ (S : Fin d → SimplexCategory) (i : Fin d), S i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (C.obj (op S)))) :
    IsWeakEquivalence (coherentNat.evalAt (F := coloured (Fin 1) d) (G := C)
      (op (cellIndex d d)) (colouredPoint d 0)) := by
  have h₀ := h (zeroIndex d) ⟨0, hd⟩ rfl
  obtain ⟨x, -⟩ := h₀.bijective_mapπ₀.2 (SSet.π₀.mk PUnit.unit)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
  refine (Local.isWeakEquivalence_forget (emptyColoured (Fin 1) d) hK
    (isWeakEquivalence_toUnit_coherentNat_of_zero hK h₀ fun K => ?_) x).of_comp_left ?_
  · exact isWeakEquivalence_of_isIso (𝟙 (𝟙_ SSet.{0}))
  have hc := (isWeakEquivalence_evColours_one C x hS hK).comp
    (CubeBoundary.isWeakEquivalence_toCell (fun S => hK (op S))
      (fun S hS => hS.2.elim fun i hi => h S i hi.2) x)
  convert hc using 1
  rw [evColours_evVertex, kEnd.toCell, ← Category.assoc, pointedMapSpace.map_forget, Category.assoc]
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (coherentNat.precomp_evalAt _ _ _).symm)
  exact congrArg (coherentNat.evalAt _) (Coloured.reindex_id _).symm

end TangleGeneral.DimensionZero
