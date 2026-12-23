import Canon.Lemmas.MatrixFactorization.FreeDescent
import Canon.Lemmas.OblomkovRozansky.ChartNormaliser
import Canon.Lemmas.OblomkovRozansky.QuotientFunctions

/-!
# The charts of the stable locus are trivial torsors

The inverse of the normaliser is a `B`-equivariant regular map from an intersection of charts to
`B` (`isEquivariantPoint_borelPoint`), so the equivariant modules there descend to the quotient.

## Main definitions

* `OblomkovRozansky.borelPoint`: the map to `B`, as a map of algebras.
-/

noncomputable section

open FurtherTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {J : Finset (ChartIndex n)} {j : ChartIndex n} (hj : j ∈ J)

/-- A point of an intersection of charts as a point of one of them. -/
def LocusPoint.toChart (p : LocusPoint J) : ChartPoint j :=
  ⟨p.1, fun h => p.2 ((map_prod _ _ _).trans (Finset.prod_eq_zero hj h))⟩

/-- The element of `B` that moves the slice to the point. -/
def borelPart (p : LocusPoint J) : borelSubgroup n :=
  (chartBorel j (p.toChart hj))⁻¹

theorem borelPart_smul (b : borelSubgroup n) (p : LocusPoint J) :
    borelPart hj (borelElement b • p) = b * borelPart hj p := by
  rw [borelPart, borelPart, chartBorel_smul b (p := p.toChart hj) rfl, mul_inv_rev, inv_inv]

/-- The equivariant map from an intersection of charts to `B`, on functions. -/
def borelPoint : borelRing n →ₐ[ℂ] locusFunctions J where
  toFun f := ⟨fun p => f.1 (borelPart hj p), comp_chartBorel_inv_mem (LocusPoint.toChart hj)
    (locusFunctions J) (fun g => (algebraMap (functions n) (locusFunctions J) g).2)
    ⟨coverFunction (J.erase j), 1, fun p => by
      have e : evalAt p.1 (coverFunction J) =
          evalAt p.1 (chartFunction j) * evalAt p.1 (coverFunction (J.erase j)) :=
        (congrArg (evalAt p.1) (Finset.mul_prod_erase J (fun w => chartFunction w) hj).symm).trans
          (map_mul _ _ _)
      rw [pow_one]
      exact (congrArg (_ * ·) e).trans (inv_mul_cancel_left₀ (p.toChart hj).2 _)⟩ f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **An intersection of charts is a trivial torsor under `B`.** -/
theorem isEquivariantPoint_borelPoint :
    FreeDescent.IsEquivariantPoint ((locusRep J).comp borelElement) (borelPoint hj) where
  inv_mem f hf := comp_inv_mem (f := id) (fun _ ha => ha) hf
  mul_left_mem f hf g := comp_mul_mem (f := fun _ => g) (g := id)
    (fun a _ => Subalgebra.algebraMap_mem _ (a g)) (fun _ ha => ha) hf
  rep_apply g f f' h := Subtype.ext <| funext fun p => by
    show f.1 (borelPart hj ((borelElement g)⁻¹ • p)) = f'.1 (borelPart hj p)
    rw [← map_inv, borelPart_smul, h]

/-- A rational representation of `B × T_sc` with semilinear action is semilinear for `B`. -/
theorem isSemilinear_borel {M : Type} [AddCommGroup M] [Module ℂ M] [Module (locusFunctions J) M]
    {ρ : Representation ℂ (EquivGroup Unit n 1) M} (hρ : IsRationalRep unitFunctions ρ)
    (h : ∀ g (a : locusFunctions J) m, ρ g (a • m) = locusTranslate J g a • ρ g m) :
    FreeDescent.IsSemilinear (borelRing n) ((locusRep J).comp borelElement)
      (ρ.comp borelElement) where
  regular m := comp_mem_regularMaps (borelElement (n := n)) (fun _ ha => comp_borelIncl_mem ha)
    (hρ m)
  rep_smul g a m := h (borelElement g) a m

end OblomkovRozansky
