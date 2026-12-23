import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.LanglandsStatement.Whittaker.Shriek
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Maps to constant sheaves

Every sheaf on a point is a coproduct of shifts of the structure sheaf. So a compact sheaf without
maps to the shifts of the structure sheaf has no maps to constant sheaves.

## Main results

* `SatakeTheory.CoarseFunctor.subsingleton_hom_map_toPoint`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {T : Prestack k}

/-- **Maps from a compact sheaf to constant sheaves** vanish if those to the shifts of the structure
sheaf do. -/
theorem subsingleton_hom_map_toPoint {K O : StableHomotopy (isStableCategory_qcoh T)}
    (hK : factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh T)) K)
    (hO : O = hoObj (structureSheaf T)) (h : ∀ n : ℤ, Subsingleton (K ⟶ O⟦n⟧))
    (V : StableHomotopy (isStableCategory_qcoh (point k))) :
    Subsingleton (K ⟶ (StableHomotopy.map (isStableCategory_qcoh (point k))
      (isStableCategory_qcoh T) (underlyingPullback (toPoint T))).obj V) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨O', hO', hs, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (point k))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh T)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  obtain ⟨J, n, i, ⟨hi⟩⟩ : ∃ (J : Type u) (n : J → ℤ) (i : ∀ j, (show
      StableHomotopy (isStableCategory_qcoh (point k)) from O')⟦n j⟧ ⟶ V),
      Nonempty (IsColimit (Cofan.mk V i)) := by
    have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (point k))) := hs
    exact exists_isColimit_shifts (C := StableHomotopy (isStableCategory_qcoh (point k))) hρ hc
      hgen hsh V
  have hR := preservesSmallColimits_underlyingPullback_field (toPoint T)
  let P := StableHomotopy.map (isStableCategory_qcoh (point k)) (isStableCategory_qcoh T)
    (underlyingPullback (toPoint T))
  have hS := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh (point k))
    (hD := isStableCategory_qcoh T) hR
  let : P.CommShift ℤ := hS.choose
  have : PreservesColimitsOfShape (Discrete J) P :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _) hR J
  have h' (j : J) : Subsingleton (K ⟶ P.obj ((show
      StableHomotopy (isStableCategory_qcoh (point k)) from O')⟦n j⟧)) := by
    have hz : (underlyingPullback (toPoint T)).app _ (structureSheaf (point k)) =
        structureSheaf T := Subtype.ext (pullback_structureSheaf (toPoint T))
    have e : P.obj O' = O := (congrArg P.obj hO').trans ((congrArg hoObj hz).trans hO.symm)
    have : Subsingleton (K ⟶ (P.obj O')⟦n j⟧) := e ▸ h (n j)
    exact ((Iso.refl K).homCongr ((P.commShiftIso (n j)).app O')).subsingleton_congr.2 this
  let hi' := isColimitCofanMkObjOfIsColimit P _ i hi
  let e := hi'.coconePointUniqueUpToIso (colimit.isColimit _)
  refine subsingleton_of_forall_eq 0 fun f => ?_
  obtain ⟨s, hs⟩ := hK _ (f ≫ e.hom)
  rw [← cancel_mono e.hom, zero_comp, ← hs, sigmaRestrict, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Category.assoc, (h' j).elim ((f ≫ e.hom) ≫ sigmaProj _ j) 0, zero_comp]

end SatakeTheory.CoarseFunctor

end
