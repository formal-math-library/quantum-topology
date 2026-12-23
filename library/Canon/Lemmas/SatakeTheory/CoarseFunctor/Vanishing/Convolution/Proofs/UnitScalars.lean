import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.RestrictedScalars
import Canon.Lemmas.SatakeTheory.Existence.Scalars.ModuleScalars

/-!
# Multiples of the structure sheaf

Scalars of the ground field act on a sheaf by multiplication on its values.  On the structure sheaf
this action agrees with the linear structure of the triangulated category of sheaves, as the values
at the point show.

## Main results

* `SatakeTheory.CoarseFunctor.hoEvaluation_sectionScalar`: the values on the point.
* `SatakeTheory.CoarseFunctor.sectionScalar_unitObject`: the structure sheaf.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry DerivedGeometry.Prestack InfinityCat SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory_homMk)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The class of an edge that multiplies a module by a scalar. -/
theorem homMk_eq_scalarEnd {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P : SemifreeModule R.1.obj} {c : k}
    {x : (moduleCategory R) _⦋0⦌} (hx : x = moduleObject R P) (e : Edge x x)
    (he : e.edge = (chainMapEdge (R := R)
      (DGModule.homCycleOfHom (scalarHom P.toDGModule c))).edge) :
    (HomotopyCategory.homMk e.toTruncated : (hoObj x : hoFunctor.obj (moduleCategory R)) ⟶ _) =
      scalarEnd (algebraMap k _ c) (hoObj x) := by
  subst hx
  obtain rfl := Edge.ext he
  rw [scalarEnd_moduleObject]
  exact congrArg hoClass (congrArg DGModule.homClass (Subtype.ext rfl))

variable {k : Type u} [Field k] [CharZero k]

/-- The values of multiples of sheaves on the point. -/
theorem hoEvaluation_sectionScalar (M : hoFunctor.obj (QCoh (deRham (point k)) : SSet.{u + 1}))
    (c : k) : (hoEvaluation k).map (sectionScalar M c) = hoScalar c _ := by
  obtain ⟨P, hP⟩ := exists_eq_moduleObject
    ((underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k)).app _ M.as.as)
  refine (mapHomotopyCategory_homMk _ _).trans (homMk_eq_scalarEnd hP _ ?_)
  exact app_scaleEdge (R := GroundModules.ground k) P c (groundDeRhamPoint k) rfl hP
    (congrArg (fun f : (QCoh (deRham (point k)) : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
      FinPtd.card (nerveEquiv (f.app (op ⦋0⦌) M.as.as))) (fibre_ι_comp (qcohProj _) _))

/-- **The multiples of the structure sheaf** by a scalar are the multiplication on its values. -/
theorem sectionScalar_unitObject (Y : Prestack k) (c : k) :
    sectionScalar (unitObject Y) c = c • 𝟙 (unitObject Y) := by
  have hp {Y : Prestack k} (f : Y ⟶ point k) :
      (hoPull f).map (sectionScalar (unitObject (point k)) c) =
          (hoPull f).map (c • 𝟙 (unitObject (point k))) ↔
        sectionScalar (unitObject Y) c = c • 𝟙 (unitObject Y) := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, ← hoPull_obj_unitObject f]
    exact Eq.congr_left (map_underlyingPullback_sectionScalar f _ c)
  let q := toPoint (deRham (point k))
  have := (isStableCategory_qcoh (point k)).quasicategory
  have := (isStableCategory_qcoh (deRham (point k))).quasicategory
  have := isIso_proj_deRham_point k
  have : (hoPull q).IsEquivalence := isEquivalence_hoFunctor_map
    (LanglandsSpectral.RK1.isEquivalence_underlyingPullback_toPoint_of_isIso k _)
  have : (hoEvaluation k).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_groundDeRhamPoint k)
  exact (hp (toPoint Y)).1 (congrArg _ ((hoPull q).map_injective ((hp q).2
    ((hoEvaluation k).map_injective ((hoEvaluation_sectionScalar _ c).trans
      (hoEvaluation_smul c).symm)))))

end SatakeTheory.CoarseFunctor

end
