import Canon.Lemmas.InfinityCat.ZeroColimit
import Canon.Models.FurtherTheory.SimplicialModules.PointPerfect
import Canon.Models.FurtherTheory.StableRelativeTensor.Sheaves
import Canon.Models.FurtherTheorems.PerfectStacks.SmallTensor.Perfect

/-!
# Perfect complexes on a point

The compact objects of a compactly generated stable infinity-category are zero only if all objects
are.  Over a nonzero ring `k` some sheaf on `Spec k` is not zero, so some perfect complex is not.

## Main results

* `FurtherTheorems.PerfectStacks.isZeroVertex_of_isCompactlyGenerated`
* `FurtherTheorems.PerfectStacks.exists_not_isZeroVertex_qc_point`
* `FurtherTheorems.PerfectStacks.exists_not_isHomInitial_perf_point`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack FurtherTheory.SimplicialModules

open scoped Cardinal

namespace FurtherTheorems.PerfectStacks

/-- If the compact objects of a compactly generated stable infinity-category are zero, then all its
objects are. -/
theorem isZeroVertex_of_isCompactlyGenerated {C : SSet.{u}} (hC : IsStableCategory C)
    (hg : InfinityCat.IsCompactlyGenerated.{w} C)
    (h : ∀ x : C _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ x → IsZeroVertex C x) (x : C _⦋0⦌) :
    IsZeroVertex C x := by
  have := hC.quasicategory
  obtain ⟨-, -, -, S, -, hS, hgen⟩ := hg
  obtain ⟨K, -, p, c, -, hp, hc, rfl⟩ := hgen x
  refine isZeroVertex_of_isColimitCocone (isColimitCocone_of_sset hc) hC.exists_zero fun k => ?_
  rw [ι₀_coconeCylinder]
  exact h _ (hS _ (hp k))

/-- Over a nonzero ring `k` some sheaf on `Spec k` is not zero. -/
theorem exists_not_isZeroVertex_qc_point (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ x : (QC (point k) : SSet.{u + 1}) _⦋0⦌, ¬ IsZeroVertex _ x := by
  obtain ⟨t, ht⟩ := FurtherTheory.exists_not_isHomInitial_qc_point k
  have := isIso_associativeUnderlying (qcProj (point k))
  let U := associativeUnderlying (qcProj (point k))
  have := (isStableCategory_qc (point k)).quasicategory
  have := quasicategory_of_iso (asIso (inv U))
  refine ⟨U.app _ t, fun h => ht (IsStronglyInitial.isHomInitial ?_)⟩
  rw [← show (inv U).app _ (U.app _ t) = t from
    congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) t) (IsIso.hom_inv_id U)]
  exact isStronglyInitial_app_of_isRightExact (isEquivalence_of_isIso (inv U)).isRightExact
    (isStronglyInitial_of_isHomInitial h.1)

/-- **Over a nonzero ring `k` some perfect complex on `Spec k` is not zero.** -/
theorem exists_not_isHomInitial_perf_point (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ t : (deltaUnderlying 1 (associativeMonoidal (perfProj (point k))) : SSet.{u + 1}) _⦋0⦌,
      ¬ IsHomInitial _ t := by
  by_contra! h
  have hY := DerivedGeometry.FurtherTheory.isPerfectQC_point k
  have hs := isStableCategory_qc (point k)
  have := hs.quasicategory
  have := (isSmallStable_perf hY).1.quasicategory
  obtain ⟨θ, _, -⟩ := exists_isIso_compactObjects hY
  have hc := isStableCategory_compactObjects.{u, u + 1} hs
  have := hc.1.quasicategory
  obtain ⟨x, hx⟩ := exists_not_isZeroVertex_qc_point k
  refine hx (isZeroVertex_of_isCompactlyGenerated hs
    (DerivedGeometry.FurtherTheory.compactlyGenerated_qc_point k).1 (fun x hx => ?_) x)
  let y : (InfinityCat.fullSubcomplex (QC (point k)) {x | SSet.IsCardinalCompact.{u} ℵ₀ x} :
    SSet.{u + 1}) _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  have hy := isStronglyInitial_app_of_isRightExact (isEquivalence_of_isIso θ).isRightExact
    (isStronglyInitial_of_isHomInitial (h ((inv θ).app _ y)))
  rw [show θ.app _ ((inv θ).app _ y) = y from
    congrArg (fun φ => φ.app (Opposite.op ⦋0⦌) y) (IsIso.inv_hom_id θ)] at hy
  exact isZeroVertex_of_isStronglyInitial hs.exists_zero
    (isStronglyInitial_app_of_isRightExact hc.2 hy)

end FurtherTheorems.PerfectStacks
