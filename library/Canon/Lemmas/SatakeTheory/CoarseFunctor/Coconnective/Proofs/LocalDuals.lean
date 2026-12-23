import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsSections
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedUnits

/-!
# Duals are local for the smooth topology

A quasi-coherent sheaf on an Artin stack has a dual as soon as its values on the affines smooth over
the stack are perfect. If the stack is smooth, these affines are those of smooth points over
ordinary algebras.

## Main result

* `SatakeTheory.CoarseFunctor.exists_exactPairing_of_smoothPoints`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Duals are local for the smooth topology**: on a smooth stack it is enough to look at the
affines of the smooth points over ordinary algebras. -/
theorem exists_exactPairing_of_smoothPoints {V : Prestack k} (hV : IsArtinStack V)
    (hs : IsSmoothStack V) {N : ColoursQCoh hm V}
    (h : ∀ w : DiscretePoint V.proj, IsSmoothPoint V w.pt → ∃ P, Nonempty (ExactPairing
      ((pullbackColourMap hm (pointSlice.toBase V w.pt)).obj N) P)) :
    ∃ P, Nonempty (ExactPairing N P) := by
  have := pointSlice.quasicategory_base V
  have := quasicategory_smoothPoints V
  obtain ⟨x, ⟨i⟩⟩ := exists_iso_colourAt (C := qcohMonoidal hm V) N
  suffices hx : IsDualisable (qcohProj V) x by
    obtain ⟨P, ⟨_⟩⟩ := (isDualisable_iff_exactPairing (C := qcohMonoidal hm V)).1 hx
    exact ⟨P, ⟨exactPairingCongrLeft i.symm⟩⟩
  refine isDualisable_of_descends_along (fun _ _ h => h.isDualisable) V (smoothPoints V).ι
    (descends_smoothPoints V
      (isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack V hV)) fun y => ?_
  -- a dg point `v` over `y` of the affine of a smooth point `w` over an ordinary algebra
  have hy := isSmoothPoint_of_mem_smoothPoints y
  obtain ⟨w, e, he⟩ := exists_discretePoint_of_isSmoothPoint hs V.property (𝟙 _)
    (Category.id_comp _) y.1.1.1 hy
  obtain ⟨e', -, -⟩ := exists_inverse_edge he
  obtain ⟨z, hz, -⟩ := exists_slicePointEdge_eq e'
  let t := pointSlice.toBase V w.pt
  let v : (dgPoints (pointSlice V w.pt) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(z, y.1.1.2), (congrArg (V.proj.app _) hz).trans y.1.2⟩
  have hv : (dgPointsMap t).app _ v = y.1 := Subtype.ext (Prod.ext hz rfl)
  obtain ⟨P, ⟨_⟩⟩ := h w (hy.of_isInvertibleEdge e he)
  let j := (underlyingToColoursIso (C := qcohMonoidal hm V)
    (D := qcohMonoidal hm (pointSlice V w.pt)) (isSymMonFunctor_pullback hm t)).app (hoObj x)
  have hd := (isDualisable_iff_exactPairing (C := qcohMonoidal hm (pointSlice V w.pt))
    (x := (underlyingPullback t).app _ x)).2
      ⟨P, ⟨exactPairingCongrLeft (j.symm ≪≫ (pullbackColourMap hm t).mapIso i)⟩⟩
  have hp := isPerfect_evaluation_dgPointsMap t (isPerfectObject_of_isDualisable _ hd) v
  rw [hv] at hp
  exact hp

end SatakeTheory.CoarseFunctor

end
