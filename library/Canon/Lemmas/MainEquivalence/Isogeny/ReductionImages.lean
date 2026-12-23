import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.IsoTransport
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts

/-!
# Reductions over larger algebras

A reduction of a bundle with connection to a smaller group gives one over every algebra over that of
the bundle.

## Main results

* `LanglandsSpectral.Reduction.exists_bundle_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry LanglandsStatement
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)
open AlgebraicGeometry.SchemeTorsor (pointAlong_mapOver pointAlong_congr pointAlong_proj MapOver)

namespace LanglandsSpectral.Reduction

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- **Reductions have images along maps of their bundles.** -/
theorem exists_bundle_eq (a : Reduction π X)
    {B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : a.bundle ⟶ B) :
    ∃ b : Reduction π X, b.bundle = B ∧ Nonempty (a.small ⟶ b.small) := by
  let s := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op
  let Q := a.torsor.pullback (X ◁ s)
  let t : MapOver (X ◁ s) Q a.torsor := .ofPullback _ _
  obtain ⟨e, he⟩ := t.exists_commutes (firstOver X ◁ s) (whisker_exchange (firstSnd X) _)
    (whisker_exchange (firstFst X) _) a.connection.iso
  let c' : Q.ConnectionAlongFst := ⟨e, he.isIdOnSection (whisker_exchange (firstDiag X) s).symm
    _ _ _ _ a.connection.iso_diag⟩
  let u := m.toBunHom.torsor
  have hw : (t.hom ≫ a.map.hom) ≫ a.bundle.toBunPoint.torsor.proj = Q.proj ≫ X ◁ s :=
    (Category.assoc _ _ _).trans ((congrArg (t.hom ≫ ·) a.map.hom_proj).trans t.isPullback.w)
  let w : TorsorMapAlong π Q B.toBunPoint.torsor :=
    { hom := u.isPullback.lift (t.hom ≫ a.map.hom) Q.proj hw
      hom_proj := IsPullback.lift_snd _ _ _ _
      act_hom := by
        apply u.isPullback.hom_ext
        · simp only [Category.assoc, IsPullback.lift_fst, u.act_hom, comp_lift_assoc,
            lift_fst_assoc, lift_snd, reassoc_of% t.act_hom, a.map.act_hom]
          simp
        · simp only [Category.assoc, IsPullback.lift_snd, Q.act_proj, B.toBunPoint.torsor.act_proj,
            lift_fst_assoc] }
  have hwu : w.hom ≫ u.hom = t.hom ≫ a.map.hom := IsPullback.lift_fst _ _ _ _
  have hc : w.IsCompatible c' B.connection := by
    refine w.isCompatible_of_affinePointAlong fun A _ _ z p hp => u.isPullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hwu).trans
        ((Category.assoc _ _ _).symm.trans ?_))
      refine (congrArg (· ≫ a.map.hom) (pointAlong_mapOver _ t he z p hp)).trans ?_
      refine (a.map.pointAlong_comp a.isCompatible _ _ _).trans ?_
      refine Eq.trans ?_ (pointAlong_mapOver _ u m.comm z _ _).symm
      exact pointAlong_congr _ _ _ _ rfl ((Category.assoc _ _ _).trans
        ((congrArg (p ≫ ·) hwu.symm).trans (Category.assoc _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w.hom_proj).trans
        ((pointAlong_proj _ _ _ _).trans (pointAlong_proj _ _ _ _).symm))
  exact ⟨⟨B, Q, c', w, hc⟩, rfl, ⟨⟨⟨m.toBunHom.map, t⟩, he⟩⟩⟩

end LanglandsSpectral.Reduction

end
