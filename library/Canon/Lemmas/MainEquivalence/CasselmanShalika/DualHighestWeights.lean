import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.Exchange.InverseFamilies
import Canon.Lemmas.MainEquivalence.LeviDatum.Dominant
import Canon.Lemmas.MainEquivalence.LeviDatum.InnerMaps
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence

/-!
# Highest weights of dual representations and one-parameter groups

Let `l` be the highest weight of an irreducible representation of the dual group.  A point that
normalises the torus makes the inverse of the one-parameter group `l` dominant.  The result is the
highest weight of the dual representation.

## Main results

* `MainEquivalence.eq_comp_of_isHighestWeight`: the highest weight of the dual.
* `MainEquivalence.comp_twoRho_eq`: its value at the sum of the positive roots.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry HopfAlgebra
open SatakeTheory.MainEquivalence (exists_loopPoint_neg_eq_mul)

namespace MainEquivalence

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {g : H →ₐ[k] k} {s : X →+ X}

/-- The loop of a one-parameter group, moved by a point that normalises the torus. -/
theorem exists_loopPoint_comp_eq {T : BorelTorus k H X}
    (hg : T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k s).comp T.torus) (l : X →+ ℤ) :
    ∃ a : ArcGroup k H k, T.loopPoint (l.comp s) =
      ArcGroup.toLoopGroup k H k a * T.loopPoint l * (ArcGroup.toLoopGroup k H k a)⁻¹ := by
  refine ⟨constantPoint _ g, ?_⟩
  have h₁ : ArcGroup.toLoopGroup k H k (constantPoint _ g) = constantPoint (LaurentSeries k) g :=
    Units.ext (WithConv.ext (AlgHom.ext fun _ =>
      (LaurentSeries.ofPowerSeriesAlgHom k k).commutes _))
  rw [h₁]
  refine Eq.trans ?_ (pointsPrecomp_pointConjugationHom g (.of k (LaurentSeries k)) (T.loopPoint l))
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
  have h₂ : T.cocharacterHom (l.comp s) = (T.cocharacterHom l).comp (pointConjugationHom g) := by
    refine BialgHom.ext fun a => ?_
    refine Eq.trans ?_ (congrArg (AddMonoidAlgebra.mapDomainBialgHom k l)
      (DFunLike.congr_fun hg a)).symm
    exact (AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom ..).symm
  exact congrArg (LaurentPolynomial.toLaurentSeriesAlgHom k) (DFunLike.congr_fun h₂ a)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- **Highest weights of dual representations**: the highest weight of the dual of an irreducible
representation of the dual group is the inverse of the highest weight, made dominant. -/
theorem eq_comp_of_isHighestWeight {A : Type u} [CommRing A] [HopfAlgebra k A]
    [ConnectedSpace (PrimeSpectrum A)] {P : Pinning k H X} {Pd : Pinning k A (Module.Dual ℤ X)}
    (hd : P.IsDual Pd) (hH : IsReductive k H) (hA : IsReductive k A) {V V' : FDComod.{u, u} k A}
    [Simple V] [Simple V'] [ExactPairing V V'] {l l' : Module.Dual ℤ X}
    (hl : Pd.IsHighestWeight V l) (hl' : Pd.IsHighestWeight V' l')
    (hg : P.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k s).comp P.torus)
    (hs : P.IsDominant ((-l.toAddMonoidHom).comp s)) :
    l'.toAddMonoidHom = (-l.toAddMonoidHom).comp s := by
  obtain ⟨a, ha⟩ := hd.exists_loopPoint_neg_eq hH hA hl hl'
  obtain ⟨b, hb⟩ := exists_loopPoint_comp_eq (T := P.toBorelTorus) hg (-l.toAddMonoidHom)
  refine (P.toBorelTorus.existsUnique_mem_arcOrbit hH (P.toBorelTorus.grassmannianPoint
    (-l.toAddMonoidHom))).unique ⟨SatakeTheory.isDominant_of_isHighestWeight hH hA hd hl',
      a, loopQuotientPoint_ground_eq_iff.2 ⟨a⁻¹, ?_⟩⟩
        ⟨hs, b⁻¹, loopQuotientPoint_ground_eq_iff.2 ⟨b, ?_⟩⟩
  · rw [ha, map_inv, inv_mul_cancel_left]
  · rw [hb, map_inv]
    group

/-- The inverse of a dominant one-parameter group, made dominant, has the same value at the sum of
the positive roots. -/
theorem comp_twoRho_eq {T : BorelTorus k H X} (hH : IsReductive k H) {l : X →+ ℤ}
    (hl : T.IsDominant l) (hg : T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k s).comp T.torus) (hs : T.IsDominant ((-l).comp s)) :
    ((-l).comp s) T.twoRho = l T.twoRho := by
  obtain ⟨m, x, y, hm, hml, e⟩ := exists_loopPoint_neg_eq_mul hH T hl
  obtain ⟨b, hb⟩ := exists_loopPoint_comp_eq hg (-l)
  rw [← hml]
  refine DFunLike.congr_fun ((T.existsUnique_mem_arcOrbit hH (T.grassmannianPoint (-l))).unique
    ⟨hs, b⁻¹, loopQuotientPoint_ground_eq_iff.2 ⟨b, ?_⟩⟩
      ⟨hm, x, loopQuotientPoint_ground_eq_iff.2 ⟨y, ?_⟩⟩) _
  · rw [hb, map_inv]
    group
  · rw [e]
    group

end MainEquivalence

end
