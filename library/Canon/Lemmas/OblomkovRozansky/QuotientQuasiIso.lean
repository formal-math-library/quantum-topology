import Canon.Lemmas.MatrixFactorization.FreeDescentHomology
import Canon.Lemmas.OblomkovRozansky.ChartQuasiIso
import Canon.Lemmas.OblomkovRozansky.QuotientDescent

/-!
# Quasi-isomorphisms of equivariant modules and of sheaves on the quotient

A map of periodic complexes of equivariant modules is a quasi-isomorphism on the stable locus if and
only if it is one of sheaves on the quotient by `B`, the free flag Hilbert scheme
(`OblomkovRozansky.quotientQuasiIsos_map_iff`).
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {P Q : PeriodicComplex n}

namespace PeriodicComplex

variable {J : Finset (ChartIndex n)}

/-- Maps of sections over an intersection of charts are linear over the functions on it. -/
abbrev locusLinear (g : P.Local J →ₗ[functions n] Q.Local J) :
    P.Local J →ₗ[locusFunctions J] Q.Local J :=
  g.extendScalarsOfIsLocalization (Submonoid.powers (coverFunction J)) (locusFunctions J)

/-- The differential on an intersection of charts commutes with `B`. -/
theorem localMap_differential_localRep (b : borelSubgroup n) (x : P.Local J) :
    P.localMap J P.differential (P.localRep J (borelElement b) x) =
      P.localRep J (borelElement b) (P.localMap J P.differential x) :=
  (localHom_localRep P.differential (P.differential_rep (borelElement b)) x).trans (one_smul _ _)

end PeriodicComplex

open PeriodicComplex

/-- **The quasi-isomorphisms on the stable locus are those of sheaves on the free flag Hilbert
scheme.** -/
theorem quotientQuasiIsos_map_iff (f : P ⟶ Q) :
    quotientQuasiIsos n ((quotientFunctor n).map f) ↔ stableQuasiIsos n f := by
  rw [stableQuasiIsos_iff_localHom]
  refine Subtype.forall.trans (forall₂_congr fun J hJ => ?_)
  obtain ⟨j, hj⟩ := hJ
  refine (bijective_endomorphismHomologyMap_iff (A := quotientFunctions J)
    (M := P.quotientSections J) (M' := Q.quotientSections J) _ _).trans
    (Iff.trans ?_ (bijective_endomorphismHomologyMap_iff _ _).symm)
  exact (FreeDescent.quasiIso_iff_fixed (isEquivariantPoint_borelPoint hj)
    (isSemilinear_borel (P.isRationalRep_localRep J) localRep_locus_smul)
    (isSemilinear_borel (Q.isRationalRep_localRep J) localRep_locus_smul)
    (ι := (P.quotientSections J).subtype.toAddMonoidHom)
    (ι' := (Q.quotientSections J).subtype.toAddMonoidHom)
    (d := locusLinear (P.localMap J P.differential))
    (d' := locusLinear (Q.localMap J Q.differential)) (f := locusLinear (localHom J f.linear))
    Subtype.val_injective Subtype.val_injective
    (fun m => ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩)
    (fun m => ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩)
    localMap_differential_localRep localMap_differential_localRep
    (fun b m => localHom_linear_localRep f J (borelElement b) m) (fun _ => rfl) (fun _ => rfl)
    fun _ => rfl).symm

end OblomkovRozansky
