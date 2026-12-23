import Canon.Lemmas.OblomkovRozansky.QuotientFunctor

/-!
# Descent of the sections over an intersection of charts

The sections of an equivariant module over an intersection of charts are the pullback of the
sections on the quotient by `B`, the sections that `B` fixes.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization TensorProduct

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ} {J K : Finset (ChartIndex n)}

/-- The functions on the quotient are the functions that `B` fixes. -/
theorem forall_locusRep_eq_iff (a : locusFunctions J) :
    (∀ b, (locusRep J).comp borelElement b a = a) ↔
      a ∈ Set.range (algebraMap (quotientFunctions J) (locusFunctions J)) := by
  refine ⟨fun h => ⟨⟨a.1, a.2, fun b p => ?_⟩, rfl⟩, ?_⟩
  · have := congrFun (congrArg Subtype.val (h b⁻¹)) p
    refine Eq.trans ?_ this
    show a.1 (borelElement b • p) = a.1 ((borelElement b⁻¹)⁻¹ • p)
    rw [← map_inv, inv_inv]
  · rintro ⟨a, rfl⟩ b
    exact locusTranslate_borelElement b a

namespace PeriodicComplex

variable (P : PeriodicComplex n)

instance : Module (quotientFunctions J) (P.Local J) :=
  Module.compHom _ (algebraMap (quotientFunctions J) (locusFunctions J))

instance : IsScalarTower (quotientFunctions J) (locusFunctions J) (P.Local J) :=
  ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩

variable (J)

/-- The sections on the quotient among the sections over an intersection of charts. -/
def quotientIncl : P.quotientSections J →ₗ[quotientFunctions J] P.Local J where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {J}

/-- **The sections over an intersection of charts are the pullback of those on the quotient.** -/
theorem isBaseChange_quotientIncl (hJ : J.Nonempty) :
    IsBaseChange (locusFunctions J) (P.quotientIncl J) := by
  obtain ⟨j, hj⟩ := hJ
  exact FreeDescent.isBaseChange (isEquivariantPoint_borelPoint hj)
    (isSemilinear_borel isRationalRep_locusRep fun g a b => map_mul (locusTranslate J g) a b)
    (isSemilinear_borel (P.isRationalRep_localRep J) localRep_locus_smul) forall_locusRep_eq_iff
    Subtype.val_injective fun m => ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩

end PeriodicComplex

end OblomkovRozansky
