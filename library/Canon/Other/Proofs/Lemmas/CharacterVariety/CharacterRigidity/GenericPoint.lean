import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Irreducible
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Pair
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Localization.Cardinality

/-!
# A complex representation of a surface group in general position

The representation algebra of a closed surface group of genus at least two is a domain of the
cardinality of the continuum, so it embeds in `ℂ` as a ring. The universal representation pushed
into `ℂ` has the property that an identity with integer coefficients between its matrix entries
holds at every representation.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.exists_genericPoint`
-/

open Cardinal Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups

namespace Canon.CharacterVariety.CharacterRigidity

variable {g : ℕ}

/-- The fundamental group of the closed surface of genus `g`, by its standard presentation. -/
abbrev SurfaceGroup (g : ℕ) : Type := PresentedGroup {orientableWord g}

/-- The representation algebra of a surface group of genus at least two embeds in `ℂ`. -/
theorem exists_injective_ringHom (hg : 2 ≤ g) :
    ∃ ι : representationRing (SurfaceGroup g) →+* ℂ, Function.Injective ι := by
  have := Relator.isDomain_representationRing_orientableWord hg
  have : Countable (FreeGroup (Fin g × Fin 2)) :=
    Function.Injective.countable FreeGroup.toWord_injective
  have : Countable (SurfaceGroup g) := (PresentedGroup.mk_surjective _).countable
  let R := representationRing (SurfaceGroup g)
  let K := AlgebraicClosure (FractionRing R)
  have hinj : Function.Injective (algebraMap R K) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R) K, RingHom.coe_comp]
    exact (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective _ _)
  have : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (FractionRing R)).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap (FractionRing R) K).injective
  have hR : mk R ≤ 𝔠 := by
    refine (mk_le_of_surjective Ideal.Quotient.mk_surjective).trans
      (MvPolynomial.cardinalMk_le_max.trans ?_)
    rw [mk_complex]
    exact sup_le (sup_le le_rfl (mk_le_aleph0.trans aleph0_le_continuum)) aleph0_le_continuum
  have hK : mk K = 𝔠 := le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing R) K).trans
      (max_le (by rw [mk_fractionRing]; exact hR) aleph0_le_continuum))
    (mk_complex ▸ mk_le_of_injective
      ((algebraMap (FractionRing R) K).comp (algebraMap ℂ (FractionRing R))).injective)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := K) (L := ℂ)
    (hK ▸ aleph0_lt_continuum) (Cardinal.eq.1 (hK.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp (algebraMap R K), e.injective.comp hinj⟩

/-- A representation of a surface group at which an integral identity between entries holds only if
it holds at every representation. -/
structure IsGenericPoint (ρ : SurfaceGroup g →* SL(2, ℂ)) : Prop where
  exists_ringHom : ∃ ι : representationRing (SurfaceGroup g) →+* ℂ, Function.Injective ι ∧
    ∀ w, ρ w = Matrix.SpecialLinearGroup.map ι (universalRepresentation _ w)

/-- In genus at least two there is a generic point. -/
theorem exists_genericPoint (hg : 2 ≤ g) :
    ∃ ρ : SurfaceGroup g →* SL(2, ℂ), IsGenericPoint ρ := by
  obtain ⟨ι, hι⟩ := exists_injective_ringHom hg
  exact ⟨(Matrix.SpecialLinearGroup.map ι).comp (universalRepresentation _), ⟨ι, hι, fun _ => rfl⟩⟩

variable {ρ : SurfaceGroup g →* SL(2, ℂ)} (h : IsGenericPoint ρ)

include h in
/-- A trace `2` at a generic point is a trace `2` at every representation. -/
theorem IsGenericPoint.sTr_eq_two (σ : SurfaceGroup g →* SL(2, ℂ)) {w : SurfaceGroup g}
    (hw : sTr (ρ w) = 2) : sTr (σ w) = 2 := by
  obtain ⟨ι, hι, hρ⟩ := h.exists_ringHom
  rw [hρ, sTr_map] at hw
  have : sTr (universalRepresentation _ w) = 2 := hι (hw.trans (map_ofNat ι 2).symm)
  rw [← map_evalRepresentation σ w, sTr_map, this, map_ofNat]

include h in
/-- An off-diagonal zero at a generic point is one at every representation. -/
theorem IsGenericPoint.entry_eq_zero (σ : SurfaceGroup g →* SL(2, ℂ)) {w : SurfaceGroup g}
    {i j : Fin 2} (hw : (ρ w).1 i j = 0) : (σ w).1 i j = 0 := by
  obtain ⟨ι, hι, hρ⟩ := h.exists_ringHom
  rw [hρ] at hw
  have : (universalRepresentation _ w).1 i j = 0 := hι (hw.trans (map_zero ι).symm)
  rw [← evalRepresentation_universalMatrix σ w i j]
  exact (congrArg (evalRepresentation σ) this).trans (map_zero _)

end Canon.CharacterVariety.CharacterRigidity
