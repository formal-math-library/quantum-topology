/-
The top Chern class with integral and with complex coefficients.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.OriginValue
import Canon.Lemmas.GromovWitten.Orbibundle.AtBasic
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Coefficients
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.FurtherNotions.IntegralChernClass

/-!
# The integral top Chern class as a complex class

The Thom class of a complex vector bundle with integral coefficients has as its complex class the
Thom class with complex coefficients, since both restrict on the fibres to the complex orientation.
So the same holds for the top Chern classes.

## Main results

* `Supplements.ChernClass.coeff_zero_eulerPolynomial_eq`: the top Chern class.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle GromovWitten OpenCochains Set
open FurtherNotions.WeightFiltration StableMappingClass.Moduli

noncomputable section

namespace Supplements.ChernClass

/-- The complex class of a relative class does not depend on the cocycle. -/
theorem mk_complexCocycle_eq {X : Type} [TopologicalSpace X] {S : Set X} {n : ℕ}
    {η η' : relativeCocycles ℤ X ℤ S n}
    (h : (Submodule.Quotient.mk η : relativeCohomology ℤ X ℤ S n) = Submodule.Quotient.mk η') :
    (Submodule.Quotient.mk (complexCocycle η) : relativeCohomology ℂ X ℂ S n) =
      Submodule.Quotient.mk (complexCocycle η') := by
  have h := (relativeCohomology.mk_eq_mk_iff η η').1 h
  have e : (complexCocycle η).1 - (complexCocycle η').1 = complexCochain (η.1 - η'.1) :=
    funext fun s => (Int.cast_sub (η.1 s) (η'.1 s)).symm
  refine (relativeCohomology.mk_eq_mk_iff (complexCocycle η) (complexCocycle η')).2 ?_
  rw [e]
  cases n with
  | zero =>
    rw [mem_relativeCoboundaries_zero_iff.1 h]
    exact mem_relativeCoboundaries_zero_iff.2 (funext fun _ => Int.cast_zero)
  | succ n =>
    obtain ⟨ζ, hζ, hd⟩ := mem_relativeCoboundaries_succ_iff.1 h
    refine mem_relativeCoboundaries_succ_iff.2 ⟨complexCochain ζ,
      mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
    · show ((ζ σ : ℤ) : ℂ) = 0
      rw [mem_relativeCochains_iff_forall.1 hζ σ hσ, Int.cast_zero]
    · rw [singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ, hd]

variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F] {V : B → Type}
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {D m : ℕ} {chart : B → OrbifoldChart D B}
  {w : Fin (m + 1) → ℕ} {E : Orbibundle chart w}

omit [NormedAddCommGroup F] [NormedSpace ℂ F] [FiberBundle F V] in
/-- A map of the total space that is linear on the fibres respects the vectors other than zero. -/
theorem mapsTo_nonzeroVectors {h : C(E.Total, TotalSpace F V)}
    (hh : ∀ b, ∀ u ∈ (E.chartAt b).source, ∃ φ : (Fin (m + 1) → ℂ) ≃L[ℂ] V ((chart b).toFun u),
      ∀ y, h ((E.chartAt b).toFun (u, y)) = ⟨_, φ y⟩) :
    MapsTo h (range E.zero)ᶜ (nonzeroVectors F V) := by
  intro x hx
  obtain ⟨y, hy⟩ := E.exists_eq x
  have h0 := (E.chartAt (E.proj x)).zero_mem
  obtain ⟨φ, hφ⟩ := hh _ 0 h0
  rw [← hy, hφ]
  intro hy0
  obtain rfl := φ.map_eq_zero_iff.1 hy0
  exact hx ⟨_, (E.zero_apply _ 0 h0).trans hy⟩

omit [NormedSpace ℂ F] in
/-- The complex class of the Thom class with integral coefficients is the Thom class. -/
theorem mk_complexCocycle_thom [CompactSpace B] [Nonempty B] {h : C(E.Total, TotalSpace F V)}
    (hh : ∀ b, ∀ u ∈ (E.chartAt b).source, ∃ φ : (Fin (m + 1) → ℂ) ≃L[ℂ] V ((chart b).toFun u),
      ∀ y, h ((E.chartAt b).toFun (u, y)) = ⟨_, φ y⟩)
    {η : relativeCocycles ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * (m + 1))}
    (hη : IsThomClass F V (m + 1) (Submodule.Quotient.mk η)) :
    (Submodule.Quotient.mk (complexCocycle (relativeCocycleMap ℤ ℤ _ h
      (mapsTo_nonzeroVectors hh) η)) : relativeCohomology ℂ E.Total ℂ (range E.zero)ᶜ _) =
      Submodule.Quotient.mk E.thomCocycle := by
  refine (E.orbiAtlas.eq_thomClass fun i x => ?_).trans
    (E.orbiAtlas.eq_thomClass fun _ => E.map_fibre_thomCocycle _).symm
  obtain ⟨ζ, hζ, hζ'⟩ := exists_mk_complexCocycle_originClass m
  obtain ⟨φ, hφ⟩ := hh _ x.1 x.2
  rw [← hζ']
  refine (mk_complexCocycle_eq (η := relativeCocycleMap ℤ ℤ _ ((E.orbiAtlas.chart i).fibre x)
    ((E.orbiAtlas.chart i).mapsTo_fibre x) (relativeCocycleMap ℤ ℤ _ h
      (mapsTo_nonzeroVectors hh) η)) (η' := ζ) ?_)
  rw [hζ, ← complexGenerator_succ, ← hη _ φ]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => congrArg η.1 ?_))
  exact SingularSimplex.ext_toMap fun t => hφ _

/-- **The constant coefficient** of the equivariant Euler class is the complex class of the integral
top Chern class. -/
theorem coeff_zero_eulerPolynomial_eq [CompactSpace B] [Nonempty B] {h : C(E.Total, TotalSpace F V)}
    (hh : ∀ b, ∀ u ∈ (E.chartAt b).source, ∃ φ : (Fin (m + 1) → ℂ) ≃L[ℂ] V ((chart b).toFun u),
      ∀ y, h ((E.chartAt b).toFun (u, y)) = ⟨_, φ y⟩)
    {d : singularCohomologyB ℤ B ℤ (2 * (m + 1))} (hd : IsTopChernClass F V (m + 1) d) :
    E.eulerPolynomial.coeff 0 = ComplexCohomology.of (2 * (m + 1))
      (coefficientMap B (2 * (m + 1)) (Int.castRingHom ℂ).toSemilinearMap d) := by
  obtain ⟨-, u, hu, hx⟩ := hd
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hη := mk_complexCocycle_thom hh ((hu _).2 rfl)
  have hz : (⟨π F V, FiberBundle.continuous_proj F V⟩ : C(TotalSpace F V, B)).comp
      (h.comp E.zero) = ContinuousMap.id B := by
    ext b
    obtain ⟨φ, hφ⟩ := hh b 0 (E.chartAt b).zero_mem
    have e := E.zero_apply b 0 (E.chartAt b).zero_mem
    rw [E.apply_zero] at e
    change (h (E.zero b)).1 = b
    rw [e, hφ]
    exact E.apply_zero b
  have hd : d = singularCohomologyB.map ℤ ℤ _ (h.comp E.zero)
      (relativeCohomology.forget ℤ _ ℤ (nonzeroVectors F V) _ (Submodule.Quotient.mk η)) := by
    rw [← (hx d).2 rfl, singularCohomologyB.map_map, hz, singularCohomologyB.map_id]
    rfl
  rw [E.coeff_zero_eulerPolynomial, hd]
  refine congrArg (ComplexCohomology.of _) ?_
  exact (congrArg (fun x => singularCohomologyB.map ℂ ℂ _ E.zero
    (relativeCohomology.forget ℂ _ ℂ (range E.zero)ᶜ _ x)) hη).symm

end Supplements.ChernClass
