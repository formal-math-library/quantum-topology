import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass
import Canon.Lemmas.SatakeTheory.CohomologyNotions.GysinPureDimension
import Canon.Lemmas.SatakeTheory.CohomologyNotions.PointsInLine

/-!
# Fundamental classes of points of the affine line

Finitely many points of the affine line over an algebraically closed field form a smooth closed
subscheme `i : X ⟶ 𝔸¹` of codimension one. For one point the classes in `Ext¹(O, i_* O_X)` are the
multiples of one of them, and the fundamental ones are those that are not zero. For more points
there is a class that is not zero and not fundamental.

## Main results

* `SatakeTheory.exists_isFundamentalClass_pointsInLine`: points have a fundamental class.
* `SatakeTheory.isFundamentalClass_pointInLine_iff`: the fundamental classes of one point.
* `SatakeTheory.exists_ne_zero_and_not_isFundamentalClass`: more than one point.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement DifferentialOperatorSheafTests Opposite

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

attribute [local instance] preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
  preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion

/-- **Finitely many points of the line have a fundamental class.** -/
theorem exists_isFundamentalClass_pointsInLine [IsAlgClosed k] (a : Fin n ↪ k) :
    ∃ γ : Ext (structureModule (affineLineOver k))
        ((pushforwardDModule (pointsInLine a)).obj (structureModule _)) 1,
      IsFundamentalClass γ :=
  have : QuasiCompact (specOver k (Fin n → k)).hom := inferInstanceAs (QuasiCompact (Spec.map _))
  have : QuasiCompact (affineLineOver k).hom := inferInstanceAs (QuasiCompact (Spec.map _))
  LanglandsSatake.exists_isFundamentalClass (pointsInLine a) fun m => by
    by_cases hm : m = 0
    · subst hm
      rw [dimensionLocus_eq_top (affineLineOver k) 1]
      exact le_top
    · rw [dimensionLocus_eq_bot _ 0 hm]
      exact bot_le

/-- **One point**: a class is fundamental exactly when it is not zero. -/
theorem isFundamentalClass_pointInLine_iff [IsAlgClosed k] (a : Fin 1 ↪ k)
    (γ : Ext (structureModule (affineLineOver k))
      ((pushforwardDModule (pointsInLine a)).obj (structureModule _)) 1) :
    IsFundamentalClass γ ↔ γ ≠ 0 := by
  have : IsDomain (Fin 1 → k) := (RingEquiv.piUnique fun _ : Fin 1 => k).toMulEquiv.isDomain k
  have : IrreducibleSpace (specOver k (Fin 1 → k)).left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Fin 1 → k)))
  obtain ⟨γ₀, hγ₀⟩ := exists_isFundamentalClass_pointsInLine a
  exact isFundamentalClass_iff_ne_zero hγ₀ 0 γ

/-- **More than one point**: there is a class that is not zero and not fundamental. -/
theorem exists_ne_zero_and_not_isFundamentalClass [IsAlgClosed k] [Nontrivial (Fin n)]
    (a : Fin n ↪ k) : ∃ γ : Ext (structureModule (affineLineOver k))
      ((pushforwardDModule (pointsInLine a)).obj (structureModule _)) 1,
      γ ≠ 0 ∧ ¬ IsFundamentalClass γ := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n)
  obtain ⟨γ₀, hγ₀⟩ := exists_isFundamentalClass_pointsInLine a
  let X := specOver k (Fin n → k)
  let f := functionsOnSpec k (Fin n → k)
  have he : IsIdempotentElem (Pi.single i 1 : Fin n → k) := by
    rw [IsIdempotentElem, ← Pi.single_mul, one_mul]
  let e := idempotentProjection X (he.map f)
  have happ (s : Γ(X.left, ⊤)) : (e.val.app (op ⊤)).hom s = f (Pi.single i 1) * s :=
    congrArg (· * s) (restrictSections_self X ⊤ _)
  refine ⟨_, comp_ne_zero_and_not_isFundamentalClass hγ₀ 0 (a := e) (fun h0 => ?_) fun h => ?_⟩
  · have h1 : f (Pi.single i 1) = f 0 := by
      rw [map_zero, ← mul_one (f _), ← happ, h0]
      rfl
    simpa using congrFun (f.injective h1) i
  · have hinj : Function.Injective (e.val.app (op ⊤)).hom :=
      Function.LeftInverse.injective (g := ((inv e).val.app (op ⊤)).hom) fun s =>
        congrArg (fun φ => (φ.val.app (op ⊤)).hom s) (IsIso.hom_inv_id e)
    have h1 : f (Pi.single i 1) = f 1 := hinj (by
      rw [happ, happ, map_one, mul_one, ← map_mul, he.eq])
    simpa [Pi.single_apply, hij.symm] using congrFun (f.injective h1) j

end SatakeTheory

end
