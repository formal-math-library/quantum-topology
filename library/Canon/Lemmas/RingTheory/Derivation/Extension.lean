import Mathlib.RingTheory.Smooth.Field

/-!
# Extension of derivations

## Main results

* `Derivation.exists_extend`: to a formally smooth algebra.
* `Derivation.exists_extend_field`: to a field of characteristic zero.
-/

open TensorProduct

namespace Derivation

/-- **A derivation extends to a formally smooth algebra.** -/
theorem exists_extend {k A B N : Type*} [CommRing k] [CommRing A] [CommRing B] [AddCommGroup N]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Module k N] [Module A N]
    [Module B N] [IsScalarTower k A N] [IsScalarTower k B N] [IsScalarTower A B N]
    [Algebra.FormallySmooth A B] (D : Derivation k A N) :
    ∃ D' : Derivation k B N, ∀ a, D' (algebraMap A B a) = D a := by
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k A B) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A B x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨l, hl⟩ := (((KaehlerDifferential.exact_mapBaseChange_map k A B).split_tfae'.out 0 1 rfl
    rfl).1 ⟨hinj, Module.projective_lifting_property _ LinearMap.id
      (KaehlerDifferential.map_surjective k A B)⟩).2
  refine ⟨(D.liftKaehlerDifferential.liftBaseChange B ∘ₗ l).compDer (KaehlerDifferential.D k B),
    fun a => ?_⟩
  have h := LinearMap.congr_fun hl (1 ⊗ₜ KaehlerDifferential.D k A a)
  rw [LinearMap.comp_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
    KaehlerDifferential.map_D] at h
  exact (congrArg (D.liftKaehlerDifferential.liftBaseChange B) h).trans (by simp)

/-- A derivation into a field of characteristic zero that kills the kernel of the map comes from a
derivation of the field. -/
theorem exists_extend_field {k P F : Type*} [CommRing k] [CommRing P] [Algebra k P] [Field F]
    [CharZero F] [Algebra k F] [Algebra P F] [IsScalarTower k P F] (D : Derivation k P F)
    (hD : ∀ f, algebraMap P F f = 0 → D f = 0) :
    ∃ D' : Derivation k F F, ∀ f, D' (algebraMap P F f) = D f := by
  let p := RingHom.ker (algebraMap P F)
  let S := P ⧸ p
  have hp : p.IsPrime := RingHom.ker_isPrime _
  let : Algebra S F := (RingHom.kerLift (algebraMap P F)).toAlgebra
  have : IsScalarTower P S F := .of_algebraMap_eq' rfl
  have : IsScalarTower k S F := .of_algebraMap_eq' (by rw [IsScalarTower.algebraMap_eq k P F]; rfl)
  have : FaithfulSMul S F :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective _)
  let K := FractionRing S
  let : Algebra K F := FractionRing.liftAlgebra S F
  have : CharZero K := (algebraMap K F).charZero
  have : Algebra.FormallySmooth K F := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
    have := hs.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hs.1
  have : Algebra.FormallySmooth S K := .of_isLocalization (nonZeroDivisors S)
  have : Algebra.FormallySmooth S F := .comp S K F
  let D₀ : Derivation k S F := .mk' ((p.restrictScalars k).liftQ (D : P →ₗ[k] F) hD) fun a b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h := D.leibniz a b
    rwa [← algebraMap_smul S a (D b), ← algebraMap_smul S b (D a)] at h
  obtain ⟨D', hD'⟩ := D₀.exists_extend (B := F)
  exact ⟨D', fun f => hD' (Ideal.Quotient.mk p f)⟩

end Derivation
