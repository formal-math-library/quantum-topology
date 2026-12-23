import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.RootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Roots of unity as locally constant functions

If a field has all `n`-th roots of unity, then those of an algebra over it are the locally constant
functions on its spectrum with values in the `n`-th roots of unity of the field.

## Main definitions

* `WebsterWilliamson.rootsOfUnity.toFunction`: the isomorphism of the roots of unity with these
  functions.
-/

noncomputable section

namespace WebsterWilliamson.rootsOfUnity

variable {F A : Type*} [Field F] [CommRing A] {n : ℕ} [NeZero n]
  (hF : (primitiveRoots n F).Nonempty) (ι : F →+* A)

/-- The roots of unity at a point of the spectrum. -/
def pointEquiv (P : PrimeSpectrum A) : rootsOfUnity n F ≃* rootsOfUnity n (A ⧸ P.asIdeal) :=
  rootsOfUnityEquivOfPrimitiveRoots (f := (Ideal.Quotient.mk _).comp ι) (RingHom.injective _) hF

/-- The value of a root of unity at a point of the spectrum. -/
def valueAt (P : PrimeSpectrum A) : rootsOfUnity n A →* rootsOfUnity n F :=
  (pointEquiv hF ι P).symm.toMonoidHom.comp (restrictRootsOfUnity (Ideal.Quotient.mk _) n)

theorem valueAt_eq_iff {P : PrimeSpectrum A} {u : rootsOfUnity n A} {ξ : rootsOfUnity n F} :
    valueAt hF ι P u = ξ ↔ ((u : Aˣ) : A) - ι (ξ : Fˣ) ∈ P.asIdeal := by
  rw [← Ideal.Quotient.eq]
  exact (pointEquiv hF ι P).symm_apply_eq.trans (Subtype.ext_iff.trans Units.ext_iff)

/-- A root of unity as a locally constant function. -/
def toFunction : Additive (rootsOfUnity n A) →+
    LocallyConstant (PrimeSpectrum A) (Additive (rootsOfUnity n F)) where
  toFun u := ⟨fun P ↦ .ofMul (valueAt hF ι P u.toMul), by
    have h (ξ : Additive (rootsOfUnity n F)) :
        IsClosed {P | Additive.ofMul (valueAt hF ι P u.toMul) = ξ} := by
      convert PrimeSpectrum.isClosed_zeroLocus {((u.toMul : Aˣ) : A) - ι (ξ.toMul : Fˣ)}
      ext P
      exact (valueAt_eq_iff hF ι).trans Set.singleton_subset_iff.symm
    intro s
    rw [← isClosed_compl_iff, ← Set.preimage_compl, ← Set.biUnion_preimage_singleton]
    exact (Set.toFinite _).isClosed_biUnion fun ξ _ ↦ h ξ⟩
  map_zero' := LocallyConstant.ext fun P ↦ map_one (valueAt hF ι P)
  map_add' u v := LocallyConstant.ext fun P ↦ map_mul (valueAt hF ι P) u.toMul v.toMul

theorem toFunction_apply_eq_iff {P : PrimeSpectrum A} {u : Additive (rootsOfUnity n A)}
    {ξ : Additive (rootsOfUnity n F)} :
    toFunction hF ι u P = ξ ↔ ((u.toMul : Aˣ) : A) - ι (ξ.toMul : Fˣ) ∈ P.asIdeal :=
  valueAt_eq_iff hF ι

theorem bijective_toFunction : Function.Bijective (toFunction hF ι) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨ζ, hζ⟩ := hF
    have := ((mem_primitiveRoots (NeZero.pos n)).1 hζ).neZero'
    have hn : IsUnit (n : A) := by
      simpa using (isUnit_iff_ne_zero.2 (NeZero.ne (n : F))).map ι
    refine Additive.toMul.injective (Subtype.ext (Units.ext
      (StatementNotions.eq_of_pow_eq_one_of_sub_mem_jacobson (NeZero.ne n) hn
        (congrArg Units.val u.toMul.2) (one_pow _) (Ideal.mem_sInf.2 fun {M} hM ↦ ?_))))
    have := (toFunction_apply_eq_iff _ ι (P := ⟨M, hM.2.isPrime⟩)).1 congr($hu _)
    simpa using this
  · have h (ξ : Additive (rootsOfUnity n F)) : ∃ u, ∀ P,
        toFunction hF ι u P = if s P = ξ then ξ else 0 := by
      obtain ⟨e, he, h⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
        (s.isLocallyConstant.isClopen_fiber ξ)
      let x := ι (ξ.toMul : Fˣ)
      have hx : x ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, ξ.toMul.2, Units.val_one, map_one]
      have hm (m : ℕ) : (1 + e * (x - 1)) ^ m = 1 + e * (x ^ m - 1) := by
        induction m with
        | zero => simp
        | succ m hm =>
          rw [pow_succ, hm]
          linear_combination (x ^ m - 1) * (x - 1) * he.eq
      refine ⟨.ofMul (rootsOfUnity.mkOfPowEq (1 + e * (x - 1)) (by rw [hm, hx]; simp)), fun P ↦ ?_⟩
      have hP : s P = ξ ↔ e ∉ P.asIdeal := Set.ext_iff.1 h P
      split_ifs with hs
      · have h₁ : 1 - e ∈ P.asIdeal := (P.2.mem_or_mem (x := e) (by
          rw [mul_sub, mul_one, he.eq, sub_self]
          exact P.asIdeal.zero_mem)).resolve_left (hP.1 hs)
        refine (toFunction_apply_eq_iff hF ι).2 ?_
        convert P.asIdeal.mul_mem_right (1 - x) h₁ using 1
        simp only [toMul_ofMul, rootsOfUnity.val_mkOfPowEq_coe]
        ring
      · refine (toFunction_apply_eq_iff hF ι).2 ?_
        convert P.asIdeal.mul_mem_right (x - 1) (not_not.1 fun h ↦ hs (hP.2 h)) using 1
        simp
    choose u hu using h
    have : Fintype (Additive (rootsOfUnity n F)) := .ofFinite _
    refine ⟨∑ ξ, u ξ, LocallyConstant.ext fun P ↦ ?_⟩
    rw [map_sum]
    refine (map_sum (LocallyConstant.evalₗ ℤ P) _ _).trans ?_
    exact (Finset.sum_congr rfl fun ξ _ ↦ hu ξ P).trans (by simp)

end WebsterWilliamson.rootsOfUnity
