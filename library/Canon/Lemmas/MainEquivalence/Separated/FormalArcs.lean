/-
Formal arcs of affine varieties.
-/
import Canon.Lemmas.FurtherProofs.LoopAtlas.Discs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz

/-!
# Formal arcs of affine varieties

Let `R` be a domain of finite type over an algebraically closed field `K`.  Through every point of
`R` there is a curve on which a given non-zero function does not vanish: by Noether normalisation
it lies over a line.  The normalisation of the curve gives a formal arc, a homomorphism from `R` to
`K⟦X⟧`, through the point.

## Main results

* `MainEquivalence.exists_curve_notMem`: the curve.
* `MainEquivalence.exists_arc`: **the arc.**
-/

universe u

open Polynomial IsDedekindDomain
open scoped PowerSeries nonZeroDivisors

namespace MainEquivalence

variable (K : Type u) [Field K] [IsAlgClosed K] {R : Type u} [CommRing R] [IsDomain R] [Algebra K R]
  [Algebra.FiniteType K R]

/-- A non-zero function at a point of an affine variety is non-zero on a curve through the point,
which is finite over a line. -/
theorem exists_curve_notMem (m : Ideal R) [m.IsMaximal] {g : R} (hg : g ≠ 0) (hgm : g ∈ m) :
    ∃ (Q : Ideal R) (f : K[X] →ₐ[K] R ⧸ Q), Q.IsPrime ∧ Q ≤ m ∧ g ∉ Q ∧
      Function.Injective f ∧ f.toRingHom.IsIntegral := by
  obtain ⟨d, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K R
  let _ : Algebra (MvPolynomial (Fin d) K) R := φ.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) K) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin d) K) R := ⟨hint⟩
  have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin d) K) m
  obtain ⟨p, hp⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 this
  obtain ⟨N, hNg, hN0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.IsIntegral.comap_ne_bot (MvPolynomial (Fin d) K) (I := Ideal.span {g})
      (mt Ideal.span_singleton_eq_bot.1 hg))
  have hNp : MvPolynomial.eval p N = 0 := by
    have : algebraMap _ R N ∈ m := (Ideal.span_singleton_le_iff_mem _).2 hgm hNg
    rw [← Ideal.mem_comap, hp] at this
    exact this p rfl
  obtain ⟨q, hq⟩ : ∃ q, MvPolynomial.eval q N ≠ 0 := by
    by_contra! h
    exact hN0 (MvPolynomial.funext fun q => by rw [h, map_zero])
  obtain ⟨j, hj⟩ : ∃ j, q j ≠ p j := by
    by_contra! h
    exact hq (funext h ▸ hNp)
  let ψ : MvPolynomial (Fin d) K →ₐ[K] K[X] :=
    MvPolynomial.aeval fun i => C (p i) + C (q i - p i) * X
  have hψ : ∀ t f, (ψ f).eval t = MvPolynomial.eval (fun i => p i + (q i - p i) * t) f := by
    intro t f
    induction f using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha => simp [map_mul, ψ] at ha ⊢; simp [ha]
  have hsurj : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← Polynomial.adjoin_X, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff]
    refine ⟨MvPolynomial.C (q j - p j)⁻¹ * (MvPolynomial.X j - MvPolynomial.C (p j)), ?_⟩
    simp [ψ, ← mul_assoc]
    rw [← Polynomial.C_sub, ← Polynomial.C_mul, inv_mul_cancel₀ (sub_ne_zero.2 hj), map_one]
  have h𝔭 : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have h𝔭m : RingHom.ker ψ ≤ m.comap (algebraMap _ R) := by
    rw [hp]
    intro f hf x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have := congrArg (Polynomial.eval 0) hf
    rw [hψ] at this
    simpa [MvPolynomial.aeval_eq_eval] using this
  have : m.LiesOver (m.comap (algebraMap (MvPolynomial (Fin d) K) R)) := ⟨rfl⟩
  obtain ⟨Q, hQm, hQprime, hQ⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := RingHom.ker ψ) (q := m.comap (algebraMap (MvPolynomial (Fin d) K) R)) m h𝔭m
  have hQ' : Q.comap (algebraMap (MvPolynomial (Fin d) K) R) = RingHom.ker ψ := hQ.over.symm
  let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  let i : (MvPolynomial (Fin d) K ⧸ RingHom.ker ψ) →ₐ[K] R ⧸ Q :=
    Ideal.quotientMapₐ Q φ hQ'.ge
  have hi : Function.Injective i := Ideal.quotientMap_injective' (H := hQ'.ge) hQ'.le
  refine ⟨Q, i.comp e.symm.toAlgHom, hQprime, hQm, fun h => hq ?_,
    hi.comp e.symm.injective, ?_⟩
  · have hN : N ∈ RingHom.ker ψ := by
      rw [← hQ', Ideal.mem_comap]
      exact (Ideal.span_singleton_le_iff_mem _).2 h hNg
    have := congrArg (Polynomial.eval 1) hN
    rw [hψ] at this
    simpa using this
  · refine RingHom.IsIntegral.tower_top ψ.toRingHom _ ?_
    have h : (i.comp e.symm.toAlgHom).toRingHom.comp ψ.toRingHom =
        (Ideal.Quotient.mk Q).comp φ.toRingHom := RingHom.ext fun x => by
      change i (e.symm (ψ x)) = Ideal.Quotient.mk Q (φ x)
      rw [← Ideal.quotientKerAlgEquivOfSurjective_mk hsurj, AlgEquiv.symm_apply_apply]
      rfl
    rw [h]
    exact RingHom.IsIntegral.trans _ _ hint
      (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)

/-- **A formal arc** through a point of an affine variety, on which a given non-zero function does
not vanish. -/
theorem exists_arc [CharZero K] {g : R} (hg : g ≠ 0) (hg' : ¬IsUnit g) :
    ∃ φ : R →ₐ[K] K⟦X⟧, φ g ≠ 0 ∧ PowerSeries.X ∣ φ g := by
  obtain ⟨m, hm, hgm⟩ := exists_max_ideal_of_mem_nonunits hg'
  obtain ⟨Q, f, hQ, hQm, hgQ, hf, hfi⟩ := exists_curve_notMem K m hg hgm
  let _ : Algebra K[X] (R ⧸ Q) := f.toRingHom.toAlgebra
  have : IsScalarTower K K[X] (R ⧸ Q) := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : FaithfulSMul K[X] (R ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hf
  have : Algebra.IsIntegral K[X] (R ⧸ Q) := ⟨hfi⟩
  have : Algebra.FiniteType K (R ⧸ Q) :=
    .of_surjective (Ideal.Quotient.mkₐ K Q) (Ideal.Quotient.mkₐ_surjective K Q)
  have : Algebra.FiniteType K[X] (R ⧸ Q) := .of_restrictScalars_finiteType K _ _
  have : Module.Finite K[X] (R ⧸ Q) := Algebra.IsIntegral.finite
  let L := FractionRing (R ⧸ Q)
  let F := FractionRing K[X]
  let _ : Algebra F L := FractionRing.liftAlgebra K[X] L
  have : Module.Finite F L :=
    .of_isLocalizedModule K[X]⁰ (IsScalarTower.toAlgHom K[X] (R ⧸ Q) L).toLinearMap
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let O := integralClosure K[X] L
  have : IsDedekindDomain O := integralClosure.isDedekindDomain K[X] F L
  have : Module.Finite K[X] O := IsIntegralClosure.finite K[X] F L O
  have : Algebra.FiniteType K O := Algebra.FiniteType.trans (S := K[X]) inferInstance inferInstance
  let j : (R ⧸ Q) →ₐ[K[X]] O := IsIntegralClosure.lift K[X] O L
  have hj : Function.Injective j := fun x y h => IsFractionRing.injective (R ⧸ Q) L <| by
    rw [← IsIntegralClosure.algebraMap_lift K[X] O L x,
      ← IsIntegralClosure.algebraMap_lift K[X] O L y]
    exact congrArg _ h
  have hji : j.toRingHom.IsIntegral := by
    refine RingHom.IsIntegral.tower_top (algebraMap K[X] (R ⧸ Q)) _ ?_
    rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]
    exact algebraMap_isIntegral_iff.2 (IsIntegralClosure.isIntegral_algebra K[X] L)
  have := hji.isLocalHom hj
  have hgQ' : ¬IsUnit (Ideal.Quotient.mk Q g) := fun h => by
    obtain ⟨y, hy⟩ := h.exists_right_inv
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk Q), Ideal.Quotient.eq] at hy
    exact hm.ne_top ((Ideal.eq_top_iff_one _).2
      ((m.sub_mem_iff_right (m.mul_mem_right _ hgm)).1 (hQm hy)))
  have hx : j (Ideal.Quotient.mk Q g) ≠ 0 := fun h => hgQ
    (Ideal.Quotient.eq_zero_iff_mem.1 (hj (h.trans (map_zero j).symm)))
  obtain ⟨n, hn, hxn⟩ := exists_max_ideal_of_mem_nonunits
    (mt (isUnit_of_map_unit j.toRingHom _) hgQ')
  let v : HeightOneSpectrum O := ⟨n, hn.isPrime, fun h => hx (by simpa [h] using hxn)⟩
  obtain ⟨φ, hφ⟩ := exists_expansion (k := K) v
  refine ⟨φ.comp ((j.restrictScalars K).comp (Ideal.Quotient.mkₐ K Q)), fun h => hx ?_, ?_⟩
  · rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain n hn.ne_top, Submodule.mem_iInf]
    exact fun i => (hφ i _).1 (h ▸ dvd_zero _)
  · exact pow_one (PowerSeries.X : K⟦X⟧) ▸ (hφ 1 _).2 ((pow_one n).symm ▸ hxn)

end MainEquivalence
