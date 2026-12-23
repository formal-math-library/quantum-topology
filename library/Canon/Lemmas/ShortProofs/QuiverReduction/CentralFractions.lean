/-
Fractions of central elements as right multiplications, out of a commutative localisation.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.CentralLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Central fractions as endomorphisms

For a map `F` of a commutative algebra into the centre of `A` that takes an ideal `I` into a left
ideal `J`, the fractions `r / f ^ k` of `Z / I` act on `A[F(f)⁻¹] / J[F(f)⁻¹]` as `F r / (F f) ^ k`,
and this is compatible with passing to a multiple of `f`.

## Main results

* `ShortProofs.QuiverReduction.exists_centralFractionMap`: the ring map.
* `ShortProofs.QuiverReduction.fractionClass_extend`: equal classes stay equal over a multiple.
-/

noncomputable section

open Polynomial QuantumGroup MulOpposite

namespace ShortProofs.QuiverReduction

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Equal classes of fractions stay equal after passing to a multiple of the denominator. -/
theorem fractionClass_extend {a b c : A} (hb : ∀ x, x * b = b * x) (hc : c = a * b)
    {J : Submodule A A} {r s : A} {k l : ℕ} (h : fractionClass a J r k = fractionClass a J s l) :
    fractionClass c J (r * b ^ k) k = fractionClass c J (s * b ^ l) l := by
  rw [fractionClass_eq, fractionClass_eq, Submodule.Quotient.eq] at h
  rw [fractionClass_eq, fractionClass_eq, Submodule.Quotient.eq, ← locMap_frac hb hc,
    ← locMap_frac hb hc, ← map_sub]
  exact locMap_mem hb hc h

/-- The right multiplications by central fractions: a ring map of the numerators, and an inverse
of that of the denominator. -/
theorem exists_centralMultiplications {Z : Type*} [CommRing Z] [Algebra ℂ Z] (F : Z →ₐ[ℂ] A)
    (hF : ∀ z b, b * F z = F z * b) (J : Submodule A A) (f : Z) :
    ∃ μ : Z → ℕ → Subring.center (Module.End (CentralLocalization (F f))
        (CentralLocalization (F f) ⧸ localizedIdeal (F f) J))ᵐᵒᵖ,
      (∀ r k, (μ r k).1.unop (Submodule.Quotient.mk 1) = fractionClass (F f) J (F r) k) ∧
        μ 1 0 = 1 ∧ μ f 1 = 1 ∧ μ 0 0 = 0 ∧ (∀ r s, μ (r + s) 0 = μ r 0 + μ s 0) ∧
        ∀ r s k l, μ r k * μ s l = μ (r * s) (k + l) := by
  choose μ hμ using fun p : Z × ℕ => exists_end (I := localizedIdeal (F f) J)
    (x := frac (F f) (F p.1) p.2) fun y hy =>
      mul_frac_mem_localizedIdeal (fun j hj => by
        rw [hF]; exact Submodule.smul_mem J _ hj) p.2 hy
  have hcen : ∀ p, op (μ p) ∈ Subring.center (Module.End (CentralLocalization (F f))
      (CentralLocalization (F f) ⧸ localizedIdeal (F f) J))ᵐᵒᵖ := fun p =>
    Subring.mem_center_iff.2 fun ψ => by
    refine unop_injective (end_ext ?_)
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (ψ.unop (Submodule.Quotient.mk 1))
    change μ p (ψ.unop _) = ψ.unop (μ p _)
    rw [← hx, (end_apply (hμ p) x).1, hμ p, (end_apply hx.symm _).1,
      (commute_frac (F f) (hF p.1) p.2 x).eq]
  refine ⟨fun r k => ⟨op (μ (r, k)), hcen _⟩, fun r k => hμ (r, k), ?_, ?_, ?_, fun r s => ?_,
    fun r s k l => ?_⟩ <;> refine Subtype.ext (unop_injective (end_ext ?_))
  · exact (hμ (1, 0)).trans (congrArg Submodule.Quotient.mk (by rw [map_one, frac_one_zero]))
  · refine (hμ (f, 1)).trans (congrArg Submodule.Quotient.mk ?_)
    simpa using frac_pow_self (F f) 1
  · refine (hμ (0, 0)).trans ?_
    rw [map_zero, frac_zero, map_zero]
    rfl
  · change μ (r + s, 0) _ = μ (r, 0) _ + μ (s, 0) _
    rw [hμ, hμ, hμ, map_add, frac_zero, frac_zero, frac_zero, map_add]
    rfl
  · change μ (s, l) (μ (r, k) _) = μ (r * s, k + l) _
    rw [hμ, (end_apply (hμ (s, l)) _).1, hμ, map_mul, frac_mul]

/-- A system of fractions in a commutative ring extends to the localisation. -/
theorem exists_lift_fractions {Z C : Type*} [CommRing Z] [CommRing C] (I : Ideal Z) (f : Z)
    (μ : Z → ℕ → C) (hone : μ 1 0 = 1) (hff : μ f 1 = 1) (hzero : μ 0 0 = 0)
    (hadd : ∀ r s, μ (r + s) 0 = μ r 0 + μ s 0)
    (hmul : ∀ r s k l, μ r k * μ s l = μ (r * s) (k + l)) (hker : ∀ r ∈ I, μ r 0 = 0) :
    ∃ L : Localization.Away (Ideal.Quotient.mk I f) →+* C,
      ∀ z k r, z * algebraMap _ _ (Ideal.Quotient.mk I f) ^ k =
        algebraMap _ _ (Ideal.Quotient.mk I r) → L z = μ r k := by
  let g : Z →+* C :=
    { toFun := fun r => μ r 0
      map_one' := hone
      map_mul' := fun r s => by rw [hmul]
      map_zero' := hzero
      map_add' := hadd }
  let gI : Z ⧸ I →+* C := Ideal.Quotient.lift I g hker
  have hinv : μ f 0 * μ 1 1 = 1 := by rw [hmul, mul_one, zero_add, hff]
  have hu : IsUnit (gI (Ideal.Quotient.mk I f)) := IsUnit.of_mul_eq_one (μ 1 1) hinv
  let L := IsLocalization.Away.lift (S := Localization.Away (Ideal.Quotient.mk I f)) _ hu
  refine ⟨L, fun z k r hz => ?_⟩
  have h1 := congrArg L hz
  rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h1
  change L z * μ f 0 ^ k = μ r 0 at h1
  have hpow : ∀ n, μ 1 1 ^ n = μ 1 n := fun n => by
    induction n with
    | zero => rw [pow_zero, hone]
    | succ n ih => rw [pow_succ, ih, hmul, mul_one]
  calc L z = L z * (μ f 0 * μ 1 1) ^ k := by rw [hinv, one_pow, mul_one]
    _ = μ r k := by rw [mul_pow, ← mul_assoc, h1, hpow, hmul, mul_one, zero_add]

set_option synthInstance.maxHeartbeats 80000 in
/-- The ring map from the fractions of `Z / I` to the right multiplications. -/
theorem exists_centralFractionMap {Z : Type*} [CommRing Z] [Algebra ℂ Z] (F : Z →ₐ[ℂ] A)
    (hF : ∀ z b, b * F z = F z * b) (I : Ideal Z) (J : Submodule A A)
    (hfib : ∀ r ∈ I, F r ∈ J) (f : Z) :
    ∃ ψ : Localization.Away (Ideal.Quotient.mk I f) →+*
        (Module.End (CentralLocalization (F f))
          (CentralLocalization (F f) ⧸ localizedIdeal (F f) J))ᵐᵒᵖ,
      ∀ z k r, z * algebraMap _ _ (Ideal.Quotient.mk I f) ^ k =
          algebraMap _ _ (Ideal.Quotient.mk I r) →
        (ψ z).unop (Submodule.Quotient.mk 1) = fractionClass (F f) J (F r) k := by
  obtain ⟨μ, hμ, hone, hff, hzero, hadd, hmul⟩ := exists_centralMultiplications F hF J f
  obtain ⟨L, hL⟩ := exists_lift_fractions I f μ hone hff hzero hadd hmul fun r hr =>
    Subtype.ext (unop_injective (end_ext ((hμ r 0).trans ((Submodule.Quotient.mk_eq_zero _).2
      (show frac (F f) (F r) 0 ∈ _ by
        rw [frac_zero]
        exact toLoc_mem_localizedIdeal _ (hfib r hr))))))
  refine ⟨(Subring.center _).subtype.comp L, fun z k r hz => ?_⟩
  change (L z).1.unop _ = _
  rw [hL z k r hz]
  exact hμ r k

end ShortProofs.QuiverReduction

end
