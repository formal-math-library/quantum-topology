/-
Integral maps of rings and valuation rings.
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The valuative criterion for integrality

A map of commutative rings is integral if the points of the second ring over algebraically closed
fields are integral at every valuation at which they are so on the first ring.

## Main result

* `RingHom.isIntegral_of_forall_valuationSubring`
-/

open Polynomial

universe u

/-- **The valuative criterion for integrality.** -/
theorem RingHom.isIntegral_of_forall_valuationSubring {R W : Type u} [CommRing R] [CommRing W]
    (f : R →+* W) (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : W →+* K)
      (V : ValuationSubring K), (∀ r, x (f r) ∈ V) → ∀ w, x w ∈ V) : f.IsIntegral := by
  intro w
  let S : Submonoid W :=
    { carrier := {y | ∃ p : R[X], p.Monic ∧ p.eval₂ f w = y}
      one_mem' := ⟨1, monic_one, eval₂_one f w⟩
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p * q, hp.mul hq, eval₂_mul f w⟩ }
  by_contra hw
  have h0 : Disjoint ((⊥ : Ideal W) : Set W) S := Set.disjoint_left.2 fun y hy ⟨p, hp, h⟩ =>
    hw ⟨p, hp, h.trans hy⟩
  obtain ⟨P, hP, -, hPS⟩ := Ideal.exists_le_prime_disjoint ⊥ S h0
  let K := AlgebraicClosure (FractionRing (W ⧸ P))
  let x : W →+* K := (algebraMap (FractionRing (W ⧸ P)) K).comp (algebraMap W _)
  have h1 : x w ∈ ⨅ V : {V : ValuationSubring K // Set.range (x.comp f) ⊆ V.toSubring},
      V.1.toSubring := Subring.mem_iInf.2 fun V => h K x V.1 (fun r => V.2 ⟨r, rfl⟩) w
  rw [iInf_valuationSubring_superset] at h1
  obtain ⟨p, hp, hpw⟩ := (mem_integralClosure_iff _ _).1 h1
  have hcl : Subring.closure (Set.range (x.comp f)) = (x.comp f).range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  obtain ⟨q, hq, -, hq'⟩ := lifts_and_natDegree_eq_and_monic (f := x.comp f)
    (p := p.map (algebraMap _ K)) ((lifts_iff_coeff_lifts _).2 fun n => by
      rw [coeff_map]
      exact hcl.le (p.coeff n).2) (hp.map _)
  have h2 : x (q.eval₂ f w) = 0 := by
    rw [hom_eval₂, ← eval_map, hq, eval_map, hpw]
  refine Set.disjoint_left.1 hPS (Ideal.Quotient.eq_zero_iff_mem.1 ?_) ⟨q, hq', rfl⟩
  exact IsFractionRing.injective (W ⧸ P) (FractionRing (W ⧸ P))
    (((algebraMap _ K).map_eq_zero_iff.1 h2).trans (map_zero _).symm)
