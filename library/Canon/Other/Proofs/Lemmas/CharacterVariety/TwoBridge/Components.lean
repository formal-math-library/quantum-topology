import Canon.Other.Proofs.CharacterVariety.NonabelianPart
import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneModel
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Reduced

/-!
# The abelian and the non-abelian component of a two-bridge knot

The traces of a two-bridge pair map the characters onto the abelian line and the curve of the
square root. So, when there are two components, one is that of the abelian characters and the
other has a character that is not abelian.

## Main results

* `Canon.CharacterVariety.hasAbelianAndNonabelianComponent_of_represents`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

namespace IsTwoBridgePair

variable {G : Type} [Group G] {l : List ℤ} {a b : G} (h : IsTwoBridgePair l a b)

include h

theorem adjoin_traceFunction :
    Algebra.adjoin ℂ ({⟨traceFunction G a, Algebra.subset_adjoin ⟨a, rfl⟩⟩,
      ⟨traceFunction G (a * b), Algebra.subset_adjoin ⟨a * b, rfl⟩⟩} :
        Set (coordinateRing G)) = ⊤ :=
  adjoin_traceFunction_eq_top h.closure_eq_top fun ρ => ⟨rfl, h.trace_eq ρ⟩

variable {m : ℤ} {Φ : ℤ[X][X]}
  (hΦ : IsSquareRoot ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1 Φ)

include hΦ

theorem exists_traceFunction_eq_iff (x y : ℂ) :
    (∃ χ : characterVariety G, traceFunction G a χ = x ∧ traceFunction G (a * b) χ = y) ↔
      (squareExpand (abelianForm m) * squareExpand Φ).evalEval x y = 0 := by
  rw [← map_mul]
  refine ⟨?_, fun hxy => ?_⟩
  · rintro ⟨⟨-, ρ, rfl⟩, rfl, rfl⟩
    exact h.eval_eq_zero hΦ ρ
  · obtain ⟨ρ, rfl, rfl⟩ := h.exists_eval_eq hΦ hxy
    exact ⟨⟨character ρ, ρ, rfl⟩, rfl, rfl⟩

omit hΦ in
/-- With two components one is that of the abelian characters. -/
theorem hasAbelianAndNonabelianComponent (hd : Odd (continuedFractionPair l).2) (h2 :
    (componentIdeals G).ncard = 2) :
    HasAbelianAndNonabelianComponent G := by
  obtain ⟨m, -, hG⟩ := exists_slopes_endTraces l
  have hf := (hG _ isTwistStable_isSlopeTrace hasSlopes_base).1
  obtain ⟨Φ, hΦ⟩ := exists_squareRoot hf hd
  set u : coordinateRing G := ⟨traceFunction G a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  set v : coordinateRing G := ⟨traceFunction G (a * b), Algebra.subset_adjoin ⟨a * b, rfl⟩⟩
  have hsurj : Function.Surjective (aevalAeval u v : ℂ[X][X] →ₐ[ℂ] coordinateRing G) :=
    aevalAeval_surjective_of_adjoin_eq_top h.adjoin_traceFunction
  set g := squareExpand (abelianForm m) * squareExpand Φ
  have hg : Squarefree g := by
    show Squarefree (_ * _)
    rw [← map_mul]
    exact squarefree_squareExpand hd hΦ
  have himage := h.exists_traceFunction_eq_iff hΦ
  have hmem := fun I => mem_componentIdeals_iff (I := I) hsurj hg himage
  have hK : Irreducible (squareExpand (abelianForm m)) :=
    (prime_squareExpand_abelianForm m).irreducible
  obtain ⟨Q, hQ, hset⟩ : ∃ Q, Q ≠ Ideal.map (aevalAeval u v)
      (Ideal.span {squareExpand (abelianForm m)}) ∧
      componentIdeals G = {Ideal.map (aevalAeval u v)
        (Ideal.span {squareExpand (abelianForm m)}), Q} := by
    obtain ⟨I, J, hIJ, hset⟩ := Set.ncard_eq_two.1 h2
    have hP := (hmem _).2 ⟨_, hK, dvd_mul_right _ (squareExpand Φ), rfl⟩
    rcases hset ▸ hP with hP' | hP'
    · exact ⟨J, hP' ▸ hIJ.symm, hP' ▸ hset⟩
    · exact ⟨I, hP' ▸ hIJ, by rw [hset, Set.pair_comm, ← hP']⟩
  refine ⟨_, Q, hset, fun χ => ?_, ?_⟩
  · rw [forall_mem_map_span_iff, h.commute_iff hΦ]
    rfl
  obtain ⟨q, hq, hqg, rfl⟩ := (hmem Q).1 (hset ▸ Set.mem_insert_of_mem _ rfl)
  by_contra hcon
  push Not at hcon
  refine hQ ?_
  rw [Ideal.span_singleton_eq_span_singleton.2
    (hq.associated_of_dvd hK (PlaneCurve.dvd_of_zeros_subset hq fun x y hxy => ?_))]
  obtain ⟨k, hk⟩ := hqg
  obtain ⟨χ, hx, hy⟩ := (himage x y).2 (by
    show g.evalEval x y = 0
    rw [hk, evalEval_mul, hxy, zero_mul])
  have := (h.commute_iff hΦ χ).1 (hcon χ ((forall_mem_map_span_iff q χ).2 (by
    show q.evalEval (traceFunction G a χ) (traceFunction G (a * b) χ) = 0
    rw [hx, hy, hxy])))
  rw [← hx, ← hy]
  exact this

end IsTwoBridgePair

/-- A two-bridge knot with two components of characters has the abelian and one non-abelian
component. -/
theorem hasAbelianAndNonabelianComponent_of_represents {l : List ℤ} {K : Knot}
    (hrep : (denominatorClosure (rationalTangle l)).Represents K.1)
    (hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings) (x : ↥(K.1.sphereImage)ᶜ)
    (h2 : (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2) :
    HasAbelianAndNonabelianComponent (knotGroup K.1.sphereImage x) := by
  obtain ⟨a, b, hab⟩ := exists_isTwoBridgePair K hrep hc x
  exact hab.hasAbelianAndNonabelianComponent (odd_of_represents_denominatorClosure hrep hc) h2

end Canon.CharacterVariety

end
