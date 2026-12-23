import Canon.Other.Proofs.Lemmas.CharacterVariety.ReducedCoordinateRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Pair
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.Parity

/-!
# The character ring of a two-bridge knot group is reduced

For a group with a two-bridge pair `a, b` the traces at `a` and `a * b` map `ℂ[x, y]` onto the
character ring. The abelian form times the square root, which is squarefree as at `x = 0` all its
roots are simple, goes to zero, and a polynomial that vanishes at all characters is a multiple of
it.

## Main results

* `Canon.CharacterVariety.IsTwoBridgePair.aevalAeval_eq_zero_iff`
* `Canon.CharacterVariety.isReduced_characterRing_of_represents`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

theorem coe_aevalAeval_eq_eval₂ {A : Type*} [CommRing A] [Algebra ℂ A] (x y : A) :
    ⇑(aevalAeval x y : ℂ[X][X] →ₐ[ℂ] A) = eval₂ (aeval x).toRingHom y := by
  have h : (aevalAeval x y : ℂ[X][X] →ₐ[ℂ] A).toRingHom = eval₂RingHom (aeval x).toRingHom y :=
    Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun r => by simp) (by simp)) (by simp)
  exact congrArg (fun f : ℂ[X][X] →+* A => (f : ℂ[X][X] → A)) h

/-- The abelian form times the square root is squarefree: at `x = 0` its roots are simple. -/
theorem squarefree_squareExpand {l : List ℤ} {m : ℤ} {Φ : ℤ[X][X]}
    (hd : Odd (continuedFractionPair l).2)
    (hΦ : IsSquareRoot ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1 Φ) :
    Squarefree (squareExpand (abelianForm m * Φ)) := by
  obtain ⟨hK1, hK2⟩ := natDegree_abelianForm m
  set g := squareExpand (abelianForm m * Φ) with hg
  have hlc : IsUnit g.leadingCoeff := by
    have hu : IsUnit (abelianForm m).leadingCoeff := by rw [hK2]; split_ifs <;> simp
    rw [hg, map_mul, leadingCoeff_mul, (show (squareExpand Φ).Monic from hΦ.monic.map
        _).leadingCoeff, mul_one,
      squareExpand, coe_mapRingHom, leadingCoeff_map_of_leadingCoeff_ne_zero _ (hu.map _).ne_zero]
    exact hu.map _
  set ev := evalRingHom (0 : ℂ)
  have hev : ev g.leadingCoeff ≠ 0 := (hlc.map ev).ne_zero
  have hg0 : g.map ev ≠ 0 := fun h0 => hev (by
    rw [← leadingCoeff_map_of_leadingCoeff_ne_zero ev hev, h0, leadingCoeff_zero])
  obtain ⟨s, hs, hroot⟩ := exists_roots_at_zero (Int.natAbs_odd.2 hd)
  have hdeg : (g.map ev).natDegree ≤ s.card := by
    refine natDegree_map_le.trans ?_
    rw [hg, squareExpand, coe_mapRingHom]
    refine natDegree_map_le.trans (natDegree_mul_le.trans ?_)
    have := hΦ.natDegree_eq
    simp only at this
    omega
  have hsub : s.val ≤ (g.map ev).roots := by
    refine (Multiset.le_iff_subset s.nodup).2 fun y hy => ?_
    rw [mem_roots hg0, Polynomial.IsRoot.def, map_evalRingHom_eval]
    exact (isRoot_relationPolynomial_iff hΦ 0 y).1 (hroot y hy)
  have hroots : (g.map ev).roots = s.val :=
    (Multiset.eq_of_le_of_card_le hsub ((card_roots' _).trans hdeg)).symm
  rintro q ⟨k, hk⟩
  have hq : IsUnit q.leadingCoeff := by
    rw [hk, leadingCoeff_mul, leadingCoeff_mul, mul_assoc] at hlc
    exact isUnit_of_mul_isUnit_left hlc
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h0
    exact isUnit_C.2 (by simpa using hq)
  exfalso
  have hqev : (q.map ev).natDegree = q.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero ev (hq.map ev).ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map ev)
    (fun hdeg0 => by
      rw [natDegree_eq_zero_iff_degree_le_zero.2 hdeg0.le] at hqev
      omega)
  have h2 : 2 ≤ (g.map ev).rootMultiplicity z := by
    rw [le_rootMultiplicity_iff hg0, hk, Polynomial.map_mul, Polynomial.map_mul, sq]
    exact (mul_dvd_mul (dvd_iff_isRoot.2 hz) (dvd_iff_isRoot.2 hz)).mul_right _
  rw [← count_roots, hroots] at h2
  have := Multiset.nodup_iff_count_le_one.1 s.nodup z
  omega

namespace IsTwoBridgePair

variable {G : Type} [Group G] {l : List ℤ} {a b : G} (h : IsTwoBridgePair l a b)
  (hd : Odd (continuedFractionPair l).2) {m : ℤ} {Φ : ℤ[X][X]}
  (hf : IsSlopeTrace ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1)
  (hΦ : IsSquareRoot ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1 Φ)

include h

theorem aevalAeval_traceElement_surjective :
    Function.Surjective (aevalAeval (traceElement G a) (traceElement G (a * b)) :
      ℂ[X][X] →ₐ[ℂ] characterRing G) := by
  set π : ℂ[X][X] →ₐ[ℂ] characterRing G :=
    aevalAeval (traceElement G a) (traceElement G (a * b))
  have hb : traceElement G b = traceElement G a :=
    Subtype.ext (h.trace_eq (universalRepresentation G))
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_traceElement]
  refine Algebra.adjoin_le (Set.range_subset_iff.2 fun g => ?_)
  obtain ⟨z, hz, hzg⟩ := trace_mem_of_two_generators h.closure_eq_top (universalRepresentation G)
    (T := π.range.toSubring.map (characterRing G).val.toRingHom)
    ⟨traceElement G a, ⟨C X, by simp [π]⟩, rfl⟩
    ⟨traceElement G b, ⟨C X, by simp [π, hb]⟩, rfl⟩
    ⟨traceElement G (a * b), ⟨X, by simp [π]⟩, rfl⟩ g
  rwa [show traceElement G g = z from Subtype.ext hzg.symm]

include hΦ

theorem exists_eval_eq {x y : ℂ}
    (hxy : (squareExpand (abelianForm m * Φ)).evalEval x y = 0) :
    ∃ ρ : G →* SL(2, ℂ), (ρ a).1.trace = x ∧ (ρ (a * b)).1.trace = y :=
  h.exists_rep ((isRoot_relationPolynomial_iff hΦ x y).2 hxy)

theorem eval_eq_zero (ρ : G →* SL(2, ℂ)) :
    (squareExpand (abelianForm m * Φ)).evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0 :=
  (isRoot_relationPolynomial_iff hΦ _ _).1 (h.isRoot ρ)

include hd in
theorem dvd_of_forall_eval_eq_zero {p : ℂ[X][X]}
    (hp : ∀ ρ : G →* SL(2, ℂ), p.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0) :
    squareExpand (abelianForm m * Φ) ∣ p := by
  have hsq := squarefree_squareExpand hd hΦ
  refine PlaneCurve.dvd_of_irreducible_dvd hsq hsq.ne_zero fun q hq hqg =>
    PlaneCurve.dvd_of_zeros_subset hq fun x y hxy => ?_
  obtain ⟨k, hk⟩ := hqg
  obtain ⟨ρ, rfl, rfl⟩ := h.exists_eval_eq hΦ (x := x) (y := y)
    (by rw [hk, evalEval_mul, hxy, zero_mul])
  exact hp ρ

include hd hf

/-- The kernel of the map to the character ring consists of the multiples of the abelian form
times the square root. -/
theorem aevalAeval_eq_zero_iff (p : ℂ[X][X]) :
    aevalAeval (traceElement G a) (traceElement G (a * b)) p = 0 ↔
      ∀ ρ : G →* SL(2, ℂ), p.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0 := by
  refine ⟨fun hp ρ => ?_, fun hp => ?_⟩
  · have hcomp : ((evalRepresentation ρ).comp (characterRing G).val).comp
        (aevalAeval (traceElement G a) (traceElement G (a * b))) =
        aevalAeval (ρ a).1.trace (ρ (a * b)).1.trace :=
      algHom_ext' (algHom_ext (by
        simp [traceElement, evalRepresentation_trace])) (by
        simp [traceElement, evalRepresentation_trace])
    rw [← coe_aevalAeval_eq_evalEval, ← hcomp]
    simp [hp]
  · obtain ⟨k, rfl⟩ := h.dvd_of_forall_eval_eq_zero hd hΦ hp
    rw [map_mul]
    refine mul_eq_zero_of_left (Subtype.ext ?_) _
    show (characterRing G).val.toRingHom _ = _
    rw [coe_aevalAeval_eq_eval₂, hom_eval₂]
    refine (Eq.trans ?_ (eval₂_squareExpand_eq_zero hf hΦ hd
      (h.trace_eq (universalRepresentation G)).symm
      (twoBridgeRelation_map _ h.relation)))
    rw [← map_mul (universalRepresentation G) a b]
    congr 1
    exact RingHom.ext fun q =>
      (aeval_algHom_apply (characterRing G).val (traceElement G a) q).symm

omit hf hΦ in
/-- The character ring of a group with a two-bridge pair is reduced. -/
theorem isReduced_characterRing : IsReduced (characterRing G) := by
  obtain ⟨m, -, hG⟩ := exists_slopes_endTraces l
  have hf := (hG _ isTwistStable_isSlopeTrace hasSlopes_base).1
  obtain ⟨Φ, hΦ⟩ := exists_squareRoot hf hd
  refine ⟨fun f ⟨n, hn⟩ => ?_⟩
  obtain ⟨p, rfl⟩ := h.aevalAeval_traceElement_surjective f
  rw [h.aevalAeval_eq_zero_iff hd hf hΦ]
  intro ρ
  rw [← map_pow, h.aevalAeval_eq_zero_iff hd hf hΦ] at hn
  have := hn ρ
  rw [evalEval_pow] at this
  exact eq_zero_of_pow_eq_zero this

end IsTwoBridgePair

/-- The character ring of the group of a two-bridge knot is reduced. -/
theorem isReduced_characterRing_of_represents {l : List ℤ} {K : Knot}
    (hrep : (denominatorClosure (rationalTangle l)).Represents K.1)
    (hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings) (x : ↥(K.1.sphereImage)ᶜ) :
    IsReduced (characterRing (knotGroup K.1.sphereImage x)) := by
  obtain ⟨a, b, hab⟩ := exists_isTwoBridgePair K hrep hc x
  exact hab.isReduced_characterRing (odd_of_represents_denominatorClosure hrep hc)

end Canon.CharacterVariety

end
