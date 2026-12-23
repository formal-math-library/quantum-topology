import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Characters
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianTube

/-!
# The characters of a two-bridge knot

For a two-bridge knot `b(p, m)` with `p > 1` the knot group has two generators in whose traces the
characters are the roots of a relation polynomial of degree `p`, with `x` the trace of the meridian
of a Seifert-framed tube.

## Main results

* `Canon.CharacterVariety.exists_knotTraceCoordinates`
-/

noncomputable section

open scoped MatrixGroups

namespace Canon.UnorientedVirtualTangleDiagram

theorem numCrossings_integerTangle (a : ℤ) : (integerTangle a).numCrossings = a.natAbs := by
  have h : ∀ n : ℕ, ((fun T => T.sum (singleCrossing (decide (0 < a))))^[n] zeroTangle).numCrossings
      = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg (· + 1) ih
  exact h a.natAbs

theorem numCrossings_rationalTangleAux : ∀ (h : Bool) (l : List ℤ),
    (rationalTangleAux h l).numCrossings = (l.map Int.natAbs).sum
  | true, [] => rfl
  | false, [] => rfl
  | true, a :: l => by
    show (rationalTangleAux false l).numCrossings + (integerTangle a).numCrossings = _
    rw [numCrossings_rationalTangleAux false l, numCrossings_integerTangle, List.map_cons,
      List.sum_cons, add_comm]
  | false, a :: l => by
    show (rationalTangleAux true l).numCrossings + (integerTangle (-a)).numCrossings = _
    rw [numCrossings_rationalTangleAux true l, numCrossings_integerTangle, Int.natAbs_neg,
      List.map_cons, List.sum_cons, add_comm]

/-- A continued fraction without crossings has both terms at most one in size. -/
theorem natAbs_continuedFractionPair_le_one : ∀ l : List ℤ, (l.map Int.natAbs).sum = 0 →
    (continuedFractionPair l).1.natAbs ≤ 1 ∧ (continuedFractionPair l).2.natAbs ≤ 1
  | [], _ => by simp [continuedFractionPair]
  | a :: l, h => by
    obtain ⟨ha, hl⟩ : a = 0 ∧ (l.map Int.natAbs).sum = 0 := by simpa using h
    obtain ⟨h₁, h₂⟩ := natAbs_continuedFractionPair_le_one l hl
    subst ha
    exact ⟨by simpa [continuedFractionPair] using h₂, by simpa [continuedFractionPair] using h₁⟩

end Canon.UnorientedVirtualTangleDiagram

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- A knot drawn by the denominator closure of a rational tangle with `|d| > 1` has a tube and two
generators of its group in whose traces the characters are the roots of the relation polynomial. -/
theorem exists_knotTraceCoordinates_of_represents {l : List ℤ} (K : Knot)
    (hrep : (denominatorClosure (rationalTangle l)).Represents K.1)
    (hd : 1 < (continuedFractionPair l).2.natAbs) :
    ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ),
      IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧ tubeCore τ = K.1.sphereImage ∧
      ∃ a b : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)),
        Subgroup.closure ({a, b} : Set _) = ⊤ ∧
        (∀ ρ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ),
          (ρ a).1.trace = (ρ hτ.meridianClass).1.trace ∧
          (ρ b).1.trace = (ρ hτ.meridianClass).1.trace ∧
          (relationPolynomial l (ρ hτ.meridianClass).1.trace).IsRoot (ρ (a * b)).1.trace) ∧
        ∀ x y : ℂ, (relationPolynomial l x).IsRoot y →
          ∃ ρ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ),
            (ρ hτ.meridianClass).1.trace = x ∧ (ρ (a * b)).1.trace = y := by
  have hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings := by
    show 0 < (rationalTangleAux true l).numCrossings
    rw [numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
    intro h0
    have := (natAbs_continuedFractionPair_le_one l h0).2
    omega
  obtain ⟨D, x₀, hD, hiso, τ, hτ, hor, hS, hcore, e, hμ⟩ :=
    UnorientedDiagram.exists_tube_arcGen K.2 hrep hc
  obtain ⟨a, b, htop, hρ, hroot⟩ := exists_traceCoordinates hD x₀ hiso
  have htr : ∀ ρ : D.WirtingerGroup →* SL(2, ℂ),
      (ρ (e hτ.meridianClass)).1.trace = (ρ (D.arcGen x₀)).1.trace := fun ρ => by
    obtain ⟨c, hc⟩ := isConj_iff.1 hμ
    rw [← hc, map_mul, map_mul, map_inv, trace_conj_sl]
  refine ⟨τ, hτ, hor, hS, hcore, e.symm a, e.symm b, ?_, fun ρ => ?_, fun x y hxy => ?_⟩
  · have hmap := MonoidHom.map_closure e.symm.toMonoidHom ({a, b} : Set D.WirtingerGroup)
    rw [htop, Subgroup.map_top_of_surjective _ e.symm.surjective, Set.image_pair] at hmap
    exact hmap.symm
  · set ρ' := ρ.comp e.symm.toMonoidHom
    have h' := hρ ρ'
    rw [← htr ρ'] at h'
    simpa [ρ'] using h'
  · obtain ⟨ρ, hx, hy⟩ := hroot x y hxy
    refine ⟨ρ.comp e.toMonoidHom, ?_, ?_⟩
    · rw [← htr] at hx
      simpa using hx
    · simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul,
        MulEquiv.apply_symm_apply] using hy

/-- A two-bridge knot `b(p, m)` with `p > 1` has a tube and two generators of its group in whose
traces the characters are the roots of the relation polynomial. -/
theorem exists_knotTraceCoordinates {p : ℕ} {m : ℤ} (hp : 1 < p) (K : Knot)
    (h : K.1.IsTwoBridgeOfType p m) :
    ∃ (l : List ℤ) (τ : SolidTorus → SphereThree) (hτ : IsTube τ),
      (continuedFractionPair l).2.natAbs = p ∧ IsOrientationPreservingTube τ ∧
      IsSeifertFramed τ ∧ tubeCore τ = K.1.sphereImage ∧
      ∃ a b : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)),
        Subgroup.closure ({a, b} : Set _) = ⊤ ∧
        (∀ ρ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ),
          (ρ a).1.trace = (ρ hτ.meridianClass).1.trace ∧
          (ρ b).1.trace = (ρ hτ.meridianClass).1.trace ∧
          (relationPolynomial l (ρ hτ.meridianClass).1.trace).IsRoot (ρ (a * b)).1.trace) ∧
        ∀ x y : ℂ, (relationPolynomial l x).IsRoot y →
          ∃ ρ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) →* SL(2, ℂ),
            (ρ hτ.meridianClass).1.trace = x ∧ (ρ (a * b)).1.trace = y := by
  obtain ⟨l, hrep, hpair⟩ := h
  have hd : (continuedFractionPair l).2.natAbs = p := by
    rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  obtain ⟨τ, hτ, h'⟩ := exists_knotTraceCoordinates_of_represents K hrep (hd ▸ hp)
  exact ⟨l, τ, hτ, hd, h'⟩

end Canon.CharacterVariety

end
