/-
A space of residual fields of a glued manifold with those of the pieces as coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.LeafKernel

/-!
# The residual space of joined representatives

Smooth families on a glued manifold that restrict to the representatives of the pieces, with the
differential of the seam, pair to one up to a block from the first piece to the second.  A form on
pairs with the conditions of a propagator whose derivative is their kernel gives a space of residual
fields on the coordinates of both pieces with the same differential, the same restrictions of the
`A`-fields and the same operator of the master equation.

## Main definitions

* `QuantisationTheory.BVBFV.IsRestrictingFamilies`: the hypotheses on the families.

## Main results

* `QuantisationTheory.BVBFV.IsRestrictingFamilies.isPropagatedComplex`: the complex, so the space
  `QuantisationTheory.BVBFV.IsPropagatedComplex.shearedSpace`.
* `QuantisationTheory.BVBFV.IsRestrictingFamilies.pullback_shearedFamily`: its restrictions.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology Classical
open _root_.BVBFV FieldTheoryResults.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂}
  (G : BoundaryGluing P₁ P₂ P) (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  (χ : ∀ R, Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (joinedDegree c₁ c₂ R))
  (ψ : ∀ R, Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
    (n + 1 - joinedDegree c₁ c₂ R))

/-- Families on the glued manifold that restrict to the representatives of the pieces, those of
the first piece to zero on the second for the `B`-fields and those of the second to zero on the
first for the `A`-fields, with the differential of the seam. -/
structure IsRestrictingFamilies : Prop where
  /-- An `A`-representative of the first piece there. -/
  chi_fst : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (χ (.inl k)).1 =
    c₁.gaugeData.chi k
  /-- An `A`-representative of the second piece on the first. -/
  chi_opposite : ∀ k,
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (χ (.inr k)).1 = 0
  /-- An `A`-representative of the second piece there. -/
  chi_snd : ∀ k, Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (χ (.inr k)).1 =
    c₂.gaugeData.chi k
  /-- A `B`-representative of the first piece there. -/
  chiDual_fst : ∀ k,
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (ψ (.inl k)).1 =
      c₁.gaugeData.chiDual k
  /-- A `B`-representative of the first piece on the second. -/
  chiDual_opposite : ∀ k,
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (ψ (.inl k)).1 = 0
  /-- A `B`-representative of the second piece there. -/
  chiDual_snd : ∀ k,
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (ψ (.inr k)).1 =
      c₂.gaugeData.chiDual k
  /-- The differential of the `A`-fields. -/
  extDeriv_chi : ∀ R, Manifold.extDeriv (𝓡∂ (n + 1)) (χ R).1 = fun y =>
    ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
      chiDifferential G c₁ c₂ R K • castForm h (χ K).1 y else 0
  /-- The differential of the `B`-fields. -/
  extDeriv_chiDual : ∀ R, Manifold.extDeriv (𝓡∂ (n + 1)) (ψ R).1 = fun y =>
    ∑ K, if h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1 then
      chiDualDifferential G c₁ c₂ R K • castForm h (ψ K).1 y else 0

/-- The seam raises the degree by one. -/
theorem chiDifferential_eq_zero (R K : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    (h : joinedDegree c₁ c₂ K ≠ joinedDegree c₁ c₂ R + 1) :
    chiDifferential G c₁ c₂ R K = 0 := by
  rcases R with r | r <;> rcases K with k | k
  case inl.inr => exact if_neg h
  all_goals rfl

/-- The coefficients of the `B`-fields are the transpose with its signs. -/
theorem chiDualDifferential_eq (R K : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    chiDualDifferential G c₁ c₂ R K =
      (-1 : ℝ) ^ (n + 1 + joinedDegree c₁ c₂ K) * chiDifferential G c₁ c₂ K R := by
  rcases R with r | r <;> rcases K with k | k
  case inr.inl =>
    by_cases h : c₁.gaugeData.deg k + 1 = c₂.gaugeData.deg r
    · show (if _ then _ else _) = _ * (if _ then _ else _)
      rw [if_pos h, if_pos h.symm, ← mul_assoc, ← pow_add]
      show _ = (-1 : ℝ) ^ (n + 1 + c₁.gaugeData.deg k + (n + c₁.gaugeData.deg k + 1)) * _
      rw [
        show n + 1 + c₁.gaugeData.deg k + (n + c₁.gaugeData.deg k + 1) =
          2 * (n + c₁.gaugeData.deg k + 1) by ring]
      simp [pow_mul]
    · show (if _ then _ else _) = _ * (if _ then _ else _)
      rw [if_neg h, if_neg (fun e => h e.symm), mul_zero]
  all_goals exact (mul_zero _).symm

variable {G c₁ c₂ χ ψ} (hF : IsRestrictingFamilies G c₁ c₂ χ ψ)
include hF

/-- **The families pair to one up to a block from the first piece to the second.** -/
theorem IsRestrictingFamilies.pairingShear_eq_zero (R K : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    (h : ∀ r k, R = .inr r → K = .inl k → False) : pairingShear χ ψ R K = 0 := by
  have hdual : ∀ {Q : PolarisedManifold n} {gf : GaugeFixing Q} (c : ResidualBases gf)
      (r s : c.gaugeData.Res), Q.wedgeIntegral (c.gaugeData.chiDual r) (c.gaugeData.chi s) =
        if r = s then 1 else 0 := fun {Q gf} c r s => by
    by_cases hd : (ResidualSpace.ofBases c).deg r = (ResidualSpace.ofBases c).deg s
    · by_cases e : r = s
      · exact (((ResidualSpace.ofBases c).duality r s hd).1 e).trans (if_pos e).symm
      · exact (((ResidualSpace.ofBases c).duality r s hd).2 e).trans (if_neg e).symm
    · rw [if_neg fun e => hd (by rw [e])]
      refine Q.wedgeIntegral_eq_zero_of_ne (fun e => hd ?_) _ _
      have h1 : c.gaugeData.deg r ≤ n + 1 := Nat.lt_succ_iff.1 r.1.2
      show c.gaugeData.deg r = c.gaugeData.deg s
      omega
  rw [pairingShear, sub_eq_zero, G.wedgeIntegral_eq_add (ψ R).2.1 (χ K).2.1]
  rcases R with r | r <;> rcases K with k | k
  · rw [hF.chiDual_fst, hF.chi_fst, hF.chiDual_opposite, P₂.wedgeIntegral_eq_zero_left _ rfl,
      add_zero]
    exact (hdual c₁ r k).trans (by by_cases e : r = k <;> simp [e])
  · rw [hF.chi_opposite, hF.chiDual_opposite, P₁.wedgeIntegral_eq_zero_right _ rfl,
      P₂.wedgeIntegral_eq_zero_left _ rfl, add_zero, if_neg (by simp)]
  · exact (h r k rfl rfl).elim
  · rw [hF.chi_opposite, hF.chiDual_snd, hF.chi_snd, P₁.wedgeIntegral_eq_zero_right _ rfl,
      zero_add]
    exact (hdual c₂ r k).trans (by by_cases e : r = k <;> simp [e])

variable {η : P.PairForm n}

/-- **The families and a form on pairs with the conditions of a propagator whose derivative is
their kernel make a complex with a propagator.** -/
theorem IsRestrictingFamilies.isPropagatedComplex (hη : IsSmoothOnTwoPoints P η)
    (hηa : ∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y →
      ∀ (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
        η (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
    (hηb : ∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z →
      ∀ (u : Fin n → TangentSpace (𝓡 n) z) (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
        η (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0)
    (hdη : ∀ x : P.M × P.M, x.1 ≠ x.2 →
      ∀ w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x w =
          ∑ R, (-1) ^ (n + (n + 1) * joinedDegree c₁ c₂ R) *
            crossValue ((χ R).1 x.1) ((ψ R).1 x.2) w)
    (hsphere : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y →
      Tendsto (fun r => chartSign P y *
        Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
          (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
        (𝓝[>] 0) (𝓝 1)) :
    IsPropagatedComplex χ ψ (chiDifferential G c₁ c₂) η where
  deg_le := joinedDegree_le c₁ c₂
  differential_eq_zero := chiDifferential_eq_zero G c₁ c₂
  extDeriv_fst R x w := by
    rw [hF.extDeriv_chi R]
    refine (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun K _ => ?_)
    by_cases h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1
    · rw [dif_pos h, ← degreeCast_apply (χ K).1 x w, degreeCast, dif_pos h]
      rfl
    · rw [dif_neg h, chiDifferential_eq_zero G c₁ c₂ R K h, zero_mul]
      rfl
  extDeriv_snd R x w := by
    rw [hF.extDeriv_chiDual R]
    refine (ContinuousAlternatingMap.sum_apply _ _).trans (Finset.sum_congr rfl fun K _ => ?_)
    rw [← chiDualDifferential_eq]
    by_cases h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1
    · rw [dif_pos h, ← degreeCast_apply (ψ K).1 x w, degreeCast, dif_pos h]
      rfl
    · rw [dif_neg h]
      exact (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne h _ w)).symm
  shear_shear R T := Finset.sum_eq_zero fun K _ => by
    rcases K with k | k
    · exact mul_eq_zero_of_right _ (hF.pairingShear_eq_zero _ _ (by simp))
    · exact mul_eq_zero_of_left (hF.pairingShear_eq_zero _ _ (by simp)) _
  shear_differential S T := Finset.sum_eq_zero fun R _ => by
    rcases R with r | r
    · exact mul_eq_zero_of_left (hF.pairingShear_eq_zero _ _ (by simp)) _
    · exact mul_eq_zero_of_right _ (by cases T <;> rfl)
  differential_shear R S := Finset.sum_eq_zero fun K _ => by
    rcases K with k | k
    · exact mul_eq_zero_of_left (by cases S <;> rfl) _
    · exact mul_eq_zero_of_right _ (hF.pairingShear_eq_zero _ _ (by simp))
  smooth_propagator := hη
  propagator_aPart := hηa
  propagator_bPart := hηb
  extDeriv_propagator := hdη
  propagator_sphere := hsphere

/-- The sheared family of the second piece is that family. -/
theorem IsRestrictingFamilies.shearedFamily_inr (k : c₂.gaugeData.Res) :
    shearedFamily χ ψ (.inr k) = χ (.inr k) := by
  rw [shearedFamily, show (fun u => pairingShear χ ψ u (Sum.inr k)) = 0 from
    funext fun u => hF.pairingShear_eq_zero u _ (by simp), map_zero, sub_zero]

/-- **The sheared families restrict to the first piece as the families do.** -/
theorem IsRestrictingFamilies.pullback_shearedFamily (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (shearedFamily χ ψ R).1 =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (χ R).1 := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, Manifold.pullback_apply]
  show (χ R).1 _ _ - (combination χ _ fun u => pairingShear χ ψ u R).1 _ _ = _
  rw [sub_eq_self]
  refine (combination_apply χ _ _ _ _).trans (Finset.sum_eq_zero fun u _ => ?_)
  rcases u with k | k
  · exact mul_eq_zero_of_left (hF.pairingShear_eq_zero _ _ (by simp)) _
  refine mul_eq_zero_of_right _ ?_
  by_cases hd : joinedDegree c₁ c₂ (.inr k) = joinedDegree c₁ c₂ R
  · refine (degreeCast_apply (χ (.inr k)).1 _ _).symm.trans ?_
    rw [degreeCast, dif_pos hd]
    refine (castForm_apply hd _ _ _).trans ?_
    have h0 := congrFun (hF.chi_opposite k) y
    exact (Manifold.pullback_apply _ _ _ _).symm.trans
      (congrArg (fun a => a (v ∘ finCongr hd)) h0)
  · exact wedgeValue_singleton_of_ne hd _ _

end QuantisationTheory.BVBFV

end
