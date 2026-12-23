/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.QuantumRep.AnalyticSections.Ampleness

/-!
# Ampleness from two powers

Two ample line bundles on the moduli variety, whose analytic line bundles are the powers of
exponents `a` and `ka + 1` of the line bundle of the moduli space, have enough products of sections:
the holomorphic sections of all large powers of this line bundle have no common zero and separate
points.

## Main results

* `QuantumRep.SUn.QuantumModuli.eventuallyEmbeds_of_isAmple`
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Filter StatementNotions FlatConnection
open FurtherTheory.Faithful (mul_mem_verlindeFibre)
open scoped Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X : Over (Spec (CommRingCat.of ℂ))} {N M : X.left.Modules}

/-- The product of two sections over the whole moduli space. -/
theorem mul_mem_globalSections {k l : ℕ+} {F G : Q.Total → ℂ} (hF : F ∈ Q.globalSections k h hh)
    (hG : G ∈ Q.globalSections l h hh) : F * G ∈ Q.globalSections (k + l) h hh :=
  ⟨hF.1.mul hG.1, mul_mem_verlindeFibre hF.2 hG.2⟩

variable [IsProper X.hom] (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
  (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
    (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))

include hΦ

/-- The sections of the large powers of an ample line bundle have no common zero and separate
points. -/
theorem IsAnalyticLine.eventually_embeds {l : ℕ+} {v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N l v) (hN : N.IsInvertible)
    (hNa : StatementNotions.IsAmple N) : ∀ᶠ x : ℕ+ in atTop,
      NoCommonZero (Q.globalSections (l * x) h hh) ∧
        SeparatesFibres Q.proj (Q.globalSections (l * x) h hh) := by
  have hx : Continuous fun p : Q.Total => Φ.symm (Q.proj p) :=
    Φ.symm.continuous.comp Q.isQuotientMap_proj.continuous
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((Checks.AmpleSections.isAmple_iff_analyticPoints X hN).1 hNa)
  filter_upwards [eventually_ge_atTop K.succPNat] with x hxK
  obtain ⟨w, hw⟩ := hv.exists_tensorPower_mul hN Φ hΦ x
  have hNx : (tensorPower N x).IsInvertible := isInvertible_tensorPower hN x
  obtain ⟨h1, h2⟩ := hK x ((Nat.le_succ K).trans (PNat.coe_le_coe _ _ |>.2 hxK))
  have hmem (s : Γ(tensorPower N x, ⊤)) : w s ∈ Q.globalSections (l * x) h hh :=
    ⟨hw.continuous_apply hNx hx s, hw.mem_verlindeFibre hNx Φ hΦ s⟩
  refine ⟨fun p => ?_, fun p q hpq => ?_⟩
  · obtain ⟨s, hs⟩ := h1 (Φ.symm (Q.proj p))
    exact ⟨w s, hmem s, fun h0 => hs ((hw.apply_eq_zero_iff hNx s p).1 h0)⟩
  · obtain ⟨s, hs, hs'⟩ := h2 _ _ fun h0 => hpq (Φ.symm.injective h0)
    exact ⟨w s, hmem s, (hw.apply_eq_zero_iff hNx s p).2 hs,
      fun h0 => hs' ((hw.apply_eq_zero_iff hNx s q).1 h0)⟩

omit hΦ Φ [IsProper X.hom] in
/-- Every large number is `ax + (ka + 1)y` for large `x` and `y`. -/
theorem eventually_eq_mul_add_mul {a b : ℕ+} {k : ℕ} (hb : (b : ℕ) = k * a + 1) (K : ℕ+) :
    ∀ᶠ j : ℕ+ in atTop, ∃ x y : ℕ+, K ≤ x ∧ K ≤ y ∧ j = a * x + b * y := by
  filter_upwards [eventually_ge_atTop (K + a * (k.succPNat * (K + a) + K))] with j hj
  have h0 : (K + a * ((k + 1) * (K + a) + K) : ℕ) ≤ j := PNat.coe_le_coe _ _ |>.2 hj
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans h0)
  have h1 := Nat.div_add_mod t a
  have h2 := Nat.mod_lt t a.pos
  have h3 : k * (K + t % a) + K ≤ t / a := by
    refine (Nat.le_div_iff_mul_le a.pos).2 ?_
    have h4 : k * (K + t % a) ≤ (k + 1) * (K + a) :=
      Nat.mul_le_mul (Nat.le_succ k) (Nat.add_le_add_left h2.le _)
    nlinarith
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans h3)
  have hKx : (K : ℕ) ≤ x := by omega
  lift x to ℕ+ using K.pos.trans_le hKx
  obtain ⟨y, hy⟩ : ∃ y : ℕ+, (y : ℕ) = K + t % a := ⟨⟨_, Nat.add_pos_left K.pos _⟩, rfl⟩
  refine ⟨x, y, hKx, PNat.coe_le_coe _ _ |>.1 (by omega), PNat.eq ?_⟩
  rw [hx] at h1
  rw [PNat.add_coe, PNat.mul_coe, PNat.mul_coe, hb, hy, ht]
  linear_combination -h1

/-- **Ampleness from two powers** whose exponents are `a` and `ka + 1`. -/
theorem eventuallyEmbeds_of_isAmple {a b : ℕ+} {k : ℕ} (hb : (b : ℕ) = k * a + 1)
    {u : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}
    (hu : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N a u) (hN : N.IsInvertible)
    (hNa : StatementNotions.IsAmple N) {v : ∀ {W : X.left.Opens}, Γ(M, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) M b v) (hM : M.IsInvertible)
    (hMa : StatementNotions.IsAmple M) :
    EventuallyEmbeds Q.proj fun k => Q.globalSections k h hh := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((hu.eventually_embeds Φ hΦ hN hNa).and
    (hv.eventually_embeds Φ hΦ hM hMa))
  filter_upwards [eventually_eq_mul_add_mul hb K] with j hj
  obtain ⟨x, y, hx, hy, rfl⟩ := hj
  obtain ⟨h1, h2⟩ := (hK x hx).1
  obtain ⟨h3, -⟩ := (hK y hy).2
  refine ⟨fun p => ?_, fun p q hpq => ?_⟩
  · obtain ⟨F, hF, hFp⟩ := h1 p
    obtain ⟨G, hG, hGp⟩ := h3 p
    exact ⟨F * G, mul_mem_globalSections hF hG, mul_ne_zero hFp hGp⟩
  · obtain ⟨F, hF, hFp, hFq⟩ := h2 p q hpq
    obtain ⟨G, hG, hGq⟩ := h3 q
    exact ⟨F * G, mul_mem_globalSections hF hG, by rw [Pi.mul_apply, hFp, zero_mul],
      mul_ne_zero hFq hGq⟩

end QuantumRep.SUn.QuantumModuli
