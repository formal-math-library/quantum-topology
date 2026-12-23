/-
Trajectories for the opposite orientation of a slice have the same signs, up to those of classes.
-/
import Canon.Lemmas.AdditionalLemmas.MonopoleSigns.TrajectoryBorders
import Canon.Lemmas.Supplements.Monopole.OrientedTrajectories
import Canon.Lemmas.MonopoleFloer.Opposite.ReversedBorders
import Canon.Lemmas.MonopoleFloer.Opposite.ReversedLines
import Canon.Lemmas.MonopoleFloer.Opposite.ReversedSigns
import Canon.Lemmas.MonopoleFloer.Push.UniqueLimits
import Canon.Lemmas.MonopoleFloer.Signs.NormalPoints
import Canon.Lemmas.MonopoleFloer.Signs.OrientedPaths
import Canon.Lemmas.MonopoleFloer.Signs.TurnedSigns

/-!
# Signs of trajectories for the opposite orientation

Trajectories of a slice run backwards for the opposite orientation.  If both slices have data that
orient the classes, then the sign of the reversed orbit is the sign of the orbit, up to one sign for
each class and a sign which depends on the degrees of the two ends.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isSignOf_opposite`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory MonopoleFloer
open AdditionalLemmas (isLeastBorder_of_isRigidBorder)
open Supplements (orientsTrajectory)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

private theorem exists_turn {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    ∃ k : D.turns, (fun y => (k.1 y : ℂ)) = g :=
  ⟨⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩, rfl⟩

/-- The gauge transform of a critical point. -/
private abbrev turned (g : D.turns) (c : D.Point) : D.Point := g • c

/-- The parity of a border. -/
private theorem borderParity_eq {U T : Type*} {b : Border U T} {z : ZMod 2}
    (h : ((b.m + b.n : ℕ) : ZMod 2) = z) : borderParity b = (-1) ^ z.val := by
  rw [← h, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two, borderParity, add_comm]

private theorem parity_eq {x y : ZMod 2} {k : ℕ} (h : ((k + 1 : ℕ) : ZMod 2) = x + y) :
    (-1 : ℤ) ^ x.val * (-1) ^ y.val = (-1) ^ (k + 1) ∧
      ((-1 : ℤ) ^ y.val) ^ k * (-1) ^ (y * (x + y)).val = (-1) ^ y.val := by
  have h1 (n : ℕ) : (-1 : ℤ) ^ n = (-1) ^ (n : ZMod 2).val := by
    rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
  have h2 (x y : ZMod 2) : (-1 : ℤ) ^ x.val * (-1) ^ y.val = (-1) ^ (x + y).val := by
    revert x y
    decide
  refine ⟨by rw [h2, ← h, ← h1], ?_⟩
  rw [← pow_mul, h1, h2, ← h, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id, Nat.cast_succ, mul_add,
    mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (d : MonopoleFloer.OrientationData D.isLocalFrameOn D.field D.perturbation)
  (d' : MonopoleFloer.OrientationData D.opposite.isLocalFrameOn D.opposite.field
    D.opposite.perturbation)

include hD in
/-- **Signs for the opposite orientation.** There are signs `ε a` of the classes as follows.  Let an
orbit from `a` to `b` have the sign `s` for borders `B` with `k` paths, and let the reversed borders
be in `B'`.  Then the reversed orbit has for `B'` the sign `s`, up to `ε a * ε b` and a sign that
depends on `k` and on the parities of `a` and `b`. -/
theorem exists_isSignOf_opposite :
    ∃ ε : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → ℤ,
      (∀ a, ε a * ε a = 1) ∧
      (∀ a, borderParity (d'.framing (D.oppositeClass a)) = borderParity (d.framing a)) ∧
      ∀ {B : (ℝ → BlownUp D.Slice) → Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) → Prop}
        {B' : (ℝ → BlownUp D.opposite.Slice) →
          Border (ExtendedPath D.opposite.Slice) (ExtendedPath D.opposite.Slice) → Prop} {k : ℕ},
        (∀ γ β, B γ β → IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧ β.m = k ∧
          ∀ j, β.ψ j ∈ decayingPaths D.Slice) →
        (∀ {a b γ β} (g : D.opposite.turns), IsTrajectory D.isLocalFrameOn D.field D.perturbation
          a b γ → B γ β → B'
            (fun t => (reversePath γ t).gauge (e := D.opposite.frame) D.opposite.isLocalFrameOn
              D.opposite.field fun y => (g.1 y : ℂ))
            ((reverseBorder β).transport
              (gaugePath (e := D.opposite.frame) D.opposite.isLocalFrameOn D.opposite.field
                fun y => (g.1 y : ℂ))
              (gaugePath (e := D.opposite.frame) D.opposite.isLocalFrameOn D.opposite.field
                fun y => (g.1 y : ℂ)⁻¹))) →
        ∀ {a b γ s}, IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ →
          d.IsSignOf B a b (unparametrisedOrbit D.isLocalFrameOn D.field γ) s →
          borderParity (d.framing a) * borderParity (d.framing b) = (-1) ^ (k + 1) ∧
          d'.IsSignOf B' (D.oppositeClass b) (D.oppositeClass a)
            (reversePath '' unparametrisedOrbit D.isLocalFrameOn D.field γ)
            ((-1) ^ (k + 1) * borderParity (d.framing a) ^ k * borderParity (d.framing b) *
              (ε a * ε b) * s) := by
  have hD' : IsAdmissiblePerturbation D.opposite.isLocalFrameOn D.opposite.field
      D.opposite.perturbation :=
    D.areOpposite.isAdmissiblePerturbation D.isLocalFrameOn D.opposite.isLocalFrameOn hD
  obtain ⟨ρ, hρ⟩ := exists_isPointLine hD
  obtain ⟨U, A, A', hr⟩ := exists_isReversal D
  obtain ⟨δ, hδ⟩ := D.exists_isDegree
  obtain ⟨δ', hδ'⟩ := D.opposite.exists_isDegree
  obtain ⟨ρ', hρ', hρρ'⟩ := hr.exists_isPointLine hD hδ hρ
  obtain ⟨μ, hμ, hμs⟩ := exists_isGluingSign_point hD d hρ
  obtain ⟨μ', hμ', hμs'⟩ := exists_isGluingSign_point hD' d' hρ'
  let pt (a : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation) : D.Point :=
    ⟨d.representative a, (d.isOrientation a).1.choose⟩
  have hp (a) : borderParity (d.framing a) =
      (-1) ^ (δ ⟨PointLabel.term (.inl (pt a)), isInvertible_line_point hD _⟩).val :=
    borderParity_eq (hδ.eq_framing_point hD (pt a) (d.isOrientation a).2)
  have hk {a : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation} {c : D.Point}
      (hc : a.IsRepresentedBy _ _ _ c.1) : ∃ k : D.opposite.turns, (turned k c.opposite).1 =
        d'.representative (D.oppositeClass a) := by
    obtain ⟨g, hg, h⟩ := (D.areOpposite.isRepresentedBy D.isLocalFrameOn D.opposite.isLocalFrameOn
      hc).exists_gauge D.opposite.field_ne_zero (d'.isOrientation (D.oppositeClass a)).1
    obtain ⟨k, rfl⟩ := exists_turn hg
    exact ⟨k, h.symm⟩
  have hp' (a) : borderParity (d'.framing (D.oppositeClass a)) = borderParity (d.framing a) := by
    obtain ⟨k, hk⟩ := hk (d.isOrientation a).1 (c := pt a)
    have h1 := hδ'.eq_framing_point hD' (turned k (pt a).opposite)
      (hk ▸ (d'.isOrientation (D.oppositeClass a)).2)
    rw [borderParity_eq h1, hp, hδ'.apply_smul_point hD', hr.degree_eq hD hδ hδ']
  refine ⟨fun a => μ a * μ' (D.oppositeClass a), fun a => ?_, hp', ?_⟩
  · rw [mul_mul_mul_comm, hμ, hμ', one_mul]
  intro B B' k hB hB' a b γ s hγ ⟨γ₁, hγ₁, g, hg, h₀, h₁, β, hβ, hs⟩
  obtain ⟨g, rfl⟩ := exists_turn hg
  obtain ⟨hf, hm, hψ⟩ := hB γ₁ β hβ
  have ht : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ₁ := by
    obtain ⟨r, l, hl, rfl⟩ := hγ₁
    exact (hγ.comp_add_const r).gauge D.contMDiff_field D.field_ne_zero D.isTame hl
  replace hs := (hs.1.isTrajectorySign_iff (isLeastBorder_of_isRigidBorder D.contMDiff_field
    D.field_ne_zero D.isTame hD.1 ht hf)).1 hs
  have h₁ : TendsToPoint D.frame atTop γ₁ (g • pt b).1 := h₁
  obtain ⟨s₀, hs₀⟩ := exists_hasLineSign hD ht (x := pt a) (y := g • pt b) h₀ h₁ hψ hf.1
    (ρ (.inl (g • pt b)) (.inl (pt a)))
  have e1 := (hμs ht (x := pt a) (y := g • pt b) h₀ h₁ rfl rfl hf.1 hs₀ s).1 hs
  have hdb := hδ.apply_smul_point hD g (pt b)
  have e2 := hδ.eq_border hD ht (x := pt a) (y := g • pt b) h₀ h₁ hf.1
  have r1 := hr.hasLineSign ht (x := pt a) (y := g • pt b) h₀ h₁
    (hρ.orients (.inl (g • pt b)) (.inl (pt a))) (hρρ' _ _) hs₀
  rw [hdb] at e2 r1
  have hb : b.IsRepresentedBy _ _ _ (g • pt b).1 := (d.isOrientation b).1.gauge D.contMDiff_field
    D.field_ne_zero D.isTame (coe_mem_gaugeGroup g)
  obtain ⟨l, hl⟩ := hk hb
  obtain ⟨m, hgm, hlm⟩ := (d'.isOrientation (D.oppositeClass a)).1.exists_gauge
    D.opposite.field_ne_zero ((D.areOpposite.isRepresentedBy D.isLocalFrameOn
      D.opposite.isLocalFrameOn (d.isOrientation a).1).gauge D.opposite.contMDiff_field
        D.opposite.field_ne_zero D.opposite.isTame (coe_mem_gaugeGroup l))
  obtain ⟨m, rfl⟩ := exists_turn hgm
  have ht' := D.areOpposite.isTrajectory D.isLocalFrameOn D.opposite.isLocalFrameOn ht
  have k₀ := D.areOpposite.tendsToPoint tendsto_neg_atBot_atTop h₁
  have k₁ := D.areOpposite.tendsToPoint tendsto_neg_atTop_atBot h₀
  have r2 := HasLineSign.gauge ht' (x := (g • pt b).opposite) (y := (pt a).opposite) k₀ k₁ hρ' l
    r1
  have ht₂ := ht'.gauge D.opposite.contMDiff_field D.opposite.field_ne_zero D.opposite.isTame
    (coe_mem_gaugeGroup l)
  have hn := SeibergWitten.contMDiff_direction D.opposite.isLocalFrameOn D.opposite.field
    D.opposite.contMDiff_field D.opposite.field_ne_zero
  have k₀ := k₀.gauge hn (coe_mem_gaugeGroup l) (fun t => (ht'.2.1 t).1) (g • pt b).opposite.2.1.1
  have k₁ := k₁.gauge hn (coe_mem_gaugeGroup l) (fun t => (ht'.2.1 t).1) (pt a).opposite.2.1.1
  have hf₂ := isRigidBorder_gauge ht' l (isRigidBorder_reverse hD ht (x := pt a) (y := g • pt b)
    h₀ h₁ hf hψ)
  have hψ₂ (j) : gaugePath (e := D.opposite.frame) D.opposite.isLocalFrameOn D.opposite.field
      (fun y => (l.1 y : ℂ)) (reverseExtended (β.ψ j)) ∈ decayingPaths D.opposite.Slice := by
    have h := reverseExtended_mem_decayingPaths (hψ j)
    exact ⟨gaugePath_mem_slowPaths hn D.opposite.field_ne_zero (coe_mem_gaugeGroup l) h.1,
      gaugePath_mem_slowPaths hn D.opposite.field_ne_zero (coe_mem_gaugeGroup l) h.2⟩
  have e3 := hμs' ht₂ (x := turned l (g • pt b).opposite) (y := turned l (pt a).opposite) (g := m)
    k₀ k₁ hl hlm hf₂.1 r2
  have hn1 : β.n = 1 := hf.2.1
  rw [hm, hn1] at e2
  obtain ⟨h1, h2⟩ := parity_eq e2
  rw [← hp a, ← hp b] at h1
  refine ⟨h1, _, ?_, _, hgm, hl ▸ k₀, hlm ▸ k₁, _, hB' l ht hβ, ((orientsTrajectory
    D.opposite.isTame d' ht₂ (hl ▸ k₀) hgm (hlm ▸ k₁) hf₂.1).isTrajectorySign_iff
      (isLeastBorder_of_isRigidBorder D.opposite.contMDiff_field D.opposite.field_ne_zero
        D.opposite.isTame hD'.1 ht₂ hf₂)).2 ((e3 _).2 ?_)⟩
  · rw [← D.areOpposite.unparametrisedOrbit D.isLocalFrameOn D.opposite.isLocalFrameOn]
    obtain ⟨r, g₀, hg₀, h⟩ := D.areOpposite.reversePath_mem_unparametrisedOrbit D.isLocalFrameOn
      D.opposite.isLocalFrameOn hγ₁
    refine ⟨r, _, mul_mem_gaugeGroup hg₀ (coe_mem_gaugeGroup l), funext fun t => ?_⟩
    rw [h, gauge_gauge_point D.opposite.field_ne_zero (coe_mem_gaugeGroup l) hg₀]
  · have h3 : borderParity (d.framing a) ^ k * borderParity (d.framing a) ^ k = 1 := by
      rw [← mul_pow, hp, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_pow]
    show _ = borderParity (d'.framing (D.oppositeClass b)) ^ β.m * (μ' (D.oppositeClass b) *
      μ' (D.oppositeClass a) * ((-1) ^ (β.m + β.n) * _))
    rw [← hp b] at h2
    rw [hp', hm, hn1, e1, hm]
    linear_combination (-1) ^ (k + 1) * μ' (D.oppositeClass a) * μ' (D.oppositeClass b) * s₀ *
      (borderParity (d.framing b) * (μ a * μ a * μ b * μ b * h3 + μ b * μ b * hμ a + hμ b) - h2)

end FurtherProofs.MonopoleKnot.SliceDatum
