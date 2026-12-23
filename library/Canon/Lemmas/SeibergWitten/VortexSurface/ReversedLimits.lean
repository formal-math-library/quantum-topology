/-
The limits of operators at the ends of a line which is read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PairTerms
import Canon.Lemmas.MonopoleFloer.Signs.TurnedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# The limits of lines read backwards

A solution of the monopole equations over the line tends to a given monopole, up to gauge. If it is
read backwards, then the operator at its limit is that of the opposite monopole, up to gauge.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.eq_of_forms`: the operator at a pair does not
  see the perturbing one-form.
* `SeibergWitten.VortexSurface.exists_eq_smul_of_tendsToField`: **the limit of a path read
  backwards.**
-/

open Filter Manifold MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open Topology
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

/-- The limit of a monopole is the part of order zero of its extended Hessian. -/
private theorem IsLimitAt.isPairTerm {v : D.Slice → Fin 3 → ℝ} {s : D.Limit}
    (h : D.IsLimitAt v x s) : D.IsPairTerm (fun _ => (v, 0)) x s.term := by
  obtain ⟨h, hx, t, ht, rfl⟩ := h
  have h1 : Limit.term (.inl t) = (D.perturb h).limitTerm hx := congrArg Prod.snd ht
  rw [h1]
  exact isPairTerm_limitTerm (D := D.perturb h) hx

/-- The operator at a pair does not depend on the one-form. -/
theorem IsLimitAt.eq_of_forms {v w : D.Slice → Fin 3 → ℝ} {s t : D.Limit} (h : D.IsLimitAt v x s)
    (h' : D.IsLimitAt w x t) : s = t := by
  have h1 : s.term = t.term := h.isPairTerm.eq h'.isPairTerm fun _ _ =>
    (fieldDerivative_const_succ _ _ _).trans (fieldDerivative_const_succ _ _ _).symm
  obtain ⟨_, _, T, hT, rfl⟩ := h
  obtain ⟨_, _, T', hT', rfl⟩ := h'
  exact congrArg Sum.inl (Subtype.ext (Prod.ext
    ((congrArg Prod.fst hT).trans (congrArg Prod.fst hT').symm) h1))

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.VortexSurface

open SliceDatum

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y}

/-- **The limit of a path read backwards.** The path `z` tends to the pair `x`, up to gauge. -/
theorem exists_eq_smul_of_tendsToField (h : AreOpposite e D.frame u D.field 0 0)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℝ → MonopoleFloer.Field D.Slice} {x y : MonopoleFloer.Field D.Slice} {γ γ₀ : D.Slice → ℂ}
    (hγ : γ ∈ gaugeGroup D.Slice) (hγ₀ : γ₀ ∈ gaugeGroup D.Slice) {l l' : Filter ℝ} [l'.NeBot]
    (hl : Tendsto Neg.neg l' l) (hz : TendsToField e l z (gaugeField he u γ₀ x))
    (hz' : ∀ t, IsSmoothField (gaugeField D.isLocalFrameOn D.field γ (reverseField z t)))
    (hy : TendsToField D.frame l'
      (fun t => gaugeField D.isLocalFrameOn D.field γ (reverseField z t)) y)
    {v w : D.Slice → Fin 3 → ℝ} {s t : D.Limit} (hs : D.IsLimitAt v y s)
    (ht : D.IsLimitAt w (oppositeField x) t) : ∃ k : D.turns, s = k • t := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have h1 : TendsToField D.frame l' (reverseField z)
      (gaugeField D.isLocalFrameOn D.field γ₀ (oppositeField x)) :=
    h.gaugeField he D.isLocalFrameOn γ₀ x ▸ tendsToField_reverseField h hl hz
  have h2 : TendsToField D.frame l' (reverseField z)
      (gaugeField D.isLocalFrameOn D.field (fun y => (γ y)⁻¹) y) := by
    have h3 := hy.gaugeField (he := D.isLocalFrameOn) hn (inv_mem_gaugeGroup hγ) hz' hs.2.1
    simpa only [gaugeField_inv_gaugeField D.field_ne_zero hγ] using h3
  have h3 : gaugeField D.isLocalFrameOn D.field (fun p => γ₀ p * γ p) (oppositeField x) = y := by
    have h4 (p : D.Slice) : (γ p)⁻¹ * γ p = 1 :=
      inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hγ.2 p]))
    rw [← gaugeField_gaugeField D.field_ne_zero hγ hγ₀, h1.eq h2,
      gaugeField_gaugeField D.field_ne_zero hγ (inv_mem_gaugeGroup hγ)]
    simp only [h4, gaugeField_one]
  have h4 := mul_mem_gaugeGroup hγ₀ hγ
  let k : D.turns := ⟨fun y => ⟨γ₀ y * γ y, mem_sphere_zero_iff_norm.2 (h4.2 y)⟩, h4.1⟩
  exact ⟨k, hs.eq_of_forms (h3 ▸ ht.smul k)⟩

end SeibergWitten.VortexSurface
