/-
The knot of a one bridge braid is the closure of the braid with its bridge and its twists.
-/
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Links5.Proofs.OneBridge.Closure
import Canon.Lemmas.Links5.Proofs.OneBridge.Strands

/-!
# The knot of a one bridge braid as the closure of a braid

The knot that follows a segment on the torus and returns over the tunnel is the closure of a braid
`(σ_b ⋯ σ_1) (σ_(w-1) ⋯ σ_1) ^ t` around a great circle.

## Main results

* `Links5.isBraidClosureThrough_braidKnot`: this statement, with `b` and `t`.
-/

open Braid Braid.ClosedBraid FloerLinks.Greene.SolidTorusBraid
open scoped Manifold

namespace Links5

variable {m w : ℕ} {a : ℤ} {n : ℕ}

/-- The twists of the braid. -/
theorem floor_neg_braidSlope (hw : 0 < w) (hn : 0 < n) :
    ⌊w * -braidSlope w a n⌋ = -longitudeTurns w a n - 1 := by
  have h0 := (endPlace_mem (a := a) hw hn).1
  have h1 := (endPlace_mem (a := a) hw hn).2
  have h2 := Int.fract_add_floor (w * braidSlope w a n)
  rw [floor_mul_braidSlope hw hn] at h2
  rw [endPlace] at h0 h1
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- The width of the bridge. -/
theorem bridgeWidth_eq (hn : 0 < n) :
    bridgeWidth m (-braidSlope (m + 1) a n) = m - outerCrossings (m + 1) a n := by
  have hneg : ∀ d : ℕ, 0 < d → d ≤ m + 1 → Int.fract (d * -braidSlope (m + 1) a n) =
      1 - Int.fract (d * braidSlope (m + 1) a n) := fun d h0 hd => by
    rw [mul_neg, Int.fract_neg (fract_mul_braidSlope hn h0 hd).2.ne']
  have hlt : ∀ j ∈ Finset.Ico 1 (m + 1), (Int.fract (j * -braidSlope (m + 1) a n) <
      Int.fract ((m + 1 : ℕ) * -braidSlope (m + 1) a n) ↔
        ¬ residue a n j < residue a n (m + 1)) := fun j hj => by
    obtain ⟨hj0, hj1⟩ := Finset.mem_Ico.1 hj
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hj' : (j : ℝ) + 1 ≤ (m + 1 : ℕ) := by exact_mod_cast hj1
    have hD : (0 : ℝ) < 2 * n * ((m + 1 : ℕ) + 1) := by positivity
    rw [hneg j hj0 hj1.le, hneg (m + 1) m.succ_pos le_rfl, (fract_mul_braidSlope hn hj0 hj1.le).1,
      (fract_mul_braidSlope hn m.succ_pos le_rfl).1, sub_lt_sub_iff_left, not_lt]
    have e : ∀ r d : ℝ, r / n - d / (2 * n * ((m + 1 : ℕ) + 1)) =
        (2 * ((m + 1 : ℕ) + 1) * r - d) / (2 * n * ((m + 1 : ℕ) + 1)) := fun r d => by
      field_simp
    rw [e, e, div_lt_div_iff_of_pos_right hD]
    constructor
    · intro h
      by_contra hlt
      have : (residue a n j : ℝ) + 1 ≤ residue a n (m + 1) := by exact_mod_cast not_le.1 hlt
      nlinarith
    · intro h
      have : (residue a n (m + 1) : ℝ) ≤ residue a n j := by exact_mod_cast h
      nlinarith
  rw [bridgeWidth, outerCrossings, Finset.filter_congr hlt, Finset.filter_not,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Nat.card_Ico, Nat.add_sub_cancel]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- **The knot of a one bridge braid is the closure of a braid around a great circle.** -/
theorem isBraidClosureThrough_braidKnot (hw : 0 < w) (hn : 0 < n) (a : ℤ) :
    Export.IsBraidClosureThrough (descendingSegment w 0 (w - 1 - outerCrossings w a n) *
      dualGarside w ^ (-longitudeTurns w a n - 1)) (fun _ => 0) (braidKnot hw hn a) := by
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  have hc := isConfLoop_strand (m := m) (a := a) hn
  have hf : ∀ k : Fin (m + 1), ∃! c : Fin 1,
      (finRotate (m + 1)).SameCycle ((fun _ => 0 : Fin 1 → Fin (m + 1)) c) k := fun k =>
    ⟨0, by simpa using sameCycle_finRotate_pow m.succ_pos (Nat.coprime_one_left _) 0 k,
      fun c _ => Subsingleton.elim _ _⟩
  let K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := strandLink (finRotate (m + 1))
    (fun i θ => (pageRadius (strandVector m a n i θ), pageHeight (strandVector m a n i θ)))
    (fun _ => 0) hf (fun i => (hc.contDiff_r i).prodMk (hc.contDiff_z i))
    (fun i θ => Prod.ext (hc.shift_r i θ) (hc.shift_z i θ))
    (fun θ i j h => hc.inj θ i j (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun i θ => hc.pos i θ)
  obtain ⟨g, hg⟩ := exists_holonomy hc.continuous_r hc.continuous_z
    fun θ _ i j hij => hc.ne_or_ne θ hij
  have hconj := isConj_strand hn hg
  rw [floor_neg_braidSlope m.succ_pos hn, bridgeWidth_eq hn] at hconj
  have hcl := isClosure_of_holonomy hc hg
    (hconj.trans (isConj_iff.2 ⟨descendingSegment (m + 1) 0 (m - outerCrossings (m + 1) a n),
      mul_inv_eq_iff_eq_mul.2 (mul_assoc _ _ _).symm⟩)) hf (L := K₀) fun _ _ => rfl
  have e : K₀.toSphere = (braidKnot m.succ_pos hn a).rotate Manifold.swapPairs := by
    refine Knot.Link.ext fun i t => Subtype.ext ?_
    have hp : Function.minimalPeriod (finRotate (m + 1)) 0 = m + 1 := by
      simpa using minimalPeriod_finRotate_pow (p := m + 1) (Nat.coprime_one_left _) 0
    have e₀ : K₀ i t = cyl
        (pageRadius (strandVector m a n 0 (Function.minimalPeriod (finRotate (m + 1)) 0 * t)),
          pageHeight (strandVector m a n 0 (Function.minimalPeriod (finRotate (m + 1)) 0 * t)))
        (Function.minimalPeriod (finRotate (m + 1)) 0 * t) := rfl
    rw [hp] at e₀
    have e₁ : (braidKnot m.succ_pos hn a i t : EuclideanSpace ℝ (Fin 4)) =
        FloerLinks.Greene.windingPoint (m + 1)
          (braidVector (m + 1) a n ((m + 1 : ℕ) * t / (2 * Real.pi))) t := rfl
    have e₂ : strandVector m a n 0 ((m + 1 : ℕ) * t) =
        braidVector (m + 1) a n ((m + 1 : ℕ) * t / (2 * Real.pi)) := by simp [strandVector]
    rw [Knot.Link.toSphere_apply, Knot.Link.coe_rotate_apply, e₀, stereoInv_page, e₁, e₂,
      Manifold.swapPairs_apply]
    ext k
    fin_cases k <;> simp [FloerLinks.Greene.windingPoint, Manifold3.TunnelOne.doubledPoint,
      Manifold3.TunnelOne.doubledVec, pageNorm, mul_div_cancel₀]
  obtain ⟨W, L₀, hW, ⟨f, hL₀⟩, hiso⟩ := hcl
  refine ⟨W, f, L₀, hW, hL₀, (Kirby.isotopic_rotate_swapPairs _).trans
    (e ▸ Knot.Link.IsotopicB.toSphere (Knot.Link.IsotopicB.symm hiso)), fun p => ?_⟩
  obtain ⟨c, hcp, -⟩ := hL₀.1 p
  rwa [Subsingleton.elim c 0, strandPerm_eq_toPerm_inv, hW, Equiv.Perm.sameCycle_inv] at hcp

end Links5
