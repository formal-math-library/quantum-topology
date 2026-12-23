/-
The value of a star at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.VertexValue

/-!
# The value of a positively ordered star at a wall

A star whose edges end on a wall in positive order is a multiple of the web without it, by the
coefficient of the relation at a vertex in front of the wall.

## Main definitions

* `Skein.WallTangle.starTangle`: the positively ordered star.

## Main results

* `Skein.WallTangle.isTangle_starTangle`: it is a tangle.
* `Skein.WallTangle.IsBase.mk_plug_star`: its value.
-/

open scoped Manifold ContDiff Topology
open Set Real

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n : ℕ}

/-- Edges from the vertex `(1, 0)` that end on the wall at the lines in decreasing and the heights
in increasing order, with the states `st`, the end `b` of each being at the vertex. -/
def starTangle (n : ℕ) (b : Bool) (st : Fin n → Fin n) : Data n 0 n :=
  bandTangle b
    (fun a u => (!₂[1 - u, -strandPos n a * fan u], strandPos n a * fan u)) st st

/-- The family from a star to a spread star. -/
def starFamily (n : ℕ) (r : ℝ) (a : Fin n) : ℝ → ModelVec :=
  rayCurve 1 0 (-strandPos n a) (fun u => (1 - r) * fan u + r * fan (2 * u))
    fun u => strandPos n a * ((1 - r) * fan u + r * spreadProfile u)

/-- The family starts at the star. -/
theorem starFamily_zero : starFamily n 0 =
    fun a u => (!₂[1 - u, -strandPos n a * fan u], strandPos n a * fan u) := by
  funext a u
  simp [starFamily, rayCurve]

/-- The family ends at the spread star. -/
theorem starFamily_one : starFamily n 1 = spreadCurve n (strandPos n) := by
  funext a u
  simp [starFamily, spreadCurve, rayCurve]

/-- Every stage from the star to the spread star is a tangle. -/
theorem isTangle_starFamily {side : Fin 0 → Bool} {line : Fin 0 → ℝ} {b : Bool} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (st : Fin n → Fin n) :
    IsTangle side line (bandTangle b (starFamily n r) st st) := by
  have hmem : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (1 - r) * x + r * y ∈ Icc (0 : ℝ) 1 := fun x y hx hy =>
    (convex_Icc (0 : ℝ) 1) hx hy (sub_nonneg.2 hr.2) hr.1 (by ring)
  refine (isFan_ray ⟨one_pos, by norm_num⟩ (neg_injective.comp (strandPos_injective n))
    ((contDiff_const.mul contDiff_fan).add (contDiff_const.mul (contDiff_fan_mul 2)))
    (by simp [fan_zero]) (fun u hu => ?_) ?_
    (fun a => contDiff_const.mul
      ((contDiff_const.mul contDiff_fan).add (contDiff_const.mul contDiff_spreadProfile)))
    (fun a a' => by simp [fan_zero, spreadProfile_zero]) ?_ (fun a u hu => ?_)
    (fun a u hu => ?_)).isTangle
  · have h1 := fan_pos hu.1
    have h2 := fan_pos (show 0 < 2 * u by linarith [hu.1])
    rcases hr.2.lt_or_eq with h | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h1) (mul_nonneg hr.1 h2.le)
    · simpa using h2
  · have hd : HasDerivAt (fun u => fan (2 * u)) 2 0 :=
      ((contDiff_fan_mul 2).differentiable (by simp) 0).hasDerivAt.congr_deriv (deriv_fan_mul 2)
    have h : HasDerivAt (fun u => (1 - r) * fan u + r * fan (2 * u))
        ((1 - r) * 1 + r * 2) 0 :=
      (hasDerivAt_fan_zero.const_mul (1 - r)).add (hd.const_mul r)
    rw [h.deriv]
    linarith [hr.1]
  · intro a a' h
    simpa [fan_of_one_le le_rfl, spreadProfile_one, strandPos_injective n |>.eq_iff] using h
  · rw [zero_add]
    exact (abs_neg_strandPos_mul_le a (hmem _ _ (fan_mem hu.1)
      (fan_mem (show 0 ≤ 2 * u by linarith [hu.1])))).trans (by norm_num)
  · have := abs_neg_strandPos_mul_le a (hmem _ _ (fan_mem hu.1) (spreadProfile_mem u))
    rw [neg_mul, abs_neg] at this
    linarith

/-- The star is a tangle. -/
theorem isTangle_starTangle {side : Fin 0 → Bool} {line : Fin 0 → ℝ} {b : Bool}
    (st : Fin n → Fin n) : IsTangle side line (starTangle n b st) := by
  unfold starTangle
  rw [← starFamily_zero]
  exact isTangle_starFamily (left_mem_Icc.2 zero_le_one) st

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {k k' nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ ψ' : EuclideanHalfSpace 2 → S} {f f' : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- A star is the coefficient of the vertex relation. -/
theorem IsBase.mk_plug_star {loc : Fin 0 → Fin nE × Bool} {δ line : Fin 0 → ℝ}
    (hB : IsBase o ψ f n c e loc δ line) (hn : 0 < n) (s : Fin nE → Bool → Fin n) {b : Bool}
    {st : Fin n → Fin n} {T₀ : Data n 0 0}
    (hT : IsTangle (fun i => (loc i).2) line (starTangle n b st))
    (h₀ : IsTangle (fun i => (loc i).2) line T₀) :
    StatedSLnSkein.mk o R v (hB.plug s hT) =
      (∑ σ : Equiv.Perm (Fin n), if st = (fun a => σ (Fin.rev a)) then vertexWeight v σ else 0) •
        StatedSLnSkein.mk o R v (hB.plug s h₀) := by
  have hs : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => starFamily n p.1 a p.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    intro a
    have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => fan p.2 := contDiff_fan.comp contDiff_snd
    exact (contDiff_ray contDiff_const contDiff_const contDiff_const
      (((contDiff_const.sub contDiff_fst).mul hf).add
        (contDiff_fst.mul ((contDiff_fan_mul 2).comp contDiff_snd)))
      (contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul hf).add
        (contDiff_fst.mul (contDiff_spreadProfile.comp contDiff_snd)))) contDiff_snd).contDiffOn
  rw [← hB.mk_plug_spread_pos (R := R) (v := v) hn s b st
    (isTangle_spreadStar (fun a => (abs_strandPos_lt_one a).le.trans (by norm_num))
      (strandPos_injective n) st) h₀]
  exact hB.mk_plug_band_congr s (G := starFamily n) (fun r hr => isTangle_starFamily hr st) hs
    starFamily_zero starFamily_one hT _

end WallTangle

end Skein
