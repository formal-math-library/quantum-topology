/-
Cutting the bands of a tangle at a wall which it crosses vertically and transversally.
-/
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Cut.Basic
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Skein.TangleLift
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The bands of a transverse tangle, cut at the wall

Let a tangle of a surface `S` cross a closed set `W` of interior points, the *wall*, vertically
and transversally.  Then the crossings of each band are isolated, hence finite in number, and the
bands are cut at them into a system of bands cut along the wall (`Skein.IsCutBandSystem`): the
closed bands which do not meet the wall are kept, a band with two ends is divided at its
crossings, and a closed band which meets the wall is cut open at one of its crossings and then
divided at the others.  Each piece is the band between two consecutive division points, run
through at constant speed.

The proof has three layers.  A rectangle *divided along the wall* at the points
`0 = d 0 < … < d N = 1` (`Skein.IsDividedBand`) has pieces which are smooth embedded rectangles
meeting each other only in common ends over the wall, where they lie on the two sides of the
wall.  The pieces of a family of pairwise disjoint divided rectangles, with closed bands off the
wall, form a system of bands cut along the wall.  Finally a rectangle that crosses the wall
vertically and transversally (`Skein.IsCrossingBand`) is divided at its two ends and its
crossing parameters, and the bands of a tangle that crosses the wall vertically and
transversally are such rectangles: a band with two ends as it stands, a closed band after it is
cut open at a crossing.

The cut is available in two forms: for given division points, with the pieces as explicit
functions of them (`Skein.IsTangleParam.isCutBandSystem_dividedPiece`), and as an existence
statement (`Skein.exists_isCutBandSystem`).

## Main definitions

* `Skein.bandPiece b u v`: the piece of the band `b` between the parameters `u` and `v`.
* `Skein.IsDividedBand W b d`: the rectangle `b` is divided at the points `d k` along the wall.
* `Skein.dividedPiece b d`: the pieces of a family of divided bands.
* `Skein.IsCrossingBand W b`: the rectangle `b` crosses the wall vertically and transversally.
* `Skein.cutOpenBand cl a f τ₀`: the bands of a tangle to be divided, the closed ones cut open.

## Main results

* `Skein.finite_setOf_mem_of_isTransverseAtB`: a curve which crosses a closed set transversally
  meets it finitely often.
* `Skein.isCutBandSystem_dividedPiece`: the pieces of a family of divided bands are a system of
  bands cut along the wall.
* `Skein.IsCrossingBand.isDividedBand`: a rectangle that crosses the wall vertically and
  transversally is divided at its ends and crossing parameters.
* `Skein.IsTangleParam.isCutBandSystem_dividedPiece`,
  `Skein.IsTangleParam.bandSystemSet_dividedPiece`: the bands of a tangle which crosses the wall
  vertically and transversally, divided at given division points, form a system of bands cut
  along the wall, with the same set of points.
* `Skein.exists_isCutBandSystem`: the bands of a tangle which crosses the wall vertically and
  transversally are cut into a system of bands cut along the wall, with the same set of points.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

/-! ### Zeros with a nonzero derivative -/

/-- A real function changes sign at a zero where its derivative is not zero. -/
theorem eventually_pos_and_neg_or_of_hasDerivAt {f : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x)
    (hd : d ≠ 0) (hx : f x = 0) :
    (∀ᶠ τ in 𝓝[>] x, 0 < f τ) ∧ (∀ᶠ τ in 𝓝[<] x, f τ < 0) ∨
      (∀ᶠ τ in 𝓝[>] x, f τ < 0) ∧ ∀ᶠ τ in 𝓝[<] x, 0 < f τ := by
  rcases hd.lt_or_gt with h | h
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg (by rwa [hf.deriv]) hx
    refine Or.inr ⟨?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with τ h1 h2
      rw [sign_neg (sub_neg.2 h2)] at h1
      exact sign_eq_neg_one_iff.1 h1
    · filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with τ h1 h2
      rw [sign_pos (sub_pos.2 h2)] at h1
      exact sign_eq_one_iff.1 h1
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos (by rwa [hf.deriv]) hx
    refine Or.inl ⟨?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with τ h1 h2
      rw [sign_pos (sub_pos.2 h2)] at h1
      exact sign_eq_one_iff.1 h1
    · filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with τ h1 h2
      rw [sign_neg (sub_neg.2 h2)] at h1
      exact sign_eq_neg_one_iff.1 h1

/-! ### Division points -/

section Division

variable {N : ℕ} {d : Fin (N + 1) → ℝ}

/-- Every point of `[0, 1]` lies between two consecutive division points. -/
theorem exists_mem_Icc_castSucc_succ (h0 : d 0 = 0) (h1 : d (Fin.last N) = 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∃ k : Fin N, x ∈ Icc (d k.castSucc) (d k.succ) := by
  by_contra h
  push Not at h
  have key : ∀ j : Fin (N + 1), d j ≤ x := by
    intro j
    induction j using Fin.induction with
    | zero => rw [h0]; exact hx.1
    | succ k ih =>
      by_contra hlt
      exact h k ⟨ih, le_of_not_ge hlt⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : d 0 = 1 := h1
    rw [h0] at this
    exact zero_ne_one this
  · have hk : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := by
      ext
      simp only [Fin.val_succ, Fin.val_last]
      omega
    refine h ⟨N - 1, by omega⟩ ⟨key _, ?_⟩
    rw [hk, h1]
    exact hx.2

/-- A division point between two consecutive division points is one of the two. -/
theorem eq_castSucc_or_eq_succ_of_mem_range (hd : StrictMono d) {k : Fin N} {x : ℝ}
    (hx : x ∈ Icc (d k.castSucc) (d k.succ)) (hr : x ∈ range d) :
    x = d k.castSucc ∨ x = d k.succ := by
  obtain ⟨j, rfl⟩ := hr
  have h1 : k.castSucc ≤ j := hd.le_iff_le.1 hx.1
  have h2 : j ≤ k.succ := hd.le_iff_le.1 hx.2
  rw [Fin.le_def] at h1 h2
  simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
  rcases Nat.lt_or_ge k.val j.val with h | h
  · exact Or.inr (congrArg d (Fin.ext (by simp only [Fin.val_succ]; omega)))
  · exact Or.inl (congrArg d (Fin.ext (by simp only [Fin.val_castSucc]; omega)))

/-- Two different pieces of a division meet at most in a common division point, the upper end of
the first one and the lower end of the second one. -/
theorem succ_eq_castSucc_of_mem_Icc (hd : StrictMono d) {k k' : Fin N} (hlt : k < k') {x : ℝ}
    (hx : x ∈ Icc (d k.castSucc) (d k.succ)) (hx' : x ∈ Icc (d k'.castSucc) (d k'.succ)) :
    x = d k.succ ∧ k.succ = k'.castSucc := by
  have h1 : k.succ ≤ k'.castSucc := by
    rw [Fin.le_def]
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact hlt
  have h2 : d k.succ ≤ d k'.castSucc := hd.monotone h1
  have h3 : x = d k.succ := le_antisymm hx.2 (h2.trans hx'.1)
  refine ⟨h3, hd.injective (le_antisymm h2 ?_)⟩
  rw [← h3]
  exact hx'.1

end Division

/-! ### Pieces of a band -/

section Piece

/-- The reparametrisation `(t, s) ↦ (u + t * (v - u), s)` of the plane, which carries the
rectangle `[0, 1] × [-1, 1]` to the rectangle `[u, v] × [-1, 1]`. -/
def pieceMap (u v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (u + p.1 * (v - u), p.2)

/-- The piece of the band `b` between the parameters `u` and `v`, run through at constant speed:
the point of the piece at `(t, s)` is the point of the band at `(u + t * (v - u), s)`. -/
def bandPiece {M : Type*} (b : ℝ × ℝ → M) (u v : ℝ) (p : ℝ × ℝ) : M :=
  b (pieceMap u v p)

/-- The end `t = 0` of a piece is the segment of the band at the lower parameter. -/
@[simp]
theorem bandPiece_zero {M : Type*} (b : ℝ × ℝ → M) (u v s : ℝ) :
    bandPiece b u v (0, s) = b (u, s) := by
  simp [bandPiece, pieceMap]

/-- The end `t = 1` of a piece is the segment of the band at the upper parameter. -/
@[simp]
theorem bandPiece_one {M : Type*} (b : ℝ × ℝ → M) (u v s : ℝ) :
    bandPiece b u v (1, s) = b (v, s) := by
  simp [bandPiece, pieceMap]

/-- The reparametrisation of a piece carries the rectangle into the strip between the two
parameters. -/
theorem pieceMap_fst_mem_Icc {u v : ℝ} (huv : u ≤ v) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (pieceMap u v p).1 ∈ Icc u v := by
  have h0 : 0 ≤ p.1 := hp.1.1
  have h1 : p.1 ≤ 1 := hp.1.2
  have h2 : 0 ≤ v - u := sub_nonneg.2 huv
  constructor
  · change u ≤ u + p.1 * (v - u)
    nlinarith [mul_nonneg h0 h2]
  · change u + p.1 * (v - u) ≤ v
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- The reparametrisation of a piece between two parameters of `[0, 1]` carries the rectangle
into itself. -/
theorem pieceMap_mem_bandRect {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : pieceMap u v p ∈ bandRect := by
  have h := pieceMap_fst_mem_Icc huv hp
  exact ⟨⟨hu.trans h.1, h.2.trans hv⟩, hp.2⟩

/-- The differential of the reparametrisation of a piece is the stretching of the first
variable by the length of the piece. -/
theorem hasFDerivAt_pieceMap (u v : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (pieceMap u v) (signMap (v - u)) p := by
  have h : pieceMap u v = fun q => (u, (0 : ℝ)) + signMap (v - u) q := by
    funext q
    simp [pieceMap, mul_comm]
  rw [h]
  exact (signMap (v - u)).hasFDerivAt.const_add _

/-- The reparametrisation of a piece is smooth. -/
theorem contDiff_pieceMap (u v : ℝ) : ContDiff ℝ ∞ (pieceMap u v) :=
  (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd

/-- The parameter of a piece tends to its lower end from above as `t` tends to `0` in the open
interval `(0, 1)`. -/
theorem tendsto_pieceParam_zero {u v : ℝ} (huv : u < v) :
    Tendsto (fun τ : ℝ => u + τ * (v - u)) (𝓝[Ioo 0 1] 0) (𝓝[>] u) := by
  have hc : Continuous fun τ : ℝ => u + τ * (v - u) := by fun_prop
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((hc.tendsto' 0 u (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
  change u < u + τ * (v - u)
  nlinarith [mul_pos hτ.1 (sub_pos.2 huv)]

/-- The parameter of a piece tends to its upper end from below as `t` tends to `1` in the open
interval `(0, 1)`. -/
theorem tendsto_pieceParam_one {u v : ℝ} (huv : u < v) :
    Tendsto (fun τ : ℝ => u + τ * (v - u)) (𝓝[Ioo 0 1] 1) (𝓝[<] v) := by
  have hc : Continuous fun τ : ℝ => u + τ * (v - u) := by fun_prop
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((hc.tendsto' 1 v (by ring)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
  change u + τ * (v - u) < v
  nlinarith [mul_pos (sub_pos.2 hτ.2) (sub_pos.2 huv)]

end Piece

/-! ### A band with its division points -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {W : Set S}

/-- The rectangle `b` is *divided at the points* `d 0 < d 1 < … < d N` of `[0, 1]`, with
`d 0 = 0` and `d N = 1`, *along the wall* `W`: the segments across the rectangle at the division
points are exactly the part of the rectangle over the boundary or over the wall, and they are
vertical segments run through upwards; only the two ends `t = 0` and `t = 1` can lie over the
boundary; the rectangle is embedded, except that its two ends may be the same segment over the
wall, run through in the same way; and at a division point over the wall the rectangle passes
from one side of the wall to the other.  The bands of a tangle that crosses the wall vertically
and transversally are of this kind: a band with two ends as it stands, and a closed band after
it is cut open at one of its crossings. -/
structure IsDividedBand (W : Set S) (b : ℝ × ℝ → S × ℝ) {N : ℕ} (d : Fin (N + 1) → ℝ) :
    Prop where
  strictMono : StrictMono d
  zero : d 0 = 0
  last : d (Fin.last N) = 1
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect
  injective_mfderivWithin : ∀ p ∈ bandRect, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p)
  mem_iff : ∀ p ∈ bandRect,
    ((b p).1 ∈ (𝓡∂ 2).boundary S ∨ (b p).1 ∈ W ↔ p.1 ∈ range d)
  eq_zero_or_eq_one : ∀ p ∈ bandRect, (b p).1 ∈ (𝓡∂ 2).boundary S → p.1 = 0 ∨ p.1 = 1
  eq_of_eq : ∀ p ∈ bandRect, ∀ p' ∈ bandRect, b p = b p' →
    p = p' ∨ ((b p).1 ∈ W ∧ p.2 = p'.2 ∧ (p.1 = 0 ∧ p'.1 = 1 ∨ p.1 = 1 ∧ p'.1 = 0))
  eq_of_mem_wall : (b (0, 0)).1 ∈ W ∨ (b (1, 0)).1 ∈ W →
    ∀ s ∈ Icc (-1 : ℝ) 1, b (0, s) = b (1, s)
  vertical : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, (b (d k, s)).1 = (b (d k, 0)).1
  strictMonoOn : ∀ k, StrictMonoOn (fun s => (b (d k, s)).2) (Icc (-1) 1)
  sides : ∀ k k' : Fin N, (b (d k.castSucc, 0)).1 ∈ W → b (d k.castSucc, 0) = b (d k'.succ, 0) →
    ∃ U ∈ 𝓝 (b (d k.castSucc, 0)).1, ∃ φ : S → ℝ, ContinuousOn φ U ∧
      W ∩ U = {z ∈ U | φ z = 0} ∧
      ((∀ᶠ τ in 𝓝[>] (d k.castSucc), 0 < φ (b (τ, 0)).1) ∧
          (∀ᶠ τ in 𝓝[<] (d k'.succ), φ (b (τ, 0)).1 < 0) ∨
        (∀ᶠ τ in 𝓝[>] (d k.castSucc), φ (b (τ, 0)).1 < 0) ∧
          ∀ᶠ τ in 𝓝[<] (d k'.succ), 0 < φ (b (τ, 0)).1)

namespace IsDividedBand

variable {b : ℝ × ℝ → S × ℝ} {N : ℕ} {d : Fin (N + 1) → ℝ}

/-- The division points are not negative. -/
theorem zero_le (h : IsDividedBand W b d) (j : Fin (N + 1)) : 0 ≤ d j := by
  rw [← h.zero]
  exact h.strictMono.monotone (Fin.zero_le j)

/-- The division points are at most `1`. -/
theorem le_one (h : IsDividedBand W b d) (j : Fin (N + 1)) : d j ≤ 1 := by
  rw [← h.last]
  exact h.strictMono.monotone (Fin.le_last j)

/-- Consecutive division points are different. -/
theorem castSucc_lt_succ (h : IsDividedBand W b d) (k : Fin N) : d k.castSucc < d k.succ :=
  h.strictMono Fin.castSucc_lt_succ

/-- The segments across the band at the division points lie in the rectangle. -/
theorem mk_mem_bandRect (h : IsDividedBand W b d) (j : Fin (N + 1)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (d j, s) ∈ bandRect :=
  ⟨⟨h.zero_le j, h.le_one j⟩, hs⟩

/-- The reparametrisation of a piece keeps the rectangle in itself. -/
theorem pieceMap_mem (h : IsDividedBand W b d) (k : Fin N) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    pieceMap (d k.castSucc) (d k.succ) p ∈ bandRect :=
  pieceMap_mem_bandRect (h.zero_le _) (h.castSucc_lt_succ k).le (h.le_one _) hp

/-- The pieces of a divided band are smooth on the rectangle. -/
theorem contMDiffOn_bandPiece (h : IsDividedBand W b d) (k : Fin N) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (bandPiece b (d k.castSucc) (d k.succ)) bandRect :=
  h.contMDiffOn.comp (contDiff_pieceMap _ _).contMDiff.contMDiffOn fun _ hp => h.pieceMap_mem k hp

/-- The pieces of a divided band have injective differentials on the rectangle. -/
theorem injective_mfderivWithin_bandPiece (h : IsDividedBand W b d) (k : Fin N) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (bandPiece b (d k.castSucc) (d k.succ)) bandRect p) := by
  have hq := h.pieceMap_mem k hp
  have hu := TangleStack.uniqueMDiffOn_bandRect p hp
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (pieceMap (d k.castSucc) (d k.succ)) p :=
    (contDiff_pieceMap _ _).contMDiff.mdifferentiableAt (by simp)
  have hcomp : bandPiece b (d k.castSucc) (d k.succ) = b ∘ pieceMap (d k.castSucc) (d k.succ) :=
    rfl
  rw [hcomp, mfderivWithin_comp p ((h.contMDiffOn _ hq).mdifferentiableWithinAt (by simp))
    hm.mdifferentiableWithinAt (fun _ hp' => h.pieceMap_mem k hp') hu,
    mfderivWithin_eq_mfderiv hu hm, mfderiv_eq_fderiv, (hasFDerivAt_pieceMap _ _ p).fderiv]
  exact (h.injective_mfderivWithin _ hq).comp
    (signMap_injective (sub_pos.2 (h.castSucc_lt_succ k)).ne')

/-- A division point which is neither `0` nor `1` lies over the wall. -/
theorem mem_wall_of_ne (h : IsDividedBand W b d) {j : Fin (N + 1)} (h0 : j ≠ 0)
    (h1 : j ≠ Fin.last N) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : (b (d j, s)).1 ∈ W := by
  rcases (h.mem_iff _ (h.mk_mem_bandRect j hs)).2 ⟨j, rfl⟩ with hb | hw
  · rcases h.eq_zero_or_eq_one _ (h.mk_mem_bandRect j hs) hb with h2 | h2
    · exact absurd (h.strictMono.injective (h2.trans h.zero.symm)) h0
    · exact absurd (h.strictMono.injective (h2.trans h.last.symm)) h1
  · exact hw

/-- A point of a band is over the wall exactly when the point of its segment across the band on
the core is. -/
theorem fst_mem_wall_iff (h : IsDividedBand W b d) (j : Fin (N + 1)) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (b (d j, s)).1 ∈ W ↔ (b (d j, 0)).1 ∈ W := by
  rw [h.vertical j s hs]

/-- **Two pieces of a divided band meet only in common ends over the wall.**  If two points of
pieces are the same point, then they are the same point of the same piece, or they lie over the
wall, at the same place across the band, on ends which are the same segment. -/
theorem bandPiece_eq_bandPiece (h : IsDividedBand W b d) {k k' : Fin N} {p p' : ℝ × ℝ}
    (hp : p ∈ bandRect) (hp' : p' ∈ bandRect)
    (heq : bandPiece b (d k.castSucc) (d k.succ) p = bandPiece b (d k'.castSucc) (d k'.succ) p') :
    (k = k' ∧ p = p') ∨ ((bandPiece b (d k.castSucc) (d k.succ) p).1 ∈ W ∧ p.2 = p'.2 ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, bandPiece b (d k.castSucc) (d k.succ) (p.1, s) =
        bandPiece b (d k'.castSucc) (d k'.succ) (p'.1, s)) := by
  have hq := h.pieceMap_mem k hp
  have hq' := h.pieceMap_mem k' hp'
  have hx := pieceMap_fst_mem_Icc (h.castSucc_lt_succ k).le hp
  have hx' := pieceMap_fst_mem_Icc (h.castSucc_lt_succ k').le hp'
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the case of a common division point of two different pieces
  have key : ∀ {k k' : Fin N} {p p' : ℝ × ℝ}, p ∈ bandRect → k < k' →
      (pieceMap (d k.castSucc) (d k.succ) p).1 ∈ Icc (d k.castSucc) (d k.succ) →
      (pieceMap (d k'.castSucc) (d k'.succ) p').1 ∈ Icc (d k'.castSucc) (d k'.succ) →
      pieceMap (d k.castSucc) (d k.succ) p = pieceMap (d k'.castSucc) (d k'.succ) p' →
      (bandPiece b (d k.castSucc) (d k.succ) p).1 ∈ W ∧ p.2 = p'.2 ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, bandPiece b (d k.castSucc) (d k.succ) (p.1, s) =
          bandPiece b (d k'.castSucc) (d k'.succ) (p'.1, s) := by
    intro k k' p p' hp hlt hx hx' hqq
    have h1 : (pieceMap (d k.castSucc) (d k.succ) p).1 =
        (pieceMap (d k'.castSucc) (d k'.succ) p').1 := congrArg Prod.fst hqq
    have h2 : p.2 = p'.2 := (congrArg Prod.snd hqq :)
    rw [← h1] at hx'
    obtain ⟨h3, h4⟩ := succ_eq_castSucc_of_mem_Icc h.strictMono hlt hx hx'
    refine ⟨?_, h2, fun s _ => ?_⟩
    · have h5 : pieceMap (d k.castSucc) (d k.succ) p = (d k.succ, p.2) := Prod.ext h3 rfl
      rw [bandPiece, h5]
      refine h.mem_wall_of_ne (Fin.succ_ne_zero k) ?_ hp.2
      rw [h4]
      exact (Fin.castSucc_lt_last k').ne
    · exact congrArg b (Prod.ext h1 rfl)
  rcases h.eq_of_eq _ hq _ hq' heq with hqq | ⟨hw, h2, h3⟩
  · rcases lt_trichotomy k k' with hlt | rfl | hlt
    · exact Or.inr (key hp hlt hx hx' hqq)
    · have h1 : d k.castSucc + p.1 * (d k.succ - d k.castSucc) =
          d k.castSucc + p'.1 * (d k.succ - d k.castSucc) := congrArg Prod.fst hqq
      have h2 : p.2 = p'.2 := (congrArg Prod.snd hqq :)
      exact Or.inl ⟨rfl, Prod.ext
        (mul_right_cancel₀ (sub_pos.2 (h.castSucc_lt_succ k)).ne' (add_left_cancel h1)) h2⟩
    · obtain ⟨h1, h2, h3⟩ := key hp' hlt hx' hx hqq.symm
      refine Or.inr ⟨?_, h2.symm, fun s hs => (h3 s hs).symm⟩
      rw [heq]
      exact h1
  · refine Or.inr ⟨hw, h2, fun s hs => ?_⟩
    have hv : (b (0, 0)).1 ∈ W ∨ (b (1, 0)).1 ∈ W := by
      have e0 : d 0 = 0 := h.zero
      have e1 : d (Fin.last N) = 1 := h.last
      rcases h3 with ⟨h4, -⟩ | ⟨h4, -⟩
      · left
        have h5 : pieceMap (d k.castSucc) (d k.succ) p = (d 0, p.2) :=
          Prod.ext (h4.trans e0.symm) rfl
        rw [h5, h.fst_mem_wall_iff 0 hp.2, e0] at hw
        exact hw
      · right
        have h5 : pieceMap (d k.castSucc) (d k.succ) p = (d (Fin.last N), p.2) :=
          Prod.ext (h4.trans e1.symm) rfl
        rw [h5, h.fst_mem_wall_iff _ hp.2, e1] at hw
        exact hw
    have hper := h.eq_of_mem_wall hv s hs
    rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · have e1 : pieceMap (d k.castSucc) (d k.succ) (p.1, s) = (0, s) := Prod.ext h4 rfl
      have e2 : pieceMap (d k'.castSucc) (d k'.succ) (p'.1, s) = (1, s) := Prod.ext h5 rfl
      rw [bandPiece, bandPiece, e1, e2, hper]
    · have e1 : pieceMap (d k.castSucc) (d k.succ) (p.1, s) = (1, s) := Prod.ext h4 rfl
      have e2 : pieceMap (d k'.castSucc) (d k'.succ) (p'.1, s) = (0, s) := Prod.ext h5 rfl
      rw [bandPiece, bandPiece, e1, e2, hper]

/-- A point of a piece lies over the boundary or over the wall exactly when it is on one of the
two ends of the piece. -/
theorem bandPiece_mem_iff (h : IsDividedBand W b d) (k : Fin N) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (bandPiece b (d k.castSucc) (d k.succ) p).1 ∈ (𝓡∂ 2).boundary S ∨
      (bandPiece b (d k.castSucc) (d k.succ) p).1 ∈ W ↔ p.1 = 0 ∨ p.1 = 1 := by
  have hlt := h.castSucc_lt_succ k
  have hx := pieceMap_fst_mem_Icc hlt.le hp
  rw [bandPiece, h.mem_iff _ (h.pieceMap_mem k hp)]
  constructor
  · intro hr
    rcases eq_castSucc_or_eq_succ_of_mem_range h.strictMono hx hr with h1 | h1
    · left
      have h2 : d k.castSucc + p.1 * (d k.succ - d k.castSucc) = d k.castSucc := h1
      have h3 : p.1 * (d k.succ - d k.castSucc) = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right (sub_pos.2 hlt).ne'
    · right
      have h2 : d k.castSucc + p.1 * (d k.succ - d k.castSucc) = d k.succ := h1
      have h3 : p.1 * (d k.succ - d k.castSucc) = 1 * (d k.succ - d k.castSucc) := by linarith
      exact mul_right_cancel₀ (sub_pos.2 hlt).ne' h3
  · rintro (h1 | h1)
    · exact ⟨k.castSucc, by simp [pieceMap, h1]⟩
    · exact ⟨k.succ, by simp [pieceMap, h1]⟩

/-- The ends of a piece are vertical segments. -/
theorem fst_bandPiece_end (h : IsDividedBand W b d) (k : Fin N) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (bandPiece b (d k.castSucc) (d k.succ) (t, s)).1 =
      (bandPiece b (d k.castSucc) (d k.succ) (t, 0)).1 := by
  rcases ht with rfl | rfl
  · simp only [bandPiece_zero]
    exact h.vertical _ s hs
  · simp only [bandPiece_one]
    exact h.vertical _ s hs

/-- The ends of a piece are run through upwards. -/
theorem strictMonoOn_bandPiece_end (h : IsDividedBand W b d) (k : Fin N) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    StrictMonoOn (fun s => (bandPiece b (d k.castSucc) (d k.succ) (t, s)).2) (Icc (-1) 1) := by
  rcases ht with rfl | rfl
  · simp only [bandPiece_zero]
    exact h.strictMonoOn _
  · simp only [bandPiece_one]
    exact h.strictMonoOn _

/-- An end of a piece over the wall is also an end of the next piece, or of the previous one, or
the other end of the same piece. -/
theorem exists_bandPiece_eq (h : IsDividedBand W b d) (k : Fin N) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ))
    (hw : (bandPiece b (d k.castSucc) (d k.succ) (t, 0)).1 ∈ W) :
    ∃ k' : Fin N, ∃ t' ∈ ({0, 1} : Set ℝ), (k', t') ≠ (k, t) ∧
      bandPiece b (d k'.castSucc) (d k'.succ) (t', 0) =
        bandPiece b (d k.castSucc) (d k.succ) (t, 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hN : 0 < N := k.pos
  rcases ht with rfl | rfl
  · rw [bandPiece_zero] at hw
    by_cases hk : k.castSucc = 0
    · have e0 : d k.castSucc = 0 := by rw [hk, h.zero]
      rw [e0] at hw
      have e1 : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      refine ⟨⟨N - 1, by omega⟩, 1, by simp, fun hc => one_ne_zero (congrArg Prod.snd hc), ?_⟩
      rw [bandPiece_one, bandPiece_zero, e1, h.last, e0]
      exact (h.eq_of_mem_wall (Or.inl hw) 0 h0).symm
    · have hk0 : k.val ≠ 0 := fun hc => hk (Fin.ext hc)
      have e1 : (⟨k.val - 1, by omega⟩ : Fin N).succ = k.castSucc :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      refine ⟨⟨k.val - 1, by omega⟩, 1, by simp, fun hc => one_ne_zero (congrArg Prod.snd hc), ?_⟩
      rw [bandPiece_one, bandPiece_zero, e1]
  · rw [bandPiece_one] at hw
    by_cases hk : k.succ = Fin.last N
    · have e0 : d k.succ = 1 := by rw [hk, h.last]
      rw [e0] at hw
      have e1 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
      refine ⟨⟨0, hN⟩, 0, by simp, fun hc => zero_ne_one (congrArg Prod.snd hc), ?_⟩
      rw [bandPiece_one, bandPiece_zero, e1, h.zero, e0]
      exact h.eq_of_mem_wall (Or.inr hw) 0 h0
    · have hk0 : k.val + 1 < N := by
        by_contra hc
        exact hk (Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega))
      have e1 : (⟨k.val + 1, hk0⟩ : Fin N).castSucc = k.succ := rfl
      refine ⟨⟨k.val + 1, hk0⟩, 0, by simp, fun hc => zero_ne_one (congrArg Prod.snd hc), ?_⟩
      rw [bandPiece_one, bandPiece_zero, e1]

/-- Two different ends of pieces which are the same segment over the wall lie on the two sides
of the wall. -/
theorem exists_sides_bandPiece (h : IsDividedBand W b d) {k k' : Fin N} {t t' : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) (ht' : t' ∈ ({0, 1} : Set ℝ)) (hne : (k, t) ≠ (k', t'))
    (hw : (bandPiece b (d k.castSucc) (d k.succ) (t, 0)).1 ∈ W)
    (heq : bandPiece b (d k.castSucc) (d k.succ) (t, 0) =
      bandPiece b (d k'.castSucc) (d k'.succ) (t', 0)) :
    ∃ U ∈ 𝓝 (bandPiece b (d k.castSucc) (d k.succ) (t, 0)).1, ∃ φ : S → ℝ, ContinuousOn φ U ∧
      W ∩ U = {z ∈ U | φ z = 0} ∧
      ((∀ᶠ τ in 𝓝[Ioo 0 1] t, 0 < φ (bandPiece b (d k.castSucc) (d k.succ) (τ, 0)).1) ∧
          (∀ᶠ τ in 𝓝[Ioo 0 1] t', φ (bandPiece b (d k'.castSucc) (d k'.succ) (τ, 0)).1 < 0) ∨
        (∀ᶠ τ in 𝓝[Ioo 0 1] t, φ (bandPiece b (d k.castSucc) (d k.succ) (τ, 0)).1 < 0) ∧
          ∀ᶠ τ in 𝓝[Ioo 0 1] t', 0 < φ (bandPiece b (d k'.castSucc) (d k'.succ) (τ, 0)).1) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have T0 : ∀ (k : Fin N) (Q : S × ℝ → Prop), (∀ᶠ τ in 𝓝[>] (d k.castSucc), Q (b (τ, 0))) →
      ∀ᶠ τ in 𝓝[Ioo 0 1] (0 : ℝ), Q (bandPiece b (d k.castSucc) (d k.succ) (τ, 0)) :=
    fun k Q hQ => (tendsto_pieceParam_zero (h.castSucc_lt_succ k)).eventually hQ
  have T1 : ∀ (k : Fin N) (Q : S × ℝ → Prop), (∀ᶠ τ in 𝓝[<] (d k.succ), Q (b (τ, 0))) →
      ∀ᶠ τ in 𝓝[Ioo 0 1] (1 : ℝ), Q (bandPiece b (d k.castSucc) (d k.succ) (τ, 0)) :=
    fun k Q hQ => (tendsto_pieceParam_one (h.castSucc_lt_succ k)).eventually hQ
  rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
  · exfalso
    rw [bandPiece_zero, bandPiece_zero] at heq
    rcases h.eq_of_eq _ (h.mk_mem_bandRect _ h0) _ (h.mk_mem_bandRect _ h0) heq with
      h1 | ⟨-, -, h1 | h1⟩
    · have h2 : k.castSucc = k'.castSucc := h.strictMono.injective (congrArg Prod.fst h1)
      exact hne (by rw [Fin.castSucc_injective _ h2])
    · exact (Fin.castSucc_lt_last k').ne (h.strictMono.injective (h1.2.trans h.last.symm))
    · exact (Fin.castSucc_lt_last k).ne (h.strictMono.injective (h1.1.trans h.last.symm))
  · rw [bandPiece_zero] at hw
    rw [bandPiece_zero, bandPiece_one] at heq
    rw [bandPiece_zero]
    obtain ⟨U, hU, φ, hφ, hWU, hs⟩ := h.sides k k' hw heq
    refine ⟨U, hU, φ, hφ, hWU, ?_⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨T0 k (fun z => 0 < φ z.1) h1, T1 k' (fun z => φ z.1 < 0) h2⟩
    · exact Or.inr ⟨T0 k (fun z => φ z.1 < 0) h1, T1 k' (fun z => 0 < φ z.1) h2⟩
  · rw [bandPiece_one] at hw
    rw [bandPiece_zero, bandPiece_one] at heq
    rw [bandPiece_one]
    rw [heq] at hw
    obtain ⟨U, hU, φ, hφ, hWU, hs⟩ := h.sides k' k hw heq.symm
    rw [← heq] at hU
    refine ⟨U, hU, φ, hφ, hWU, ?_⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨T1 k (fun z => φ z.1 < 0) h2, T0 k' (fun z => 0 < φ z.1) h1⟩
    · exact Or.inl ⟨T1 k (fun z => 0 < φ z.1) h2, T0 k' (fun z => φ z.1 < 0) h1⟩
  · exfalso
    rw [bandPiece_one, bandPiece_one] at heq
    rcases h.eq_of_eq _ (h.mk_mem_bandRect _ h0) _ (h.mk_mem_bandRect _ h0) heq with
      h1 | ⟨-, -, h1 | h1⟩
    · have h2 : k.succ = k'.succ := h.strictMono.injective (congrArg Prod.fst h1)
      exact hne (by rw [Fin.succ_injective _ h2])
    · exact Fin.succ_ne_zero k (h.strictMono.injective (h1.1.trans h.zero.symm))
    · exact Fin.succ_ne_zero k' (h.strictMono.injective (h1.2.trans h.zero.symm))

/-- The pieces of a divided band cover it. -/
theorem iUnion_image_bandPiece (h : IsDividedBand W b d) :
    ⋃ k : Fin N, bandPiece b (d k.castSucc) (d k.succ) '' bandRect = b '' bandRect := by
  ext x
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨k, p, hp, rfl⟩
    exact ⟨_, h.pieceMap_mem k hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, hk⟩ := exists_mem_Icc_castSucc_succ h.zero h.last hq.1
    have hlt := sub_pos.2 (h.castSucc_lt_succ k)
    refine ⟨k, ((q.1 - d k.castSucc) / (d k.succ - d k.castSucc), q.2),
      ⟨⟨div_nonneg (sub_nonneg.2 hk.1) hlt.le, (div_le_one hlt).2 (by linarith [hk.2])⟩, hq.2⟩,
      ?_⟩
    refine congrArg b (Prod.ext ?_ rfl)
    change d k.castSucc + (q.1 - d k.castSucc) / (d k.succ - d k.castSucc) *
      (d k.succ - d k.castSucc) = q.1
    rw [div_mul_cancel₀ _ hlt.ne']
    ring

end IsDividedBand

/-! ### The pieces of a family of divided bands -/

section Family

variable {B : Type*} {b : B → ℝ × ℝ → S × ℝ} {N : B → ℕ} {d : ∀ β, Fin (N β + 1) → ℝ}

/-- The pieces of a family of divided bands: the piece with the index `⟨β, k⟩` is the piece of
the band `b β` between its division points `d β k` and `d β (k + 1)`. -/
def dividedPiece (b : B → ℝ × ℝ → S × ℝ) {N : B → ℕ} (d : ∀ β, Fin (N β + 1) → ℝ)
    (x : Σ β, Fin (N β)) : ℝ × ℝ → S × ℝ :=
  bandPiece (b x.1) (d x.1 x.2.castSucc) (d x.1 x.2.succ)

/-- A point of a piece of a band is a point of the band. -/
theorem dividedPiece_mem_image (hb : ∀ β, IsDividedBand W (b β) (d β)) (x : Σ β, Fin (N β))
    {p : ℝ × ℝ} (hp : p ∈ bandRect) : dividedPiece b d x p ∈ b x.1 '' bandRect :=
  ⟨_, (hb x.1).pieceMap_mem x.2 hp, rfl⟩

/-- Two pieces of pairwise disjoint divided bands meet only in common ends over the wall. -/
theorem dividedPiece_eq_dividedPiece (hb : ∀ β, IsDividedBand W (b β) (d β))
    (hbb : ∀ β β', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, b β p = b β' p' → β = β')
    {x x' : Σ β, Fin (N β)} {p p' : ℝ × ℝ} (hp : p ∈ bandRect) (hp' : p' ∈ bandRect)
    (heq : dividedPiece b d x p = dividedPiece b d x' p') :
    (x = x' ∧ p = p') ∨ ((dividedPiece b d x p).1 ∈ W ∧ p.2 = p'.2 ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, dividedPiece b d x (p.1, s) = dividedPiece b d x' (p'.1, s)) := by
  obtain ⟨β, k⟩ := x
  obtain ⟨β', k'⟩ := x'
  obtain rfl : β = β' :=
    hbb _ _ _ ((hb β).pieceMap_mem k hp) _ ((hb β').pieceMap_mem k' hp') heq
  rcases (hb β).bandPiece_eq_bandPiece hp hp' heq with ⟨rfl, rfl⟩ | h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr h

/-- An end over the wall of a piece of a divided band is an end of a second piece, or the other
end of the same piece. -/
theorem exists_dividedPiece_eq (hb : ∀ β, IsDividedBand W (b β) (d β)) (x : Σ β, Fin (N β))
    {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (hw : (dividedPiece b d x (t, 0)).1 ∈ W) :
    ∃ x' : Σ β, Fin (N β), ∃ t' ∈ ({0, 1} : Set ℝ), (x', t') ≠ (x, t) ∧
      dividedPiece b d x' (t', 0) = dividedPiece b d x (t, 0) := by
  obtain ⟨β, k⟩ := x
  obtain ⟨k', t', ht', hne, heq⟩ := (hb β).exists_bandPiece_eq k ht hw
  refine ⟨⟨β, k'⟩, t', ht', fun hc => hne ?_, heq⟩
  simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hc
  exact Prod.ext hc.1 hc.2

/-- Two different ends of pieces of pairwise disjoint divided bands which are the same segment
over the wall lie on the two sides of the wall. -/
theorem exists_sides_dividedPiece (hb : ∀ β, IsDividedBand W (b β) (d β))
    (hbb : ∀ β β', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, b β p = b β' p' → β = β')
    {x x' : Σ β, Fin (N β)} {t t' : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (ht' : t' ∈ ({0, 1} : Set ℝ))
    (hne : (x, t) ≠ (x', t')) (hw : (dividedPiece b d x (t, 0)).1 ∈ W)
    (heq : dividedPiece b d x (t, 0) = dividedPiece b d x' (t', 0)) :
    ∃ U ∈ 𝓝 (dividedPiece b d x (t, 0)).1, ∃ φ : S → ℝ, ContinuousOn φ U ∧
      W ∩ U = {z ∈ U | φ z = 0} ∧
      ((∀ᶠ τ in 𝓝[Ioo 0 1] t, 0 < φ (dividedPiece b d x (τ, 0)).1) ∧
          (∀ᶠ τ in 𝓝[Ioo 0 1] t', φ (dividedPiece b d x' (τ, 0)).1 < 0) ∨
        (∀ᶠ τ in 𝓝[Ioo 0 1] t, φ (dividedPiece b d x (τ, 0)).1 < 0) ∧
          ∀ᶠ τ in 𝓝[Ioo 0 1] t', 0 < φ (dividedPiece b d x' (τ, 0)).1) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), ((t, 0) : ℝ × ℝ) ∈ bandRect := by
    rintro t (rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, h0⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, h0⟩
  obtain ⟨β, k⟩ := x
  obtain ⟨β', k'⟩ := x'
  obtain rfl : β = β' :=
    hbb _ _ _ ((hb β).pieceMap_mem k (h01 t ht)) _ ((hb β').pieceMap_mem k' (h01 t' ht')) heq
  refine (hb β).exists_sides_bandPiece ht ht' (fun hc => hne ?_) hw heq
  have h1 : k = k' := congrArg Prod.fst hc
  have h2 : t = t' := congrArg Prod.snd hc
  rw [h1, h2]

/-- **The pieces of a family of divided bands are a system of bands cut along the wall.**  Closed
bands off the wall, and the pieces of pairwise disjoint divided bands which do not meet the closed
bands, listed in any order, form a system of bands cut along the wall. -/
theorem isCutBandSystem_dividedPiece {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c) (hcW : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 ∉ W)
    (hb : ∀ β, IsDividedBand W (b β) (d β))
    (hbb : ∀ β β', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, b β p = b β' p' → β = β')
    (hcb : ∀ β, Disjoint (bandSet c) (b β '' bandRect)) (e : Fin m ≃ Σ β, Fin (N β)) :
    IsCutBandSystem W c fun k => dividedPiece b d (e k) where
  isBandFamily := hc
  notMem_wall := hcW
  contMDiffOn k := (hb _).contMDiffOn_bandPiece _
  injective_mfderivWithin k _ hp := (hb _).injective_mfderivWithin_bandPiece _ hp
  eq_of_eq k k' p hp p' hp' heq := by
    rcases dividedPiece_eq_dividedPiece hb hbb hp hp' heq with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨e.injective h1, h2⟩
    · exact Or.inr h
  mem_iff k _ hp := (hb _).bandPiece_mem_iff _ hp
  disjoint := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx'
    exact Set.disjoint_left.1 (hcb (e k).1) hx (dividedPiece_mem_image hb (e k) hp)
  vertical k _ ht _ hs := (hb _).fst_bandPiece_end _ ht hs
  strictMonoOn k _ ht := (hb _).strictMonoOn_bandPiece_end _ ht
  exists_partner k t ht hw := by
    obtain ⟨x', t', ht', hne, heq⟩ := exists_dividedPiece_eq hb (e k) ht hw
    refine ⟨e.symm x', t', ht', fun hc => hne ?_, ?_⟩
    · rw [Prod.mk.injEq] at hc
      rw [← hc.1, hc.2, Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]
      exact heq
  sides k k' t ht t' ht' hne hw heq :=
    exists_sides_dividedPiece hb hbb ht ht'
      (fun hc => hne (by rw [Prod.mk.injEq] at hc ⊢; exact ⟨e.injective hc.1, hc.2⟩)) hw heq

/-- The pieces of a family of divided bands sweep out the bands. -/
theorem arcBandSet_dividedPiece (hb : ∀ β, IsDividedBand W (b β) (d β)) {m : ℕ}
    (e : Fin m ≃ Σ β, Fin (N β)) :
    arcBandSet (fun k => dividedPiece b d (e k)) = ⋃ β, b β '' bandRect := by
  ext x
  simp only [arcBandSet, mem_iUnion]
  constructor
  · rintro ⟨k, p, hp, rfl⟩
    exact ⟨(e k).1, dividedPiece_mem_image hb (e k) hp⟩
  · rintro ⟨β, hx⟩
    rw [← (hb β).iUnion_image_bandPiece] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    refine ⟨e.symm ⟨β, k⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hk

end Family

/-! ### Bands that cross the wall vertically and transversally -/

/-- A curve of the surface which crosses a closed set transversally wherever it meets it meets
it at finitely many parameters of `[0, 1]`. -/
theorem finite_setOf_mem_of_isTransverseAtB (hW : IsClosed W) {γ : ℝ → S}
    (hγ : ContinuousOn γ (Icc 0 1))
    (htr : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ W → IsTransverseAtB (𝓡∂ 2) W γ τ) :
    {τ ∈ Icc (0 : ℝ) 1 | γ τ ∈ W}.Finite := by
  have hcl : IsClosed {τ ∈ Icc (0 : ℝ) 1 | γ τ ∈ W} :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hW
  refine (isCompact_Icc.of_isClosed_subset hcl fun τ hτ => hτ.1).finite
    (isDiscrete_iff_nhdsNE.2 fun τ hτ => ?_)
  obtain ⟨U, hU, φ, -, hWU, d, hd, hder⟩ := htr τ hτ.1 hτ.2
  rw [inf_principal_eq_bot]
  have h1 : ∀ᶠ z in 𝓝[≠] τ, (φ ∘ γ) z ≠ 0 := hder.eventually_ne hd
  have h2 : ∀ᶠ z in 𝓝[Icc 0 1] τ, γ z ∈ U := hγ τ hτ.1 hU
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h1, nhdsWithin_le_nhds h2] with z hz1 hz2 hz
  have h3 : γ z ∈ W ∩ U := ⟨hz.2, hz2 hz.1⟩
  rw [hWU] at h3
  exact hz1 h3.2

/-- The rectangle `b` *crosses the wall `W` vertically and transversally*: it is smooth with
injective differentials on the rectangle; wherever it lies over the wall it crosses it vertically
and transversally; it meets the boundary only in its two ends `t = 0` and `t = 1`, which are
vertical segments over the boundary or over the wall, run through upwards; it is embedded,
except that its two ends may be the same segment over the wall, run through in the same way;
and if an end lies over the wall, then `b` has period `1` along the band.  The bands with two
ends of a tangle which crosses the wall vertically and transversally are of this kind, and so
are its closed bands which meet the wall, cut open at a crossing. -/
structure IsCrossingBand (W : Set S) (b : ℝ × ℝ → S × ℝ) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect
  injective_mfderivWithin : ∀ p ∈ bandRect, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p)
  isVerticalCrossing : ∀ p ∈ bandRect, (b p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W b p
  eq_zero_or_eq_one : ∀ p ∈ bandRect, (b p).1 ∈ (𝓡∂ 2).boundary S → p.1 = 0 ∨ p.1 = 1
  ends : ∀ t ∈ ({0, 1} : Set ℝ),
    ((b (t, 0)).1 ∈ (𝓡∂ 2).boundary S ∨ (b (t, 0)).1 ∈ W) ∧
    (∀ s ∈ Icc (-1 : ℝ) 1, (b (t, s)).1 = (b (t, 0)).1) ∧
    StrictMonoOn (fun s => (b (t, s)).2) (Icc (-1) 1)
  eq_of_eq : ∀ p ∈ bandRect, ∀ p' ∈ bandRect, b p = b p' →
    p = p' ∨ ((b p).1 ∈ W ∧ p.2 = p'.2 ∧ (p.1 = 0 ∧ p'.1 = 1 ∨ p.1 = 1 ∧ p'.1 = 0))
  periodic : (b (0, 0)).1 ∈ W ∨ (b (1, 0)).1 ∈ W → ∀ τ s, b (τ + 1, s) = b (τ, s)

namespace IsCrossingBand

variable {b : ℝ × ℝ → S × ℝ}

/-- A band which crosses a closed wall vertically and transversally crosses it at finitely many
parameters. -/
theorem finite_setOf_mem_wall (hW : IsClosed W) (h : IsCrossingBand W b) :
    {τ ∈ Icc (0 : ℝ) 1 | (b (τ, 0)).1 ∈ W}.Finite := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, ((τ, 0) : ℝ × ℝ) ∈ bandRect := fun τ hτ => ⟨hτ, h0⟩
  have hγc : ContinuousOn (fun τ : ℝ => (b (τ, 0)).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (h.contMDiffOn.continuousOn.comp
      (by fun_prop : Continuous fun τ : ℝ => (τ, (0 : ℝ))).continuousOn hmem)
  exact finite_setOf_mem_of_isTransverseAtB hW hγc fun τ hτ hw =>
    (h.isVerticalCrossing _ (hmem τ hτ) hw).2.2

/-- **A band that crosses the wall vertically and transversally is divided at its crossings.**
If the strictly increasing points `d 0 = 0 < … < d N = 1` are exactly the two ends and the
parameters of `[0, 1]` at which the band lies over the wall, then the band is divided at these
points along the wall. -/
theorem isDividedBand (h : IsCrossingBand W b) {N : ℕ} {d : Fin (N + 1) → ℝ}
    (hd : StrictMono d) (hd0 : d 0 = 0) (hd1 : d (Fin.last N) = 1)
    (hD : ∀ x, x ∈ range d ↔ (x ∈ Icc (0 : ℝ) 1 ∧ (b (x, 0)).1 ∈ W) ∨ x = 0 ∨ x = 1) :
    IsDividedBand W b d := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, ((τ, 0) : ℝ × ℝ) ∈ bandRect := fun τ hτ => ⟨hτ, h0⟩
  have hdD : ∀ k, (d k ∈ Icc (0 : ℝ) 1 ∧ (b (d k, 0)).1 ∈ W) ∨ d k = 0 ∨ d k = 1 :=
    fun k => (hD _).1 (mem_range_self k)
  have hD01 : ∀ k, d k ∈ Icc (0 : ℝ) 1 := by
    intro k
    rcases hdD k with h1 | h1 | h1
    · exact h1.1
    · rw [h1]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]
      exact ⟨zero_le_one, le_rfl⟩
  have hvert : ∀ k, (∀ s ∈ Icc (-1 : ℝ) 1, (b (d k, s)).1 = (b (d k, 0)).1) ∧
      StrictMonoOn (fun s => (b (d k, s)).2) (Icc (-1) 1) := by
    intro k
    rcases hdD k with ⟨hx01, hw⟩ | h01
    · have hc := h.isVerticalCrossing (d k, 0) (hmem _ hx01) hw
      exact ⟨hc.1, hc.2.1⟩
    · exact (h.ends (d k) h01).2
  refine ⟨hd, hd0, hd1, h.contMDiffOn, h.injective_mfderivWithin, fun p hp => ?_,
    h.eq_zero_or_eq_one, h.eq_of_eq, fun hw s _ => ?_, fun k => (hvert k).1,
    fun k => (hvert k).2, fun k k' hw heqk => ?_⟩
  · rw [hD]
    constructor
    · rintro (hbp | hw)
      · exact Or.inr (h.eq_zero_or_eq_one p hp hbp)
      · refine Or.inl ⟨hp.1, ?_⟩
        rw [(h.isVerticalCrossing p hp hw).1 0 h0]
        exact hw
    · rintro (⟨-, hw⟩ | h01)
      · right
        have h1 : (b p).1 = (b (p.1, 0)).1 :=
          (h.isVerticalCrossing (p.1, 0) (hmem p.1 hp.1) hw).1 p.2 hp.2
        rw [h1]
        exact hw
      · have he := h.ends p.1 h01
        have h1 : (b p).1 = (b (p.1, 0)).1 := he.2.1 p.2 hp.2
        rw [h1]
        exact he.1
  · have h1 := h.periodic hw 0 s
    rw [zero_add] at h1
    exact h1.symm
  · have hx01 := hD01 k.castSucc
    have hy01 := hD01 k'.succ
    obtain ⟨U, hU, φ, hφ, hWU, d', hd', hder⟩ := (h.isVerticalCrossing _ (hmem _ hx01) hw).2.2
    have hzero : (φ ∘ fun t => (b (t, 0)).1) (d k.castSucc) = 0 := by
      have h1 : (b (d k.castSucc, 0)).1 ∈ W ∩ U := ⟨hw, mem_of_mem_nhds hU⟩
      rw [hWU] at h1
      exact h1.2
    have hsgn := eventually_pos_and_neg_or_of_hasDerivAt hder hd' hzero
    refine ⟨U, hU, φ, hφ.continuousOn, hWU, ?_⟩
    rcases h.eq_of_eq _ (hmem _ hx01) _ (hmem _ hy01) heqk with h1 | ⟨-, -, h1 | h1⟩
    · have hxy : d k.castSucc = d k'.succ := congrArg Prod.fst h1
      rw [← hxy]
      exact hsgn
    · have hx0 : d k.castSucc = 0 := h1.1
      have hy1 : d k'.succ = 1 := h1.2
      rw [hx0] at hw hsgn
      rw [hx0, hy1]
      have hperiod := h.periodic (Or.inl hw)
      have ht : Tendsto (fun τ : ℝ => τ - 1) (𝓝[<] (1 : ℝ)) (𝓝[<] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((by fun_prop : Continuous fun τ : ℝ => τ - 1).tendsto' 1 0 (by norm_num)).mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun τ hτ => mem_Iio.2 (sub_neg.2 (mem_Iio.1 hτ)))
      have hshift : ∀ Q : ℝ → Prop, (∀ᶠ τ in 𝓝[<] (0 : ℝ), Q (φ (b (τ, 0)).1)) →
          ∀ᶠ τ in 𝓝[<] (1 : ℝ), Q (φ (b (τ, 0)).1) := by
        intro Q hQ
        refine (ht.eventually hQ).mono fun τ hτ => ?_
        have h2 := hperiod (τ - 1) 0
        rw [sub_add_cancel] at h2
        rw [h2]
        exact hτ
      rcases hsgn with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨h2, hshift (· < 0) h3⟩
      · exact Or.inr ⟨h2, hshift (0 < ·) h3⟩
    · exact absurd (hd.injective (h1.1.trans hd1.symm)) (Fin.castSucc_lt_last k).ne

/-- The two ends of a band which crosses a closed wall vertically and transversally and its
crossing parameters, listed in increasing order. -/
theorem exists_strictMono_range (hW : IsClosed W) (h : IsCrossingBand W b) :
    ∃ (N : ℕ) (d : Fin (N + 1) → ℝ), StrictMono d ∧ d 0 = 0 ∧ d (Fin.last N) = 1 ∧
      ∀ x, x ∈ range d ↔ (x ∈ Icc (0 : ℝ) 1 ∧ (b (x, 0)).1 ∈ W) ∨ x = 0 ∨ x = 1 := by
  have hfin := h.finite_setOf_mem_wall hW
  let D : Finset ℝ := hfin.toFinset ∪ {0, 1}
  have hD : ∀ x, x ∈ D ↔ (x ∈ Icc (0 : ℝ) 1 ∧ (b (x, 0)).1 ∈ W) ∨ x = 0 ∨ x = 1 := by
    intro x
    simp only [D, Finset.mem_union, Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]
  have hD01 : ∀ x ∈ D, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases (hD x).1 hx with h1 | rfl | rfl
    · exact h1.1
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h0D : (0 : ℝ) ∈ D := (hD 0).2 (Or.inr (Or.inl rfl))
  have h1D : (1 : ℝ) ∈ D := (hD 1).2 (Or.inr (Or.inr rfl))
  have hcard : 1 < D.card := Finset.one_lt_card.2 ⟨0, h0D, 1, h1D, zero_ne_one⟩
  obtain ⟨N, hN⟩ : ∃ N, D.card = N + 1 := ⟨D.card - 1, by omega⟩
  have hrange : range (D.orderEmbOfFin hN) = D := Finset.range_orderEmbOfFin D hN
  have hdD : ∀ k, D.orderEmbOfFin hN k ∈ D := fun k => by
    rw [← Finset.mem_coe, ← hrange]
    exact mem_range_self k
  refine ⟨N, D.orderEmbOfFin hN, (D.orderEmbOfFin hN).strictMono, ?_, ?_, fun x => ?_⟩
  · refine le_antisymm ?_ (hD01 _ (hdD 0)).1
    have h1 : D.orderEmbOfFin hN 0 = D.min' _ := Finset.orderEmbOfFin_zero hN (Nat.succ_pos N)
    rw [h1]
    exact Finset.min'_le D 0 h0D
  · refine le_antisymm (hD01 _ (hdD _)).2 ?_
    have h1 : D.orderEmbOfFin hN (Fin.last N) = D.max' _ :=
      Finset.orderEmbOfFin_last hN (Nat.succ_pos N)
    rw [h1]
    exact Finset.le_max' D 1 h1D
  · rw [hrange, Finset.mem_coe, hD]

end IsCrossingBand

variable {n m : ℕ} {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A band with two ends of a tangle which crosses the wall vertically and transversally
crosses it vertically and transversally as a rectangle. -/
theorem IsTangleParam.isCrossingBand (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a j) p) (j : Fin m) :
    IsCrossingBand W (a j) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨⟨-, hsm, hinj, hemb, hbdy, -⟩, hends, hmono, -⟩ := h
  refine ⟨hsm j, hinj j, ha j,
    fun p hp hb => (hbdy j p hp).1 (TangleStack.mem_boundary_prod_real_iff.2 hb),
    fun t ht => ⟨Or.inl (hends j t ht 0 h0).1, fun s hs => (hends j t ht s hs).2, hmono j t ht⟩,
    fun p hp p' hp' hpp => Or.inl (hemb j j p hp p' hp' hpp).2, fun hw => ?_⟩
  exfalso
  rcases hw with hw | hw
  · exact Set.disjoint_left.1 hWb hw (hends j 0 (by simp) 0 h0).1
  · exact Set.disjoint_left.1 hWb hw (hends j 1 (by simp) 0 h0).1

/-- A closed band of a tangle which crosses the wall vertically and transversally, cut open at
one of its crossings, crosses the wall vertically and transversally as a rectangle. -/
theorem IsBandFamily.isCrossingBand (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p) (i : Fin n) {τ₀ : ℝ} (hτ₀ : (cl i (τ₀, 0)).1 ∈ W) :
    IsCrossingBand W fun p : ℝ × ℝ => cl i (τ₀ + p.1, p.2) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have habs : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |s| ≤ 1 := fun hs => abs_le.2 hs
  obtain ⟨hsm, hper, hinj, hemb, hint⟩ := hc
  have hshift : (fun p : ℝ × ℝ => cl i (τ₀ + p.1, p.2)) =
      cl i ∘ fun p : ℝ × ℝ => (τ₀, (0 : ℝ)) + p := by
    funext p
    exact congrArg (cl i) (Prod.ext (by simp) (by simp))
  have hcd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (τ₀, (0 : ℝ)) + p := contDiff_const.add contDiff_id
  have hvert := hcl i (τ₀, 0) h0 hτ₀
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s : ℝ, cl i (τ₀ + t, s) = cl i (τ₀, s) := by
    rintro t (rfl | rfl) s
    · rw [add_zero]
    · exact hper i τ₀ s
  have hendW : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (cl i (τ₀ + t, s)).1 ∈ W := by
    intro t ht s hs
    rw [hend t ht, hvert.1 s hs]
    exact hτ₀
  refine ⟨?_, fun p hp => ?_, fun p hp hw => ?_, fun p hp hbp => ?_,
    fun t ht => ⟨Or.inr ?_, fun s hs => ?_, ?_⟩, fun p hp p' hp' hpp => ?_, fun _ τ s => ?_⟩
  · rw [hshift]
    exact ((hsm i).comp hcd.contMDiff).contMDiffOn
  · have hu := TangleStack.uniqueMDiffOn_bandRect p hp
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ => (τ₀, (0 : ℝ)) + p) p :=
      hcd.contMDiff.mdifferentiableAt (by simp)
    have hpt : (τ₀, (0 : ℝ)) + p = (τ₀ + p.1, p.2) := by simp [Prod.ext_iff]
    have hfd : fderiv ℝ (fun p : ℝ × ℝ => (τ₀, (0 : ℝ)) + p) p =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := ((hasFDerivAt_id p).const_add (τ₀, (0 : ℝ))).fderiv
    have h1 := hinj i (τ₀ + p.1) p.2 (habs hp.2)
    rw [← hpt] at h1
    rw [hshift, mfderiv_comp_mfderivWithin p ((hsm i).mdifferentiableAt (by simp))
      hm.mdifferentiableWithinAt hu, mfderivWithin_eq_mfderiv hu hm, mfderiv_eq_fderiv, hfd]
    exact h1.comp Function.injective_id
  · obtain ⟨h1, h2, U, hU, φ, hφ, hWU, d', hd', hder⟩ := hcl i (τ₀ + p.1, p.2) hp.2 hw
    exact ⟨h1, h2, U, hU, φ, hφ, hWU, d', hd', hder.comp_const_add τ₀ p.1⟩
  · exfalso
    exact Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      (isInteriorPoint_prod_real_iff.1 (hint i (τ₀ + p.1) p.2 (habs hp.2))) hbp
  · exact hendW t ht 0 h0
  · change (cl i (τ₀ + t, s)).1 = (cl i (τ₀ + t, 0)).1
    rw [hend t ht, hend t ht]
    exact hvert.1 s hs
  · change StrictMonoOn (fun s => (cl i (τ₀ + t, s)).2) (Icc (-1) 1)
    simp only [hend t ht]
    exact hvert.2.1
  · obtain ⟨-, h2, k, hk⟩ :=
      hemb i i (τ₀ + p.1) p.2 (τ₀ + p'.1) p'.2 (habs hp.2) (habs hp'.2) hpp
    have hk' : p'.1 - p.1 = k := by linarith
    have hk1 : k ≤ 1 := by
      have : (k : ℝ) ≤ 1 := by rw [← hk']; linarith [hp.1.1, hp'.1.2]
      exact_mod_cast this
    have hk2 : -1 ≤ k := by
      have : (-1 : ℝ) ≤ k := by rw [← hk']; linarith [hp.1.2, hp'.1.1]
      exact_mod_cast this
    have hk3 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk3 with rfl | rfl | rfl
    · have e1 : p.1 = 1 := by push_cast at hk'; linarith [hp.1.2, hp'.1.1]
      have e2 : p'.1 = 0 := by push_cast at hk'; linarith
      refine Or.inr ⟨?_, h2, Or.inr ⟨e1, e2⟩⟩
      rw [e1]
      exact hendW 1 (by simp) p.2 hp.2
    · exact Or.inl (Prod.ext (by push_cast at hk'; linarith) h2)
    · have e1 : p.1 = 0 := by push_cast at hk'; linarith [hp.1.1, hp'.1.2]
      have e2 : p'.1 = 1 := by push_cast at hk'; linarith
      refine Or.inr ⟨?_, h2, Or.inl ⟨e1, e2⟩⟩
      rw [e1]
      exact hendW 0 (by simp) p.2 hp.2
  · change cl i (τ₀ + (τ + 1), s) = cl i (τ₀ + τ, s)
    rw [← add_assoc]
    exact hper i (τ₀ + τ) s

/-! ### The bands of a tangle, cut at the wall -/

section Cut

variable {ι : Type*} {f : ι → Fin n} {τ₀ : ι → ℝ}

/-- The bands of a tangle which are divided at the wall: the closed bands `cl (f i)`, each cut
open at the parameter `τ₀ i`, that is, run through from `τ₀ i` to `τ₀ i + 1`, and the bands
`a j` with two ends. -/
def cutOpenBand (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (f : ι → Fin n)
    (τ₀ : ι → ℝ) : ι ⊕ Fin m → ℝ × ℝ → S × ℝ :=
  Sum.elim (fun i p => cl (f i) (τ₀ i + p.1, p.2)) a

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A piece of a closed band cut open at `τ₀ i` is the closed band between the corresponding
parameters. -/
theorem dividedPiece_cutOpenBand_inl {N : ι ⊕ Fin m → ℕ} (d : ∀ β, Fin (N β + 1) → ℝ) (i : ι)
    (k : Fin (N (Sum.inl i))) (p : ℝ × ℝ) :
    dividedPiece (cutOpenBand cl a f τ₀) d ⟨Sum.inl i, k⟩ p =
      cl (f i) (τ₀ i + d _ k.castSucc +
        p.1 * (τ₀ i + d _ k.succ - (τ₀ i + d _ k.castSucc)), p.2) := by
  change cl (f i) (τ₀ i + (d _ k.castSucc + p.1 * (d _ k.succ - d _ k.castSucc)), p.2) = _
  refine congrArg (cl (f i)) (Prod.ext ?_ rfl)
  change τ₀ i + (d _ k.castSucc + p.1 * (d _ k.succ - d _ k.castSucc)) =
    τ₀ i + d _ k.castSucc + p.1 * (τ₀ i + d _ k.succ - (τ₀ i + d _ k.castSucc))
  ring

/-- The bands of a tangle which crosses the wall vertically and transversally, the closed ones
cut open at crossings, cross the wall vertically and transversally as rectangles. -/
theorem IsTangleParam.isCrossingBand_cutOpenBand (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a j) p)
    (hτ₀ : ∀ i, (cl (f i) (τ₀ i, 0)).1 ∈ W) (β : ι ⊕ Fin m) :
    IsCrossingBand W (cutOpenBand cl a f τ₀ β) := by
  rcases β with i | j
  · exact h.1.1.isCrossingBand hcl (f i) (hτ₀ i)
  · exact h.isCrossingBand hWb ha j

/-- The bands of a tangle which crosses the wall vertically and transversally, the closed ones
cut open at crossings, are divided along the wall at their ends and crossing parameters, listed
in increasing order. -/
theorem IsTangleParam.isDividedBand_cutOpenBand (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a j) p)
    (hτ₀ : ∀ i, (cl (f i) (τ₀ i, 0)).1 ∈ W) {N : ι ⊕ Fin m → ℕ}
    {d : ∀ β, Fin (N β + 1) → ℝ} (hd : ∀ β, StrictMono (d β)) (hd0 : ∀ β, d β 0 = 0)
    (hd1 : ∀ β, d β (Fin.last (N β)) = 1)
    (hD : ∀ β x, x ∈ range (d β) ↔
      (x ∈ Icc (0 : ℝ) 1 ∧ (cutOpenBand cl a f τ₀ β (x, 0)).1 ∈ W) ∨ x = 0 ∨ x = 1)
    (β : ι ⊕ Fin m) : IsDividedBand W (cutOpenBand cl a f τ₀ β) (d β) :=
  (h.isCrossingBand_cutOpenBand hWb hcl ha hτ₀ β).isDividedBand (hd β) (hd0 β) (hd1 β) (hD β)

/-- **The bands of a transverse tangle, cut at the wall at given division points.**  Let a tangle
cross the set `W` of interior points vertically and transversally.  Keep the closed bands
`cl (σ i')`, which do not meet `W`; cut open the closed bands `cl (f i)` at crossing parameters
`τ₀ i`; and divide these and the bands with two ends at the points `d β k`, which for each band
are its two ends and its crossing parameters in increasing order.  Then the kept bands and the
pieces, listed in any order, form a system of bands cut along `W`. -/
theorem IsTangleParam.isCutBandSystem_dividedPiece (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a j) p)
    {n' : ℕ} {σ : Fin n' → Fin n} (hσ : Function.Injective σ)
    (hσW : ∀ i' s, (cl (σ i') (s, 0)).1 ∉ W) (hf : Function.Injective f)
    (hτ₀ : ∀ i, (cl (f i) (τ₀ i, 0)).1 ∈ W) {N : ι ⊕ Fin m → ℕ}
    {d : ∀ β, Fin (N β + 1) → ℝ} (hd : ∀ β, StrictMono (d β)) (hd0 : ∀ β, d β 0 = 0)
    (hd1 : ∀ β, d β (Fin.last (N β)) = 1)
    (hD : ∀ β x, x ∈ range (d β) ↔
      (x ∈ Icc (0 : ℝ) 1 ∧ (cutOpenBand cl a f τ₀ β (x, 0)).1 ∈ W) ∨ x = 0 ∨ x = 1)
    {m' : ℕ} (e : Fin m' ≃ Σ β, Fin (N β)) :
    IsCutBandSystem W (fun i' => cl (σ i'))
      fun k => dividedPiece (cutOpenBand cl a f τ₀) d (e k) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have habs : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |s| ≤ 1 := fun hs => abs_le.2 hs
  have hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl := h.1.1
  have hemb := hc.2.2.2.1
  have hdisj : Disjoint (bandSet cl) (arcBandSet a) := h.1.2.2.2.2.2
  have hσf : ∀ i' i, σ i' ≠ f i := fun i' i hc' => hσW i' (τ₀ i) (hc' ▸ hτ₀ i)
  refine Skein.isCutBandSystem_dividedPiece (hc.reindex hσ) (fun i' s t ht hw => ?_)
    (h.isDividedBand_cutOpenBand hWb hcl ha hτ₀ hd hd0 hd1 hD) ?_ ?_ e
  · refine hσW i' s ?_
    rw [(hcl (σ i') (s, t) (abs_le.1 ht) hw).1 0 h0]
    exact hw
  · rintro (i | j) (i' | j') p hp p' hp' hpp
    · exact congrArg Sum.inl (hf (hemb (f i) (f i') _ _ _ _ (habs hp.2) (habs hp'.2) hpp).1)
    · exact (Set.disjoint_left.1 hdisj
        (show cl (f i) (τ₀ i + p.1, p.2) ∈ bandSet cl from ⟨f i, _, _, habs hp.2, rfl⟩)
        (mem_iUnion.2 ⟨j', p', hp', hpp.symm⟩)).elim
    · exact (Set.disjoint_left.1 hdisj
        (show cl (f i') (τ₀ i' + p'.1, p'.2) ∈ bandSet cl from ⟨f i', _, _, habs hp'.2, rfl⟩)
        (mem_iUnion.2 ⟨j, p, hp, hpp⟩)).elim
    · exact congrArg Sum.inr (h.1.2.2.2.1 j j' p hp p' hp' hpp).1
  · rintro (i | j)
    · rw [Set.disjoint_left]
      rintro x ⟨i', s, t, ht, rfl⟩ ⟨p, hp, hpx⟩
      exact hσf i' i (hemb (f i) (σ i') _ _ _ _ (habs hp.2) ht hpx).1.symm
    · refine hdisj.mono ?_ (subset_iUnion (fun j => a j '' bandRect) j)
      rintro x ⟨i', s, t, ht, rfl⟩
      exact ⟨σ i', s, t, ht, rfl⟩

/-- The kept closed bands and the pieces of the divided bands of a tangle sweep out the tangle,
when every closed band is kept or cut open. -/
theorem IsTangleParam.bandSystemSet_dividedPiece (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a j) p)
    {n' : ℕ} {σ : Fin n' → Fin n} (hσf : ∀ i, (∃ i', σ i' = i) ∨ ∃ i', f i' = i)
    (hτ₀ : ∀ i, (cl (f i) (τ₀ i, 0)).1 ∈ W) {N : ι ⊕ Fin m → ℕ}
    {d : ∀ β, Fin (N β + 1) → ℝ} (hd : ∀ β, StrictMono (d β)) (hd0 : ∀ β, d β 0 = 0)
    (hd1 : ∀ β, d β (Fin.last (N β)) = 1)
    (hD : ∀ β x, x ∈ range (d β) ↔
      (x ∈ Icc (0 : ℝ) 1 ∧ (cutOpenBand cl a f τ₀ β (x, 0)).1 ∈ W) ∨ x = 0 ∨ x = 1)
    {m' : ℕ} (e : Fin m' ≃ Σ β, Fin (N β)) :
    bandSystemSet (fun i' => cl (σ i')) (fun k => dividedPiece (cutOpenBand cl a f τ₀) d (e k)) =
      bandSystemSet cl a := by
  have habs : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |s| ≤ 1 := fun hs => abs_le.2 hs
  have hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl := h.1.1
  rw [bandSystemSet, bandSystemSet,
    arcBandSet_dividedPiece (h.isDividedBand_cutOpenBand hWb hcl ha hτ₀ hd hd0 hd1 hD) e]
  ext x
  constructor
  · rintro (⟨i', s, t, ht, rfl⟩ | hx)
    · exact Or.inl ⟨_, s, t, ht, rfl⟩
    · obtain ⟨β, p, hp, rfl⟩ := mem_iUnion.1 hx
      rcases β with i | j
      · exact Or.inl ⟨f i, _, _, habs hp.2, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
  · rintro (⟨i, s, t, ht, rfl⟩ | hx)
    · rcases hσf i with ⟨i', rfl⟩ | ⟨i', rfl⟩
      · exact Or.inl ⟨i', s, t, ht, rfl⟩
      · refine Or.inr (mem_iUnion.2 ⟨Sum.inl i', (Int.fract (s - τ₀ i'), t),
          ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 ht⟩, ?_⟩)
        change cl (f i') (τ₀ i' + Int.fract (s - τ₀ i'), t) = cl (f i') (s, t)
        have h1 : τ₀ i' + Int.fract (s - τ₀ i') = s + ((-⌊s - τ₀ i'⌋ : ℤ) : ℝ) := by
          rw [Int.fract]
          push_cast
          ring
        rw [h1, hc.apply_add_int]
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨Sum.inr j, hj⟩)

end Cut

/-- **The bands of a transverse tangle, cut at the wall.**  The bands of a tangle which crosses
the closed set `W` of interior points vertically and transversally are cut at their finitely
many crossings into a system of bands cut along `W`: the closed bands which do not meet `W` are
kept, every other band is divided at its crossings, and each piece is the band between two
consecutive division points, run through at constant speed (a closed band is cut open at one of
its crossings first, so with one crossing its one piece has both its ends on the same segment).
The pieces sweep out the same set; and an end of a piece over the boundary is an end of a band
of the tangle. -/
theorem exists_isCutBandSystem (hW : IsClosed W) (hWb : Disjoint W ((𝓡∂ 2).boundary S))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsVerticalCrossing (𝓡∂ 2) W (cl i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ W → IsVerticalCrossing (𝓡∂ 2) W (a j) p) :
    ∃ (n' m' : ℕ) (c : Fin n' → ℝ × ℝ → S × ℝ) (A : Fin m' → ℝ × ℝ → S × ℝ),
      IsCutBandSystem W c A ∧ bandSystemSet c A = bandSystemSet cl a ∧
      (∀ i', ∃ i, c i' = cl i) ∧
      (∀ k, ∃ (b : ℝ × ℝ → S × ℝ) (u v : ℝ),
        ((∃ i, b = cl i) ∨ ∃ j, b = a j ∧ 0 ≤ u ∧ v ≤ 1) ∧ u < v ∧
        ∀ p ∈ bandRect, A k p = b (u + p.1 * (v - u), p.2)) ∧
      ∀ k, ∀ t ∈ ({0, 1} : Set ℝ), (A k (t, 0)).1 ∈ (𝓡∂ 2).boundary S →
        ∃ j, ∃ t' ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, A k (t, s) = a j (t', s) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have habs : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |s| ≤ 1 := fun hs => abs_le.2 hs
  have hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl := h.1.1
  -- the closed bands that meet the wall, each with one of its crossings
  let X : Fin n → Prop := fun i => ∃ s, (cl i (s, 0)).1 ∈ W
  choose τ₀ hτ₀ using fun i : {i // X i} => i.2
  have hcross := h.isCrossingBand_cutOpenBand hWb hcl ha (f := Subtype.val) hτ₀
  choose N d hd hd0 hd1 hD using fun β => (hcross β).exists_strictMono_range hW
  have hdiv := h.isDividedBand_cutOpenBand hWb hcl ha hτ₀ hd hd0 hd1 hD
  let e₀ : Fin (Nat.card {i // ¬X i}) ≃ {i // ¬X i} := (Finite.equivFin _).symm
  let e : Fin (Nat.card (Σ β, Fin (N β))) ≃ Σ β, Fin (N β) := (Finite.equivFin _).symm
  refine ⟨_, _, fun i' => cl (e₀ i').1,
    fun k => dividedPiece (cutOpenBand cl a Subtype.val τ₀) d (e k),
    h.isCutBandSystem_dividedPiece hWb hcl ha (σ := fun i' => (e₀ i').1)
      (Subtype.val_injective.comp e₀.injective) (fun i' s hw => (e₀ i').2 ⟨s, hw⟩)
      Subtype.val_injective hτ₀ hd hd0 hd1 hD e,
    h.bandSystemSet_dividedPiece hWb hcl ha (σ := fun i' => (e₀ i').1) (fun i => ?_) hτ₀ hd hd0
      hd1 hD e, fun i' => ⟨_, rfl⟩, fun k => ?_, fun k t ht hbd => ?_⟩
  · by_cases hi : X i
    · exact Or.inr ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inl ⟨e₀.symm ⟨i, hi⟩, by rw [Equiv.apply_symm_apply]⟩
  · beta_reduce
    rcases e k with ⟨i | j, κ⟩
    · exact ⟨cl i.1, τ₀ i + d _ κ.castSucc, τ₀ i + d _ κ.succ, Or.inl ⟨_, rfl⟩,
        by linarith [(hdiv (Sum.inl i)).castSucc_lt_succ κ],
        fun p _ => dividedPiece_cutOpenBand_inl d i κ p⟩
    · exact ⟨a j, d _ κ.castSucc, d _ κ.succ, Or.inr ⟨j, rfl, (hdiv (Sum.inr j)).zero_le _,
        (hdiv (Sum.inr j)).le_one _⟩, (hdiv (Sum.inr j)).castSucc_lt_succ κ, fun p _ => rfl⟩
  · beta_reduce at hbd ⊢
    revert hbd
    rcases e k with ⟨i | j, κ⟩
    · intro hbd
      exfalso
      have hmem : pieceMap (d (Sum.inl i) κ.castSucc) (d (Sum.inl i) κ.succ) (t, 0) ∈ bandRect :=
        (hdiv (Sum.inl i)).pieceMap_mem κ (by
          rcases ht with rfl | rfl
          · exact ⟨⟨le_rfl, zero_le_one⟩, h0⟩
          · exact ⟨⟨zero_le_one, le_rfl⟩, h0⟩)
      exact Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
        (isInteriorPoint_prod_real_iff.1 (hc.2.2.2.2 i.1 _ _ (habs hmem.2))) hbd
    · intro hbd
      have hj := hdiv (Sum.inr j)
      have key : ∀ j' : Fin (N (Sum.inr j) + 1),
          (a j (d (Sum.inr j) j', 0)).1 ∈ (𝓡∂ 2).boundary S →
          d (Sum.inr j) j' ∈ ({0, 1} : Set ℝ) :=
        fun j' hb' => hj.eq_zero_or_eq_one _ (hj.mk_mem_bandRect j' h0) hb'
      rcases ht with rfl | rfl
      · have e1 : ∀ s, dividedPiece (cutOpenBand cl a Subtype.val τ₀) d ⟨Sum.inr j, κ⟩ (0, s) =
            a j (d (Sum.inr j) κ.castSucc, s) := fun s => bandPiece_zero _ _ _ _
        rw [e1] at hbd
        exact ⟨j, _, key _ hbd, fun s _ => e1 s⟩
      · have e1 : ∀ s, dividedPiece (cutOpenBand cl a Subtype.val τ₀) d ⟨Sum.inr j, κ⟩ (1, s) =
            a j (d (Sum.inr j) κ.succ, s) := fun s => bandPiece_one _ _ _ _
        rw [e1] at hbd
        exact ⟨j, _, key _ hbd, fun s _ => e1 s⟩

end Skein
