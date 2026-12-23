import Canon.Models.MobiusBand
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Convex

open Set Topology Manifold Module Filter
open scoped ContDiff

noncomputable section

namespace Canon.Models.MobiusBand

/-- The seam arc: the image of `{0} × ℝ`, the whole fibre over `t = 0`. Ours.
Witness: uncited. -/
def seam : Set Band := mk '' ({0} ×ˢ univ)

/-- Off the seam: the orientation of the square `(0, 1) × ℝ`, read in the chart at `x`, whose
coordinates differ from the square's by `deck ⌊t⌋`. Ours. Witness: uncited. -/
def orientOff (x : Band) :
    Orientation ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (Fin (finrank ℝ (ℝ × ℝ))) :=
  if Even ⌊(Quotient.out x).1⌋ then stdO else -stdO

/-- The fringe: tangent vectors pointing to increasing `t`, in every chart of the atlas. Ours.
Witness: uncited. -/
def fringeAt (x : Band) : Set (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) := {v | 0 < (v : ℝ × ℝ).1}

/-- A point lies on the seam iff its first coordinate is an integer. Ours. Witness: uncited. -/
theorem mk_mem_seam_iff (p : ℝ × ℝ) : mk p ∈ seam ↔ ∃ n : ℤ, p.1 = n := by
  constructor
  · rintro ⟨q, ⟨hq, -⟩, h⟩
    obtain ⟨n, rfl⟩ := mk_eq_mk.1 h
    exact ⟨n, by simp [deck, show q.1 = 0 from hq]⟩
  · rintro ⟨n, hn⟩
    exact ⟨deck (-n) p, ⟨by simp [deck, hn], trivial⟩,
      mk_eq_mk.2 ⟨n, by rw [deck_deck, neg_add_cancel, deck_zero]⟩⟩

/-- The seam is closed: its preimage is `ℤ × ℝ`. Ours. Witness: uncited. -/
theorem isClosed_seam : IsClosed seam := by
  have hq : IsQuotientMap mk := isQuotientMap_quotient_mk'
  refine hq.isClosed_preimage.1 ?_
  have : mk ⁻¹' seam = Prod.fst ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext p; simp only [mem_preimage, mk_mem_seam_iff, mem_range, eq_comm]
  rw [this]; exact Real.isClosed_range_intCast.preimage continuous_fst

/-- The band has no boundary point. Ours. Witness: uncited. -/
theorem notMem_boundary (x : Band) : x ∉ 𝓘(ℝ, ℝ × ℝ).boundary Band := by
  simp [ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- `(-1)^k stdO = (-1)^j stdO` iff `k` and `j` have the same parity. Ours. -/
theorem ite_orient_eq_iff (j k : ℤ) :
    ((if Even k then stdO else -stdO) = if Even j then stdO else -stdO) ↔ (Even k ↔ Even j) := by
  have h := Module.Ray.ne_neg_self stdO
  by_cases hk : Even k <;> by_cases hj : Even j <;> simp [hk, hj, h, h.symm]

/-- Off the seam the orientation is continuous: near `x₀`, the frame of the chart over the
open square containing `x₀` is positive everywhere or nowhere. Ours. Witness: uncited. -/
theorem exists_frame (x₀ : Band) (hx₀ : x₀ ∉ seam) : ∃ U ∈ 𝓝 x₀, ∃ _hU : ∀ x ∈ U, x ∉ seam,
    ∃ v : Fin (finrank ℝ (ℝ × ℝ)) → Band → TangentBundle 𝓘(ℝ, ℝ × ℝ) Band,
      (∀ i, ContinuousOn (v i) U) ∧ ∃ s : Bool, ∀ x (_hx : x ∈ U),
        ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
          (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧ (b.orientation = orientOff x ↔ s) := by
  set m := ⌊(Quotient.out x₀).1⌋ with hm
  have hnot : ∀ p ∈ strip (m + 1/2), mk p ∉ seam := by
    rintro p ⟨⟨h1, h2⟩, -⟩ hs
    obtain ⟨n, hn⟩ := (mk_mem_seam_iff p).1 hs
    rw [hn] at h1 h2
    have e1 : ((m : ℤ) : ℝ) < n := by linarith
    have e2 : ((n : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 e1; have := Int.cast_lt.1 e2; omega
  have hne : (Quotient.out x₀).1 ≠ m := fun h =>
    hx₀ (by rw [← Quotient.out_eq x₀]; exact (mk_mem_seam_iff _).2 ⟨m, h⟩)
  have hlo := Int.floor_le (Quotient.out x₀).1
  have hhi := Int.lt_floor_add_one (Quotient.out x₀).1
  have hsrc : x₀ ∈ (chart (m + 1/2)).source :=
    ⟨Quotient.out x₀, ⟨⟨by rw [← hm] at hlo; linarith [lt_of_le_of_ne hlo (Ne.symm hne)],
      by rw [← hm] at hhi; linarith⟩, trivial⟩, Quotient.out_eq x₀⟩
  refine ⟨(chart (m + 1/2)).source, (chart _).open_source.mem_nhds hsrc, ?_,
    fun i => frame (m + 1/2) (stdB i), fun i => continuousOn_frame _ _, decide (Even m),
    fun x hx => ?_⟩
  · rintro x ⟨p, hp, rfl⟩; exact hnot p hp
  obtain ⟨k, hk, b, hb, hbo⟩ := frame_basis (m + 1/2) hx
  refine ⟨b, hb, ?_⟩
  have ht : (chart (m + 1/2) x) ∈ strip (m + 1/2) := (chart (m + 1/2)).map_source hx
  have hfl : ⌊(chart (m + 1/2) x).1⌋ = m := by
    rw [Int.floor_eq_iff]; constructor <;> linarith [ht.1.1, ht.1.2]
  rw [hbo, orientOff]
  refine (ite_orient_eq_iff ⌊(Quotient.out x).1⌋ k).trans ?_
  rw [hk, Int.floor_add_intCast, hfl, Int.even_add]
  by_cases h1 : Even m <;> by_cases h2 : Even k <;> simp [h1, h2]

/-- The defining function of the seam on the source of `chart c`: `(chart c ·).1 - c`. Ours.
Witness: uncited. -/
def defFn (c : ℝ) (q : Band) : ℝ := (chart c q).1 - c

/-- `defFn c` is smooth on the source of `chart c`. Ours. Witness: uncited. -/
theorem contMDiffOn_defFn (c : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (defFn c) (chart c).source :=
  ((contDiff_fst.sub contDiff_const).contMDiff).comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (mem_range_self c)))

/-- The derivative of `defFn c` is the first projection at every point of the chart's source.
Ours. Witness: uncited. -/
theorem hasMFDerivAt_defFn (c : ℝ) {x : Band} (hx : x ∈ (chart c).source) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (defFn c) x (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  refine ⟨((chart c).continuousAt hx).fst.sub continuousAt_const, ?_⟩
  have hm : mk (chartAt (ℝ × ℝ) x x) = x := (chartAt (ℝ × ℝ) x).left_inv (mem_chart_source _ x)
  obtain ⟨n, -, hev⟩ := eventually_chart_mk c (p := chartAt (ℝ × ℝ) x x) (by rw [hm]; exact hx)
  change HasFDerivWithinAt (fun q => (chart c (mk q)).1 - c) _ (range 𝓘(ℝ, ℝ × ℝ))
    (chartAt (ℝ × ℝ) x x)
  rw [modelWithCornersSelf_coe, range_id]
  refine HasFDerivAt.hasFDerivWithinAt ?_
  refine ((hasFDerivAt_fst.add_const (n : ℝ)).sub_const c).congr_of_eventuallyEq ?_
  exact hev.mono fun q hq => by simp only [hq, deck]

/-- `mfderiv (defFn c) x = fst` on the chart's source. Ours. Witness: uncited. -/
theorem mfderiv_defFn (c : ℝ) {x : Band} (hx : x ∈ (chart c).source) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (defFn c) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
  (hasMFDerivAt_defFn c hx).mfderiv

/-- On the source of `chart n`, `n` an integer, the seam is the zero set of `defFn n`. Ours.
Witness: uncited. -/
theorem defFn_eq_zero_iff (n : ℤ) {x : Band} (hx : x ∈ (chart n).source) :
    defFn n x = 0 ↔ x ∈ seam := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [defFn, chart_mk _ hp, mk_mem_seam_iff, sub_eq_zero]
  refine ⟨fun h => ⟨n, h⟩, fun ⟨m, hm⟩ => ?_⟩
  have h1 := hp.1.1; have h2 := hp.1.2; rw [hm] at h1 h2
  have e1 : ((n - 1 : ℤ) : ℝ) < m := by push_cast; linarith
  have e2 : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_lt.1 e1; have := Int.cast_lt.1 e2
  rw [hm, show m = n by omega]

/-- Two-sidedness: a zero of `defFn c` is a limit of points on either side. Ours.
Witness: uncited. -/
theorem mem_closure_sides (c : ℝ) {x : Band} (hx : x ∈ (chart c).source) (hc : defFn c x = 0) :
    x ∈ closure {y | y ∈ (chart c).source ∧ 0 < defFn c y} ∧
      x ∈ closure {y | y ∈ (chart c).source ∧ defFn c y < 0} := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hp1 : p.1 = c := by rw [defFn, chart_mk _ hp, sub_eq_zero] at hc; exact hc
  let f : ℝ → Band := fun e => mk (p.1 + e, p.2)
  have hf : Continuous f := continuous_mk.comp (by fun_prop)
  have hf0 : f 0 = mk p := by simp [f]
  have hin : ∀ e, |e| < 1/2 → (p.1 + e, p.2) ∈ strip c := fun e he =>
    ⟨⟨by rw [hp1]; linarith [neg_abs_le e], by rw [hp1]; linarith [le_abs_self e]⟩, trivial⟩
  have hφ : ∀ e, |e| < 1/2 → defFn c (f e) = e := fun e he => by
    show (chart c (mk (p.1 + e, p.2))).1 - c = e
    rw [chart_mk _ (hin e he)]; simp [hp1]
  constructor
  · have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (1/2)) := by
      rw [closure_Ioo (by norm_num)]; norm_num
    rw [← hf0]
    refine map_mem_closure hf h0 fun e he => ?_
    have he' : |e| < 1/2 := by rw [abs_of_pos he.1]; exact he.2
    exact ⟨⟨_, hin e he', rfl⟩, by rw [hφ e he']; exact he.1⟩
  · have h0 : (0 : ℝ) ∈ closure (Ioo (-1/2 : ℝ) 0) := by
      rw [closure_Ioo (by norm_num)]; norm_num
    rw [← hf0]
    refine map_mem_closure hf h0 fun e he => ?_
    have he' : |e| < 1/2 := by rw [abs_of_neg he.2]; linarith [he.1]
    exact ⟨⟨_, hin e he', rfl⟩, by rw [hφ e he']; exact he.2⟩

/-- Clause (v) at a point of `chart n` off the seam: the orientation `(-1)^k stdO` of the frame
of `chart n` agrees with `orientOff` iff the point lies on the side `0 < defFn n` when `n` is
even, and on the other side when `n` is odd. Ours. Witness: uncited. -/
theorem reversal_iff (n k : ℤ) {x : Band} (hx : x ∈ (chart n).source) (hxs : x ∉ seam)
    (hk : (Quotient.out x).1 = (chart n x).1 + k) :
    ((if Even k then stdO else -stdO) = orientOff x) ↔
      (0 < defFn n x ↔ decide (Even n) = true) := by
  rw [orientOff]
  refine (ite_orient_eq_iff _ k).trans ?_
  have ht := ((chart n).map_source hx).1
  have hne : (chart n x).1 ≠ n := fun h =>
    hxs ((defFn_eq_zero_iff n hx).1 (by simp [defFn, h]))
  rw [hk, Int.floor_add_intCast]
  rcases lt_or_gt_of_ne hne with h | h
  · have hfl : ⌊(chart n x).1⌋ = n - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [ht.1]
    have hφ : ¬ 0 < defFn n x := by simp only [defFn]; linarith
    rw [hfl]
    by_cases h1 : Even n <;> by_cases h2 : Even k <;>
      simp [h1, h2, hφ, Int.even_add, ← Int.not_even_iff_odd]
  · have hfl : ⌊(chart n x).1⌋ = n := by
      rw [Int.floor_eq_iff]; constructor <;> linarith [ht.2]
    have hφ : 0 < defFn n x := by simp only [defFn]; linarith
    rw [hfl]
    by_cases h1 : Even n <;> by_cases h2 : Even k <;> simp [h1, h2, hφ, Int.even_add]

/-- Near every seam point a local defining function: `defFn n` on the source of `chart n`, with
the field's seven clauses for the seam, `orientOff` and `fringeAt` (the boundary clause holds
vacuously). Ours. Witness: uncited. -/
theorem exists_defining_function (x₀ : Band) (hx₀ : x₀ ∈ seam) : ∃ U ∈ 𝓝 x₀, ∃ φ : Band → ℝ,
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ φ U ∧
    (∀ x ∈ U, φ x = 0 ↔ x ∈ seam) ∧
    (∀ x ∈ U, x ∈ seam → mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ x ≠ 0) ∧
    (∀ x ∈ U, x ∈ seam →
      fringeAt x = {v | @LT.lt ℝ _ 0 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ x v)}) ∧
    (∃ v : Fin (finrank ℝ (ℝ × ℝ)) → Band → TangentBundle 𝓘(ℝ, ℝ × ℝ) Band,
      (∀ i, ContinuousOn (v i) U) ∧
      ∃ s : Bool, ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        (∀ i, (v i x).proj = x ∧ b i = (v i x).2) ∧
        ∀ _hx : x ∉ seam, (b.orientation = orientOff x ↔ (0 < φ x ↔ s))) ∧
    (∀ x ∈ U, x ∈ seam → x ∈ 𝓘(ℝ, ℝ × ℝ).boundary Band → False) ∧
    (∀ x ∈ U, x ∈ seam →
      x ∈ closure {y | y ∈ U ∧ 0 < φ y} ∧ x ∈ closure {y | y ∈ U ∧ φ y < 0}) := by
  obtain ⟨n, hn⟩ := (mk_mem_seam_iff (Quotient.out x₀)).1
    (by rw [show mk (Quotient.out x₀) = x₀ from Quotient.out_eq x₀]; exact hx₀)
  have hsrc : x₀ ∈ (chart n).source :=
    ⟨Quotient.out x₀, ⟨⟨by rw [hn]; linarith, by rw [hn]; linarith⟩, trivial⟩,
      Quotient.out_eq x₀⟩
  refine ⟨(chart n).source, (chart n).open_source.mem_nhds hsrc, defFn n, contMDiffOn_defFn n,
    fun x hx => defFn_eq_zero_iff n hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx _ h
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) ((mfderiv_defFn n hx).symm.trans h)
    simp only [ContinuousLinearMap.coe_fst'] at this
    exact one_ne_zero (α := ℝ) this
  · intro x hx _
    ext v; rw [mfderiv_defFn n hx]; rfl
  · refine ⟨fun i => frame n (stdB i), fun i => continuousOn_frame _ _, decide (Even n),
      fun x hx => ?_⟩
    obtain ⟨k, hk, b, hb, hbo⟩ := frame_basis n hx
    exact ⟨b, hb, fun hxs => by rw [hbo]; exact reversal_iff n k hx hxs hk⟩
  · intro x _ _ hb; exact notMem_boundary x hb
  · intro x hx hxs; exact mem_closure_sides n hx ((defFn_eq_zero_iff n hx).2 hxs)

/-- A point `(t, y)` with `|t| < 1/2` lies in the source of `chart 0`, which reads it back as
`(t, y)`. Ours. Witness: uncited. -/
theorem mk_mem_chart_zero {t : ℝ} (y : ℝ) (ht : |t| < 1/2) :
    mk (t, y) ∈ (chart 0).source ∧ chart 0 (mk (t, y)) = (t, y) := by
  have hs : (t, y) ∈ strip 0 :=
    ⟨⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, trivial⟩
  exact ⟨⟨(t, y), hs, rfl⟩, chart_mk 0 hs⟩

/-- A point `(t, y)` with `0 < |t| < 1/2` is off the seam. Ours. Witness: uncited. -/
theorem mk_notMem_seam {t : ℝ} (y : ℝ) (ht : |t| < 1/2) (ht0 : t ≠ 0) : mk (t, y) ∉ seam := by
  rw [mk_mem_seam_iff]
  rintro ⟨n, hn⟩
  have hn' : t = n := hn
  have e1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [neg_abs_le t]
  have e2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [le_abs_self t]
  have := Int.cast_lt.1 e1; have := Int.cast_lt.1 e2
  exact ht0 (by rw [hn', show n = 0 by omega, Int.cast_zero])

/-- The point `(0, y)` lies on the seam. Ours. Witness: uncited. -/
theorem mk_zero_mem_seam (y : ℝ) : mk (0, y) ∈ seam :=
  (mk_mem_seam_iff _).2 ⟨0, Int.cast_zero.symm⟩

/-- The frame of `chart 0` across the seam: at every point of its source off the seam it is a
basis whose orientation agrees with `orientOff` exactly on the side `0 < t` of the chart. Ours.
Witness: uncited. -/
theorem frame_zero_orientation_iff {x : Band} (hx : x ∈ (chart 0).source) (hxs : x ∉ seam) :
    ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      (∀ i, (frame 0 (stdB i) x).proj = x ∧ b i = (frame 0 (stdB i) x).2) ∧
      (b.orientation = orientOff x ↔ 0 < (chart 0 x).1) := by
  have hx' : x ∈ (chart ((0 : ℤ) : ℝ)).source := by rwa [Int.cast_zero]
  obtain ⟨k, hk, b, hb, hbo⟩ := frame_basis ((0 : ℤ) : ℝ) hx'
  refine ⟨b, by rwa [Int.cast_zero] at hb, ?_⟩
  rw [hbo]
  refine (reversal_iff 0 k hx' hxs hk).trans ?_
  simp only [defFn, Int.cast_zero, sub_zero, Even.zero, decide_true, iff_true]

/-- `lin j (lin k v) = lin (k + j) v`. Ours. Witness: uncited. -/
theorem lin_lin (j k : ℤ) (v : ℝ × ℝ) : lin j (lin k v) = lin (k + j) v := by
  rw [← ContinuousLinearMap.comp_apply, lin_comp]

/-- `lin 0` is the identity. Ours. Witness: uncited. -/
theorem lin_zero (v : ℝ × ℝ) : lin 0 v = v := by
  rw [lin_apply, zpow_zero, one_mul]

/-- `lin j` as a linear equivalence, with inverse `lin (-j)`. Ours. Witness: uncited. -/
def linEquiv (j : ℤ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  { (lin j).toLinearMap with
    invFun := lin (-j)
    left_inv := fun v => by
      change lin (-j) (lin j v) = v; rw [lin_lin, add_neg_cancel, lin_zero]
    right_inv := fun v => by
      change lin j (lin (-j) v) = v; rw [lin_lin, neg_add_cancel, lin_zero] }

/-- The tangent trivialization at `x₀`, on the fibre over a point `x` of its base, is `lin j`
for one integer `j`. Ours. Witness: uncited. -/
theorem triv_eq_lin (x₀ : Band) {x : Band} (hx : x ∈ (chartAt (ℝ × ℝ) x₀).source) :
    ∃ j : ℤ, ∀ z : TangentBundle 𝓘(ℝ, ℝ × ℝ) Band, z.proj = x →
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀ z).2 = lin j z.2 := by
  have hsrc : mk (chartAt (ℝ × ℝ) x x) ∈ (chart (Quotient.out x₀).1).source := by
    rw [show mk (chartAt (ℝ × ℝ) x x) = x from (chartAt (ℝ × ℝ) x).left_inv
      (mem_chart_source _ x)]
    exact hx
  obtain ⟨j, -, hev⟩ := eventually_chart_mk (Quotient.out x₀).1 hsrc
  refine ⟨j, ?_⟩
  rintro ⟨y, u⟩ rfl
  change fderivWithin ℝ (fun q => chart (Quotient.out x₀).1 (mk q))
    (range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) y y) u = lin j u
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    ((hasFDerivAt_deck j _).congr_of_eventuallyEq hev).fderiv]

/-- Near a point `x₀` of the source of `chart 0`, the frame of `chart 0` read in the tangent
trivialization at `x₀` is the constant `lin m`. Ours. Witness: uncited. -/
theorem eventually_triv_frame {x₀ : Band} (hx₀ : x₀ ∈ (chart 0).source) :
    ∃ m : ℤ, ∀ᶠ x in 𝓝 x₀, ∀ w : ℝ × ℝ,
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀ (frame 0 w x)).2 = lin m w := by
  have hm₀ : mk (chart 0 x₀) = x₀ := (chart 0).left_inv hx₀
  obtain ⟨m, -, hev⟩ := eventually_chart_mk (Quotient.out x₀).1 (p := chart 0 x₀)
    (by rw [hm₀]; exact mem_chart_source (ℝ × ℝ) x₀)
  have hc : ContinuousAt (chart 0) x₀ := (chart 0).continuousAt hx₀
  refine ⟨m, ?_⟩
  filter_upwards [(chart 0).open_source.mem_nhds hx₀, hc.preimage_mem_nhds hev,
    (chartAt (ℝ × ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx hx' hx₀' w
  obtain ⟨k, hk, hf⟩ := frame_eq 0 w hx
  have hmx : mk (chart 0 x) = x := (chart 0).left_inv hx
  have hsrc : mk (chartAt (ℝ × ℝ) x x) ∈ (chart (Quotient.out x₀).1).source := by
    rw [show mk (chartAt (ℝ × ℝ) x x) = x from (chartAt (ℝ × ℝ) x).left_inv
      (mem_chart_source _ x)]
    exact hx₀'
  obtain ⟨j, hj, hev'⟩ := eventually_chart_mk (Quotient.out x₀).1 hsrc
  have hjk : k + j = m := by
    refine deck_inj (p := chart 0 x) ?_
    rw [← deck_deck, ← hk, ← hj, ← hx', hmx,
      show mk (chartAt (ℝ × ℝ) x x) = x from (chartAt (ℝ × ℝ) x).left_inv (mem_chart_source _ x)]
  change fderivWithin ℝ (fun q => chart (Quotient.out x₀).1 (mk q))
    (range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x x) (frame 0 w x).2 = lin m w
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    ((hasFDerivAt_deck j _).congr_of_eventuallyEq hev').fderiv, hf,
    ← ContinuousLinearMap.comp_apply, lin_comp, hjk]

/-- The determinant in the basis `bk m` is continuous in the family of vectors. Ours.
Witness: uncited. -/
theorem continuous_bk_det (m : ℤ) :
    Continuous fun w : Fin (finrank ℝ (ℝ × ℝ)) → ℝ × ℝ => (bk m).det w := by
  have h : (fun w => (bk m).det w) = fun w => ((bk m).toMatrix w).det :=
    funext fun w => (bk m).det_apply w
  rw [h]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact (LinearMap.continuous_of_finiteDimensional ((bk m).coord i)).comp (continuous_apply j)

/-- Near a point `x₀` of the source of `chart 0`, a continuous frame `v` (a basis at each point
of `U`) is positive for the orientation of the frame of `chart 0` everywhere or nowhere on a
neighbourhood `W`: the orientation of `chart 0` does not change across the seam. Ours.
Witness: uncited. -/
theorem frame_zero_sign_const {x₀ : Band} (hx₀ : x₀ ∈ (chart 0).source) {U : Set Band}
    (hU : U ∈ 𝓝 x₀) (v : Fin (finrank ℝ (ℝ × ℝ)) → Band → TangentBundle 𝓘(ℝ, ℝ × ℝ) Band)
    (hv : ∀ i, ContinuousOn (v i) U)
    (hb : ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      ∀ i, (v i x).proj = x ∧ b i = (v i x).2) :
    ∃ W ∈ 𝓝 x₀, W ⊆ U ∧ W ⊆ (chart 0).source ∧ ∃ t : Prop, ∀ x ∈ W,
      ∀ b f : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        (∀ i, b i = (v i x).2) → (∀ i, f i = (frame 0 (stdB i) x).2) →
        (f.orientation = b.orientation ↔ t) := by
  obtain ⟨m, hm⟩ := eventually_triv_frame hx₀
  set e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀ with he
  set S := {x | x ∈ U ∧ x ∈ (chart 0).source ∧ x ∈ (chartAt (ℝ × ℝ) x₀).source ∧
    ∀ w, (e (frame 0 w x)).2 = lin m w} with hSdef
  have hS : S ∈ 𝓝 x₀ := by
    filter_upwards [hU, (chart 0).open_source.mem_nhds hx₀,
      (chartAt (ℝ × ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀), hm]
      with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hS' : (chart 0).symm ⁻¹' S ∈ 𝓝 (chart 0 x₀) :=
    ((chart 0).continuousAt_symm ((chart 0).map_source hx₀)).preimage_mem_nhds
      (by rwa [(chart 0).left_inv hx₀])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hS' ((chart 0).open_target.mem_nhds ((chart 0).map_source hx₀)))
  set W := (chart 0).symm '' Metric.ball (chart 0 x₀) r with hWdef
  have hWeq : W = (chart 0).source ∩ chart 0 ⁻¹' Metric.ball (chart 0 x₀) r :=
    (chart 0).symm_image_eq_source_inter_preimage fun p hp => (hball hp).2
  have hWS : W ⊆ S := by rintro _ ⟨p, hp, rfl⟩; exact (hball hp).1
  have hWn : W ∈ 𝓝 x₀ := by
    rw [hWeq]
    exact ((chart 0).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hx₀, Metric.mem_ball_self hr⟩
  have hWc : IsPreconnected W :=
    (convex_ball _ _).isPreconnected.image _
      ((chart 0).continuousOn_symm.mono fun p hp => (hball hp).2)
  have hproj : ∀ x ∈ U, ∀ i, (v i x).proj = x := fun x hx i => by
    obtain ⟨b, hb'⟩ := hb x hx; exact (hb' i).1
  let g : Band → ℝ := fun x => (bk m).det fun i => (e (v i x)).2
  have hg : ContinuousOn g W := by
    refine (continuous_bk_det m).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine continuous_snd.comp_continuousOn (e.continuousOn.comp
      ((hv i).mono fun y hy => (hWS hy).1) fun y hy => e.mem_source.2 ?_)
    rw [hproj y (hWS hy).1 i]
    exact (hWS hy).2.2.1
  have key : ∀ x ∈ W,
      ∀ b f : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        (∀ i, b i = (v i x).2) → (∀ i, f i = (frame 0 (stdB i) x).2) → f.det b = g x := by
    intro x hx b f hbv hf
    obtain ⟨hxU, -, hxc, hfr⟩ := hWS hx
    obtain ⟨j, hj⟩ := triv_eq_lin x₀ hxc
    let f' : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ) := f
    let b' : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ) := b
    have hmap : f'.map (linEquiv j) = bk m := Basis.eq_of_apply_eq fun i => by
      rw [Basis.map_apply, bk_apply]
      change lin j (f i) = lin m (stdB i)
      rw [hf i, ← hj (frame 0 (stdB i) x) rfl, hfr]
    have h1 : f'.det b' = (f'.map (linEquiv j)).det (linEquiv j ∘ b') := by
      rw [Basis.det_map]
      congr 1
      funext i
      exact ((linEquiv j).symm_apply_apply (b' i)).symm
    change f'.det b' = g x
    rw [h1, hmap]
    congr 1
    funext i
    change lin j (b i) = (e (v i x)).2
    rw [hbv i, hj (v i x) (hproj x hxU i)]
  have hnz : ∀ y ∈ W, g y ≠ 0 := fun y hy => by
    obtain ⟨b', hb'⟩ := hb y (hWS hy).1
    obtain ⟨-, -, f', hf', -⟩ := frame_basis 0 (hWS hy).2.1
    rw [← key y hy b' f' (fun i => (hb' i).2) (fun i => (hf' i).2)]
    exact (f'.isUnit_det b').ne_zero
  have hx₀W : x₀ ∈ W := mem_of_mem_nhds hWn
  refine ⟨W, hWn, fun x hx => (hWS hx).1, fun x hx => (hWS hx).2.1, 0 < g x₀,
    fun x hx b f hbv hf => ?_⟩
  rw [Basis.orientation_eq_iff_det_pos, key x hx b f hbv hf]
  rcases lt_or_gt_of_ne (hnz x hx) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hnz x₀ hx₀W) with h2 | h2
  · exact iff_of_false (by linarith) (by linarith)
  · obtain ⟨z, hz, hz0⟩ := hWc.intermediate_value hx hx₀W hg ⟨h1.le, h2.le⟩
    exact absurd hz0 (hnz z hz)
  · obtain ⟨z, hz, hz0⟩ := hWc.intermediate_value hx₀W hx hg ⟨h2.le, h1.le⟩
    exact absurd hz0 (hnz z hz)
  · exact iff_of_true h1 h2

/-- At a point of the band, an orientation of the tangent plane is `-O` iff it is not `O`. Ours.
Witness: uncited. -/
theorem orientation_eq_neg_iff {x : Band}
    (o O : Orientation ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (Fin (finrank ℝ (ℝ × ℝ)))) :
    o = -O ↔ ¬ o = O := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
    inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))
  refine ⟨fun h h' => Module.Ray.ne_neg_self O (h'.symm.trans h), fun h => ?_⟩
  exact (Orientation.eq_or_eq_neg o O (Fintype.card_fin _)).resolve_left h

/-- At a point of the band, an orientation of the tangent plane is `O` iff it is not `-O`. Ours.
Witness: uncited. -/
theorem orientation_eq_iff_not_neg {x : Band}
    (o O : Orientation ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (Fin (finrank ℝ (ℝ × ℝ)))) :
    o = O ↔ ¬ o = -O := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :=
    inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))
  refine ⟨fun h h' => Module.Ray.ne_neg_self O (h.symm.trans h'), fun h => ?_⟩
  exact (Orientation.eq_or_eq_neg o O (Fintype.card_fin _)).resolve_right h

/-- Three orientations `o`, `φ`, `β` of one tangent plane: `o = φ` iff `β = o` and `φ = β` are
both true or both false. Ours. Witness: uncited. -/
theorem orientation_eq_iff_iff {x : Band}
    (o φ β : Orientation ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (Fin (finrank ℝ (ℝ × ℝ)))) :
    o = φ ↔ (β = o ↔ φ = β) := by
  by_cases h : β = o
  · subst h; exact ⟨fun h' => iff_of_true rfl h'.symm, fun h' => (h'.1 rfl).symm⟩
  · have hβ : β = -o := (orientation_eq_neg_iff β o).2 h
    subst hβ
    rw [iff_false_intro h, false_iff, orientation_eq_neg_iff, not_not, eq_comm]

/-- Near a point `x₀` of the source of `chart c`, the frame of `chart c` read in the tangent
trivialization at `x₀` is the constant `lin m` (`eventually_triv_frame` at any chart). Ours.
Witness: uncited. -/
theorem eventually_triv_frame_at (c : ℝ) {x₀ : Band} (hx₀ : x₀ ∈ (chart c).source) :
    ∃ m : ℤ, ∀ᶠ x in 𝓝 x₀, ∀ w : ℝ × ℝ,
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀ (frame c w x)).2 = lin m w := by
  have hm₀ : mk (chart c x₀) = x₀ := (chart c).left_inv hx₀
  obtain ⟨m, -, hev⟩ := eventually_chart_mk (Quotient.out x₀).1 (p := chart c x₀)
    (by rw [hm₀]; exact mem_chart_source (ℝ × ℝ) x₀)
  have hc : ContinuousAt (chart c) x₀ := (chart c).continuousAt hx₀
  refine ⟨m, ?_⟩
  filter_upwards [(chart c).open_source.mem_nhds hx₀, hc.preimage_mem_nhds hev,
    (chartAt (ℝ × ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx hx' hx₀' w
  obtain ⟨k, hk, hf⟩ := frame_eq c w hx
  have hmx : mk (chart c x) = x := (chart c).left_inv hx
  have hsrc : mk (chartAt (ℝ × ℝ) x x) ∈ (chart (Quotient.out x₀).1).source := by
    rw [show mk (chartAt (ℝ × ℝ) x x) = x from (chartAt (ℝ × ℝ) x).left_inv
      (mem_chart_source _ x)]
    exact hx₀'
  obtain ⟨j, hj, hev'⟩ := eventually_chart_mk (Quotient.out x₀).1 hsrc
  have hjk : k + j = m := by
    refine deck_inj (p := chart c x) ?_
    rw [← deck_deck, ← hk, ← hj, ← hx', hmx,
      show mk (chartAt (ℝ × ℝ) x x) = x from (chartAt (ℝ × ℝ) x).left_inv (mem_chart_source _ x)]
  change fderivWithin ℝ (fun q => chart (Quotient.out x₀).1 (mk q))
    (range 𝓘(ℝ, ℝ × ℝ)) (chartAt (ℝ × ℝ) x x) (frame c w x).2 = lin m w
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    ((hasFDerivAt_deck j _).congr_of_eventuallyEq hev').fderiv, hf,
    ← ContinuousLinearMap.comp_apply, lin_comp, hjk]

/-- Near a point `x₀` of the source of `chart c`, a continuous frame `v` (a basis at each point
of `U`) is positive for the orientation of the frame of `chart c` everywhere or nowhere on a
neighbourhood `W` (`frame_zero_sign_const` at any chart). Ours. Witness: uncited. -/
theorem frame_sign_const (c : ℝ) {x₀ : Band} (hx₀ : x₀ ∈ (chart c).source) {U : Set Band}
    (hU : U ∈ 𝓝 x₀) (v : Fin (finrank ℝ (ℝ × ℝ)) → Band → TangentBundle 𝓘(ℝ, ℝ × ℝ) Band)
    (hv : ∀ i, ContinuousOn (v i) U)
    (hb : ∀ x ∈ U, ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
      ∀ i, (v i x).proj = x ∧ b i = (v i x).2) :
    ∃ W ∈ 𝓝 x₀, W ⊆ U ∧ W ⊆ (chart c).source ∧ ∃ t : Prop, ∀ x ∈ W,
      ∀ b f : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        (∀ i, b i = (v i x).2) → (∀ i, f i = (frame c (stdB i) x).2) →
        (f.orientation = b.orientation ↔ t) := by
  obtain ⟨m, hm⟩ := eventually_triv_frame_at c hx₀
  set e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀ with he
  set S := {x | x ∈ U ∧ x ∈ (chart c).source ∧ x ∈ (chartAt (ℝ × ℝ) x₀).source ∧
    ∀ w, (e (frame c w x)).2 = lin m w} with hSdef
  have hS : S ∈ 𝓝 x₀ := by
    filter_upwards [hU, (chart c).open_source.mem_nhds hx₀,
      (chartAt (ℝ × ℝ) x₀).open_source.mem_nhds (mem_chart_source _ x₀), hm]
      with x h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hS' : (chart c).symm ⁻¹' S ∈ 𝓝 (chart c x₀) :=
    ((chart c).continuousAt_symm ((chart c).map_source hx₀)).preimage_mem_nhds
      (by rwa [(chart c).left_inv hx₀])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hS' ((chart c).open_target.mem_nhds ((chart c).map_source hx₀)))
  set W := (chart c).symm '' Metric.ball (chart c x₀) r with hWdef
  have hWeq : W = (chart c).source ∩ chart c ⁻¹' Metric.ball (chart c x₀) r :=
    (chart c).symm_image_eq_source_inter_preimage fun p hp => (hball hp).2
  have hWS : W ⊆ S := by rintro _ ⟨p, hp, rfl⟩; exact (hball hp).1
  have hWn : W ∈ 𝓝 x₀ := by
    rw [hWeq]
    exact ((chart c).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hx₀, Metric.mem_ball_self hr⟩
  have hWc : IsPreconnected W :=
    (convex_ball _ _).isPreconnected.image _
      ((chart c).continuousOn_symm.mono fun p hp => (hball hp).2)
  have hproj : ∀ x ∈ U, ∀ i, (v i x).proj = x := fun x hx i => by
    obtain ⟨b, hb'⟩ := hb x hx; exact (hb' i).1
  let g : Band → ℝ := fun x => (bk m).det fun i => (e (v i x)).2
  have hg : ContinuousOn g W := by
    refine (continuous_bk_det m).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    refine continuous_snd.comp_continuousOn (e.continuousOn.comp
      ((hv i).mono fun y hy => (hWS hy).1) fun y hy => e.mem_source.2 ?_)
    rw [hproj y (hWS hy).1 i]
    exact (hWS hy).2.2.1
  have key : ∀ x ∈ W,
      ∀ b f : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        (∀ i, b i = (v i x).2) → (∀ i, f i = (frame c (stdB i) x).2) → f.det b = g x := by
    intro x hx b f hbv hf
    obtain ⟨hxU, -, hxc, hfr⟩ := hWS hx
    obtain ⟨j, hj⟩ := triv_eq_lin x₀ hxc
    let f' : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ) := f
    let b' : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ) := b
    have hmap : f'.map (linEquiv j) = bk m := Basis.eq_of_apply_eq fun i => by
      rw [Basis.map_apply, bk_apply]
      change lin j (f i) = lin m (stdB i)
      rw [hf i, ← hj (frame c (stdB i) x) rfl, hfr]
    have h1 : f'.det b' = (f'.map (linEquiv j)).det (linEquiv j ∘ b') := by
      rw [Basis.det_map]
      congr 1
      funext i
      exact ((linEquiv j).symm_apply_apply (b' i)).symm
    change f'.det b' = g x
    rw [h1, hmap]
    congr 1
    funext i
    change lin j (b i) = (e (v i x)).2
    rw [hbv i, hj (v i x) (hproj x hxU i)]
  have hnz : ∀ y ∈ W, g y ≠ 0 := fun y hy => by
    obtain ⟨b', hb'⟩ := hb y (hWS hy).1
    obtain ⟨-, -, f', hf', -⟩ := frame_basis c (hWS hy).2.1
    rw [← key y hy b' f' (fun i => (hb' i).2) (fun i => (hf' i).2)]
    exact (f'.isUnit_det b').ne_zero
  have hx₀W : x₀ ∈ W := mem_of_mem_nhds hWn
  refine ⟨W, hWn, fun x hx => (hWS hx).1, fun x hx => (hWS hx).2.1, 0 < g x₀,
    fun x hx b f hbv hf => ?_⟩
  rw [Basis.orientation_eq_iff_det_pos, key x hx b f hbv hf]
  rcases lt_or_gt_of_ne (hnz x hx) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hnz x₀ hx₀W) with h2 | h2
  · exact iff_of_false (by linarith) (by linarith)
  · obtain ⟨z, hz, hz0⟩ := hWc.intermediate_value hx hx₀W hg ⟨h1.le, h2.le⟩
    exact absurd hz0 (hnz z hz)
  · obtain ⟨z, hz, hz0⟩ := hWc.intermediate_value hx₀W hx hg ⟨h2.le, h1.le⟩
    exact absurd hz0 (hnz z hz)
  · exact iff_of_true h1 h2

/-- Every point `p` of the plane has an index `k` with `(Quotient.out (mk p)).1 = p.1 + k`. Ours.
Witness: uncited. -/
theorem exists_index (p : ℝ × ℝ) : ∃ k : ℤ, (Quotient.out (mk p)).1 = p.1 + k := by
  obtain ⟨n, hn⟩ := mk_eq_mk.1 (show mk p = mk (Quotient.out (mk p)) from
    (Quotient.out_eq (mk p)).symm)
  exact ⟨n, by rw [hn]; rfl⟩

end Canon.Models.MobiusBand

namespace Canon.Models.MobiusBand

/-- The core of the band: the image of `ℝ × {0}`. Ours. Witness: uncited. -/
def core : Set Band := mk '' (univ ×ˢ {0})

/-- A point lies on the core iff its second coordinate is `0`. Ours. Witness: uncited. -/
theorem mk_mem_core_iff (p : ℝ × ℝ) : mk p ∈ core ↔ p.2 = 0 := by
  constructor
  · rintro ⟨q, ⟨-, hq⟩, h⟩
    obtain ⟨n, rfl⟩ := mk_eq_mk.1 h
    simp only [deck, show q.2 = 0 from hq, mul_zero]
  · intro h
    exact ⟨p, ⟨trivial, h⟩, rfl⟩

/-- The core is closed: its preimage is `ℝ × {0}`. Ours. Witness: uncited. -/
theorem isClosed_core : IsClosed core := by
  have hq : IsQuotientMap mk := isQuotientMap_quotient_mk'
  refine hq.isClosed_preimage.1 ?_
  have : mk ⁻¹' core = Prod.snd ⁻¹' {0} := by
    ext p
    simp only [mem_preimage, mk_mem_core_iff, mem_singleton_iff]
  rw [this]
  exact isClosed_singleton.preimage continuous_snd

/-- The core is connected: the image of the line `ℝ × {0}`. Ours. Witness: uncited. -/
theorem isConnected_core : IsConnected core :=
  (isConnected_univ.prod isConnected_singleton).image mk continuous_mk.continuousOn

/-- The core is compact: it is the image of the segment `[0, 1] × {0}`. Ours.
Witness: uncited. -/
theorem isCompact_core : IsCompact core := by
  have h : core = mk '' (Icc 0 1 ×ˢ {0}) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) Subset.rfl))
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    refine ⟨deck (-⌊p.1⌋) p, ⟨⟨?_, ?_⟩, ?_⟩, (mk_eq_mk.2 ⟨-⌊p.1⌋, rfl⟩).symm⟩
    · simp only [deck, Int.cast_neg]
      linarith [Int.floor_le p.1]
    · simp only [deck, Int.cast_neg]
      linarith [Int.lt_floor_add_one p.1]
    · simp only [deck, show p.2 = 0 from hp, mul_zero, mem_singleton_iff]
  rw [h]
  exact (isCompact_Icc.prod isCompact_singleton).image continuous_mk

/-- The chart at `mk p`, read through `mk`, is near `p` a deck map `deck k`; so it has derivative
`lin k` at `p`. Ours. Witness: uncited. -/
theorem hasFDerivAt_chartAt_mk (p : ℝ × ℝ) : ∃ k : ℤ,
    chartAt (ℝ × ℝ) (mk p) (mk p) = deck k p ∧
      HasFDerivAt (fun q => chartAt (ℝ × ℝ) (mk p) (mk q)) (lin k) p := by
  obtain ⟨k, hk, hev⟩ := eventually_chart_mk (Quotient.out (mk p)).1 (p := p)
    (mem_chart_source (ℝ × ℝ) (mk p))
  exact ⟨k, hk, (hasFDerivAt_deck k p).congr_of_eventuallyEq hev⟩

/-- The normal at `p`: the vector `(0, 1)` at `p`, read in the chart at `mk p` (the tangent space
of the band at `mk p` is `ℝ × ℝ` in that chart). Ours. Witness: uncited. -/
def nrm (p : ℝ × ℝ) : ℝ × ℝ := fderiv ℝ (fun q => chartAt (ℝ × ℝ) (mk p) (mk q)) p (0, 1)

/-- `nrm p = lin k (0, 1)`, `k` the deck index of the chart at `mk p` at `p`. Ours.
Witness: uncited. -/
theorem nrm_eq (p : ℝ × ℝ) : ∃ k : ℤ,
    chartAt (ℝ × ℝ) (mk p) (mk p) = deck k p ∧ nrm p = lin k (0, 1) := by
  obtain ⟨k, hk, hd⟩ := hasFDerivAt_chartAt_mk p
  exact ⟨k, hk, by rw [nrm, hd.fderiv]⟩

/-- The deck map `(t, y) ↦ (t + 1, -y)` reverses the normal: `mk (deck 1 p) = mk p`, and the
normal at `deck 1 p` is minus the normal at `p`. Ours. Witness: uncited. -/
theorem nrm_deck_one (p : ℝ × ℝ) : nrm (deck 1 p) = -nrm p := by
  obtain ⟨k, hk, hn⟩ := nrm_eq p
  obtain ⟨j, hj, hn'⟩ := nrm_eq (deck 1 p)
  have he : mk (deck 1 p) = mk p := (mk_eq_mk.2 ⟨1, rfl⟩).symm
  have hjk : 1 + j = k := by
    refine deck_inj (p := p) ?_
    rw [← deck_deck, ← hj, ← hk, he]
  rw [hn, hn', lin_apply, lin_apply, ← hjk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one,
    Prod.neg_mk, neg_zero]
  ring_nf

/-- The manifold derivative of a real function `φ` on the band at `x`, typed as a linear form on
`ℝ × ℝ` (the tangent space of the band in the chart at `x`). Ours. Witness: uncited. -/
def mder (φ : Band → ℝ) (x : Band) : (ℝ × ℝ) →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ x

/-- Chain rule through `mk`: where `φ` is differentiable at `mk p`, its pull-back `φ ∘ mk` has at
`p` the derivative `mder φ (mk p) ∘ lin k`, `k` the deck index of `nrm p`. Ours.
Witness: uncited. -/
theorem hasFDerivAt_comp_mk {φ : Band → ℝ} {p : ℝ × ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ (mk p)) : ∃ k : ℤ, nrm p = lin k (0, 1) ∧
      HasFDerivAt (fun q => φ (mk q)) ((mder φ (mk p)).comp (lin k)) p := by
  obtain ⟨k, -, hG⟩ := hasFDerivAt_chartAt_mk p
  obtain ⟨-, hd⟩ := hφ.hasMFDerivAt
  change HasFDerivWithinAt (fun q => φ (mk q)) _ (range 𝓘(ℝ, ℝ × ℝ))
    (chartAt (ℝ × ℝ) (mk p) (mk p)) at hd
  rw [modelWithCornersSelf_coe, range_id] at hd
  have hd' : HasFDerivAt (fun q => φ (mk q)) (mder φ (mk p))
      (chartAt (ℝ × ℝ) (mk p) (mk p)) := hasFDerivWithinAt_univ.1 hd
  refine ⟨k, by rw [nrm, hG.fderiv], (hd'.comp p hG).congr_of_eventuallyEq ?_⟩
  filter_upwards [continuous_mk.continuousAt.preimage_mem_nhds
    ((chartAt (ℝ × ℝ) (mk p)).open_source.mem_nhds (mem_chart_source _ (mk p)))] with q hq
  change φ (mk q) = φ (mk (chartAt (ℝ × ℝ) (mk p) (mk q)))
  rw [show mk (chartAt (ℝ × ℝ) (mk p) (mk q)) = mk q from (chartAt (ℝ × ℝ) (mk p)).left_inv hq]

/-- Where `φ` is smooth at `mk p`, its pull-back `φ ∘ mk` is smooth at `p`. Ours.
Witness: uncited. -/
theorem contDiffAt_comp_mk {φ : Band → ℝ} {p : ℝ × ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ φ (mk p)) :
    ContDiffAt ℝ ∞ (fun q => φ (mk q)) p := by
  obtain ⟨k, -, hev⟩ := eventually_chart_mk (Quotient.out (mk p)).1 (p := p)
    (mem_chart_source (ℝ × ℝ) (mk p))
  obtain ⟨-, hd⟩ := contMDiffAt_iff.1 hφ
  change ContDiffWithinAt ℝ ∞ (fun q => φ (mk q)) (range 𝓘(ℝ, ℝ × ℝ))
    (chartAt (ℝ × ℝ) (mk p) (mk p)) at hd
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hd
  have hG : ContDiffAt ℝ ∞ (fun q => chartAt (ℝ × ℝ) (mk p) (mk q)) p :=
    (contDiff_deck k).contDiffAt.congr_of_eventuallyEq hev
  refine (hd.comp p hG).congr_of_eventuallyEq ?_
  filter_upwards [continuous_mk.continuousAt.preimage_mem_nhds
    ((chartAt (ℝ × ℝ) (mk p)).open_source.mem_nhds (mem_chart_source _ (mk p)))] with q hq
  change φ (mk q) = φ (mk (chartAt (ℝ × ℝ) (mk p) (mk q)))
  rw [show mk (chartAt (ℝ × ℝ) (mk p) (mk q)) = mk q from (chartAt (ℝ × ℝ) (mk p)).left_inv hq]

/-- A non-zero linear form on `ℝ × ℝ` stays non-zero after `lin k`, an isomorphism. Ours.
Witness: uncited. -/
theorem comp_lin_ne_zero {L : (ℝ × ℝ) →L[ℝ] ℝ} (hL : L ≠ 0) (k : ℤ) : L.comp (lin k) ≠ 0 := by
  intro h
  refine hL (ContinuousLinearMap.ext fun v => ?_)
  show L v = 0
  rw [← lin_zero v, ← neg_add_cancel k, ← lin_lin, ← ContinuousLinearMap.comp_apply L (lin k), h]
  rfl

/-- The normal derivative at a zero of a line: if `f` has derivative `L ≠ 0` at `p` and vanishes
on the horizontal line through `p` near `p`, then `L (0, 1) ≠ 0`. Ours. Witness: uncited. -/
theorem normal_ne_zero {f : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) (hz : ∀ᶠ t in 𝓝 p.1, f (t, p.2) = 0) (hL : L ≠ 0) :
    L (0, 1) ≠ 0 := by
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h1 : HasDerivAt (fun t => f (t, p.2)) (L (1, 0)) p.1 := hf.comp_hasDerivAt p.1 hl
  have h0 : HasDerivAt (fun t => f (t, p.2)) 0 p.1 :=
    (hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq hz
  have e : L (1, 0) = 0 := h1.unique h0
  intro h
  refine hL (ContinuousLinearMap.ext fun v => ?_)
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
        mul_zero, add_zero, zero_add]
  show L v = 0
  rw [hv, map_add, map_smul, map_smul, e, h, smul_zero, smul_zero, add_zero]

/-- A function on the plane invariant under `deck 1` has, at `deck 1 p`, minus its derivative at
`p` in the direction `(0, 1)`. Ours. Witness: uncited. -/
theorem fderiv_deck_one_normal {F : ℝ × ℝ → ℝ} (hF : ∀ q, F (deck 1 q) = F q) {p : ℝ × ℝ}
    (hd : DifferentiableAt ℝ F (deck 1 p)) :
    fderiv ℝ F (deck 1 p) (0, 1) = -fderiv ℝ F p (0, 1) := by
  have h : HasFDerivAt F ((fderiv ℝ F (deck 1 p)).comp (lin 1)) p := by
    have h' := hd.hasFDerivAt.comp p (hasFDerivAt_deck 1 p)
    rwa [show F ∘ deck 1 = F from funext hF] at h'
  have e : ((0 : ℝ), (-1 : ℝ) ^ (1 : ℤ) * 1) = -((0 : ℝ), (1 : ℝ)) := by
    rw [Prod.neg_mk, neg_zero, zpow_one, mul_one]
  rw [h.fderiv, ContinuousLinearMap.comp_apply, lin_apply, e, map_neg, neg_neg]

/-- The normal derivative of a function `φ` on the band at `p`: the derivative of `φ ∘ mk` at `p`
in the direction `(0, 1)`. Ours. Witness: uncited. -/
def nder (φ : Band → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ (fun q => φ (mk q)) p (0, 1)

/-- Where `φ` is differentiable at `mk p`, `nder φ p` is its manifold derivative at `mk p` on the
normal `nrm p`. Ours. Witness: uncited. -/
theorem nder_eq {φ : Band → ℝ} {p : ℝ × ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ (mk p)) :
    nder φ p = mder φ (mk p) (nrm p) := by
  obtain ⟨k, hn, hF⟩ := hasFDerivAt_comp_mk hφ
  rw [nder, hF.fderiv, ContinuousLinearMap.comp_apply, hn]

/-- Where `φ` is differentiable at `mk p` with non-zero derivative and vanishes on the horizontal
line through `p` near `p`, its normal derivative at `p` is non-zero. Ours. Witness: uncited. -/
theorem nder_ne_zero {φ : Band → ℝ} {p : ℝ × ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ (mk p))
    (hL : mder φ (mk p) ≠ 0)
    (hz : ∀ᶠ t in 𝓝 p.1, φ (mk (t, p.2)) = 0) : nder φ p ≠ 0 := by
  obtain ⟨k, -, hF⟩ := hasFDerivAt_comp_mk hφ
  rw [nder, hF.fderiv]
  exact normal_ne_zero hF hz (comp_lin_ne_zero hL k)

/-- The deck map `(t, y) ↦ (t + 1, -y)` reverses the normal derivative: where `φ` is
differentiable at `mk p`, `nder φ (deck 1 p) = -nder φ p`. Ours. Witness: uncited. -/
theorem nder_deck_one {φ : Band → ℝ} {p : ℝ × ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ (mk p)) : nder φ (deck 1 p) = -nder φ p := by
  have he : mk (deck 1 p) = mk p := (mk_eq_mk.2 ⟨1, rfl⟩).symm
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ (mk (deck 1 p)) := by rw [he]; exact hφ
  obtain ⟨k, -, hF⟩ := hasFDerivAt_comp_mk h1
  exact fderiv_deck_one_normal (fun q => congrArg φ (mk_eq_mk.2 ⟨1, rfl⟩).symm) hF.differentiableAt

/-- Where `φ` is smooth at `mk p`, its normal derivative is continuous at `p`. Ours.
Witness: uncited. -/
theorem continuousAt_nder {φ : Band → ℝ} {p : ℝ × ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ φ (mk p)) : ContinuousAt (nder φ) p :=
  ((contDiffAt_comp_mk hφ).continuousAt_fderiv
    (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).clm_apply continuousAt_const

/-- The sign lemma: no locally constant choice `s` of one of two signs on `ℝ` (here `s t` true
for `+1`) is reversed by `t ↦ t + 1`: `ℝ` is connected. Ours. Witness: uncited. -/
theorem not_exists_locallyConstant_antiperiodic :
    ¬ ∃ s : ℝ → Prop, (∀ t₀, ∀ᶠ t in 𝓝 t₀, (s t ↔ s t₀)) ∧ ∀ t, (s (t + 1) ↔ ¬ s t) := by
  rintro ⟨s, hloc, hflip⟩
  have hAo : IsOpen {t | s t} :=
    isOpen_iff_mem_nhds.2 fun t₀ h => (hloc t₀).mono fun _ ht => ht.2 h
  have hAc : IsClosed {t | s t} := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t₀ h =>
    (hloc t₀).mono fun _ ht h' => h (ht.1 h'))
  rcases isClopen_iff.1 ⟨hAc, hAo⟩ with h | h
  · have h0 : (0 : ℝ) ∉ {t | s t} := by rw [h]; exact notMem_empty 0
    have h1 : (0 + 1 : ℝ) ∉ {t | s t} := by rw [h]; exact notMem_empty _
    exact h1 ((hflip 0).2 h0)
  · have h0 : (0 : ℝ) ∈ {t | s t} := by rw [h]; exact mem_univ 0
    have h1 : (0 + 1 : ℝ) ∈ {t | s t} := by rw [h]; exact mem_univ _
    exact (hflip 0).1 h1 h0

/-- The sign lemma with values in `ℤˣ = {±1}`: no locally constant `s : ℝ → ℤˣ` (near every
`t₀` equal to `s t₀`) has `s (t + 1) = -s t`. Ours. Witness: uncited. -/
theorem not_exists_locallyConstant_units_antiperiodic :
    ¬ ∃ s : ℝ → ℤˣ, (∀ t₀, ∀ᶠ t in 𝓝 t₀, s t = s t₀) ∧ ∀ t, s (t + 1) = -s t := by
  rintro ⟨s, hs, h⟩
  refine not_exists_locallyConstant_antiperiodic ⟨fun t => s t = 1, fun t₀ => ?_, fun t => ?_⟩
  · filter_upwards [hs t₀] with t ht
    rw [ht]
  · show s (t + 1) = 1 ↔ ¬ s t = 1
    rw [h t]
    rcases Int.units_eq_one_or (s t) with e | e <;> rw [e] <;> decide

end Canon.Models.MobiusBand
