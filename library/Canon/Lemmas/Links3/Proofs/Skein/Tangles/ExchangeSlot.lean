import Canon.Lemmas.Links2.Proofs.StatedTangle.EdgeOutlet
import Canon.Lemmas.Links2.Proofs.StatedTangle.TripleOutlet
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ExchangeCurves
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ExchangeHeights
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.RunningCores

/-!
# The slot of an exchange of states

After a change of heights the standard pictures of an exchange of states at the boundary of a
surface lie in one slanted plane.  There is a slot at the boundary edge whose coordinates bring
their lines into the position of a boundary triple.

## Main definitions and results

* `Published3.Links.Tangles.slantFrame`: the framed points of the slanted plane.
* `Published3.Links.Tangles.StandsOver.exists_crossFrame_iff`: the framed points of moved bands.
* `Published3.Links.Tangles.exists_isExchangeSlot`: the slot.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein (vertPoint FramedPoint planeCoords IsPositiveHalfPlaneChart planeCoords_zero
  planeCoords_one)
open Canon.Skein.Splitting (Slot)
open Published2.Links.StatedTangle (turnPos capTurn)
open Skein.KRel (coreDom core)

/-- **The line of the cap** in the coordinates of a slot. -/
theorem exists_capTurn {x y : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1)
    (h : (4 * y) ^ 2 + 2 * Real.smoothTransition (5 / 2 - 4 * x) = 1) :
    ∃ s ∈ Icc (-1 : ℝ) 1, turnPos s = x ∧ capTurn s = y := by
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one
    Published2.Links.StatedTangle.contDiff_turnPos.continuous.continuousOn
    (show x ∈ Icc (turnPos 0) (turnPos 1) by
      rw [Published2.Links.StatedTangle.turnPos_one]
      simpa [turnPos] using hx)
  have h1 : capTurn s ^ 2 = y ^ 2 := by
    have h2 := Skein.capCoord_sq (2 * Real.sin (Real.pi / 4 * s))
    rw [Skein.capProfile, show 1 / 2 - (2 * Real.sin (Real.pi / 4 * s)) ^ 2 =
      5 / 2 - 4 * turnPos s by rw [turnPos]; ring] at h2
    rw [capTurn, div_pow, h2]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl, h2⟩
  · refine ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      Published2.Links.StatedTangle.turnPos_neg s, ?_⟩
    rw [capTurn] at h2 ⊢
    rw [mul_neg, Real.sin_neg, mul_neg, Skein.capCoord_neg]
    linarith

/-- The line of the cap in the coordinates of a slot. -/
theorem capTurn_sq (s : ℝ) :
    (4 * capTurn s) ^ 2 + 2 * Real.smoothTransition (5 / 2 - 4 * turnPos s) = 1 := by
  have h2 := Skein.capCoord_sq (2 * Real.sin (Real.pi / 4 * s))
  rw [Skein.capProfile, show 1 / 2 - (2 * Real.sin (Real.pi / 4 * s)) ^ 2 =
    5 / 2 - 4 * turnPos s by rw [turnPos]; ring] at h2
  rw [capTurn, mul_div_cancel₀ _ (by norm_num), h2]
  ring

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {ψ : EuclideanHalfSpace 2 → F} {f : ℝ → ℝ} {h : F × ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The framed point over a point of the half-plane in a slanted plane. -/
def slantFrame (ψ : EuclideanHalfSpace 2 → F) (y : EuclideanHalfSpace 2) : FramedPoint F :=
  vertPoint (ψ y) (1 / 2 - y.1 1 / 32) (1 / 8)

/-- The change of heights brings the standard pictures into the slanted plane. -/
theorem IsExchangeShift.apply_exchangeFibre (hh : IsExchangeShift ψ f h) {y : EuclideanHalfSpace 2}
    (h0 : y.1 0 ≤ 5 / 2) (h1 : |y.1 1| ≤ 1) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    h (exchangeFibre ψ f y s) = 1 / 2 - y.1 1 / 32 + s / 64 := by
  have h2 := exchangeHeight_mem h1
  have h3 := abs_le.1 hs
  rw [exchangeFibre, hh.apply_chart y h0 h1 _ (by constructor <;> linarith [h2.1, h2.2]),
    exchangeHeight]
  ring

/-- A vertical transversal gives a framed point of the slanted plane. -/
theorem IsExchangeShift.crossFrame_exchangeFibre (hh : IsExchangeShift ψ f h)
    {y : EuclideanHalfSpace 2} (h0 : y.1 0 ≤ 5 / 2) (h1 : |y.1 1| ≤ 1) {g : ℝ → F × ℝ}
    (hg : ∀ s ∈ Icc (-1 : ℝ) 1, g s = exchangeFibre ψ f y s) :
    crossFrame 8 (fun s => ((g s).1, h (g s))) = slantFrame ψ y := by
  refine Canon.Skein.framedPoint_ext ?_ ?_
  · show ((g 0).1, h (g 0)) = (ψ y, 1 / 2 - y.1 1 / 32)
    rw [hg 0 (by norm_num), hh.apply_exchangeFibre h0 h1 (by norm_num)]
    simp [exchangeFibre]
  · have hd : HasDerivAt (fun s : ℝ => 1 / 2 - y.1 1 / 32 + s / 64) (1 / 64) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const 64).const_add _
    refine (vector_crossFrame_of_vertical (x := ψ y) ?_ hd 8).trans ?_
    · filter_upwards [Icc_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
      rw [hg s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        hh.apply_exchangeFibre h0 h1 (abs_le.2 hs)]
      rfl
    · exact Prod.ext rfl (show (8 : ℝ) * (1 / 64) = 1 / 8 by norm_num)

/-- A change of heights as a map of the thickened surface. -/
def heightMove (h : F × ℝ → ℝ) (p : F × ℝ) : F × ℝ :=
  (p.1, h p)

/-- The change of heights is injective. -/
theorem IsExchangeShift.injective (hh : IsExchangeShift ψ f h) : Injective (heightMove h) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ e
  obtain rfl : x = x' := congrArg Prod.fst e
  exact Prod.ext rfl ((strictMono_of_deriv_pos (hh.deriv_pos x)).injective (congrArg Prod.snd e))

/-- The points of the lines lie under the half-ball. -/
theorem lines_le {y : EuclideanHalfSpace 2} (hy : y ∈ strandLines ∨ y ∈ capLine) :
    y.1 0 ≤ 5 / 2 ∧ |y.1 1| ≤ 1 := by
  rcases hy with hy | hy
  · exact ⟨hy.1, abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact hy.2.le)⟩
  · have := Real.smoothTransition.nonneg (2 - y.1 0)
    exact ⟨hy.1, abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; linarith [hy.2])⟩

/-- Far from the boundary the strands are the cap. -/
theorem mem_strandLines_iff {y : EuclideanHalfSpace 2} (hy : 2 ≤ y.1 0) :
    y ∈ strandLines ↔ y ∈ capLine := by
  refine and_congr_right fun _ => ?_
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- **The framed points of moved bands** which stand over a line. -/
theorem StandsOver.exists_crossFrame_iff {Y : Set (EuclideanHalfSpace 2)}
    (hY : StandsOver ψ f c a Y) (hh : IsExchangeShift ψ f h)
    (hle : ∀ y ∈ Y, y.1 0 ≤ 5 / 2 ∧ |y.1 1| ≤ 1) {z : FramedPoint F}
    (hz : z.proj ∈ heightMove h '' exchangeZone ψ f) :
    (∃ x, ∃ t ∈ coreDom (n := n) (m := m) x, crossFrame 8 (fun s =>
      Sum.elim (fun i => heightMove h ∘ c i) (fun j => heightMove h ∘ a j) x (t, s)) = z) ↔
      ∃ y ∈ Y, slantFrame ψ y = z := by
  have key : ∀ x t, (fun s => Sum.elim (fun i => heightMove h ∘ c i) (fun j => heightMove h ∘ a j) x
      (t, s)) = fun s => ((Sum.elim c a x (t, s)).1, h (Sum.elim c a x (t, s))) := by
    rintro (i | j) t <;> rfl
  constructor
  · rintro ⟨x, t, ht, rfl⟩
    rw [key] at hz ⊢
    obtain ⟨p, hp, e⟩ := hz
    obtain rfl : p = core c a x t := by
      refine hh.injective (e.trans ?_)
      cases x <;> rfl
    obtain ⟨y, hy, hs⟩ := hY.exchangeFibre_of_mem x t ht hp
    exact ⟨y, hy, (hh.crossFrame_exchangeFibre (hle y hy).1 (hle y hy).2 hs).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, t, ht, hs⟩ := hY.exists_exchangeFibre y hy
    refine ⟨x, t, ht, ?_⟩
    rw [key]
    exact hh.crossFrame_exchangeFibre (hle y hy).1 (hle y hy).2 hs

/-- The change of heights brings the middle lines of the standard pictures into the slanted
plane. -/
theorem IsExchangeShift.heightMove_exchangeFibre (hh : IsExchangeShift ψ f h)
    {y : EuclideanHalfSpace 2} (h0 : y.1 0 ≤ 5 / 2) (h1 : |y.1 1| ≤ 1) :
    heightMove h (exchangeFibre ψ f y 0) = (slantFrame ψ y).proj := by
  refine Prod.ext rfl ?_
  show h (exchangeFibre ψ f y 0) = 1 / 2 - y.1 1 / 32
  rw [hh.apply_exchangeFibre h0 h1 (by norm_num)]
  ring

/-- The framed points of the slanted plane over the lines lie in the moved half-ball. -/
theorem IsExchangeShift.proj_slantFrame_mem (hh : IsExchangeShift ψ f h) {y : EuclideanHalfSpace 2}
    (h0 : y.1 0 ≤ 5 / 2) (h1 : |y.1 1| ≤ 1) :
    (slantFrame ψ y).proj ∈ heightMove h '' exchangeZone ψ f :=
  ⟨_, exchangeFibre_mem_exchangeZone h0 h1 (s := 0) (by norm_num),
    hh.heightMove_exchangeFibre h0 h1⟩

section Slot

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F}

/-- The coordinates of the slot `W` bring the lines of an exchange of states into the position of a
boundary triple: the point of the slot with coordinates `(x, y)` is the point `(A x, B y)` of the
chart `ψ`. -/
structure IsExchangeSlot (ψ : EuclideanHalfSpace 2 → F) (W : Slot o) (A B : ℝ → ℝ) : Prop where
  center_eq : W.center = 1 / 2
  size_eq : W.size = 1 / 2
  surf_eq : ∀ x y, 0 ≤ x → W.surf x y = ψ (planeCoords (A x) (B y))
  continuous : Continuous A
  strictMono : StrictMono A
  map_zero : A 0 = 0
  le : ∀ x, A x ≤ 5 / 2
  map_of_mem : ∀ x ∈ Icc (1 / 2 : ℝ) (5 / 8), A x = 4 * x - 1 / 2
  abs_le : ∀ y, |B y| ≤ 3
  map_of_abs_le : ∀ y, |y| ≤ 1 / 4 → B y = 4 * y

/-- **The slot exists.** -/
theorem exists_isExchangeSlot (hψ : IsPositiveHalfPlaneChart o ψ) :
    ∃ (W : Slot o) (A B : ℝ → ℝ), IsExchangeSlot ψ W A B := by
  have hd : ∀ (k l t : ℝ), HasDerivAt (fun t => k * t - l) k t := fun k l t =>
    (((hasDerivAt_id t).const_mul k).sub_const l).congr_deriv (mul_one k)
  obtain ⟨A, hA, hA', hA0, hA1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 3 / 8) (b := 1 / 2) (by norm_num) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (show ContDiff ℝ ∞ fun t : ℝ => 2 * t - 0 by fun_prop).contDiffOn
    (show ContDiff ℝ ∞ fun t : ℝ => 4 * t - 1 / 2 by fun_prop).contDiffOn
    (fun t _ => by rw [(hd 2 0 t).deriv]; norm_num)
    (fun t _ => by rw [(hd 4 (1 / 2) t).deriv]; norm_num) fun t ht => by linarith [ht.1]
  set M := Skein.scaledCompress 0 (2 / 3) (3 / 8)
  set N := Skein.scaledCompress 0 (2 / 3) 1
  have hM : ContDiff ℝ ∞ M := Skein.contDiff_scaledCompress _ _ _
  have hN : ContDiff ℝ ∞ N := Skein.contDiff_scaledCompress _ _ _
  have hM' : ∀ t, 0 < deriv M t := Skein.deriv_scaledCompress_pos (by norm_num) (by norm_num)
  have hN' : ∀ t, 0 < deriv N t := Skein.deriv_scaledCompress_pos (by norm_num) (by norm_num)
  have hMe : ∀ t, |t| ≤ 2 → M t = t := fun t ht => Skein.scaledCompress_of_abs_le (by norm_num)
    (by norm_num) (by rw [sub_zero]; linarith)
  have hNe : ∀ t, |t| ≤ 2 → N t = t := fun t ht => Skein.scaledCompress_of_abs_le (by norm_num)
    (by norm_num) (by rw [sub_zero]; linarith)
  have hM1 : ∀ t, |M t| ≤ 5 / 2 := fun t => by
    have := Skein.abs_scaledCompress_sub_lt (m := 0) (w := 2 / 3) (ε := 3 / 8) (by norm_num)
      (by norm_num) t
    rw [sub_zero] at this
    exact this.le.trans (by norm_num)
  have hN1 : ∀ t, |N t| ≤ 3 := fun t => by
    have := Skein.abs_scaledCompress_sub_lt (m := 0) (w := 2 / 3) (ε := 1) (by norm_num)
      (by norm_num) t
    rw [sub_zero] at this
    exact this.le.trans (by norm_num)
  have hMA : ∀ t, 0 < deriv (M ∘ A) t := fun t => by
    rw [((hM.differentiable (by simp) _).hasDerivAt.comp t
      (hA.differentiable (by simp) t).hasDerivAt).deriv]
    exact mul_pos (hM' _) (hA' t)
  have hNB : ∀ t, 0 < deriv (fun t => N (4 * t - 0)) t := fun t => by
    exact (mul_pos (hN' (4 * t - 0)) four_pos).trans_eq
      ((hN.differentiable (by simp) _).hasDerivAt.comp t (hd 4 0 t)).deriv.symm
  have h0 : (M ∘ A) 0 = 0 := by
    rw [comp_apply, hA0 0 (by norm_num), mul_zero, sub_zero, hMe 0 (by norm_num)]
  refine ⟨⟨_, 1 / 2, 1 / 2, Published2.Links.StatedTangle.isPositiveHalfPlaneChart_coords hψ
    (hM.comp hA) (hN.comp (show ContDiff ℝ ∞ fun t : ℝ => 4 * t - 0 by fun_prop)) hMA hNB h0,
    by norm_num, by norm_num, by norm_num⟩, M ∘ A, fun t => N (4 * t - 0), rfl, rfl,
    fun x y hx => ?_, (hM.comp hA).continuous, strictMono_of_deriv_pos hMA, h0,
    fun x => (abs_le.1 (hM1 _)).2, fun x hx => ?_, fun y => hN1 _, fun y hy => ?_⟩
  · simp only [Slot.surf, planeCoords_zero hx, planeCoords_one hx]
    rfl
  · rw [comp_apply, hA1 x hx.1, hMe]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  · rw [sub_zero, hNe]
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith

end Slot

end Published3.Links.Tangles
