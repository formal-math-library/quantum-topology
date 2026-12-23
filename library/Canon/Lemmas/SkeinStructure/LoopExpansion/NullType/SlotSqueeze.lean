/-
A component at a node of a clasper drawn back into its slot.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.EdgeTree
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Squeezing a node into one slot

A plane map, the identity beyond the abscissa `17/10`, carries the chart domain of a disk-leaf
into the part of the chart domain of a node that belongs to the slot `0`, that is, into the sector
`|y| < √3 x`. Interpolated with the identity it gives the isotopy by which a component at a node
is drawn back into its slot.

## Main definitions

* `SkeinStructure.NullType.slotSqueeze s`: the squeeze at the time `s`.

## Main results

* `SkeinStructure.NullType.slotSqueeze_of_le`: it moves nothing beyond `17/10`.
* `SkeinStructure.NullType.slotSqueeze_one_mem_nodeDomain`,
  `SkeinStructure.NullType.abs_im_slotSqueeze_one_lt`: where the squeezed domain lies.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- How far inside `17/10` a point at the distance `v` inside it goes. -/
def squeezeDepth (v : ℝ) : ℝ :=
  (1 - smoothTransition (50 * v)) * v + smoothTransition (50 * v) * (1 / 25 + v / 100)

/-- The factor of the ordinates at the distance `v` inside `17/10`. -/
def squeezeWidth (v : ℝ) : ℝ := 1 - smoothTransition (25 * v) / 2

/-- The depth is smooth. -/
theorem contDiff_squeezeDepth : ContDiff ℝ ∞ squeezeDepth := by
  have h : ContDiff ℝ ∞ fun v : ℝ => smoothTransition (50 * v) :=
    smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  exact ((contDiff_const.sub h).mul contDiff_id).add
    (h.mul (contDiff_const.add (contDiff_id.div_const 100)))

/-- The width is smooth. -/
theorem contDiff_squeezeWidth : ContDiff ℝ ∞ squeezeWidth :=
  contDiff_const.sub
    ((smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).div_const 2)

/-- The width lies in `[1/2, 1]`. -/
theorem squeezeWidth_mem (v : ℝ) : squeezeWidth v ∈ Icc (1 / 2 : ℝ) 1 := by
  have h0 := smoothTransition.nonneg (25 * v)
  have h1 := smoothTransition.le_one (25 * v)
  simp only [squeezeWidth, mem_Icc]
  constructor <;> linarith

/-- From the depth `1/25` on the width is `1/2`. -/
theorem squeezeWidth_of_ge {v : ℝ} (h : 1 / 25 ≤ v) : squeezeWidth v = 1 / 2 := by
  rw [squeezeWidth, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- Outside, nothing is moved. -/
theorem squeezeDepth_of_nonpos {v : ℝ} (h : v ≤ 0) : squeezeDepth v = v := by
  rw [squeezeDepth, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Up to the depth `1/25` points move inwards. -/
theorem le_squeezeDepth {v : ℝ} (h : v ≤ 1 / 25) : v ≤ squeezeDepth v := by
  have h0 := smoothTransition.nonneg (50 * v)
  have : 0 ≤ smoothTransition (50 * v) * (1 / 25 + v / 100 - v) :=
    mul_nonneg h0 (by linarith)
  rw [squeezeDepth]
  linarith

/-- From the depth `1/25` on the depth is affine. -/
theorem squeezeDepth_of_ge {v : ℝ} (h : 1 / 25 ≤ v) : squeezeDepth v = 1 / 25 + v / 100 := by
  rw [squeezeDepth, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Inside, the depth stays between `0` and a twelfth for the depths that occur. -/
theorem squeezeDepth_mem {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 5) :
    squeezeDepth v ∈ Icc (0 : ℝ) (9 / 100) := by
  rcases le_or_gt v (1 / 25) with h | h
  · have hs0 := smoothTransition.nonneg (50 * v)
    have hs1 := smoothTransition.le_one (50 * v)
    refine ⟨h0.trans (le_squeezeDepth h), ?_⟩
    rw [squeezeDepth]
    nlinarith
  · rw [squeezeDepth_of_ge h.le]
    constructor <;> linarith

/-- The depth increases. -/
theorem deriv_squeezeDepth_pos (v : ℝ) : 0 < deriv squeezeDepth v := by
  have hσ : HasDerivAt (fun t => smoothTransition (50 * t))
      (deriv smoothTransition (50 * v) * 50) v :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp v
      (by simpa using (hasDerivAt_id v).const_mul 50)
  have hd := ((hσ.const_sub 1).mul (hasDerivAt_id v)).add
    (hσ.mul (((hasDerivAt_id v).div_const 100).const_add (1 / 25)))
  have hd' : HasDerivAt squeezeDepth _ v := hd
  rw [hd'.deriv]
  have h0 := smoothTransition.nonneg (50 * v)
  have h1 := smoothTransition.le_one (50 * v)
  have hmono : 0 ≤ deriv smoothTransition (50 * v) := smoothTransition.monotone.deriv_nonneg
  rcases le_or_gt v (1 / 25) with h | h
  · have := mul_nonneg (mul_nonneg hmono (by norm_num : (0 : ℝ) ≤ 50))
      (by linarith : (0 : ℝ) ≤ 1 / 25 + v / 100 - v)
    simp only [id_eq]
    nlinarith
  · have : deriv smoothTransition (50 * v) = 0 := by
      refine (Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (Ioi_mem_nhds (show (1 : ℝ) < 50 * v by linarith))
          fun t ht => smoothTransition.one_of_one_le (le_of_lt ht))).trans (deriv_const _ _)
    simp only [id_eq, this]
    nlinarith

/-- The abscissa after the squeeze at the time `s`. -/
def squeezeRe (s x : ℝ) : ℝ := (1 - s) * x + s * (17 / 10 - squeezeDepth (17 / 10 - x))

/-- The factor of the ordinate after the squeeze at the time `s`. -/
def squeezeIm (s x : ℝ) : ℝ := 1 - s + s * squeezeWidth (17 / 10 - x)

/-- **The squeeze into a slot** at the time `s`: the height is kept. -/
def slotSqueeze (s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, ⟨squeezeRe s p.2.re, p.2.im * squeezeIm s p.2.re⟩)

/-- The squeeze is smooth, also in the time. -/
theorem contDiff_slotSqueeze : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => slotSqueeze q.1 q.2 := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hy : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2.im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => 17 / 10 - q.2.2.re := contDiff_const.sub hx
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => squeezeRe q.1 q.2.2.re :=
    ((contDiff_const.sub contDiff_fst).mul hx).add
      (contDiff_fst.mul (contDiff_const.sub (contDiff_squeezeDepth.comp hv)))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => squeezeIm q.1 q.2.2.re :=
    (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (contDiff_squeezeWidth.comp hv))
  exact (contDiff_fst.comp contDiff_snd).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp (h1.prodMk (hy.mul h2)))

/-- Beyond `17/10` the squeeze moves nothing. -/
theorem slotSqueeze_of_le (s : ℝ) {p : ℝ × ℂ} (h : 17 / 10 ≤ p.2.re) : slotSqueeze s p = p := by
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · show squeezeRe s p.2.re = p.2.re
    rw [squeezeRe, squeezeDepth_of_nonpos (by linarith)]
    ring
  · show p.2.im * squeezeIm s p.2.re = p.2.im
    rw [squeezeIm, squeezeWidth, smoothTransition.zero_of_nonpos (by linarith)]
    ring

/-- At the time `0` the squeeze is the identity. -/
theorem slotSqueeze_zero (p : ℝ × ℂ) : slotSqueeze 0 p = p := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [slotSqueeze, squeezeRe, squeezeIm]

/-- The abscissa increases. -/
theorem hasDerivAt_squeezeRe {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    ∃ a, 0 < a ∧ HasDerivAt (squeezeRe s) a x := by
  obtain ⟨hs0, hs1⟩ := hs
  have hd : HasDerivAt (fun y => squeezeDepth (17 / 10 - y))
      (-deriv squeezeDepth (17 / 10 - x)) x := by
    have := ((contDiff_squeezeDepth.differentiable (by simp) (17 / 10 - x)).hasDerivAt).comp x
      ((hasDerivAt_id x).const_sub (17 / 10))
    exact this.congr_deriv (by simp)
  refine ⟨(1 - s) + s * deriv squeezeDepth (17 / 10 - x), ?_, ?_⟩
  · have := deriv_squeezeDepth_pos (17 / 10 - x)
    rcases eq_or_lt_of_le hs0 with h | h
    · rw [← h]; norm_num
    · have := mul_pos h this
      linarith
  · have := ((hasDerivAt_id x).const_mul (1 - s)).add ((hd.const_sub (17 / 10)).const_mul s)
    exact this.congr_deriv (by ring)

/-- The factor of the ordinate lies in `[1/2, 1]`. -/
theorem squeezeIm_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    squeezeIm s x ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := squeezeWidth_mem (17 / 10 - x)
  obtain ⟨hs0, hs1⟩ := hs
  simp only [squeezeIm, mem_Icc]
  constructor <;> nlinarith

/-- The squeeze is injective. -/
theorem injective_slotSqueeze {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective (slotSqueeze s) := by
  intro p q h
  have hmono : StrictMono (squeezeRe s) := strictMono_of_deriv_pos fun x => by
    obtain ⟨a, ha, hd⟩ := hasDerivAt_squeezeRe hs x
    rwa [hd.deriv]
  have hre : p.2.re = q.2.re := hmono.injective (congrArg (fun r : ℝ × ℂ => r.2.re) h)
  have h1 : p.1 = q.1 := (congrArg Prod.fst h :)
  refine Prod.ext h1 (Complex.ext hre ?_)
  have him : p.2.im * squeezeIm s p.2.re = q.2.im * squeezeIm s q.2.re :=
    congrArg (fun r : ℝ × ℂ => r.2.im) h
  rw [hre] at him
  exact mul_right_cancel₀ (by linarith [(squeezeIm_mem hs q.2.re).1]) him

/-- The Jacobian of the squeeze is positive. -/
theorem det_fderiv_slotSqueeze_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℂ) :
    0 < (fderiv ℝ (slotSqueeze s) p).det := by
  obtain ⟨a, ha, hg⟩ := hasDerivAt_squeezeRe hs p.2.re
  have hI : HasDerivAt (squeezeIm s) (deriv (squeezeIm s) p.2.re) p.2.re := by
    refine (DifferentiableAt.hasDerivAt ?_)
    exact (differentiableAt_const _).add ((differentiableAt_const _).mul
      ((contDiff_squeezeWidth.differentiable (by simp) _).comp _
        ((differentiableAt_const _).sub differentiableAt_id)))
  have hre := Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have him := Complex.imCLM.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have hX : HasFDerivAt (fun q : ℝ × ℂ => squeezeRe s q.2.re) _ p :=
    hg.comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.2.re) p hre
  have hY : HasFDerivAt (fun q : ℝ × ℂ => q.2.im * squeezeIm s q.2.re) _ p :=
    him.mul (hI.comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.2.re) p hre)
  have h : HasFDerivAt (slotSqueeze s) _ p :=
    (hasFDerivAt_fst).prodMk
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp p (hX.prodMk hY))
  rw [h.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  exact mul_pos ha (by linarith [(squeezeIm_mem hs p.2.re).1])

/-- The squeeze preserves the orientation. -/
theorem preservesAt_slotSqueeze {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (slotSqueeze s) p :=
  Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_slotSqueeze_pos hs p)

/-- The coordinates of a point of the domain of a disk-leaf. -/
theorem of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    |p.1| < 1 ∧ (p.2.re ^ 2 + p.2.im ^ 2 < 9 ∨ (0 < p.2.re ∧ p.2.re < 7 / 2 ∧ |p.2.im| < 11 / 5)) ∧
      -3 < p.2.re ∧ |p.2.im| < 3 := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · have hn := Complex.sq_norm p.2
    rw [Complex.normSq_apply] at hn
    refine ⟨h1, Or.inl (by nlinarith [norm_nonneg p.2]), ?_, ?_⟩
    · linarith [(abs_le.1 (Complex.abs_re_le_norm p.2)).1]
    · linarith [Complex.abs_im_le_norm p.2]
  · exact ⟨h1, Or.inr ⟨h2, h3, h4⟩, by linarith, by linarith⟩

/-- The squeezed abscissa of the part inside `17/10` lies between `161/100` and `17/10`. -/
theorem squeezeRe_one_mem {x : ℝ} (hx : x ≤ 17 / 10) (hx3 : -3 ≤ x) :
    squeezeRe 1 x ∈ Icc (161 / 100 : ℝ) (17 / 10) := by
  obtain ⟨h0, h1⟩ := squeezeDepth_mem (v := 17 / 10 - x) (by linarith) (by linarith)
  simp only [squeezeRe, mem_Icc]
  constructor <;> linarith

/-- The squeezed domain of a disk-leaf lies in the domain of a node. -/
theorem slotSqueeze_one_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    slotSqueeze 1 p ∈ nodeDomain := by
  obtain ⟨h1, hd, h3, hy⟩ := of_mem_diskLeafDomain hp
  have hstrip : ∀ {q : ℝ × ℂ}, q ∈ stdStrip → q ∈ nodeDomain := fun {q} hq =>
    Or.inr (mem_iUnion.2 ⟨0, q, hq, slotRot_zero q⟩)
  rcases le_or_gt p.2.re (17 / 10) with hx | hx
  · obtain ⟨hX0, hX1⟩ := squeezeRe_one_mem hx h3.le
    rcases le_or_gt (1 / 25) (17 / 10 - p.2.re) with hv | hv
    · refine hstrip ⟨h1, ?_, ?_, ?_⟩
      · show 0 < squeezeRe 1 p.2.re
        linarith
      · show squeezeRe 1 p.2.re < 7 / 2
        linarith
      · show |p.2.im * squeezeIm 1 p.2.re| < 11 / 5
        rw [squeezeIm, squeezeWidth_of_ge hv, abs_mul]
        norm_num
        linarith
    · have hle : squeezeRe 1 p.2.re ≤ p.2.re := by
        have := le_squeezeDepth (v := 17 / 10 - p.2.re) hv.le
        simp only [squeezeRe]
        linarith
      obtain ⟨hw0, hw1⟩ := squeezeIm_mem (s := 1) ⟨zero_le_one, le_rfl⟩ p.2.re
      rcases hd with hd | ⟨-, -, hd⟩
      · refine Or.inl ⟨h1, ?_⟩
        show ‖(⟨squeezeRe 1 p.2.re, p.2.im * squeezeIm 1 p.2.re⟩ : ℂ)‖ < 3
        have h9 : squeezeRe 1 p.2.re * squeezeRe 1 p.2.re +
            p.2.im * squeezeIm 1 p.2.re * (p.2.im * squeezeIm 1 p.2.re) < 9 := by
          have hm : squeezeIm 1 p.2.re * squeezeIm 1 p.2.re ≤ 1 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hm (mul_self_nonneg p.2.im)]
        rw [Complex.norm_def, Complex.normSq_mk]
        calc Real.sqrt _ < Real.sqrt 9 :=
              Real.sqrt_lt_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) h9
          _ = 3 := by rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.sqrt_mul_self]; norm_num
      · refine hstrip ⟨h1, ?_, ?_, ?_⟩
        · show 0 < squeezeRe 1 p.2.re
          linarith
        · show squeezeRe 1 p.2.re < 7 / 2
          linarith
        · show |p.2.im * squeezeIm 1 p.2.re| < 11 / 5
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ squeezeIm 1 p.2.re by linarith)]
          nlinarith [abs_nonneg p.2.im]
  · rw [slotSqueeze_of_le 1 hx.le]
    rcases hp with hp | hp
    exacts [Or.inl hp, hstrip hp]

/-- The squeezed domain of a disk-leaf lies in the open sector of the slot `0`. -/
theorem abs_im_slotSqueeze_one_lt {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    |(slotSqueeze 1 p).2.im| < Real.sqrt 3 * (slotSqueeze 1 p).2.re := by
  obtain ⟨-, hd, h3, hy⟩ := of_mem_diskLeafDomain hp
  have hs : (17 / 10 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rcases le_or_gt p.2.re (17 / 10) with hx | hx
  · obtain ⟨hX0, hX1⟩ := squeezeRe_one_mem hx h3.le
    show |p.2.im * squeezeIm 1 p.2.re| < Real.sqrt 3 * squeezeRe 1 p.2.re
    have hr : (5 / 2 : ℝ) < Real.sqrt 3 * squeezeRe 1 p.2.re := by nlinarith
    obtain ⟨hw0, hw1⟩ := squeezeIm_mem (s := 1) ⟨zero_le_one, le_rfl⟩ p.2.re
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ squeezeIm 1 p.2.re by linarith)]
    rcases le_or_gt (1 / 25) (17 / 10 - p.2.re) with hv | hv
    · rw [squeezeIm, squeezeWidth_of_ge hv]
      linarith
    · have hy' : |p.2.im| ≤ 5 / 2 := by
        rcases hd with hd | ⟨-, -, hd⟩
        · nlinarith [sq_abs p.2.im, abs_nonneg p.2.im]
        · linarith
      nlinarith [abs_nonneg p.2.im]
  · rw [slotSqueeze_of_le 1 hx.le]
    rcases hd with hd | ⟨-, -, hd⟩
    · have : |p.2.im| < 5 / 2 := by nlinarith [sq_abs p.2.im, abs_nonneg p.2.im]
      nlinarith
    · nlinarith

end SkeinStructure.NullType

end
