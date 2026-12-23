import Canon.Lemmas.Topology.Knot.Clasper.PlaneClasper
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The point sets of the plane I-shaped claspers, and three boxes across their band

The band and the two constituents of the I-shaped claspers of `PlaneClasper` are described by
inequalities, and three maps of the cube `[-1, 1]³` into `ℂ × ℝ` are given: `midChart`, a box about
the middle of the band that reaches both long sides of the band; `lowChart`, a box that reaches one
of them only; and `bentChart`, whose middle slice reaches both and also meets a constituent.
-/

noncomputable section

namespace PlaneClasper

open Set unitInterval Clasper

/-- A point of `ℂ × ℝ` is on the band of the I-shaped claspers exactly when its height is `0`, its
imaginary part `y` has `|y| ≤ ¼` and its real part `x` has `|x| ≤ 2 - √(1 - y²)`: the band is the
part of the strip `|y| ≤ ¼` of the plane between the unit circles about `-2` and `2`. -/
theorem mem_range_bandFun_iff (q : ℂ × ℝ) :
    q ∈ range bandFun ↔
      q.2 = 0 ∧ |q.1.im| ≤ 1 / 4 ∧ |q.1.re| ≤ 2 - Real.sqrt (1 - q.1.im ^ 2) := by
  constructor
  · rintro ⟨p, rfl⟩
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have ha := bandA_le_one p.2
    refine ⟨rfl, ?_, ?_⟩
    · rw [bandFun_im, abs_le]
      have := p.2.2.1
      have := p.2.2.2
      unfold bandY
      constructor <;> linarith
    · rw [bandFun_re, bandFun_im]
      change _ ≤ 2 - bandA p.2
      rw [abs_le]
      constructor <;> nlinarith
  · rintro ⟨h0, him, hre⟩
    have ht : 2 * q.1.im + 1 / 2 ∈ I :=
      ⟨by linarith [(abs_le.1 him).1], by linarith [(abs_le.1 him).2]⟩
    have hy : bandY ⟨_, ht⟩ = q.1.im := by
      unfold bandY
      simp only
      ring
    have ha : bandA ⟨_, ht⟩ = Real.sqrt (1 - q.1.im ^ 2) := by rw [bandA, hy]
    have ha1 := bandA_le_one ⟨_, ht⟩
    rw [← ha] at hre
    have hd : 0 < 2 - bandA ⟨_, ht⟩ := by linarith
    have hs : (1 + q.1.re / (2 - bandA ⟨_, ht⟩)) / 2 ∈ I := by
      have h1 : -1 ≤ q.1.re / (2 - bandA ⟨_, ht⟩) := by
        rw [le_div_iff₀ hd]
        linarith [(abs_le.1 hre).1]
      have h2 : q.1.re / (2 - bandA ⟨_, ht⟩) ≤ 1 := by
        rw [div_le_iff₀ hd]
        linarith [(abs_le.1 hre).2]
      exact ⟨by linarith, by linarith⟩
    refine ⟨(⟨_, hs⟩, ⟨_, ht⟩), Prod.ext (Complex.ext ?_ ?_) h0.symm⟩
    · rw [bandFun_re]
      simp only
      have key : q.1.re / (2 - bandA ⟨_, ht⟩) * (2 - bandA ⟨_, ht⟩) = q.1.re :=
        div_mul_cancel₀ _ hd.ne'
      linear_combination key
    · rw [bandFun_im, hy]

/-- The image of a leaf of the I-shaped leaf clasper is the annulus `½ ≤ ‖z - c‖ ≤ 1` of the plane
of height `0` about its centre `c = ∓2`: the model leaf of the basic clasper. -/
theorem range_piece_leaf (c : Fin 2) : range (piece .leaf c) = BasicClasper.modelLeaf c := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    have hz : 1 / 2 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1 := z.2
    change 1 / 2 ≤ ‖BasicClasper.center c + (z : ℂ) - BasicClasper.center c‖ ∧
      ‖BasicClasper.center c + (z : ℂ) - BasicClasper.center c‖ ≤ 1 ∧ (0 : ℝ) = 0
    rw [add_sub_cancel_left]
    exact ⟨hz.1, hz.2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨q.1 - BasicClasper.center c, h1, h2⟩, Prod.ext ?_ h3.symm⟩
    change BasicClasper.center c + (q.1 - BasicClasper.center c) = q.1
    ring

/-- The image of a disk-leaf of the I-shaped disk clasper is the closed unit disc of the plane of
height `0` about its centre `c = ∓2`. -/
theorem mem_range_piece_diskLeaf_iff (c : Fin 2) (q : ℂ × ℝ) :
    q ∈ range (piece .diskLeaf c) ↔ ‖q.1 - BasicClasper.center c‖ ≤ 1 ∧ q.2 = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    change ‖BasicClasper.center c + (z : ℂ) - BasicClasper.center c‖ ≤ 1 ∧ (0 : ℝ) = 0
    rw [add_sub_cancel_left]
    exact ⟨hz, rfl⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨q.1 - BasicClasper.center c, mem_closedBall_zero_iff.2 h1⟩, Prod.ext ?_ h3.symm⟩
    change BasicClasper.center c + (q.1 - BasicClasper.center c) = q.1
    ring

/-- The box `(x, y, z) ↦ (x/2 + i y/2, z)` about the middle of the band of the I-shaped claspers:
the cube is sent onto `[-½, ½]² × [-1, 1]`, with the first coordinate along the band. -/
def midChart : C(SkeinCube, ℂ × ℝ) :=
  ⟨fun p => (((p.1.1 / 2 : ℝ) : ℂ) + ((p.1.2.1 / 2 : ℝ) : ℂ) * Complex.I, p.1.2.2), by fun_prop⟩

/-- The real part of `midChart`. -/
theorem midChart_re (p : SkeinCube) : (midChart p).1.re = p.1.1 / 2 := by
  simp [midChart]

/-- The imaginary part of `midChart`. -/
theorem midChart_im (p : SkeinCube) : (midChart p).1.im = p.1.2.1 / 2 := by
  simp [midChart]

/-- The height of `midChart`. -/
theorem midChart_snd (p : SkeinCube) : (midChart p).2 = p.1.2.2 := rfl

/-- `midChart` is injective. -/
theorem midChart_injective : Function.Injective midChart := by
  intro p q h
  have h1 := congrArg (fun x : ℂ × ℝ => x.1.re) h
  have h2 := congrArg (fun x : ℂ × ℝ => x.1.im) h
  have h3 := congrArg Prod.snd h
  simp only [midChart_re, midChart_im, midChart_snd] at h1 h2 h3
  exact Subtype.ext (Prod.ext (by linarith) (Prod.ext (by linarith) h3))

/-- In the box `midChart` the band of the I-shaped claspers is the flat strip `|y| ≤ ½`, `z = 0`,
running from the left face of the cube to the right one. -/
theorem midChart_mem_range_bandFun_iff (p : SkeinCube) :
    midChart p ∈ range bandFun ↔ |p.1.2.1| ≤ 1 / 2 ∧ p.1.2.2 = 0 := by
  rw [mem_range_bandFun_iff, midChart_re, midChart_im, midChart_snd]
  constructor
  · rintro ⟨h0, him, -⟩
    rw [abs_le] at him ⊢
    exact ⟨⟨by linarith, by linarith⟩, h0⟩
  · rintro ⟨hy, h0⟩
    obtain ⟨⟨h1, -, -⟩, h4, -, -⟩ := p.2
    simp only [Prod.fst_neg, Prod.fst_one] at h1 h4
    have hsq : Real.sqrt (1 - (p.1.2.1 / 2) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (p.1.2.1 / 2)])
    rw [abs_le] at hy
    refine ⟨h0, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The constituents of an I-shaped clasper lie outside the slab `|Re| < 1`: a point of one of them
has real part of absolute value at least `1`. -/
theorem one_le_abs_re_of_mem_range_piece {κ : ConstituentKind} (hκ : κ = .leaf ∨ κ = .diskLeaf)
    (c : Fin 2) {q : ℂ × ℝ} (hq : q ∈ range (piece κ c)) : 1 ≤ |q.1.re| := by
  obtain ⟨z, rfl⟩ := hq
  have hn := norm_le_one_of_mem hκ z
  have a := abs_le.1 (Complex.abs_re_le_norm (z : ℂ))
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  change 1 ≤ |(BasicClasper.center c + (z : ℂ)).re|
  rw [le_abs]
  fin_cases c
  · simp only [Fin.zero_eta, c0, Complex.add_re, Complex.neg_re, Complex.re_ofNat]
    exact Or.inr (by linarith)
  · simp only [Fin.mk_one, c1, Complex.add_re, Complex.re_ofNat]
    exact Or.inl (by linarith)

/-- The box `midChart` meets neither constituent of an I-shaped clasper: its points have real part
in `[-½, ½]`. -/
theorem midChart_notMem_range_piece {κ : ConstituentKind} (hκ : κ = .leaf ∨ κ = .diskLeaf)
    (c : Fin 2) (p : SkeinCube) : midChart p ∉ range (piece κ c) := fun h => by
  have h1 := one_le_abs_re_of_mem_range_piece hκ c h
  obtain ⟨⟨h2, -, -⟩, h4, -, -⟩ := p.2
  simp only [Prod.fst_neg, Prod.fst_one] at h2 h4
  rw [midChart_re, le_abs] at h1
  rcases h1 with h1 | h1 <;> linarith

/-- On the middle line `s = ½` of the band of the I-shaped claspers the band map is
`t ↦ (i (t - ½)/2, 0)`: the segment from `-i/4` to `i/4`. -/
theorem bandFun_half (t : I) :
    bandFun (⟨1 / 2, by norm_num, by norm_num⟩, t) = ((bandY t : ℂ) * Complex.I, 0) := by
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · rw [bandFun_re]
    simp
  · rw [bandFun_im]
    simp

/-- The middle of the cube is sent by `midChart` to the middle line of the band: the point
`(0, y, 0)` with `|y| ≤ ½` goes to the point `(½, y + ½)` of the band. -/
theorem midChart_eq_bandFun_half (p : SkeinCube) (hx : p.1.1 = 0) (hz : p.1.2.2 = 0) (t : I)
    (ht : (t : ℝ) = p.1.2.1 + 1 / 2) :
    midChart p = bandFun (⟨1 / 2, by norm_num, by norm_num⟩, t) := by
  rw [bandFun_half]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · rw [midChart_re, hx]
    simp
  · rw [midChart_im]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, bandY, ht]
    ring
  · rw [midChart_snd, hz]

/-- The box `(x, y, z) ↦ (x/2 + i (y - 1)/8, z)`: its points have imaginary part in `[-¼, 0]`, so it
reaches the long side `t = 0` of the band of the I-shaped claspers and not the side `t = 1`. -/
def lowChart : C(SkeinCube, ℂ × ℝ) :=
  ⟨fun p => (((p.1.1 / 2 : ℝ) : ℂ) + (((p.1.2.1 - 1) / 8 : ℝ) : ℂ) * Complex.I, p.1.2.2),
    by fun_prop⟩

/-- The real part of `lowChart`. -/
theorem lowChart_re (p : SkeinCube) : (lowChart p).1.re = p.1.1 / 2 := by
  simp [lowChart]

/-- The imaginary part of `lowChart`. -/
theorem lowChart_im (p : SkeinCube) : (lowChart p).1.im = (p.1.2.1 - 1) / 8 := by
  simp [lowChart]

/-- The box `(x, y, z) ↦ (x/2 - 4 max(0, |y| - ¼) + i y, z)`: its middle slice `x = 0` reaches the
two long sides of the band of the I-shaped claspers, at `y = ∓¼`, and then bends into the first
constituent, which it meets at `y = ¾` in the point `-2 + ¾ i`. -/
def bentChart : C(SkeinCube, ℂ × ℝ) :=
  ⟨fun p => (((p.1.1 / 2 - 4 * max 0 (|p.1.2.1| - 1 / 4) : ℝ) : ℂ) +
    ((p.1.2.1 : ℝ) : ℂ) * Complex.I, p.1.2.2), by fun_prop⟩

/-- The real part of `bentChart`. -/
theorem bentChart_re (p : SkeinCube) :
    (bentChart p).1.re = p.1.1 / 2 - 4 * max 0 (|p.1.2.1| - 1 / 4) := by
  simp [bentChart]

/-- The imaginary part of `bentChart`. -/
theorem bentChart_im (p : SkeinCube) : (bentChart p).1.im = p.1.2.1 := by
  simp [bentChart]

/-- The height of `bentChart`. -/
theorem bentChart_snd (p : SkeinCube) : (bentChart p).2 = p.1.2.2 := rfl

/-- The round circle at a height `h` with `|h| ≤ 1` misses the two leaves of the I-shaped leaf
clasper: it passes through the hole of the leaf about `-2`. -/
theorem circFun_notMem_range_piece_leaf {h : ℝ} (hh : |h| ≤ 1) (ζ : Circle) (c : Fin 2) :
    circFun h ζ ∉ range (piece .leaf c) := by
  rw [range_piece_leaf]
  rintro ⟨h1, h2, h3⟩
  have hc := circle_re_sq_add_im_sq ζ
  have hv : 3 * (ζ : ℂ).im + h = 0 := h3
  have hh' := abs_le.1 hh
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  fin_cases c
  · have e : (circFun h ζ).1 - BasicClasper.center 0 = ((3 * (ζ : ℂ).re - 3 : ℝ) : ℂ) := by
      rw [c0]
      simp only [circFun]
      push_cast
      ring
    simp only [Fin.zero_eta] at h1 h2
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1 h2
    have hu : (ζ : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (ζ : ℂ).im]
    rw [abs_of_nonpos (by linarith)] at h1 h2
    nlinarith [sq_nonneg (ζ : ℂ).im, sq_nonneg h]
  · have e : (circFun h ζ).1 - BasicClasper.center 1 = ((3 * (ζ : ℂ).re - 7 : ℝ) : ℂ) := by
      rw [c1]
      simp only [circFun]
      push_cast
      ring
    simp only [Fin.mk_one] at h1 h2
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h1 h2
    have hu : (ζ : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (ζ : ℂ).im]
    rw [abs_of_nonpos (by linarith)] at h2
    linarith

/-- The round circle at any height misses the band of the I-shaped claspers. -/
theorem circFun_notMem_range_bandFun (h : ℝ) (ζ : Circle) : circFun h ζ ∉ range bandFun := by
  rw [mem_range_bandFun_iff]
  rintro ⟨-, -, h3⟩
  have hc := circle_re_sq_add_im_sq ζ
  have hu : (ζ : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (ζ : ℂ).im]
  have e1 : (circFun h ζ).1.im = 0 := by simp [circFun]
  have e2 : (circFun h ζ).1.re = -5 + 3 * (ζ : ℂ).re := by simp [circFun]
  rw [e1, e2] at h3
  norm_num at h3
  have := (abs_le.1 h3).1
  linarith

/-- The I-shaped leaf clasper of `leafClasper`, as a clasper for the round circle `circLink h` at a
height `h` with `|h| ≤ 1`: the circle passes through the hole of the leaf about `-2` and misses
the clasper. -/
def leafClasperOver (h : ℝ) (hh : |h| ≤ 1) : Clasper (circLink h) where
  Constituent := leafClasper.Constituent
  kind := leafClasper.kind
  Edge := leafClasper.Edge
  target := leafClasper.target
  piece := leafClasper.piece
  piece_tame := leafClasper.piece_tame
  band := leafClasper.band
  piece_injective := leafClasper.piece_injective
  band_injective := leafClasper.band_injective
  end_mem := leafClasper.end_mem
  band_meets := leafClasper.band_meets
  mem_interior := leafClasper.mem_interior
  disjoint_link := ⟨fun c z x _ hx =>
      circFun_notMem_range_piece_leaf hh (proj x) c ⟨z, hx⟩,
    fun _ p x hx => circFun_notMem_range_bandFun h (proj x) ⟨p, hx⟩⟩
  diskLeaf_meets c hc := absurd hc (by simp [leafClasper, iClasper])
  card_ends := leafClasper.card_ends
  output := leafClasper.output
  target_output := leafClasper.target_output

/-- The I-shaped leaf clasper for the round circle at height `0`. -/
def leafClasperZero : Clasper (circLink 0) := leafClasperOver 0 (by norm_num)

/-- The I-shaped leaf clasper for the round circle at height `1`. -/
def leafClasperOne : Clasper (circLink 1) := leafClasperOver 1 (by norm_num)

/-- The circles at the heights `0` and `1` differ at every point of the source. -/
theorem circLink_zero_apply_ne_one (x : circPattern.Source) :
    (circLink 0).toFun x ≠ (circLink 1).toFun x := by
  intro h
  have h2 : (3 * (proj x : ℂ).im + 0 : ℝ) = 3 * (proj x : ℂ).im + 1 := congrArg Prod.snd h
  linarith

/-- The point `(-2, 1)` of the circle at height `1` is not on the circle at height `0`. -/
theorem circLink_one_notMem_range_zero :
    (circLink 1).toFun (Sum.inl ⟨(), 1⟩) ∉ range (circLink 0).toFun := by
  rintro ⟨x, hx⟩
  have hc := circle_re_sq_add_im_sq (proj x)
  have h1 : (3 * (proj x : ℂ).im + 0 : ℝ) = 3 * ((1 : Circle) : ℂ).im + 1 := congrArg Prod.snd hx
  have h2 : ((-5 + 3 * (proj x : ℂ).re : ℝ) : ℂ).re =
      ((-5 + 3 * ((1 : Circle) : ℂ).re : ℝ) : ℂ).re := congrArg (fun q : ℂ × ℝ => q.1.re) hx
  simp only [Complex.ofReal_re, Circle.coe_one, Complex.one_re, Complex.one_im] at h1 h2
  nlinarith

/-- The smooth transition takes the value `½` at `½`. -/
theorem _root_.Real.smoothTransition_one_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hp := expNegInvGlue.pos_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
  rw [Real.smoothTransition, h]
  field_simp
  ring

/-- The smooth transition function leaves `0` with slope `0`: it is `o(t)` as `t → 0`. -/
theorem _root_.Real.smoothTransition_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 ≤ t → t < δ → Real.smoothTransition t ≤ ε * t := by
  have hd : DifferentiableAt ℝ Real.smoothTransition 0 :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero
  have h1 : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition 0) (Iic 0) 0 :=
    hd.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt Real.smoothTransition 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
      (fun x hx => Real.smoothTransition.zero_of_nonpos hx)
      (Real.smoothTransition.zero_of_nonpos le_rfl)
  have h0 : deriv Real.smoothTransition 0 = 0 := (uniqueDiffWithinAt_Iic 0).eq_deriv _ h1 h2
  have h3 := hd.hasDerivAt
  rw [h0, hasDerivAt_iff_isLittleO_nhds_zero] at h3
  have h4 := h3.def hε
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
  have h6 := h5 (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht0])
  simp only [zero_add, Real.smoothTransition.zero, sub_zero, smul_eq_mul, mul_zero,
    Real.norm_eq_abs] at h6
  rwa [abs_of_nonneg (Real.smoothTransition.nonneg t), abs_of_nonneg ht0] at h6

/-- The smooth transition function arrives at `1` with slope `0`: `1 - S(t)` is `o(1 - t)` as
`t → 1`. -/
theorem _root_.Real.one_sub_smoothTransition_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, t ≤ 1 → 1 - δ < t → 1 - Real.smoothTransition t ≤ ε * (1 - t) := by
  have hd : DifferentiableAt ℝ Real.smoothTransition 1 :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt one_ne_zero
  have h1 : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition 1) (Ici 1) 1 :=
    hd.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt Real.smoothTransition 0 (Ici 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
      (fun x hx => Real.smoothTransition.one_of_one_le hx)
      (Real.smoothTransition.one_of_one_le le_rfl)
  have h0 : deriv Real.smoothTransition 1 = 0 := (uniqueDiffWithinAt_Ici 1).eq_deriv _ h1 h2
  have h3 := hd.hasDerivAt
  rw [h0, hasDerivAt_iff_isLittleO_nhds_zero] at h3
  have h4 := h3.def hε
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨δ, hδ, fun t ht1 htδ => ?_⟩
  have h6 := h5 (y := t - 1) (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)
  simp only [add_sub_cancel, Real.smoothTransition.one, smul_eq_mul, mul_zero, sub_zero,
    Real.norm_eq_abs] at h6
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one t)),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht1)] at h6
  exact h6

end PlaneClasper
