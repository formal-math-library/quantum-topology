import Canon.Topology.Knot.Clasper.BandKit

/-!
# The band, the empty link and the pieces of the I-shaped claspers in `ℂ × ℝ`

The parts of the I-shaped claspers of `ℂ × ℝ` that do not depend on the definition of a clasper:
the band along the real axis between the unit circles about `-2` and `2` (`PlaneClasper.band`), the
empty link (`PlaneClasper.link`), and what the laws of a clasper ask of two pieces
`z ↦ (∓2 + z, 0)` on sets between the unit circle and the closed unit disc, joined by this band.

The file does not import `Canon.Topology.Knot.Clasper.Basic`, so the claspers are
described by bare maps and sets.
-/

noncomputable section

namespace PlaneClasper

open Set unitInterval
open scoped Manifold ContDiff

/-- The height coordinate `y = (t - ½)/2 ∈ [-¼, ¼]` across the band. -/
def bandY (t : I) : ℝ := ((t : ℝ) - 1 / 2) / 2

/-- `a = √(1 - y²)`, so that `a + iy` lies on the unit circle. -/
def bandA (t : I) : ℝ := Real.sqrt (1 - bandY t ^ 2)

/-- `a² = 1 - y²`. -/
theorem bandA_sq (t : I) : bandA t ^ 2 = 1 - bandY t ^ 2 := by
  have hy : bandY t ^ 2 ≤ 1 / 16 := by
    have h1 := t.2.1; have h2 := t.2.2
    unfold bandY
    nlinarith
  exact Real.sq_sqrt (by linarith)

/-- `0 ≤ a`. -/
theorem bandA_nonneg (t : I) : 0 ≤ bandA t := Real.sqrt_nonneg _

/-- `a ≤ 1`. -/
theorem bandA_le_one (t : I) : bandA t ≤ 1 := by
  rw [bandA, Real.sqrt_le_one]; nlinarith [sq_nonneg (bandY t)]

/-- The band `(s, t) ↦ ((a - 2)(1 - 2s) + iy, 0)`, from the arc `-2 + (a + iy)` of the outer
circle about `-2` to the arc `2 + (-a + iy)` of that about `2`. -/
def bandFun (p : I × I) : ℂ × ℝ :=
  (((bandA p.2 - 2) * (1 - 2 * (p.1 : ℝ)) : ℝ) + (bandY p.2 : ℂ) * Complex.I, 0)

/-- The band map is continuous. -/
theorem continuous_bandFun : Continuous bandFun := by
  unfold bandFun bandA bandY; fun_prop

/-- The real part of the band map. -/
theorem bandFun_re (p : I × I) :
    (bandFun p).1.re = (bandA p.2 - 2) * (1 - 2 * (p.1 : ℝ)) := by
  simp [bandFun]

/-- The imaginary part of the band map. -/
theorem bandFun_im (p : I × I) : (bandFun p).1.im = bandY p.2 := by
  simp [bandFun]

/-- The band map is injective. -/
theorem bandFun_injective : Function.Injective bandFun := by
  intro p q h
  have him : bandY p.2 = bandY q.2 := by rw [← bandFun_im, ← bandFun_im, h]
  have ht : p.2 = q.2 := Subtype.ext (by unfold bandY at him; linarith)
  have hre := congrArg (fun x : ℂ × ℝ => x.1.re) h
  simp only [bandFun_re, ht] at hre
  have ha : bandA q.2 - 2 ≠ 0 := by linarith [bandA_le_one q.2]
  have hs := mul_left_cancel₀ ha hre
  exact Prod.ext (Subtype.ext (by linarith)) ht

/-- `‖z‖² = (Re z)² + (Im z)²`. -/
theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- `sg·a + iy` (`sg = ±1`) lies on the unit circle. -/
theorem norm_arc (t : I) (sg : ℝ) (hsg : sg ^ 2 = 1) :
    ‖((sg * bandA t : ℝ) : ℂ) + (bandY t : ℂ) * Complex.I‖ = 1 := by
  have h := norm_sq_eq_re_sq_add_im_sq (((sg * bandA t : ℝ) : ℂ) + (bandY t : ℂ) * Complex.I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add] at h
  rw [mul_pow, hsg, one_mul, bandA_sq] at h
  have h0 := norm_nonneg (((sg * bandA t : ℝ) : ℂ) + (bandY t : ℂ) * Complex.I)
  nlinarith

/-- The empty pattern on `ℂ × ℝ`: no circles, no arcs. -/
def pattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Empty
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

/-- The empty pattern on `ℂ × ℝ` has an empty 1-manifold. -/
instance isEmpty_pattern_source : IsEmpty pattern.Source :=
  ⟨fun x => by rcases x with ⟨c, _⟩ | ⟨a, _⟩; exacts [Empty.elim c, Empty.elim a]⟩

/-- The empty link of the empty pattern on `ℂ × ℝ`. -/
def link : pattern.Link where
  toFun := ⟨isEmptyElim, continuous_iff_continuousAt.2 fun x => isEmptyElim x⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior x _ := isEmptyElim x
  tame := ⟨⟨fun x => isEmptyElim x.1, continuous_iff_continuousAt.2 fun x => isEmptyElim x.1⟩,
    fun x => isEmptyElim x.1, fun x => isEmptyElim x, fun e => e.1.elim⟩

/-- The band map read on the whole plane,
`(s, t) ↦ ((√(1 - ((t - ½)/2)²) - 2)(1 - 2s) + i (t - ½)/2, 0)`; on the unit square it is the band
map. -/
def bandPlane (q : ℝ × ℝ) : ℂ × ℝ :=
  (((Real.sqrt (1 - ((q.2 - 1 / 2) / 2) ^ 2) - 2) * (1 - 2 * q.1) : ℝ) +
    (((q.2 - 1 / 2) / 2 : ℝ) : ℂ) * Complex.I, 0)

/-- The plane map is smooth near the unit square (there the radicand is at least `15/16`). -/
theorem contDiffAt_bandPlane (p : I × I) :
    ContDiffAt ℝ ∞ bandPlane (SmoothBandKit.squareIncl p) := by
  have hr : 0 < 1 - (((SmoothBandKit.squareIncl p).2 - 1 / 2) / 2) ^ 2 := by
    have h1 := p.2.2.1
    have h2 := p.2.2.2
    show 0 < 1 - (((p.2 : ℝ) - 1 / 2) / 2) ^ 2
    nlinarith
  unfold bandPlane
  refine ContDiffAt.prodMk ?_ contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sqrt (1 - ((q.2 - 1 / 2) / 2) ^ 2))
      (SmoothBandKit.squareIncl p) :=
    ContDiffAt.sqrt (by fun_prop) hr.ne'
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      (Real.sqrt (1 - ((q.2 - 1 / 2) / 2) ^ 2) - 2) * (1 - 2 * q.1))
      (SmoothBandKit.squareIncl p) :=
    (h1.sub contDiffAt_const).mul (by fun_prop)
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.2 - 1 / 2) / 2) (SmoothBandKit.squareIncl p) := by
    fun_prop
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h2).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ h3).mul contDiffAt_const)

/-- The plane map has injective derivative at the points of the unit square: along the second
axis its imaginary part moves at rate `½`, along the first its real part at rate
`-2 (a - 2) ≠ 0`. -/
theorem fderiv_bandPlane_injective (p : I × I) :
    Function.Injective (fderiv ℝ bandPlane (SmoothBandKit.squareIncl p)) := by
  set q := SmoothBandKit.squareIncl p with hq
  set D := fderiv ℝ bandPlane q
  have hD : HasFDerivAt bandPlane D q :=
    ((contDiffAt_bandPlane p).differentiableAt (by simp)).hasFDerivAt
  let P : ℂ × ℝ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have hP : HasFDerivAt (fun x => P (bandPlane x)) (P.comp D) q := P.hasFDerivAt.comp q hD
  have hPe : (fun x => P (bandPlane x)) = fun x : ℝ × ℝ => 1 / 2 * (x.2 - 1 / 2) := by
    funext x
    simp [P, bandPlane]
    ring
  have hL : HasFDerivAt (fun x : ℝ × ℝ => 1 / 2 * (x.2 - 1 / 2))
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).sub_const (1 / 2)).const_mul (1 / 2)
  rw [hPe] at hP
  have k2 : ∀ v, (D v).1.im = v.2 / 2 := fun v => by
    have := DFunLike.congr_fun (hP.unique hL) v
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      Complex.imCLM_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul] at this
    rw [this]; ring
  set a := Real.sqrt (1 - ((q.2 - 1 / 2) / 2) ^ 2)
  have ha : a - 2 ≠ 0 := by
    have : a ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg ((q.2 - 1 / 2) / 2)]
    linarith
  let Q : ℂ × ℝ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have hl : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hD' : HasFDerivAt bandPlane D (q.1, q.2) := hD
  have hc := HasFDerivAt.comp_hasDerivAt (l := bandPlane) q.1 hD' hl
  have hQ0 := Q.hasFDerivAt.comp_hasDerivAt q.1 hc
  have hQ : HasDerivAt (fun s : ℝ => (a - 2) * (1 - 2 * s)) (Q (D ((1 : ℝ), (0 : ℝ)))) q.1 :=
    hQ0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [Q, bandPlane, a])
  have hR : HasDerivAt (fun s : ℝ => (a - 2) * (1 - 2 * s)) ((a - 2) * (-2)) q.1 := by
    have := ((hasDerivAt_id q.1).const_mul 2).const_sub 1 |>.const_mul (a - 2)
    simpa using this
  have k1 : (D ((1 : ℝ), (0 : ℝ))).1.re = (a - 2) * (-2) := hQ.unique hR
  intro w w' hw
  have hv' : D (w - w') = 0 := by rw [map_sub, hw, sub_self]
  set v := w - w' with hvd
  have e2 : v.2 = 0 := by
    have := congrArg (fun x : ℂ × ℝ => x.1.im) hv'
    simp only [k2, Prod.fst_zero, Complex.zero_im] at this
    linarith
  have hsplit : v = v.1 • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [e2]
  rw [hsplit, map_smul] at hv'
  have h1 := congrArg (fun x : ℂ × ℝ => x.1.re) hv'
  simp only [Prod.smul_fst, Complex.smul_re, smul_eq_mul, k1, Prod.fst_zero,
    Complex.zero_re, mul_eq_zero, ha, false_or] at h1
  have e1 : v.1 = 0 := by
    rcases h1 with h1 | h1
    · exact h1
    · norm_num at h1
  have hv0 : v = 0 := Prod.ext e1 e2
  exact sub_eq_zero.1 hv0

/-- The band of the I-shaped claspers. -/
def band : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  toFun := ⟨bandFun, continuous_bandFun⟩
  contMDiff_toFun := SmoothBandKit.contMDiff_of _ bandPlane rfl contDiffAt_bandPlane
  mfderiv_injective := SmoothBandKit.mfderiv_injective_of _ bandPlane rfl
    (fun p => (contDiffAt_bandPlane p).differentiableAt (by simp)) fderiv_bandPlane_injective
  isEmbedding := SmoothBandKit.isEmbedding_of _ bandFun_injective

/-- The end `(e, false)` of the band is on the constituent `0` (about `-2`), the end `(e, true)`
on the constituent `1` (about `2`). -/
def target (x : Unit × Bool) : Fin 2 := if x.2 then 1 else 0

/-- A piece `z ↦ (a + z, 0)` on a set of the plane is the middle slice of an embedded slab. -/
theorem exists_thickening (S : Set ℂ) (a : ℂ) :
    ∃ T : C(S × I, ℂ × ℝ), Function.Injective T ∧
      ∀ z : S, T (z, ⟨1 / 2, by norm_num, by norm_num⟩) = (a + (z : ℂ), 0) :=
  ⟨⟨fun q => (a + (q.1 : ℂ), (q.2 : ℝ) - 1 / 2), by fun_prop⟩, by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext (by linarith [h.2])), fun z => by
    simp only [ContinuousMap.coe_mk]
    exact Prod.ext rfl (by norm_num)⟩

/-- Two pieces `z ↦ (∓2 + z, 0)` on subsets of the closed unit disc are disjoint and
injective. -/
theorem piece_injective_of {S : Fin 2 → Set ℂ} (hS : ∀ c, S c ⊆ Metric.closedBall (0 : ℂ) 1) :
    Function.Injective fun x : Σ c, S c =>
      (((![-2, 2] : Fin 2 → ℂ) x.1 + (x.2 : ℂ), (0 : ℝ)) : ℂ × ℝ) := by
  rintro ⟨c, z⟩ ⟨c', z'⟩ h
  simp only [Prod.mk.injEq, and_true] at h
  have hz := mem_closedBall_zero_iff.1 (hS c z.2)
  have hz' := mem_closedBall_zero_iff.1 (hS c' z'.2)
  have a := Complex.abs_re_le_norm (z : ℂ)
  have b := Complex.abs_re_le_norm (z' : ℂ)
  have hre := congrArg Complex.re h
  have c0 : (![-2, 2] : Fin 2 → ℂ) 0 = -2 := rfl
  have c1 : (![-2, 2] : Fin 2 → ℂ) 1 = 2 := rfl
  fin_cases c <;> fin_cases c'
  · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_left_cancel h)))
  · simp only [Fin.zero_eta, Fin.mk_one, c0, c1, Complex.add_re, Complex.neg_re,
      Complex.re_ofNat] at hre
    linarith [abs_le.1 a, abs_le.1 b]
  · simp only [Fin.zero_eta, Fin.mk_one, c0, c1, Complex.add_re, Complex.neg_re,
      Complex.re_ofNat] at hre
    linarith [abs_le.1 a, abs_le.1 b]
  · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_left_cancel h)))

/-- The one band is injective on `Unit × I × I`. -/
theorem band_injective_unit :
    Function.Injective fun x : Unit × I × I => band.toFun x.2 := by
  rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
  exact Prod.ext rfl (bandFun_injective h)

/-- Each end of the band lies on the unit circle about the centre of its piece. -/
theorem exists_end {S : Fin 2 → Set ℂ} (hS : ∀ c, Metric.sphere (0 : ℂ) 1 ⊆ S c) (b : Bool)
    (t : I) : ∃ z : S (target ((), b)), ‖(z : ℂ)‖ = 1 ∧
      (((![-2, 2] : Fin 2 → ℂ) (target ((), b)) + (z : ℂ), (0 : ℝ)) : ℂ × ℝ) =
        band.toFun (if b then 1 else 0, t) := by
  have c0 : (![-2, 2] : Fin 2 → ℂ) 0 = -2 := rfl
  have c1 : (![-2, 2] : Fin 2 → ℂ) 1 = 2 := rfl
  cases b
  · refine ⟨⟨_, hS _ (mem_sphere_zero_iff_norm.2 (norm_arc t 1 (by norm_num)))⟩,
      norm_arc t 1 (by norm_num), ?_⟩
    show ((![-2, 2] : Fin 2 → ℂ) 0 + _, (0 : ℝ)) = bandFun (0, t)
    refine Prod.ext ?_ rfl
    apply Complex.ext
    · simp [bandFun, c0]; ring
    · simp [bandFun, c0]
  · refine ⟨⟨_, hS _ (mem_sphere_zero_iff_norm.2 (norm_arc t (-1) (by norm_num)))⟩,
      norm_arc t (-1) (by norm_num), ?_⟩
    show ((![-2, 2] : Fin 2 → ℂ) 1 + _, (0 : ℝ)) = bandFun (1, t)
    refine Prod.ext ?_ rfl
    apply Complex.ext
    · simp [bandFun, c1]; ring
    · simp [bandFun, c1]

/-- The band meets a piece `z ↦ (∓2 + z, 0)` on a subset of the closed unit disc only along its
end on that piece. -/
theorem band_meets_of {S : Fin 2 → Set ℂ} (hS : ∀ c, S c ⊆ Metric.closedBall (0 : ℂ) 1)
    (p : I × I) (c : Fin 2) (z : S c)
    (h : band.toFun p = (((![-2, 2] : Fin 2 → ℂ) c + (z : ℂ), (0 : ℝ)) : ℂ × ℝ)) :
    p.1 = 0 ∧ target ((), false) = c ∨ p.1 = 1 ∧ target ((), true) = c := by
  have h1 : (bandFun p).1 = (![-2, 2] : Fin 2 → ℂ) c + (z : ℂ) := congrArg Prod.fst h
  have hz := mem_closedBall_zero_iff.1 (hS c z.2)
  have hn := norm_sq_eq_re_sq_add_im_sq (z : ℂ)
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  rw [bandFun_re] at hre
  rw [bandFun_im] at him
  have ha0 := bandA_nonneg p.2
  have ha1 := bandA_le_one p.2
  have ha2 := bandA_sq p.2
  have hs0 := p.1.2.1
  have hs1 := p.1.2.2
  have hz2 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
  have c0 : (![-2, 2] : Fin 2 → ℂ) 0 = -2 := rfl
  have c1 : (![-2, 2] : Fin 2 → ℂ) 1 = 2 := rfl
  fin_cases c
  · simp only [Fin.zero_eta, c0, Complex.add_re, Complex.neg_re,
      Complex.re_ofNat, Complex.add_im, Complex.neg_im, Complex.im_ofNat, neg_zero, zero_add]
      at hre him
    have hk : (z : ℂ).re = bandA p.2 + 2 * (p.1 : ℝ) * (2 - bandA p.2) := by linarith
    rw [hk, ← him] at hn
    have hs : (p.1 : ℝ) = 0 := by
      nlinarith [mul_nonneg (mul_nonneg ha0 hs0) (by linarith : (0 : ℝ) ≤ 2 - bandA p.2),
        mul_nonneg hs0 hs0]
    exact Or.inl ⟨Subtype.ext hs, rfl⟩
  · simp only [Fin.mk_one, c1, Complex.add_re, Complex.re_ofNat,
      Complex.add_im, Complex.im_ofNat, zero_add] at hre him
    have hk : (z : ℂ).re = -(bandA p.2 + 2 * (1 - (p.1 : ℝ)) * (2 - bandA p.2)) := by
      linarith
    rw [hk, ← him] at hn
    have hs : (p.1 : ℝ) = 1 := by
      nlinarith [mul_nonneg (mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 - p.1))
        (by linarith : (0 : ℝ) ≤ 2 - bandA p.2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p.1) (by linarith : (0 : ℝ) ≤ 1 - p.1)]
    exact Or.inr ⟨Subtype.ext hs, rfl⟩

/-- The band stays within distance less than `2` of the imaginary axis: it misses the centres
`∓2` of the two pieces. -/
theorem abs_bandFun_re_lt_two (p : I × I) : |(bandFun p).1.re| < 2 := by
  rw [bandFun_re]
  have ha0 := bandA_nonneg p.2
  have ha2 := bandA_sq p.2
  have hy : bandY p.2 ^ 2 ≤ 1 / 16 := by
    have h1 := p.2.2.1
    have h2 := p.2.2.2
    unfold bandY
    nlinarith
  have ha : 0 < bandA p.2 := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · rw [← h] at ha2
      nlinarith
  have hs0 := p.1.2.1
  have hs1 := p.1.2.2
  rw [abs_lt]
  constructor <;> nlinarith [bandA_le_one p.2]

/-- A piece `z ↦ (∓2 + z, 0)` on a subset of the closed unit disc misses the point `(0, 0)` of
the band. -/
theorem piece_ne_zero {c : Fin 2} {z : ℂ} (hz : ‖z‖ ≤ 1) : (![-2, 2] : Fin 2 → ℂ) c + z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have a := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  have c0 : (![-2, 2] : Fin 2 → ℂ) 0 = -2 := rfl
  have c1 : (![-2, 2] : Fin 2 → ℂ) 1 = 2 := rfl
  fin_cases c
  · simp only [Fin.zero_eta, c0, Complex.add_re, Complex.neg_re, Complex.re_ofNat,
      Complex.zero_re] at hre
    linarith [a.1, a.2]
  · simp only [Fin.mk_one, c1, Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith [a.1, a.2]

end PlaneClasper
