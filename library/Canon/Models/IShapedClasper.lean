import Canon.Topology.Knot.Clasper.Basic
import Canon.Topology.Knot.Clasper.BandKit

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace IShapedClasper

open Clasper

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

/-- The band `(s, t) ↦ ((a - 2)(1 - 2s) + iy, 0)`, from the arc `-2 + (a + iy)` of the
outer circle of the leaf about `-2` to the arc `2 + (-a + iy)` of that about `2`. -/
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
def planePattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Empty
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

/-- The empty pattern on `ℂ × ℝ` has an empty 1-manifold. -/
instance isEmpty_planePattern_source : IsEmpty planePattern.Source :=
  ⟨fun x => by rcases x with ⟨c, _⟩ | ⟨a, _⟩; exacts [Empty.elim c, Empty.elim a]⟩

/-- The empty link of the empty pattern on `ℂ × ℝ`. -/
def planeLink : planePattern.Link where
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

/-- The plane map is smooth near the unit square (there the radicand is at least
`15/16`). -/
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

/-- The plane map has injective derivative at the points of the unit square: along the
second axis its imaginary part moves at rate `½`, along the first its real part at rate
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

/-- The band of the I-clasper. -/
def iBand : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  toFun := ⟨bandFun, continuous_bandFun⟩
  contMDiff_toFun := SmoothBandKit.contMDiff_of _ bandPlane rfl contDiffAt_bandPlane
  mfderiv_injective := SmoothBandKit.mfderiv_injective_of _ bandPlane rfl
    (fun p => (contDiffAt_bandPlane p).differentiableAt (by simp)) fderiv_bandPlane_injective
  isEmbedding := SmoothBandKit.isEmbedding_of _ bandFun_injective

/-- Every constituent of the I-clasper is a leaf. -/
def iKind (_ : Fin 2) : ConstituentKind := .leaf

/-- The end `(e, false)` is on the leaf `0` (about `-2`), the end `(e, true)` on the
leaf `1`. -/
def iTarget (x : Unit × Bool) : Fin 2 := if x.2 then 1 else 0

/-- The leaf `c`, `z ↦ (cᵢ + z, 0)` on the annulus `½ ≤ ‖z‖ ≤ 1`. -/
def iPiece (c : Fin 2) : C((iKind c).model, ℂ × ℝ) :=
  ⟨fun z => (BasicClasper.center c + (z : ℂ), 0), by fun_prop⟩

/-- A point of the leaf model has norm at most `1`. -/
theorem norm_le_one_of_mem {c : Fin 2} (z : (iKind c).model) : ‖(z : ℂ)‖ ≤ 1 := z.2.2

/-- The point `sg·a + iy` (`sg = ±1`) of the unit circle, in the leaf model. -/
def arcPoint (c : Fin 2) (t : I) (sg : ℝ) (hsg : sg ^ 2 = 1) : (iKind c).model :=
  ⟨((sg * bandA t : ℝ) : ℂ) + (bandY t : ℂ) * Complex.I, by
    show 1 / 2 ≤ _ ∧ _ ≤ 1
    rw [norm_arc t sg hsg]; norm_num⟩

/-- The I-shaped clasper in `ℂ × ℝ`: two leaves (the annuli about `-2` and `2`) and one edge,
Habiro's basic clasper viewed as a clasper, for the empty link; it has no node.
Catalogue: none; auxiliary to qt-def-clasper. -/
def iClasper : Clasper planeLink where
  Constituent := Fin 2
  kind := iKind
  Edge := Unit
  target := iTarget
  piece := iPiece
  piece_tame c := ⟨⟨fun q => (BasicClasper.center c + (q.1 : ℂ), (q.2 : ℝ) - 1 / 2),
      by fun_prop⟩, by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext (by linarith [h.2])), fun z => by
    simp only [ContinuousMap.coe_mk, iPiece]
    exact Prod.ext rfl (by norm_num)⟩
  band _ := iBand
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    simp only [iPiece, ContinuousMap.coe_mk, Prod.mk.injEq, and_true] at h
    have hz := norm_le_one_of_mem z
    have hz' := norm_le_one_of_mem z'
    have a := Complex.abs_re_le_norm (z : ℂ)
    have b := Complex.abs_re_le_norm (z' : ℂ)
    have hre := congrArg Complex.re h
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    fin_cases c <;> fin_cases c'
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_left_cancel h)))
    · simp only [Fin.zero_eta, Fin.mk_one, c0, c1, Complex.add_re, Complex.neg_re,
        Complex.re_ofNat] at hre
      linarith [abs_le.1 a, abs_le.1 b]
    · simp only [Fin.zero_eta, Fin.mk_one, c0, c1, Complex.add_re, Complex.neg_re,
        Complex.re_ofNat] at hre
      linarith [abs_le.1 a, abs_le.1 b]
    · exact Sigma.ext rfl (heq_of_eq (Subtype.ext (add_left_cancel h)))
  band_injective := by
    rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
    exact Prod.ext rfl (bandFun_injective h)
  end_mem e b t := by
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    cases b
    · refine ⟨arcPoint 0 t 1 (by norm_num), norm_arc t 1 (by norm_num), ?_⟩
      show (BasicClasper.center 0 + _, (0 : ℝ)) = bandFun (0, t)
      refine Prod.ext ?_ rfl
      apply Complex.ext
      · simp [bandFun, c0, arcPoint]; ring
      · simp [bandFun, c0, arcPoint]
    · refine ⟨arcPoint 1 t (-1) (by norm_num), norm_arc t (-1) (by norm_num), ?_⟩
      show (BasicClasper.center 1 + _, (0 : ℝ)) = bandFun (1, t)
      refine Prod.ext ?_ rfl
      apply Complex.ext
      · simp [bandFun, c1, arcPoint]; ring
      · simp [bandFun, c1, arcPoint]
  band_meets e p c z h := by
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    have h1 : (bandFun p).1 = BasicClasper.center c + (z : ℂ) := congrArg Prod.fst h
    have hz := norm_le_one_of_mem z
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
    fin_cases c
    · simp only [Fin.zero_eta, c0, Complex.add_re, Complex.neg_re, Complex.re_ofNat,
        Complex.add_im, Complex.neg_im, Complex.im_ofNat, neg_zero, zero_add] at hre him
      have hk : (z : ℂ).re = bandA p.2 + 2 * (p.1 : ℝ) * (2 - bandA p.2) := by linarith
      rw [hk, ← him] at hn
      have hs : (p.1 : ℝ) = 0 := by
        nlinarith [mul_nonneg (mul_nonneg ha0 hs0) (by linarith : (0 : ℝ) ≤ 2 - bandA p.2),
          mul_nonneg hs0 hs0]
      exact Or.inl ⟨Subtype.ext hs, rfl⟩
    · simp only [Fin.mk_one, c1, Complex.add_re, Complex.re_ofNat, Complex.add_im,
        Complex.im_ofNat, zero_add] at hre him
      have hk : (z : ℂ).re = -(bandA p.2 + 2 * (1 - (p.1 : ℝ)) * (2 - bandA p.2)) := by
        linarith
      rw [hk, ← him] at hn
      have hs : (p.1 : ℝ) = 1 := by
        nlinarith [mul_nonneg (mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 - p.1))
          (by linarith : (0 : ℝ) ≤ 2 - bandA p.2),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p.1) (by linarith : (0 : ℝ) ≤ 1 - p.1)]
      exact Or.inr ⟨Subtype.ext hs, rfl⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets c h := absurd h (by simp [iKind])
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    fin_cases c <;> rfl
  output c := absurd c.2 (by simp [iKind])
  target_output c := absurd c.2 (by simp [iKind])

/-- The two constituents of the I-clasper are leaves, `0` about `-2` and `1` about `2`: neither
is a node, a box or a disk-leaf. -/
theorem iClasper_kind (c : Fin 2) : iClasper.kind c = .leaf := rfl

end IShapedClasper
