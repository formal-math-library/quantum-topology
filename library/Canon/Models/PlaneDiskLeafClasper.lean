import Canon.Models.PlaneClasper
import Canon.Topology.Knot.FiniteType.ForestScheme

noncomputable section

namespace PlaneDiskLeafClasper

open Set unitInterval Clasper
open scoped Manifold ContDiff

/-- The pattern on `ℂ × ℝ` with two circles, `false` and `true`, and no arcs.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def twoPattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Bool
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

/-- The source of `twoPattern` read as `Bool × S¹`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def proj : C(twoPattern.Source, Bool × Circle) :=
  ⟨Sum.elim (fun x => (x.1, x.2)) (fun x => x.1.elim),
    continuous_sum_dom.2 ⟨continuous_sigma fun _ => continuous_const.prodMk continuous_id,
      continuous_sigma (·.elim)⟩⟩

/-- The reading of the source as `Bool × S¹` is injective.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem proj_injective : Function.Injective proj := by
  rintro (⟨b, ζ⟩ | ⟨a, _⟩) (⟨b', ζ'⟩ | ⟨a', _⟩) h
  · simp only [proj, ContinuousMap.coe_mk, Sum.elim_inl] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · exact a'.elim
  · exact a.elim
  · exact a.elim

/-- The shift of the real part of the circle `b`: `0` for `false`, `10` for `true`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def shiftRe (b : Bool) : ℝ := if b then 10 else 0

/-- The thickened circle `b`: the thickened circle of `PlaneClasper` about `(-5, 0)`, moved by
`shiftRe b` along the real axis.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def thickAll (x : Bool × Circle × I × I) : ℂ × ℝ :=
  PlaneClasper.thick 0 x.2 + (((shiftRe x.1 : ℝ) : ℂ), 0)

/-- The thickened circles are continuous.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem continuous_thickAll : Continuous thickAll :=
  continuous_prod_of_discrete_left.2 fun b =>
    (PlaneClasper.continuous_thick 0).add
      (continuous_const : Continuous fun _ : Circle × I × I => (((shiftRe b : ℝ) : ℂ), (0 : ℝ)))

/-- The real part of a point of the thickened circle of `PlaneClasper` is at most `-19/10`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem thick_re_le (x : Circle × I × I) : (PlaneClasper.thick 0 x).1.re ≤ -19 / 10 := by
  obtain ⟨ζ, s, u⟩ := x
  have hu1 := u.2.1
  have hu2 := u.2.2
  have hre := Complex.abs_re_le_norm (ζ : ℂ)
  rw [Circle.norm_coe] at hre
  have hb := abs_le.1 hre
  simp only [PlaneClasper.thick, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left hb.2 (by linarith : (0 : ℝ) ≤ 3 + ((u : ℝ) - 1 / 2) / 5),
    mul_le_mul_of_nonneg_left hb.1 (by linarith : (0 : ℝ) ≤ 3 + ((u : ℝ) - 1 / 2) / 5)]

/-- The real part of a point of the thickened circle of `PlaneClasper` is at least `-81/10`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem thick_re_ge (x : Circle × I × I) : -81 / 10 ≤ (PlaneClasper.thick 0 x).1.re := by
  obtain ⟨ζ, s, u⟩ := x
  have hu1 := u.2.1
  have hu2 := u.2.2
  have hre := Complex.abs_re_le_norm (ζ : ℂ)
  rw [Circle.norm_coe] at hre
  have hb := abs_le.1 hre
  simp only [PlaneClasper.thick, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, add_zero]
  nlinarith [mul_le_mul_of_nonneg_left hb.2 (by linarith : (0 : ℝ) ≤ 3 + ((u : ℝ) - 1 / 2) / 5),
    mul_le_mul_of_nonneg_left hb.1 (by linarith : (0 : ℝ) ≤ 3 + ((u : ℝ) - 1 / 2) / 5)]

/-- The two thickened circles together are injective: each is, and their real parts lie in
`[-81/10, -19/10]` and `[19/10, 81/10]`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem thickAll_injective : Function.Injective thickAll := by
  rintro ⟨b, x⟩ ⟨b', x'⟩ h
  have hre := congrArg (fun p : ℂ × ℝ => p.1.re) h
  simp only [thickAll, Prod.fst_add, Complex.add_re, Complex.ofReal_re] at hre
  have h1 := thick_re_le x
  have h2 := thick_re_le x'
  have h3 := thick_re_ge x
  have h4 := thick_re_ge x'
  have hb : b = b' := by
    cases b <;> cases b' <;> simp only [shiftRe] at hre <;> norm_num at hre
    · rfl
    · linarith
    · linarith
    · rfl
  subst hb
  exact Prod.ext rfl (PlaneClasper.thick_injective 0 (add_right_cancel h))

/-- The circle `b` of the link: `ζ ↦ (-5 + shiftRe b + 3 Re ζ, 3 Im ζ)`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def circ (p : Bool × Circle) : ℂ × ℝ :=
  (((-5 + shiftRe p.1 + 3 * (p.2 : ℂ).re : ℝ) : ℂ), 3 * (p.2 : ℂ).im)

/-- The circles are continuous.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem continuous_circ : Continuous circ :=
  continuous_prod_of_discrete_left.2 fun _ => by unfold circ; fun_prop

/-- The core of the thickened circle `b` is the circle `b`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem thickAll_half (b : Bool) (ζ : Circle) :
    thickAll (b, ζ, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
      circ (b, ζ) := by
  rw [thickAll, PlaneClasper.thick_half]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [PlaneClasper.circFun, circ]
  ring

/-- The two-component link of `twoPattern`: the circles of radius `3` about `(-5, 0)` and `(5, 0)`
in the vertical plane `Im w = 0`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def twoLink : twoPattern.Link where
  toFun := ⟨fun x => circ (proj x), continuous_circ.comp proj.continuous⟩
  toFun_boundaryPoint e := e.1.elim
  mem_interior _ _ := by rw [ModelWithCorners.interior_eq_univ]; trivial
  tame := ⟨⟨fun q => thickAll ((proj q.1).1, (proj q.1).2, q.2),
      continuous_thickAll.comp (by fun_prop)⟩,
    fun q q' hq => by
      have h' := thickAll_injective hq
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (proj_injective (Prod.ext h'.1 h'.2.1)) h'.2.2,
    fun x => thickAll_half (proj x).1 (proj x).2, fun e => e.1.elim⟩

/-- At height `0` the link lies on the real axis, at `-8`, `-2`, `2` or `8`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem twoLink_height_zero (x : twoPattern.Source) (hx : (twoLink.toFun x).2 = 0) :
    ∃ r : ℝ, (twoLink.toFun x).1 = r ∧ (r = -8 ∨ r = -2 ∨ r = 2 ∨ r = 8) := by
  rcases x with ⟨b, ζ⟩ | ⟨a, _⟩
  · change (circ (b, ζ)).2 = 0 at hx
    change ∃ r : ℝ, (circ (b, ζ)).1 = r ∧ _
    simp only [circ] at hx ⊢
    have him : (ζ : ℂ).im = 0 := by linarith
    have hc := PlaneClasper.circle_re_sq_add_im_sq ζ
    rw [him] at hc
    have hre : (ζ : ℂ).re = 1 ∨ (ζ : ℂ).re = -1 := by
      have : ((ζ : ℂ).re - 1) * ((ζ : ℂ).re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    refine ⟨_, rfl, ?_⟩
    cases b <;> rcases hre with h | h <;> simp only [shiftRe, h] <;> norm_num
  · exact a.elim

/-- The circle `false` near the point `(-2, 0)`, parametrised by its height.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def circShift : C(I, ℂ) :=
  ⟨fun s => ((Real.sqrt (9 - ((s : ℝ) - 1 / 2) ^ 2) - 3 : ℝ) : ℂ), by fun_prop⟩

/-- The shifted point lies on the link at height `s - 1 / 2`.
See more: habiro-claspers, §1.1, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem circShift_mem (s : I) :
    ((-2 : ℂ) + circShift s, (s : ℝ) - 1 / 2) ∈ range twoLink.toFun := by
  set h : ℝ := (s : ℝ) - 1 / 2 with hh
  have hb : h ^ 2 ≤ 9 := by nlinarith [s.2.1, s.2.2]
  have hs : Real.sqrt (9 - h ^ 2) ^ 2 = 9 - h ^ 2 := Real.sq_sqrt (by linarith)
  have hm : ((Real.sqrt (9 - h ^ 2) / 3 : ℝ) : ℂ) + ((h / 3 : ℝ) : ℂ) * Complex.I ∈
      Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      PlaneClasper.norm_sq_eq_re_sq_add_im_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add]
    rw [div_pow, div_pow, hs]
    ring
  refine ⟨Sum.inl ⟨false, ⟨_, hm⟩⟩, ?_⟩
  show circ (false, ⟨_, hm⟩) = (_, h)
  rw [show circShift s = ((Real.sqrt (9 - h ^ 2) - 3 : ℝ) : ℂ) from rfl]
  clear_value h
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [circ, shiftRe] <;> ring

/-- The kinds of the two constituents: a disk-leaf about `-2` and a leaf about `2`.
See more: habiro-claspers, Definition 2.5; §8.2, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def kind : Fin 2 → ConstituentKind := ![.diskLeaf, .leaf]

/-- Each constituent is a leaf or a disk-leaf.
See more: habiro-claspers, Definition 2.5.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem kind_cases (c : Fin 2) : kind c = .leaf ∨ kind c = .diskLeaf := by
  fin_cases c
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A point `(c + z, 0)` of height `0` on the link, with `c = ∓2`, has `z` real, `z = r - c` for a
point `r` of the link on the real axis.
See more: habiro-claspers, Definition 2.5.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem eq_of_piece_eq (c : ℂ) (z : ℂ) (x : twoPattern.Source)
    (h : (c + z, (0 : ℝ)) = twoLink.toFun x) :
    ∃ r : ℝ, c + z = r ∧ (r = -8 ∨ r = -2 ∨ r = 2 ∨ r = 8) := by
  obtain ⟨r, hr, hr'⟩ := twoLink_height_zero x (by rw [← h])
  exact ⟨r, by rw [← hr, ← h], hr'⟩

/-- The band of `PlaneClasper` misses the link: its real part lies in `(-2, 2)`.
See more: habiro-claspers, Definition 2.5.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem band_ne_link (p : I × I) (x : twoPattern.Source) :
    PlaneClasper.bandFun p ≠ twoLink.toFun x := by
  intro h
  have h0 : (twoLink.toFun x).2 = 0 := by rw [← h]; rfl
  obtain ⟨r, hr, hr'⟩ := twoLink_height_zero x h0
  have hre := congrArg Complex.re (congrArg Prod.fst h)
  rw [PlaneClasper.bandFun_re, hr, Complex.ofReal_re] at hre
  have ha0 := PlaneClasper.bandA_nonneg p.2
  have ha1 := PlaneClasper.bandA_le_one p.2
  have ha2 := PlaneClasper.bandA_sq p.2
  have hy : PlaneClasper.bandY p.2 ^ 2 ≤ 1 / 16 := by
    have h1 := p.2.2.1; have h2 := p.2.2.2
    unfold PlaneClasper.bandY
    nlinarith
  have hapos : 0 < PlaneClasper.bandA p.2 := by nlinarith
  have hs0 := p.1.2.1
  have hs1 := p.1.2.2
  have hlt : |(PlaneClasper.bandA p.2 - 2) * (1 - 2 * (p.1 : ℝ))| < 2 := by
    rw [abs_mul, abs_of_neg (by linarith : PlaneClasper.bandA p.2 - 2 < 0)]
    have : |1 - 2 * (p.1 : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - 2 * (p.1 : ℝ))]
  rw [hre] at hlt
  rcases hr' with rfl | rfl | rfl | rfl <;> norm_num [abs_of_neg, abs_of_pos] at hlt

/-- The clasper: the disk-leaf `‖w + 2‖ ≤ 1` and the leaf `½ ≤ ‖w - 2‖ ≤ 1` at height `0`, joined
by the band of `PlaneClasper`, for the two-component link `twoLink`.
See more: habiro-claspers, Definition 2.5; §8.2, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
def clasper : Clasper twoLink where
  Constituent := Fin 2
  kind := kind
  Edge := Unit
  target := PlaneClasper.target
  piece c := PlaneClasper.piece (kind c) c
  piece_tame c := ⟨⟨fun q => (BasicClasper.center c + (q.1 : ℂ), (q.2 : ℝ) - 1 / 2),
      by fun_prop⟩, by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq, add_right_inj] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext (by linarith [h.2])), fun z => by
    simp only [ContinuousMap.coe_mk, PlaneClasper.piece]
    exact Prod.ext rfl (by norm_num)⟩
  band _ := PlaneClasper.band
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    simp only [PlaneClasper.piece, ContinuousMap.coe_mk, Prod.mk.injEq, and_true] at h
    have hz := PlaneClasper.norm_le_one_of_mem (kind_cases c) z
    have hz' := PlaneClasper.norm_le_one_of_mem (kind_cases c') z'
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
    exact Prod.ext rfl (PlaneClasper.bandFun_injective h)
  end_mem e b t := by
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    cases b
    · refine ⟨⟨_, PlaneClasper.mem_model_of_norm_eq_one (kind_cases 0)
        (PlaneClasper.norm_arc t 1 (by norm_num))⟩, PlaneClasper.norm_arc t 1 (by norm_num), ?_⟩
      show (BasicClasper.center 0 + _, (0 : ℝ)) = PlaneClasper.bandFun (0, t)
      refine Prod.ext ?_ rfl
      apply Complex.ext
      · simp [PlaneClasper.bandFun, c0]; ring
      · simp [PlaneClasper.bandFun, c0]
    · refine ⟨⟨_, PlaneClasper.mem_model_of_norm_eq_one (kind_cases 1)
        (PlaneClasper.norm_arc t (-1) (by norm_num))⟩,
        PlaneClasper.norm_arc t (-1) (by norm_num), ?_⟩
      show (BasicClasper.center 1 + _, (0 : ℝ)) = PlaneClasper.bandFun (1, t)
      refine Prod.ext ?_ rfl
      apply Complex.ext
      · simp [PlaneClasper.bandFun, c1]; ring
      · simp [PlaneClasper.bandFun, c1]
  band_meets e p c z h := by
    have c0 : BasicClasper.center 0 = -2 := rfl
    have c1 : BasicClasper.center 1 = 2 := rfl
    have h1 : (PlaneClasper.bandFun p).1 = BasicClasper.center c + (z : ℂ) := congrArg Prod.fst h
    have hz := PlaneClasper.norm_le_one_of_mem (kind_cases c) z
    have hn := PlaneClasper.norm_sq_eq_re_sq_add_im_sq (z : ℂ)
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    rw [PlaneClasper.bandFun_re] at hre
    rw [PlaneClasper.bandFun_im] at him
    have ha0 := PlaneClasper.bandA_nonneg p.2
    have ha1 := PlaneClasper.bandA_le_one p.2
    have ha2 := PlaneClasper.bandA_sq p.2
    have hs0 := p.1.2.1
    have hs1 := p.1.2.2
    have hz2 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
    fin_cases c
    · simp only [Fin.zero_eta, c0, Complex.add_re, Complex.neg_re, Complex.re_ofNat,
        Complex.add_im, Complex.neg_im, Complex.im_ofNat, neg_zero, zero_add] at hre him
      have hk : (z : ℂ).re = PlaneClasper.bandA p.2 +
          2 * (p.1 : ℝ) * (2 - PlaneClasper.bandA p.2) := by linarith
      rw [hk, ← him] at hn
      have hs : (p.1 : ℝ) = 0 := by
        nlinarith [mul_nonneg (mul_nonneg ha0 hs0)
          (by linarith : (0 : ℝ) ≤ 2 - PlaneClasper.bandA p.2), mul_nonneg hs0 hs0]
      exact Or.inl ⟨Subtype.ext hs, rfl⟩
    · simp only [Fin.mk_one, c1, Complex.add_re, Complex.re_ofNat, Complex.add_im,
        Complex.im_ofNat, zero_add] at hre him
      have hk : (z : ℂ).re = -(PlaneClasper.bandA p.2 +
          2 * (1 - (p.1 : ℝ)) * (2 - PlaneClasper.bandA p.2)) := by
        linarith
      rw [hk, ← him] at hn
      have hs : (p.1 : ℝ) = 1 := by
        nlinarith [mul_nonneg (mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 - p.1))
          (by linarith : (0 : ℝ) ≤ 2 - PlaneClasper.bandA p.2),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p.1) (by linarith : (0 : ℝ) ≤ 1 - p.1)]
      exact Or.inr ⟨Subtype.ext hs, rfl⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := by
    refine ⟨fun c z x hc h => ?_, fun _ p x => band_ne_link p x⟩
    have c1 : BasicClasper.center 1 = 2 := rfl
    fin_cases c
    · exact hc rfl
    · obtain ⟨r, hr, hr'⟩ := eq_of_piece_eq _ _ x h
      have hz : (z : ℂ) = ((r - 2 : ℝ) : ℂ) := by
        simp only [Fin.mk_one, c1] at hr
        push_cast
        rw [← hr]
        ring
      have hm := z.2
      change 1 / 2 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1 at hm
      rw [hz, Complex.norm_real, Real.norm_eq_abs] at hm
      rcases hr' with rfl | rfl | rfl | rfl <;> norm_num [abs_of_neg, abs_of_pos] at hm
  diskLeaf_meets c hc := by
    have c0 : BasicClasper.center 0 = -2 := rfl
    have key : ∀ (z : (kind c).model) x,
        PlaneClasper.piece (kind c) c z = twoLink.toFun x → (z : ℂ) = 0 := by
      intro z x h
      fin_cases c
      · obtain ⟨r, hr, hr'⟩ := eq_of_piece_eq _ _ x h
        have hz : (z : ℂ) = ((r + 2 : ℝ) : ℂ) := by
          simp only [Fin.zero_eta, c0] at hr
          push_cast
          rw [← hr]
          ring
        have hm := PlaneClasper.norm_le_one_of_mem (kind_cases 0) z
        rw [hz, Complex.norm_real, Real.norm_eq_abs] at hm
        rw [hz]
        rcases hr' with rfl | rfl | rfl | rfl <;>
          first | (norm_num [abs_of_neg, abs_of_pos] at hm; done) | norm_num
      · exact absurd hc (by simp [kind])
    refine ⟨(Set.finite_singleton (0 : ℂ)).preimage Subtype.val_injective.injOn |>.subset ?_,
      fun z x h => ⟨by rw [key z x h, norm_zero]; exact one_pos, ?_⟩⟩
    swap
    · have hz := key z x h
      fin_cases c
      · refine ⟨⟨fun q => ((-2 : ℂ) + (q.1 : ℂ) + circShift q.2, (q.2 : ℝ) - 1 / 2),
          by fun_prop⟩, ?_, fun w => ?_, fun s => ?_⟩
        · rintro ⟨w, s⟩ ⟨w', s'⟩ h'
          simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h'
          obtain rfl : s = s' := Subtype.ext (by linarith [h'.2])
          exact Prod.ext (Subtype.ext (add_left_cancel (add_right_cancel h'.1))) rfl
        · have h9 : Real.sqrt 9 = 3 := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          refine Prod.ext ?_ ?_ <;>
            simp [circShift, h9, PlaneClasper.piece, c0]
        · simp only [ContinuousMap.coe_mk, hz, add_zero]
          exact circShift_mem s
      · exact absurd hc (by simp [kind])
    rintro z ⟨x, hx⟩
    exact key z x hx
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    fin_cases c <;> rfl
  output c := absurd c.2 (by rcases kind_cases c.1 with h | h <;> rw [h] <;> simp)
  target_output c := absurd c.2 (by rcases kind_cases c.1 with h | h <;> rw [h] <;> simp)

/-- The disk-leaf meets the link only at its centre: a point `z` of its model carried onto the
link is `0`.
See more: habiro-claspers, p. 11, prose (simple disk-leaves).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem eq_zero_of_piece_zero_eq (z : (kind 0).model) (x : twoPattern.Source)
    (h : clasper.piece (0 : Fin 2) z = twoLink.toFun x) : (z : ℂ) = 0 := by
  obtain ⟨r, hr, hr'⟩ := eq_of_piece_eq _ _ x h
  have hz : (z : ℂ) = ((r + 2 : ℝ) : ℂ) := by
    have c0 : BasicClasper.center 0 = -2 := rfl
    rw [c0] at hr
    push_cast
    rw [← hr]
    ring
  have hm := PlaneClasper.norm_le_one_of_mem (kind_cases 0) z
  rw [hz, Complex.norm_real, Real.norm_eq_abs] at hm
  rw [hz]
  rcases hr' with rfl | rfl | rfl | rfl <;>
    first | (norm_num [abs_of_neg, abs_of_pos] at hm; done) | norm_num

/-- The disk-leaf of the clasper is simple: it meets the link in exactly one point, `(-2, 0)`,
where the first circle crosses it.
See more: habiro-claspers, p. 11, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem isSimpleDiskLeaf : clasper.IsSimpleDiskLeaf (0 : Fin 2) := by
  refine ⟨rfl, ((-2 : ℂ), 0), ?_⟩
  ext p
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨z, rfl⟩, x, hx⟩
    have hz := eq_zero_of_piece_zero_eq z x hx.symm
    change (BasicClasper.center 0 + (z : ℂ), (0 : ℝ)) = _
    rw [hz, add_zero]
    rfl
  · rintro rfl
    refine ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, ?_⟩, Sum.inl ⟨false, 1⟩, ?_⟩
    · change (BasicClasper.center 0 + 0, (0 : ℝ)) = _
      rw [add_zero]
      rfl
    · change circ (false, 1) = _
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [circ, shiftRe]
      norm_num

/-- The leaf model, the annulus `½ ≤ ‖z‖ ≤ 1`, is the image of `[½, 1] × ℝ` under polar
coordinates, hence connected.
See more: habiro-claspers, Definition 2.5.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem isConnected_leafModel : IsConnected ConstituentKind.leaf.model := by
  have h : ConstituentKind.leaf.model =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        Icc (1 / 2 : ℝ) 1 ×ˢ univ := by
    ext z
    simp only [ConstituentKind.model, mem_ofPred_eq, mem_image, mem_prod, mem_Icc,
      mem_univ, and_true, Prod.exists]
    constructor
    · rintro h
      exact ⟨‖z‖, z.arg, h, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, hr, rfl⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hr.1])]
      exact hr
  rw [h]
  exact ((isConnected_Icc (by norm_num)).prod isConnected_univ).image _ (by fun_prop)

/-- Each constituent of the clasper is connected.
See more: habiro-claspers, Definition 2.5.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem isConnected_range_piece (c : Fin 2) : IsConnected (range (clasper.piece c)) := by
  have hm : IsConnected (kind c).model := by
    fin_cases c
    · exact (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩
    · exact isConnected_leafModel
  have := isConnected_iff_connectedSpace.1 hm
  change IsConnected (range (PlaneClasper.piece (kind c) c))
  exact isConnected_range (PlaneClasper.piece (kind c) c).continuous

/-- The band meets the constituent `c` (at its end on `c`).
See more: habiro-claspers, Definition 2.5.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem band_inter_piece (c : Fin 2) :
    (range PlaneClasper.bandFun ∩ range (clasper.piece c)).Nonempty := by
  fin_cases c
  · obtain ⟨z, -, hz⟩ := clasper.end_mem () false 0
    exact ⟨PlaneClasper.bandFun (0, 0), mem_range_self _, z, hz⟩
  · obtain ⟨z, -, hz⟩ := clasper.end_mem () true 0
    exact ⟨PlaneClasper.bandFun (1, 0), mem_range_self _, z, hz⟩

/-- The surface of the clasper is connected: each constituent meets the band.
See more: habiro-claspers, Definition 2.5; §8.2, unnumbered, prose.
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem isConnected_surface : IsConnected clasper.surface := by
  have h : clasper.surface =
      (range (clasper.piece (0 : Fin 2)) ∪ range PlaneClasper.bandFun) ∪
        range (clasper.piece (1 : Fin 2)) := by
    change ((⋃ c : Fin 2, range (clasper.piece c)) ∪ ⋃ _ : Unit, range PlaneClasper.bandFun) = _
    ext p
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, exists_const]
    tauto
  rw [h]
  refine IsConnected.union ?_ (IsConnected.union ?_ (isConnected_range_piece 0)
    (isConnected_range PlaneClasper.continuous_bandFun)) (isConnected_range_piece 1)
  · obtain ⟨p, hb, hp⟩ := band_inter_piece 1
    exact ⟨p, Or.inr hb, hp⟩
  · obtain ⟨p, hb, hp⟩ := band_inter_piece 0
    exact ⟨p, hp, hb⟩

/-- The clasper has no node.
See more: habiro-claspers, §8.3, unnumbered (p. 70, prose).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem card_node : Nat.card {c // clasper.kind c = .node} = 0 := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The clasper has one disk-leaf.
See more: habiro-claspers, §8.3, unnumbered (p. 70, prose).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem card_diskLeaf : Nat.card {c // clasper.kind c = .diskLeaf} = 1 := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The clasper has one leaf.
See more: habiro-claspers, §8.3, unnumbered (p. 70, prose).
Catalogue: none; auxiliary to qt-def-invariant-of-a-type-k-special-finite-type-invariant. -/
theorem card_leaf : Nat.card {c // clasper.kind c = .leaf} = 1 := by
  rw [Nat.card_eq_fintype_card]
  rfl

end PlaneDiskLeafClasper
