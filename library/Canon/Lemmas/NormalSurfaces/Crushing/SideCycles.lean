/-
The bands round the circles of sides.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.EdgeColumns
import Canon.Lemmas.NormalSurfaces.Crushing.SideSquares
import Mathlib.Analysis.Complex.Isometry

/-!
# Circles of sides

The walk along the rims divides the positive labels into circles, and the flip pairs different
circles with one another.  For a pair the squares of segments, in the order of the walk, close up
to a band: a circle times the time times the margin.  The bands of different pairs are disjoint,
and they are all points of strips with margins in their range.

## Main definitions and results

* `NormalSurfaces.SideCircle`: pairs of opposite circles.
* `NormalSurfaces.SideCircle.band`: the band.
* `NormalSurfaces.SideCircle.band_spec`: its points are in strips.
* `NormalSurfaces.SideCircle.band_inj`: bands are injective and disjoint.
* `NormalSurfaces.SideCircle.exists_band_eq`: they fill the strips.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function Equiv NormalSurface TetrahedralGluing

noncomputable section

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {μ : τ → ZMod 2}

/-- The pairs of opposite circles of sides. -/
abbrev SideCircle (q : τ → Option (Fin 3)) (hμ : IsSigning g μ) : Type := Quotient (rimSetoid q hμ)

/-- The circle in the plane as the unit circle of the complex numbers. -/
def planeCircle : sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ≃ₜ Circle where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z.1,
    mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map]; simp)⟩
  invFun w := ⟨Complex.orthonormalBasisOneI.repr (w : ℂ),
    mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map, Circle.norm_coe])⟩
  left_inv z := Subtype.ext (LinearIsometryEquiv.apply_symm_apply _ _)
  right_inv w := Subtype.ext (LinearIsometryEquiv.symm_apply_apply _ _)

/-- The margin at the place `t` across a band. -/
def bandMargin (ε t : ℝ) : ℝ := ε * (1 + t / 8)

/-- The margin of a band is positive and at most twice the given one. -/
theorem bandMargin_mem {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) :
    bandMargin ε t ∈ Ioc 0 (2 * ε) := by
  constructor <;> unfold bandMargin <;> nlinarith [ht.1, ht.2]

namespace SideCircle

variable {q : τ → Option (Fin 3)} {hμ : IsSigning g μ} (l : SideCircle q hμ)

/-- The label from which a circle is read. -/
def start : PositiveLabel μ := l.out

/-- The number of squares round a band. -/
def length : ℕ := minimalPeriod (rimWalk g q hμ) l.start

/-- The label of a square of a band. -/
def label (n : ℤ) : PositiveLabel μ := (rimWalk g q hμ ^ n) l.start

/-- The band on the line which covers the circle. -/
def bandLine (x : τ × Fin 10 → ℕ) (η ε : ℝ) (p : ℝ × ℝ × ℝ) : g.space :=
  Quot.mk g.Glued ⟨(l.label ⌊p.1⌋).1.1,
    sideSquare x q η (l.label ⌊p.1⌋).1 (p.1 - ⌊p.1⌋) p.2.1 (bandMargin ε p.2.2)⟩

open Classical in
/-- The band: a point of the circle, the time from end to end and the place across. -/
def band (x : τ × Fin 10 → ℕ) (η ε : ℝ) (p : (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ) : g.space :=
  l.bandLine x η ε ((if h : p.1 ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 then
    Complex.arg (planeCircle ⟨p.1, h⟩ : ℂ) / (2 * Real.pi) * l.length else 0), p.2)

/-- The labels of a cycle follow the walk along the rim. -/
theorem label_add_one (n : ℤ) : l.label (n + 1) = rimWalk g q hμ (l.label n) := by
  rw [label, label, ← Perm.mul_apply, add_comm, zpow_add, zpow_one]

variable [Finite τ]

/-- A cycle has positive length. -/
theorem length_pos : 0 < l.length :=
  minimalPeriod_pos_of_mem_periodicPts ((rimWalk g q hμ).injective.mem_periodicPts _)

omit [Finite τ] in
/-- Two labels of a cycle agree exactly a number of turns apart. -/
theorem label_eq_label_iff {m n : ℤ} : l.label m = l.label n ↔ (l.length : ℤ) ∣ n - m := by
  rw [← sub_add_cancel n m, add_sub_cancel_right]
  rw [label, label, add_comm, zpow_add, Perm.mul_apply]
  rw [(rimWalk g q hμ ^ m).injective.eq_iff]
  exact (eq_comm.trans (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd
    (a := rimWalk g q hμ) (b := l.start)))

variable {x : τ × Fin 10 → ℕ} {η ε : ℝ} (hx : IsFlatCoordinates g x) (hc : IsSquareChoice x q)
  (hm : IsMargin x η (2 * ε))

omit [Finite τ] in
/-- The margin of a band stays within the range of a square. -/
theorem squareRange_mem {ε a : ℝ} (hε : 0 < ε) {u t : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-2 : ℝ) 2) (ha : a ∈ Icc (0 : ℝ) 1) :
    (a, u, bandMargin ε t) ∈ squareRange (2 * ε) :=
  ⟨ha, hu, bandMargin_mem hε ht⟩

include hx hc hm

omit [Finite τ] in
/-- On the line the band is read in either of the two squares at a corner. -/
theorem bandLine_eq (hε : 0 < ε) (n : ℤ) {a u t : ℝ} (ha : a ∈ Icc (n : ℝ) (n + 1))
    (hu : u ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-2 : ℝ) 2) :
    l.bandLine x η ε (a, u, t) = Quot.mk g.Glued
      ⟨(l.label n).1.1, sideSquare x q η (l.label n).1 (a - n) u (bandMargin ε t)⟩ := by
  rcases ha.2.lt_or_eq with h | h
  · have : ⌊a⌋ = n := Int.floor_eq_iff.2 ⟨ha.1, h⟩
    simp only [bandLine, this]
  · subst h
    have hfl : ⌊(n : ℝ) + 1⌋ = n + 1 := by simp
    have h1 := squareRange_mem hε hu ht ⟨zero_le_one, le_rfl⟩
    have h0 := squareRange_mem hε hu ht ⟨le_rfl, zero_le_one⟩
    simp only [bandLine, hfl, add_sub_cancel_left, Int.cast_add, Int.cast_one, sub_self]
    rw [← hx.sideSquare_rimAlong hc hm (L := (l.label n).1) h1, sub_self]
    have hL : (l.label (n + 1)).1 = rimAcross g (rimAlong q (l.label n).1) := by
      rw [label_add_one]
      rfl
    rw [hL, hx.sideSquare_rimAcross hc hm h0]
    refine (Quot.sound ⟨(rimAlong q (l.label n).1).2 0, ?_, rfl, fun c => by
      simp [show (rimAlong q (l.label n).1).1 = (l.label n).1.1 from rfl]⟩).symm
    obtain ⟨-, -, hf, -⟩ := hx.sideSquare_spec hc hm (rimAlong q (l.label n).1) h0
    set y := sideSquare x q η (rimAlong q (l.label n).1) 0 u (bandMargin ε t)
    rcases div_eq_zero_iff.1 hf with h | h
    · exact h
    · linarith [coord_nonneg y ((rimAlong q (l.label n).1).2 0),
        coord_nonneg y ((rimAlong q (rimAlong q (l.label n).1)).2 0)]

omit hx hc hm [Finite τ] in
/-- The band on the line repeats after the number of its squares. -/
theorem bandLine_add_zsmul (a : ℝ) (u t : ℝ) (k : ℤ) :
    l.bandLine x η ε (a + k * l.length, u, t) = l.bandLine x η ε (a, u, t) := by
  have hfl : ⌊a + k * l.length⌋ = ⌊a⌋ + k * l.length := by
    rw [show (k : ℝ) * l.length = ((k * l.length : ℤ) : ℝ) by push_cast; ring,
      Int.floor_add_intCast]
  have hlab : l.label (⌊a⌋ + k * l.length) = l.label ⌊a⌋ :=
    (l.label_eq_label_iff).2 ⟨-k, by ring⟩
  simp only [bandLine, hfl, hlab]
  congr 2
  push_cast
  ring_nf

omit [Finite τ] in
/-- The band on the line is continuous. -/
theorem continuousOn_bandLine (hε : 0 < ε) :
    ContinuousOn (l.bandLine x η ε) (univ ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) := by
  let A : ℤ → Set (ℝ × ℝ × ℝ) := fun n =>
    Icc (n : ℝ) (n + 1) ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2
  have hA : (⋃ n, A n) = univ ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 := by
    have hu : (⋃ n : ℤ, Icc (n : ℝ) (n + 1)) = univ := eq_univ_of_forall fun a =>
      mem_iUnion.2 ⟨⌊a⌋, Int.floor_le a, (Int.lt_floor_add_one a).le⟩
    rw [← iUnion_prod_const, hu]
  rw [← hA]
  have hlf : LocallyFinite A := by
    intro p
    refine ⟨(fun r : ℝ × ℝ × ℝ => r.1) ⁻¹' Ioo (p.1 - 1) (p.1 + 1),
      (isOpen_Ioo.preimage continuous_fst).mem_nhds
        (show p.1 ∈ Ioo (p.1 - 1) (p.1 + 1) from ⟨sub_one_lt _, lt_add_one _⟩),
      (finite_Icc (⌊p.1⌋ - 2) (⌊p.1⌋ + 2)).subset fun n hn => ?_⟩
    obtain ⟨r, ⟨hlo, -⟩, hr : p.1 - 1 < r.1, hr'⟩ := hn
    have h1 := Int.floor_le p.1
    have h2 := Int.lt_floor_add_one p.1
    constructor
    · have : ((⌊p.1⌋ - 2 : ℤ) : ℝ) ≤ n := by push_cast; linarith [hlo.2]
      exact_mod_cast this
    · have : (n : ℝ) ≤ ((⌊p.1⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith [hlo.1]
      exact_mod_cast this
  refine hlf.continuousOn_iUnion (fun n => isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))
    fun n => ?_
  refine ContinuousOn.congr ?_ fun p hp => l.bandLine_eq hx hc hm hε n hp.1 hp.2.1 hp.2.2
  have h := hx.continuousOn_sideSquare hc hm (l.label n).1
  have hmap : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1 - n, p.2.1, bandMargin ε p.2.2)) (A n)
      (squareRange (2 * ε)) := fun p hp =>
    squareRange_mem hε hp.2.1 hp.2.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hc' : Continuous fun p : ℝ × ℝ × ℝ => (p.1 - (n : ℝ), p.2.1, bandMargin ε p.2.2) := by
    unfold bandMargin
    fun_prop
  have hk := h.comp hc'.continuousOn hmap
  exact (continuous_quot_mk.comp continuous_sigmaMk).comp_continuousOn hk

omit hx hc hm [Finite τ] in
/-- The band reads the line at the angle of the point of the circle. -/
theorem band_exp (a u t : ℝ) :
    l.band x η ε ((planeCircle.symm (Circle.exp a) : (EuclideanSpace ℝ (Fin 2))), u, t) =
      l.bandLine x η ε (a / (2 * Real.pi) * l.length, u, t) := by
  rw [band, dif_pos (planeCircle.symm (Circle.exp a)).2, Subtype.coe_eta,
    Homeomorph.apply_symm_apply]
  obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp a))
  rw [hm', show (a + m * (2 * Real.pi)) / (2 * Real.pi) * l.length =
      a / (2 * Real.pi) * l.length + m * l.length by field_simp]
  exact l.bandLine_add_zsmul _ _ _ m

omit [Finite τ] in
/-- **A band is continuous.** -/
theorem continuousOn_band (hε : 0 < ε) :
    ContinuousOn (l.band x η ε)
        (sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := Icc (-Real.pi) Real.pi ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2
  let f : ℝ × ℝ × ℝ → (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ := fun p =>
      ((planeCircle.symm (Circle.exp p.1) : (EuclideanSpace ℝ (Fin 2))), p.2)
  have hf : Continuous f := by fun_prop
  have hmap : MapsTo f D (sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ Icc (-1 : ℝ)
      1 ×ˢ Icc (-2 : ℝ) 2) :=
    fun p hp => ⟨(planeCircle.symm _).2, hp.2⟩
  have : CompactSpace D :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hq : Topology.IsQuotientMap (hmap.restrict) := by
    refine IsClosedMap.isQuotientMap ((hf.continuousOn.mapsToRestrict hmap).isClosedMap)
      (hf.continuousOn.mapsToRestrict hmap) ?_
    rintro ⟨⟨z, u, t⟩, hz, hu, ht⟩
    refine ⟨⟨(Complex.arg (planeCircle ⟨z, hz⟩ : ℂ), u, t),
      ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, hu, ht⟩⟩, Subtype.ext ?_⟩
    show ((planeCircle.symm (Circle.exp _) : (EuclideanSpace ℝ (Fin 2))), u, t) = (z, u, t)
    rw [Circle.exp_arg, Homeomorph.symm_apply_apply]
  rw [hq.continuous_iff]
  have h := (l.continuousOn_bandLine hx hc hm hε).comp_continuous
    (f := fun p : D => ((p.1.1 / (2 * Real.pi) * l.length, p.1.2) : ℝ × ℝ × ℝ)) (by fun_prop)
    fun p => ⟨trivial, p.2.2⟩
  exact h.congr fun p => (l.band_exp p.1.1 p.1.2.1 p.1.2.2).symm

omit hx hc hm in
/-- The point of a band in a square. -/
theorem exists_band_eq_square (hε : 0 < ε) {p : (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ}
    (hp : p ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) :
    ∃ (n : ℤ) (f : ℝ), f ∈ Ico (0 : ℝ) 1 ∧
      (f, p.2.1, bandMargin ε p.2.2) ∈ squareRange (2 * ε) ∧
      (p.1 = planeCircle.symm (Circle.exp ((n + f) * (2 * Real.pi) / l.length)) ∧
      l.band x η ε p = Quot.mk g.Glued
        ⟨(l.label n).1.1, sideSquare x q η (l.label n).1 f p.2.1 (bandMargin ε p.2.2)⟩) := by
  obtain ⟨z, u, t⟩ := p
  set θ := Complex.arg (planeCircle ⟨z, hp.1⟩ : ℂ) with hθ
  set a := θ / (2 * Real.pi) * l.length with ha
  have hz : z = planeCircle.symm (Circle.exp θ) := by
    rw [hθ, Circle.exp_arg, Homeomorph.symm_apply_apply]
  refine ⟨⌊a⌋, a - ⌊a⌋, ⟨sub_nonneg.2 (Int.floor_le a), by linarith [Int.lt_floor_add_one a]⟩,
    squareRange_mem hε hp.2.1 hp.2.2
      ⟨sub_nonneg.2 (Int.floor_le a), by linarith [Int.lt_floor_add_one a]⟩, ?_, ?_⟩
  · simp only [add_sub_cancel]
    have hl : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 l.length_pos.ne'
    rw [ha, show θ / (2 * Real.pi) * l.length * (2 * Real.pi) / l.length = θ by field_simp]
    exact hz
  · show l.band x η ε (z, u, t) = _
    conv_lhs => rw [hz]
    rw [band_exp]
    rfl

/-- A point of a band lies in a strip. -/
theorem band_spec (hε : 0 < ε) {p : (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ}
    (hp : p ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2) :
    ∃ (L : RimLabel τ) (y : stdSimplex ℝ (Fin 4)), y ∈ sideRegion x q η (2 * ε) L ∧
      sideMargin q L (y : Fin 4 → ℝ) = bandMargin ε p.2.2 ∧
      l.band x η ε p = Quot.mk g.Glued ⟨L.1, y⟩ ∧
      y = segPoint (sidePoint x q η L y) (sidePoint x q η (rimOther L) y)
        (projIcc 0 1 zero_le_one ((p.2.1 + 1) / 2)) := by
  obtain ⟨n, f, -, hr, -, he⟩ := l.exists_band_eq_square hε hp
  obtain ⟨h1, h2, -, h4⟩ := hx.sideSquare_spec hc hm (l.label n).1 hr
  exact ⟨_, _, h1, h2, he, h4⟩

omit hx hc hm [Finite τ] in
/-- The positive label across from the other end is that of the opposite circle. -/
theorem rimAcross_rimOther (L : PositiveLabel μ) :
    rimAcross g (rimOther L.1) = (rimWalk g q hμ (rimFlip q L)).1 := by
  simp [rimWalk, rimFlip, rimAlong_rimAlong]

/-- **Bands are injective and disjoint.** -/
theorem band_inj (hε : 0 < ε) {l' : SideCircle q hμ} {p p' : (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ}
    (hp : p ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2)
    (hp' : p' ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2)
    (h : l.band x η ε p = l'.band x η ε p') : l = l' ∧ p = p' := by
  obtain ⟨n, f, hf, hr, hz, he⟩ := l.exists_band_eq_square hε hp
  obtain ⟨n', f', hf', hr', hz', he'⟩ := l'.exists_band_eq_square hε hp'
  rw [he, he'] at h
  obtain ⟨M, hM, hmar, hcases⟩ := hx.sideSquare_mk_eq hc hm hr hr' hf.2 h
  set P := l.label n
  set P' := l'.label n'
  have hsP : (rimWalk g q hμ).SameCycle l.start P := ⟨n, rfl⟩
  have hsP' : (rimWalk g q hμ).SameCycle l'.start P' := ⟨n', rfl⟩
  have hopp : ¬(rimWalk g q hμ).SameCycle (rimFlip q P) P' := by
    intro hc'
    have hc'' := ((sameCycle_rimFlip hμ hsP).trans hc').trans hsP'.symm
    obtain rfl : l = l' := Quotient.out_equiv_out.1 (Or.inr hc'')
    exact not_sameCycle_rimFlip hμ l.start hc''.symm
  have heq : P' = P ∧ f' = f ∧ p'.2.1 = p.2.1 := by
    have hP := P.2
    have hP' := P'.2
    rcases hM with rfl | ⟨rfl, rfl⟩
    · rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · exact ⟨Subtype.ext h1, h2, h3⟩
      · rw [h1, rimParity_rimAlong, hP] at hP'; exact absurd hP' (by decide)
      · rw [h1, rimParity_rimOther, hP] at hP'; exact absurd hP' (by decide)
      · exact absurd ⟨0, Subtype.ext h1.symm⟩ hopp
    · rcases hcases with ⟨h1, -, -⟩ | ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · rw [h1, rimParity_rimAcross hμ, hP] at hP'; exact absurd hP' (by decide)
      · exact absurd h2 (by simpa using hf'.2.ne)
      · refine absurd ⟨1, Subtype.ext ?_⟩ hopp
        rw [zpow_one, h1, rimOther_rimAcross, rimAcross_rimOther (q := q) P]
      · rw [h1, rimParity_rimAlong, rimParity_rimOther, rimParity_rimAcross hμ, hP] at hP'
        exact absurd hP' (by decide)
  obtain rfl : l = l' := Quotient.out_equiv_out.1 (Or.inl (hsP.trans (heq.1 ▸ hsP'.symm)))
  obtain ⟨k, hk⟩ := (l.label_eq_label_iff).1 heq.1
  have hl : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 l.length_pos.ne'
  have hk' : (n : ℝ) - n' = l.length * k := by exact_mod_cast hk
  refine ⟨rfl, Prod.ext ?_ (Prod.ext heq.2.2.symm ?_)⟩
  · rw [hz, hz', heq.2.1]
    congr 2
    refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
    field_simp
    linear_combination hk'
  · have := hmar
    simp only [bandMargin, mul_right_inj' hε.ne', add_right_inj] at this
    linarith

/-- **The bands fill the strips.** -/
theorem exists_band_eq (hε : 0 < ε) {L : RimLabel τ} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ sideRegion x q η (2 * ε) L) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2)
    (hmar : sideMargin q L (y : Fin 4 → ℝ) = bandMargin ε t) :
    ∃ (l : SideCircle q hμ) (z : (EuclideanSpace ℝ (Fin 2))) (u : ℝ),
        z ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ∧ u ∈ Icc (-1 : ℝ) 1 ∧
      l.band x η ε (z, u, t) = Quot.mk g.Glued ⟨L.1, y⟩ := by
  have h0 : 0 < sideMargin q L (y : Fin 4 → ℝ) := hmar ▸ (bandMargin_mem hε ht).1
  obtain ⟨u, hu, he⟩ := hx.exists_eq_sideSquare hc hm hy h0
  set f := sideFraction q L (y : Fin 4 → ℝ)
  have hf01 : f ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (coord_nonneg y _) (add_nonneg (coord_nonneg y _) (coord_nonneg y _)),
      div_le_one_of_le₀ (le_add_of_nonneg_right (coord_nonneg y _))
        (add_nonneg (coord_nonneg y _) (coord_nonneg y _))⟩
  rw [hmar] at he
  have hf1 : 1 - f ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hf01.2, by linarith [hf01.1]⟩
  -- read the point in a positive label
  obtain ⟨Q, f', hf', hQ, hQy⟩ : ∃ (Q : PositiveLabel μ) (f' : ℝ), f' ∈ Icc (0 : ℝ) 1 ∧
      Q.1.1 = L.1 ∧ sideSquare x q η Q.1 f' u (bandMargin ε t) = y := by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (rimParity μ L) with hpar | hpar
    · exact ⟨⟨L, hpar⟩, f, hf01, rfl, he.symm⟩
    · exact ⟨⟨rimAlong q L, by rw [rimParity_rimAlong, hpar]; rfl⟩, 1 - f, hf1, rfl,
        (hx.sideSquare_rimAlong hc hm (squareRange_mem hε hu ht hf01)).trans he.symm⟩
  set l : SideCircle q hμ := Quotient.mk _ Q
  have hl : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 l.length_pos.ne'
  have key : ∀ (P : PositiveLabel μ) (a u' : ℝ), (rimWalk g q hμ).SameCycle l.start P →
      a ∈ Icc (0 : ℝ) 1 → u' ∈ Icc (-1 : ℝ) 1 → ∃ z : (EuclideanSpace ℝ (Fin 2)),
          z ∈ sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1 ∧
        l.band x η ε (z, u', t) =
          Quot.mk g.Glued ⟨P.1.1, sideSquare x q η P.1 a u' (bandMargin ε t)⟩ := by
    rintro P a u' ⟨n, rfl⟩ ha hu'
    refine ⟨planeCircle.symm (Circle.exp ((n + a) * (2 * Real.pi) / l.length)),
      (planeCircle.symm _).2, ?_⟩
    rw [band_exp, show (n + a) * (2 * Real.pi) / l.length / (2 * Real.pi) * l.length = n + a by
      field_simp, l.bandLine_eq hx hc hm hε n ⟨by linarith [ha.1], by linarith [ha.2]⟩ hu' ht,
      add_sub_cancel_left]
    rfl
  rcases Quotient.mk_out (s := rimSetoid q hμ) Q with hs | hs
  · obtain ⟨z, hz, hb⟩ := key Q f' u hs hf' hu
    exact ⟨l, z, u, hz, hu, hb.trans (by rw [hQy, hQ])⟩
  · have hu' : -u ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hu.2, neg_le.1 hu.1⟩
    obtain ⟨z, hz, hb⟩ := key (rimFlip q Q) (1 - f') (-u)
      (by simpa [rimFlip_rimFlip, l, start] using sameCycle_rimFlip hμ hs)
      ⟨sub_nonneg.2 hf'.2, by linarith [hf'.1]⟩ hu'
    refine ⟨l, z, -u, hz, hu', hb.trans ?_⟩
    have e1 : (rimFlip q Q).1 = rimAlong q (rimOther Q.1) := rfl
    rw [e1, hx.sideSquare_rimAlong hc hm (squareRange_mem hε hu' ht hf'),
      hx.sideSquare_rimOther hc hm (squareRange_mem hε hu ht hf'), hQy]
    congr 2

end SideCircle

end NormalSurfaces
