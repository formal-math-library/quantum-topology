import Canon.Other.Proofs.Knot.KnotType
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.ChartGluing
import Canon.Other.Proofs.Lemmas.FiniteType.CrossingHomotopy
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Sliding straight strands of a knot out of their boxes

A knot meets some boxes in one straight vertical strand each, and a second knot runs along these
strands. Sliding the strands sideways, to beyond the ends of the hairpins, gives a family of
closed curves over a cube. Only where the second knot crosses the surfaces swept out do the
branches meet; for almost all directions of sliding there are finitely many such crossings, all
transversal, so that the family is a homotopy by crossing changes in independent parameters.

## Main definitions

* `Canon.Knot.StrandBoxes`

## Main results

* `Canon.Knot.StrandBoxes.exists_crossingEvents`
* `Canon.Knot.StrandBoxes.exists_knot_slid`
-/

noncomputable section

open Set Filter Function Module MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

open Clasper
open UnknotTube (V)

/-- Independent vectors have non-zero triple product. -/
theorem tripleProduct_ne_zero_of_linearIndependent {u v w : V}
    (h : LinearIndependent ℝ ![u, v, w]) : tripleProduct u v w ≠ 0 := by
  have h' := h.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
  rw [show ⇑(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![u, v, w] =
    (Matrix.of ![u.ofLp, v.ofLp, w.ofLp]).row from funext fun i => by fin_cases i <;> rfl] at h'
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h')).ne_zero

namespace Clasper

/-- A curve in space is differentiated coordinate by coordinate. -/
theorem hasDerivAt_of_coord {f : ℝ → V} {f' : V} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun u => f u i) (f' i) t) : HasDerivAt f f' t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h)

/-- The interior of the box around a hairpin. -/
def openSlab : Set V := {p | p 0 ∈ Ioo (-3 : ℝ) 6 ∧ p 1 ∈ Ioo (-2 : ℝ) 2 ∧ p 2 ∈ Ioo (-2 : ℝ) 2}

theorem openSlab_subset_slab : openSlab ⊆ slab := fun _ h =>
  ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩

theorem isOpen_openSlab : IsOpen openSlab :=
  (isOpen_Ioo.preimage (UnknotTube.contDiff_coord 0).continuous).inter
    ((isOpen_Ioo.preimage (UnknotTube.contDiff_coord 1).continuous).inter
      (isOpen_Ioo.preimage (UnknotTube.contDiff_coord 2).continuous))

/-- A height profile: positive in `(-1, 1)`, zero outside, and one at zero. -/
def slideProfile (z : ℝ) : ℝ := expNegInvGlue (1 - z ^ 2) / expNegInvGlue 1

theorem contDiff_slideProfile : ContDiff ℝ ∞ slideProfile :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const _

theorem slideProfile_mem (z : ℝ) : slideProfile z ∈ Icc (0 : ℝ) 1 := by
  have h1 := expNegInvGlue.pos_of_pos one_pos
  refine ⟨div_nonneg (expNegInvGlue.nonneg _) h1.le, (div_le_one h1).2 ?_⟩
  rcases le_or_gt (1 - z ^ 2) 0 with h | h
  · rw [expNegInvGlue.zero_of_nonpos h]; exact h1.le
  · unfold expNegInvGlue
    rw [if_neg h.not_ge, if_neg (by norm_num)]
    gcongr
    nlinarith [sq_nonneg z]

theorem slideProfile_pos {z : ℝ} (h : |z| < 1) : 0 < slideProfile z :=
  div_pos (expNegInvGlue.pos_of_pos (by nlinarith [abs_lt.1 h])) (expNegInvGlue.pos_of_pos one_pos)

theorem slideProfile_eq_zero {z : ℝ} (h : 1 ≤ |z|) : slideProfile z = 0 := by
  rw [slideProfile, expNegInvGlue.zero_of_nonpos, zero_div]
  nlinarith [sq_abs z, mul_le_mul h h zero_le_one (abs_nonneg z)]

theorem slideProfile_zero : slideProfile 0 = 1 := by
  simp [slideProfile, (expNegInvGlue.pos_of_pos one_pos).ne']

/-- The vertical line through `a` moved sideways: at time one its middle is at `x = -9/4`, moved
by `β` along the second axis. -/
def slideLine (a : ℝ × ℝ) (β s z : ℝ) : V :=
  !₂[a.1 - s * (a.1 + 9 / 4) * slideProfile z, a.2 + s * β * slideProfile z, z]

theorem slideLine_coord (a : ℝ × ℝ) (β s z : ℝ) :
    slideLine a β s z 0 = a.1 - s * (a.1 + 9 / 4) * slideProfile z ∧
      slideLine a β s z 1 = a.2 + s * β * slideProfile z ∧ slideLine a β s z 2 = z := by
  simp [slideLine]

theorem slideLine_of_eq_zero (a : ℝ × ℝ) {β s z : ℝ} (h : s = 0 ∨ 1 ≤ |z|) :
    slideLine a β s z = !₂[a.1, a.2, z] := by
  rcases h with rfl | h
  · simp [slideLine]
  · simp [slideLine, slideProfile_eq_zero h]

theorem contDiff_slideLine (a : ℝ × ℝ) (β : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => slideLine a β p.1 p.2 := by
  have hφ := contDiff_slideProfile.comp (contDiff_snd (E := ℝ) (F := ℝ))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_const.sub ((contDiff_fst.mul contDiff_const).mul hφ),
    contDiff_const.add ((contDiff_fst.mul contDiff_const).mul hφ), contDiff_snd]

theorem slideLine_mem_openSlab {a : ℝ × ℝ} (ha : a.1 ∈ Ioo (-1 / 2 : ℝ) 4)
    (ha' : a.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) {β : ℝ} (hβ : |β| ≤ 1 / 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {z : ℝ} (hz : |z| < 2) : slideLine a β s z ∈ openSlab := by
  obtain ⟨h0, h1, h2⟩ := slideLine_coord a β s z
  obtain ⟨hp0, hp1⟩ := slideProfile_mem z
  have hsp : s * slideProfile z ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 hp0, mul_le_one₀ hs.2 hp0 hp1⟩
  obtain ⟨hb, hb'⟩ := abs_le.1 hβ
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]; constructor <;> nlinarith [hsp.1, hsp.2, ha.1, ha.2]
  · rw [h1]; constructor <;> nlinarith [hsp.1, hsp.2, ha'.1, ha'.2]
  · rw [h2]; exact abs_lt.1 hz

/-- The strands reached at time one, for all admissible directions. -/
def slideEnd (a : ℝ × ℝ) : Set V :=
  (fun p : ℝ × ℝ => slideLine a p.1 1 p.2) '' (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 : ℝ) 1)

end Clasper

namespace Knot

/-- Boxes in which the knot `K` is a straight vertical strand, along which the knot `α` runs
too, away from the places to which the strands can be slid. -/
structure StrandBoxes (K α : Knot) (m : ℕ) where
  /-- The charts of the boxes. -/
  chart : Fin m → V → V
  /-- The places of the strands in the boxes. -/
  place : Fin m → ℝ × ℝ
  isPositiveEmbeddingOn : ∀ l, IsPositiveEmbeddingOn (standardOrientation 3) univ (chart l)
  place_mem : ∀ l, (place l).1 ∈ Ioo (-1 / 2 : ℝ) 4 ∧ (place l).2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
  disjoint : Pairwise fun l l' => Disjoint (chart l '' slab) (chart l' '' slab)
  mem_iff : ∀ l, ∀ q ∈ slab, chart l q ∈ range K.curve ↔ (q 0, q 1) = place l
  agree : ∀ l t, K.curve t ∈ chart l '' slab → α.curve t = K.curve t
  avoid : ∀ l t, α.curve t ∉ chart l '' slideEnd (place l)

namespace StrandBoxes

variable {K α : Knot} {m : ℕ} (X : K.StrandBoxes α m)

theorem chart_injective (l : Fin m) : Injective (X.chart l) := fun _ _ h =>
  (X.isPositiveEmbeddingOn l).injOn (mem_univ _) (mem_univ _) h

theorem contDiff_chart (l : Fin m) : ContDiff ℝ ∞ (X.chart l) :=
  contMDiff_iff_contDiff.1 (contMDiffOn_univ.1 (X.isPositiveEmbeddingOn l).2.1)

theorem bijective_fderiv (l : Fin m) (p : V) : Bijective (fderiv ℝ (X.chart l) p) := by
  have h := bijective_differential ((X.isPositiveEmbeddingOn l).isLocalDiffeomorphAt p) (by simp)
  rwa [differential, mfderiv_eq_fderiv] at h

theorem isOpenEmbedding_chart (l : Fin m) : Topology.IsOpenEmbedding (X.chart l) :=
  (X.isPositiveEmbeddingOn l).1.comp (Homeomorph.Set.univ V).symm.isOpenEmbedding

/-- The coordinates of a box depend smoothly on the point. -/
theorem exists_coordinates (l : Fin m) : ∃ P : V → V,
    (∀ x, P (X.chart l x) = x) ∧ ∀ x, ContDiffAt ℝ ∞ P (X.chart l x) := by
  let Q := (X.isOpenEmbedding_chart l).toOpenPartialHomeomorph (X.chart l)
  have hQ : ∀ x, Q.symm (X.chart l x) = x := fun x => Q.left_inv (mem_univ x)
  refine ⟨Q.symm, hQ, fun x => ?_⟩
  let L : V ≃L[ℝ] V := (LinearEquiv.ofBijective (fderiv ℝ (X.chart l) x).toLinearMap
    (X.bijective_fderiv l x)).toContinuousLinearEquiv
  refine Q.contDiffAt_symm (f₀' := L) (Q.map_source (mem_univ x)) ?_
    (X.contDiff_chart l).contDiffAt
  rw [hQ]
  exact ((X.contDiff_chart l).differentiable (by simp) x).hasFDerivAt

/-- The part of the strand in the box `l` that moves. -/
def moving (l : Fin m) : Set ℝ :=
  {t | ∃ z : ℝ, |z| < 1 ∧ X.chart l !₂[(X.place l).1, (X.place l).2, z] = K.curve t}

theorem line_mem_slab (l : Fin m) {z : ℝ} (hz : |z| ≤ 2) :
    (!₂[(X.place l).1, (X.place l).2, z] : V) ∈ slab := by
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := X.place_mem l
  obtain ⟨h2, h2'⟩ := abs_le.1 hz
  exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩,
    by simpa using h2, by simpa using h2'⟩

theorem line_mem_openSlab (l : Fin m) {z : ℝ} (hz : |z| ≤ 1) :
    (!₂[(X.place l).1, (X.place l).2, z] : V) ∈ openSlab := by
  obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := X.place_mem l
  obtain ⟨h2, h2'⟩ := abs_le.1 hz
  exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩,
    ⟨by simp; linarith, by simp; linarith⟩⟩

/-- Away from the box the strand does not move. -/
theorem eventually_not_moving (l : Fin m) {t : ℝ} (ht : K.curve t ∉ X.chart l '' openSlab) :
    ∀ᶠ u in 𝓝 t, u ∉ X.moving l := by
  have hC : IsClosed (X.chart l '' ((fun z : ℝ => !₂[(X.place l).1, (X.place l).2, z]) ''
      Icc (-1 : ℝ) 1)) :=
    ((isCompact_Icc.image (by fun_prop)).image (X.contDiff_chart l).continuous).isClosed
  refine (K.contDiff_curve.continuous.continuousAt.eventually_mem
    (hC.isOpen_compl.mem_nhds ?_)).mono fun u hu ⟨z, hz, e⟩ =>
      hu ⟨_, ⟨z, ⟨(abs_lt.1 hz).1.le, (abs_lt.1 hz).2.le⟩, rfl⟩, e⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
  exact ht ⟨_, X.line_mem_openSlab l (abs_le.2 hz), e⟩

theorem moving_unique {l l' : Fin m} {t : ℝ} (h : t ∈ X.moving l) (h' : t ∈ X.moving l') :
    l = l' := by
  by_contra hne
  obtain ⟨z, hz, e⟩ := h
  obtain ⟨z', hz', e'⟩ := h'
  exact disjoint_left.1 (X.disjoint hne) ⟨_, X.line_mem_slab l (by linarith), e⟩
    ⟨_, X.line_mem_slab l' (by linarith), e'⟩

/-- The strand in the box `l` slid by `s`, as a displacement of the points of `K`. -/
def slideShift (β : ℝ) (l : Fin m) (s t : ℝ) : V :=
  open Classical in
  if h : t ∈ X.moving l then X.chart l (slideLine (X.place l) β s h.choose) - K.curve t else 0

/-- The curves which run like `α`, with the strands slid by `s`. -/
def slid (β : Fin m → ℝ) (s : Fin m → ℝ) (t : ℝ) : V :=
  α.curve t + ∑ l, X.slideShift (β l) l (s l) t

theorem slid_of_moving (β s : Fin m → ℝ) {l : Fin m} {t z : ℝ} (hz : |z| < 1)
    (h : X.chart l !₂[(X.place l).1, (X.place l).2, z] = K.curve t) :
    X.slid β s t = X.chart l (slideLine (X.place l) (β l) (s l) z) := by
  have hm : t ∈ X.moving l := ⟨z, hz, h⟩
  have e : hm.choose = z := by
    have := congrArg (fun p : V => p 2) (X.chart_injective l (hm.choose_spec.2.trans h.symm))
    simpa using this
  have ha : α.curve t = K.curve t :=
    X.agree l t ⟨_, X.line_mem_slab l (by linarith), h⟩
  rw [slid, Finset.sum_eq_single l (fun l' _ hl' => dif_neg fun h' => hl' (X.moving_unique h' hm))
    (fun h' => absurd (Finset.mem_univ l) h'), slideShift, dif_pos hm, e, ha, add_sub_cancel]

theorem slid_of_static (β s : Fin m → ℝ) {t : ℝ} (h : ∀ l, t ∉ X.moving l) :
    X.slid β s t = α.curve t := by
  rw [slid, Finset.sum_eq_zero fun l _ => dif_neg (h l), add_zero]

theorem moving_cases (t : ℝ) :
    (∃ l z, |z| < 1 ∧ X.chart l !₂[(X.place l).1, (X.place l).2, z] = K.curve t) ∨
      ∀ l, t ∉ X.moving l :=
  (em (∃ l, t ∈ X.moving l)).imp (fun ⟨l, z, h⟩ => ⟨l, z, h⟩) fun h l hl => h ⟨l, hl⟩

theorem slid_periodic (β s : Fin m → ℝ) : Periodic (X.slid β s) 1 := fun t => by
  rcases X.moving_cases t with ⟨l, z, hz, h⟩ | h
  · rw [X.slid_of_moving β s hz h, X.slid_of_moving β s hz (h.trans (K.periodic_curve t).symm)]
  · rw [X.slid_of_static β s h, X.slid_of_static β s fun l ⟨z, hz, e⟩ =>
      h l ⟨z, hz, e.trans (K.periodic_curve t)⟩, α.periodic_curve]

/-- Near a parameter of a strand the height along it is smooth, with non-zero derivative. -/
theorem exists_height (l : Fin m) {t : ℝ} (ht : K.curve t ∈ X.chart l '' openSlab) :
    ∃ (z : ℝ → ℝ) (d : ℝ), d ≠ 0 ∧ ContDiffAt ℝ ∞ z t ∧ HasDerivAt z d t ∧ |z t| < 2 ∧
      ∀ᶠ u in 𝓝 t, K.curve u = X.chart l !₂[(X.place l).1, (X.place l).2, z u] ∧
        α.curve u = K.curve u ∧ ∀ l', u ∈ X.moving l' → l' = l ∧ |z u| < 1 := by
  obtain ⟨q₀, hq₀, hq₀t⟩ := ht
  obtain ⟨P, hP, hPs⟩ := X.exists_coordinates l
  set z : ℝ → ℝ := fun u => P (K.curve u) 2 with hz
  have hzs : ContDiffAt ℝ ∞ z t :=
    (UnknotTube.contDiff_coord 2).contDiffAt.comp t
      ((hq₀t ▸ hPs q₀).comp t K.contDiff_curve.contDiffAt)
  have hopen : IsOpen (X.chart l '' openSlab) :=
    (X.isOpenEmbedding_chart l).isOpenMap _ isOpen_openSlab
  have hev : ∀ᶠ u in 𝓝 t, K.curve u = X.chart l !₂[(X.place l).1, (X.place l).2, z u] ∧
      α.curve u = K.curve u ∧ ∀ l', u ∈ X.moving l' → l' = l ∧ |z u| < 1 := by
    filter_upwards [K.contDiff_curve.continuous.continuousAt.eventually_mem
      (hopen.mem_nhds ⟨q₀, hq₀, hq₀t⟩)] with u hu
    obtain ⟨q, hq, hqu⟩ := hu
    have hq' := openSlab_subset_slab hq
    have hqa := (X.mem_iff l q hq').1 ⟨u, hqu.symm⟩
    have hzu : z u = q 2 := by rw [hz]; simp only [← hqu, hP]
    have hqe : (!₂[(X.place l).1, (X.place l).2, q 2] : V) = q := by
      ext i; fin_cases i <;> simp [← hqa]
    refine ⟨by rw [hzu, hqe, hqu], X.agree l u ⟨q, hq', hqu⟩, fun l' ⟨w, hw, hwu⟩ => ?_⟩
    have hl : l' = l := by
      by_contra hne
      exact disjoint_left.1 (X.disjoint hne) ⟨_, X.line_mem_slab l' (by linarith), hwu⟩
        ⟨q, hq', hqu⟩
    subst hl
    refine ⟨rfl, ?_⟩
    rw [← hqe] at hqu
    have := congrArg (fun p : V => p 2) (X.chart_injective l' (hwu.trans hqu.symm))
    simp at this
    rwa [hzu, ← this]
  have hzd := (hzs.differentiableAt (by simp)).hasDerivAt
  refine ⟨z, _, fun h0 => ?_, hzs, hzd, ?_, hev⟩
  · refine K.deriv_curve_ne_zero t ?_
    have hline : HasDerivAt (fun u => X.chart l !₂[(X.place l).1, (X.place l).2, z u])
        (fderiv ℝ (X.chart l) !₂[(X.place l).1, (X.place l).2, z t] (deriv z t • !₂[0, 0, 1])) t :=
      (((X.contDiff_chart l).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t <| by
        refine hasDerivAt_of_coord fun i => ?_
        fin_cases i
        exacts [by simpa using hasDerivAt_const t (X.place l).1,
          by simpa using hasDerivAt_const t (X.place l).2, by simpa using hzd]
    rw [(hline.congr_of_eventuallyEq (hev.mono fun u h => h.1)).deriv, h0]
    simp
  · rw [hz]
    simp only [← hq₀t, hP]
    exact abs_lt.2 hq₀.2.2

theorem contDiff_slid (β : Fin m → ℝ) : ContDiff ℝ ∞ (uncurry (X.slid β)) := by
  refine (α.contDiff_curve.comp contDiff_snd).add (ContDiff.sum fun l _ => ?_)
  refine contDiff_iff_contDiffAt.2 fun ⟨s, t⟩ => ?_
  by_cases ht : K.curve t ∈ X.chart l '' openSlab
  · obtain ⟨z, d, -, hzs, -, -, hev⟩ := X.exists_height l ht
    have hsm : ContDiffAt ℝ ∞ (fun p : (Fin m → ℝ) × ℝ =>
        X.chart l (slideLine (X.place l) (β l) (p.1 l) (z p.2)) - K.curve p.2) (s, t) :=
      ((X.contDiff_chart l).contDiffAt.comp _ ((contDiff_slideLine _ _).contDiffAt.comp _
        (((contDiff_apply ℝ ℝ l).comp contDiff_fst).contDiffAt.prodMk
          (hzs.comp (s, t) contDiffAt_snd)))).sub
        (K.contDiff_curve.comp contDiff_snd).contDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hev] with p hp
    obtain ⟨hK, -, hl⟩ := hp
    by_cases hm : p.2 ∈ X.moving l
    · have e := congrArg (fun q : V => q 2) (X.chart_injective l (hm.choose_spec.2.trans hK))
      simp at e
      simp [slideShift, hm, e]
    · rw [slideShift, dif_neg hm, eq_comm, sub_eq_zero, slideLine_of_eq_zero _ (.inr ?_), hK]
      by_contra hlt
      exact hm ⟨z p.2, not_le.1 hlt, hK.symm⟩
  · refine contDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (X.eventually_not_moving l ht)] with p hp
    exact dif_neg hp

/-- Near a point of a strand the slid curves are the lines slid in the chart. -/
theorem hasDerivAt_slid (β s : Fin m → ℝ) (l : Fin m) {t : ℝ}
    (ht : K.curve t ∈ X.chart l '' openSlab) :
    ∃ d z₀ : ℝ, d ≠ 0 ∧ X.chart l !₂[(X.place l).1, (X.place l).2, z₀] = K.curve t ∧
      HasDerivAt (X.slid β s) (d • fderiv ℝ (X.chart l) (slideLine (X.place l) (β l) (s l) z₀)
        !₂[-(s l * ((X.place l).1 + 9 / 4) * deriv slideProfile z₀),
          s l * β l * deriv slideProfile z₀, 1]) t := by
  obtain ⟨z, d, hd, -, hzd, -, hev⟩ := X.exists_height l ht
  refine ⟨d, z t, hd, hev.self_of_nhds.1.symm, ?_⟩
  have hφ : HasDerivAt (fun u => slideProfile (z u)) (deriv slideProfile (z t) * d) t :=
    ((contDiff_slideProfile.differentiable (by simp)) _).hasDerivAt.comp t hzd
  have hline : HasDerivAt (fun u => slideLine (X.place l) (β l) (s l) (z u))
      (d • !₂[-(s l * ((X.place l).1 + 9 / 4) * deriv slideProfile (z t)),
        s l * β l * deriv slideProfile (z t), 1]) t := by
    refine hasDerivAt_of_coord fun i => ?_
    fin_cases i
    · exact ((hφ.const_mul (s l * ((X.place l).1 + 9 / 4))).const_sub (X.place l).1).congr_deriv
        (by simp; ring)
    · exact ((hφ.const_mul (s l * β l)).const_add (X.place l).2).congr_deriv (by simp; ring)
    · exact hzd.congr_deriv (by simp)
  have h := (((X.contDiff_chart l).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hline
  rw [map_smul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hev] with u ⟨hK, hα, hl⟩
  rcases X.moving_cases u with ⟨l', w, hw, e⟩ | hs
  · obtain ⟨rfl, -⟩ := hl l' ⟨w, hw, e⟩
    have := congrArg (fun p : V => p 2) (X.chart_injective _ (e.trans hK))
    simp at this
    rw [X.slid_of_moving β s hw e, comp_apply, this]
  · rw [X.slid_of_static β s hs, comp_apply, slideLine_of_eq_zero _ (.inr ?_), hα, hK]
    by_contra hlt
    exact hs l ⟨z u, not_le.1 hlt, hK.symm⟩

theorem deriv_slid_ne_zero (β s : Fin m → ℝ) (t : ℝ) : deriv (X.slid β s) t ≠ 0 := by
  by_cases h : ∃ l, K.curve t ∈ X.chart l '' openSlab
  · obtain ⟨l, hl⟩ := h
    obtain ⟨d, z, hd, -, hder⟩ := X.hasDerivAt_slid β s l hl
    rw [hder.deriv, smul_ne_zero_iff]
    refine ⟨hd, fun h0 => ?_⟩
    simpa using congrArg (fun p : V => p 2)
      ((X.bijective_fderiv l _).1 (h0.trans (map_zero _).symm))
  · have hev : ∀ᶠ u in 𝓝 t, ∀ l, u ∉ X.moving l :=
      eventually_all.2 fun l => X.eventually_not_moving l fun hl => h ⟨l, hl⟩
    rw [EventuallyEq.deriv_eq (hev.mono fun u hu => X.slid_of_static β s hu)]
    exact α.deriv_curve_ne_zero t

/-- When two branches of a slid curve meet, one is a strand slid into its box and the other is
not sliding. -/
theorem slid_meet (β : Fin m → ℝ) (hβ : ∀ l, |β l| ≤ 1 / 2) {s : Fin m → ℝ}
    (hs : s ∈ univ.pi fun _ => Icc (0 : ℝ) 1) {t t' : ℝ} (h : X.slid β s t = X.slid β s t')
    (hne : (t : UnitAddCircle) ≠ t') :
    ∃ (l : Fin m) (z : ℝ), |z| < 1 ∧ s l ∈ Ioo (0 : ℝ) 1 ∧
      ((X.chart l !₂[(X.place l).1, (X.place l).2, z] = K.curve t ∧ (∀ l', t' ∉ X.moving l') ∧
          α.curve t' = X.chart l (slideLine (X.place l) (β l) (s l) z)) ∨
        (X.chart l !₂[(X.place l).1, (X.place l).2, z] = K.curve t' ∧ (∀ l', t ∉ X.moving l') ∧
          α.curve t = X.chart l (slideLine (X.place l) (β l) (s l) z))) := by
  have hslide : ∀ l z, |z| < 1 → X.chart l (slideLine (X.place l) (β l) (s l) z) ∈
      X.chart l '' slab := fun l z hz => mem_image_of_mem _ (openSlab_subset_slab
    (slideLine_mem_openSlab (X.place_mem l).1 (X.place_mem l).2 (hβ l) (hs l trivial)
      (by linarith)))
  have mixed : ∀ {u u' l z}, |z| < 1 →
      X.chart l !₂[(X.place l).1, (X.place l).2, z] = K.curve u → (∀ l', u' ∉ X.moving l') →
      α.curve u' = X.chart l (slideLine (X.place l) (β l) (s l) z) →
      (u : UnitAddCircle) ≠ u' → s l ∈ Ioo (0 : ℝ) 1 := by
    intro u u' l z hz e _ hα hne
    refine ⟨(hs l trivial).1.lt_of_ne' fun h0 => hne (α.coe_eq_of_curve_eq ?_),
      (hs l trivial).2.lt_of_ne fun h1 => X.avoid l u' ⟨_, ⟨(β l, z), ⟨?_, abs_lt.1 hz⟩, rfl⟩, ?_⟩⟩
    · rw [hα, slideLine_of_eq_zero _ (.inl h0), e, X.agree l u ⟨_, X.line_mem_slab l
        (by linarith), e⟩]
    · obtain ⟨h, h'⟩ := abs_le.1 (hβ l); exact ⟨by linarith, h'⟩
    · rw [hα, h1]
  rcases X.moving_cases t with ⟨l, z, hz, e⟩ | hst <;>
    rcases X.moving_cases t' with ⟨l', z', hz', e'⟩ | hst'
  · rw [X.slid_of_moving β s hz e, X.slid_of_moving β s hz' e'] at h
    obtain rfl : l = l' := by
      by_contra hll
      exact disjoint_left.1 (X.disjoint hll) (hslide l z hz) (h ▸ hslide l' z' hz')
    have := congrArg (fun p : V => p 2) (X.chart_injective l h)
    simp only [(slideLine_coord _ _ _ _).2.2] at this
    exact absurd (K.coe_eq_of_curve_eq (by rw [← e, ← e', this])) hne
  · rw [X.slid_of_moving β s hz e, X.slid_of_static β s hst'] at h
    exact ⟨l, z, hz, mixed hz e hst' h.symm hne, .inl ⟨e, hst', h.symm⟩⟩
  · rw [X.slid_of_static β s hst, X.slid_of_moving β s hz' e'] at h
    exact ⟨l', z', hz', mixed hz' e' hst h hne.symm, .inr ⟨e', hst, h⟩⟩
  · rw [X.slid_of_static β s hst, X.slid_of_static β s hst'] at h
    exact absurd (α.coe_eq_of_curve_eq h) hne

/-- Of three branches at one point two are equal. -/
theorem slid_no_triple (β : Fin m → ℝ) (hβ : ∀ l, |β l| ≤ 1 / 2) {s : Fin m → ℝ}
    (hs : s ∈ univ.pi fun _ => Icc (0 : ℝ) 1) {r t t' : ℝ} (h : X.slid β s r = X.slid β s t)
    (h' : X.slid β s r = X.slid β s t') :
    (r : UnitAddCircle) = t ∨ (r : UnitAddCircle) = t' ∨ (t : UnitAddCircle) = t' := by
  have key : ∀ {u u'}, X.slid β s u = X.slid β s u' → (u : UnitAddCircle) ≠ u' →
      ((∃ l, u ∈ X.moving l) ↔ ¬∃ l, u' ∈ X.moving l) := by
    intro u u' hu hne
    obtain ⟨l, z, hz, -, ⟨e, hst, -⟩ | ⟨e, hst, -⟩⟩ := X.slid_meet β hβ hs hu hne
    · exact iff_of_true ⟨l, z, hz, e⟩ fun ⟨l', h'⟩ => hst l' h'
    · exact iff_of_false (fun ⟨l', h'⟩ => hst l' h') fun h'' => h'' ⟨l, z, hz, e⟩
  by_contra hcon
  simp only [not_or] at hcon
  have h1 := key h hcon.1
  have h2 := key h' hcon.2.1
  have h3 := key (h.symm.trans h') hcon.2.2
  tauto

/-- The strands of a knot can be slid: if `α` is `K` itself, all the slid curves are knots. -/
theorem exists_knot_slid (X : K.StrandBoxes K m) (β : Fin m → ℝ) (hβ : ∀ l, |β l| ≤ 1 / 2)
    {s : Fin m → ℝ} (hs : s ∈ univ.pi fun _ => Icc (0 : ℝ) 1) :
    ∃ J : Knot, J.curve = X.slid β s := by
  refine ⟨Knot.ofCurve _ ((X.contDiff_slid β).comp (contDiff_const.prodMk contDiff_id))
    (X.slid_periodic β s) (X.deriv_slid_ne_zero β s) fun t t' h => ?_, rfl⟩
  by_contra hne
  obtain ⟨l, z, hz, hsl, hcase⟩ := X.slid_meet β hβ hs h hne
  obtain ⟨u, hu⟩ : ∃ u, K.curve u = X.chart l (slideLine (X.place l) (β l) (s l) z) :=
    hcase.elim (fun h => ⟨_, h.2.2⟩) fun h => ⟨_, h.2.2⟩
  have := (X.mem_iff l _ (openSlab_subset_slab (slideLine_mem_openSlab (X.place_mem l).1
    (X.place_mem l).2 (hβ l) (hs l trivial) (by linarith)))).1 ⟨u, hu⟩
  have hx := congrArg Prod.fst this
  simp only [(slideLine_coord _ _ _ _).1] at hx
  have := slideProfile_pos hz
  nlinarith [hsl.1, (X.place_mem l).1.1, mul_pos (mul_pos hsl.1
    (show (0 : ℝ) < (X.place l).1 + 9 / 4 by linarith [(X.place_mem l).1.1])) this]

/-- For suitable directions the second knot crosses the slid strands in finitely many points,
transversally, so that sliding is a homotopy by crossing changes. -/
theorem exists_crossingEvents : ∃ β : Fin m → ℝ, (∀ l, |β l| ≤ 1 / 2) ∧
    ∃ (E : Type) (_ : Finite E), Nonempty (CrossingEvents (X.slid β) E) := by
  classical
  -- coordinates of `α` in the boxes
  choose P hP hPc using X.exists_coordinates
  let q : Fin m → ℝ → V := fun l t => P l (α.curve t)
  let O : Fin m → Set ℝ := fun l =>
    {t | α.curve t ∈ X.chart l '' openSlab ∧ q l t 0 < (X.place l).1}
  have hq : ∀ l {t}, t ∈ O l → X.chart l (q l t) = α.curve t ∧ DifferentiableAt ℝ (q l) t :=
    fun l t ht => by
      obtain ⟨x, -, hx⟩ := ht.1
      refine ⟨by rw [show q l t = P l (α.curve t) from rfl, ← hx, hP l x],
        ((hx ▸ hPc l x).comp t α.contDiff_curve.contDiffAt).differentiableAt (by simp)⟩
  have hco : ∀ l {t} (i : Fin 3), t ∈ O l →
      HasDerivAt (fun u => q l u i) (deriv (q l) t i) t := fun l t i ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hq l ht).2.hasDerivAt
  let f : Fin m → ℝ → ℝ := fun l t =>
    (q l t 1 - (X.place l).2) / ((X.place l).1 - q l t 0)
  have hf : ∀ l {t}, t ∈ O l → HasDerivAt (f l)
      ((deriv (q l) t 1 * ((X.place l).1 - q l t 0) - (q l t 1 - (X.place l).2) *
        -deriv (q l) t 0) / ((X.place l).1 - q l t 0) ^ 2) t := fun l t ht =>
    ((hco l 1 ht).sub_const _).div ((hco l 0 ht).const_sub _) (sub_pos.2 ht.2).ne'
  -- regular values of the slope
  have hnull : ∀ l, volume (f l '' {t | t ∈ O l ∧ deriv (f l) t = 0}) = 0 := fun l =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun t ht =>
        (hasDerivAt_iff_hasFDerivAt.1 (((hf l ht.1).differentiableAt.hasDerivAt).congr_deriv ht.2)
          |>.congr_fderiv (by ext; simp)).hasFDerivWithinAt)
      fun t _ => by simp
  have hDpos : ∀ l, 0 < (X.place l).1 + 9 / 4 := fun l => by linarith [(X.place_mem l).1.1]
  have hc : ∀ l, ∃ c ∈ Ioo (-(1 / 2) / ((X.place l).1 + 9 / 4))
      ((1 / 2) / ((X.place l).1 + 9 / 4)), c ∉ f l '' {t | t ∈ O l ∧ deriv (f l) t = 0} := by
    intro l
    by_contra hall
    push Not at hall
    have h0 := measure_mono_null (μ := volume) (fun c hc => hall c hc) (hnull l)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
    have : (0 : ℝ) < (1 / 2) / ((X.place l).1 + 9 / 4) := div_pos (by norm_num) (hDpos l)
    rw [neg_div] at h0
    linarith
  choose c hcI hcreg using hc
  set β : Fin m → ℝ := fun l => c l * ((X.place l).1 + 9 / 4) with hβdef
  have hβ : ∀ l, |β l| ≤ 1 / 2 := fun l => by
    obtain ⟨h1, h2⟩ := hcI l
    rw [div_lt_iff₀ (hDpos l)] at h1
    rw [lt_div_iff₀ (hDpos l)] at h2
    exact abs_le.2 ⟨by linarith [show β l = c l * ((X.place l).1 + 9 / 4) from rfl],
      by linarith [show β l = c l * ((X.place l).1 + 9 / 4) from rfl]⟩
  let Z : Fin m → Set ℝ := fun l => {t | t ∈ Ico (0 : ℝ) 1 ∧ ∃ s ∈ Ioo (0 : ℝ) 1, ∃ z : ℝ,
    |z| < 1 ∧ α.curve t = X.chart l (slideLine (X.place l) (β l) s z)}
  -- at a crossing the slope is the regular value
  have hcross : ∀ l {t s z}, s ∈ Ioc (0 : ℝ) 1 → |z| < 1 →
      α.curve t = X.chart l (slideLine (X.place l) (β l) s z) →
      t ∈ O l ∧ f l t = c l ∧ q l t = slideLine (X.place l) (β l) s z := by
    intro l t s z hs hz e
    have hqt : q l t = slideLine (X.place l) (β l) s z := by
      show P l _ = _
      rw [e]
      exact hP l _
    have hpos : 0 < s * ((X.place l).1 + 9 / 4) * slideProfile z :=
      mul_pos (mul_pos hs.1 (hDpos l)) (slideProfile_pos hz)
    refine ⟨⟨e ▸ mem_image_of_mem _ (slideLine_mem_openSlab (X.place_mem l).1 (X.place_mem l).2
      (hβ l) (Ioc_subset_Icc_self hs) (by linarith)), ?_⟩, ?_, hqt⟩
    · rw [hqt, (slideLine_coord _ _ _ _).1]; linarith
    · simp only [f, hqt, (slideLine_coord _ _ _ _).1, (slideLine_coord _ _ _ _).2.1, hβdef]
      rw [div_eq_iff (by linarith)]
      ring
  have hregular : ∀ l {t}, t ∈ O l → f l t = c l → deriv (f l) t ≠ 0 := fun l t ht e h0 =>
    hcreg l ⟨t, ⟨ht, h0⟩, e⟩
  -- the crossings are finitely many
  have hZ : ∀ l, (Z l).Finite := by
    intro l
    by_contra hinf
    obtain ⟨t₁, ht₁, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun t ht => Ico_subset_Icc_self ht.1
    have hmem : α.curve t₁ ∈ X.chart l ''
        ((fun p : ℝ × ℝ => slideLine (X.place l) (β l) p.1 p.2) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
      have hC : IsClosed (X.chart l '' ((fun p : ℝ × ℝ => slideLine (X.place l) (β l) p.1 p.2) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :=
        (((isCompact_Icc.prod isCompact_Icc).image
          (contDiff_slideLine _ _).continuous).image (X.contDiff_chart l).continuous).isClosed
      refine (hC.preimage α.contDiff_curve.continuous).mem_of_frequently_of_tendsto
        ?_ tendsto_id
      refine ((accPt_iff_frequently.1 hacc).mono fun t ht => ?_)
      obtain ⟨-, s, hs, z, hz, e⟩ := ht.2
      exact ⟨_, ⟨(s, z), ⟨Ioo_subset_Icc_self hs, (abs_lt.1 hz).1.le, (abs_lt.1 hz).2.le⟩, rfl⟩,
        e.symm⟩
    obtain ⟨_, ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩, e⟩ := hmem
    by_cases hline : s = 0 ∨ 1 ≤ |z|
    · -- then `α` runs along the strand
      simp only [slideLine_of_eq_zero _ hline] at e
      obtain ⟨u, hu⟩ := (X.mem_iff l _ (X.line_mem_slab l (z := z)
        (by have := abs_le.2 ⟨hz.1, hz.2⟩; linarith))).2 (by simp)
      have hαu : α.curve u = K.curve u := X.agree l u ⟨_, X.line_mem_slab l
        (by have := abs_le.2 ⟨hz.1, hz.2⟩; linarith), hu.symm⟩
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
        (QuotientAddGroup.eq.1 (α.coe_eq_of_curve_eq (s := t₁) (t := u)
          (by rw [hαu, hu, e])))
      simp at hj
      have hK₁ : K.curve t₁ ∈ X.chart l '' openSlab := by
        refine ⟨!₂[(X.place l).1, (X.place l).2, z],
          X.line_mem_openSlab l (abs_le.2 hz), ?_⟩
        rw [← hu, show u = t₁ + j by linarith]
        simpa using (K.periodic_curve.int_mul j t₁)
      obtain ⟨w, -, -, -, -, -, hev⟩ := X.exists_height l hK₁
      obtain ⟨t, ht, hK, hα, -⟩ := ((accPt_iff_frequently.1 hacc).and_eventually hev).exists
      obtain ⟨-, s', hs', z', hz', e'⟩ := ht.2
      have := congrArg (fun p : V => p 0)
        (X.chart_injective l (hK.symm.trans (hα.symm.trans e')))
      simp [(slideLine_coord _ _ _ _).1] at this
      linarith [mul_pos (mul_pos hs'.1 (hDpos l)) (slideProfile_pos hz')]
    · push Not at hline
      obtain ⟨hO, hft, -⟩ := hcross l ⟨hs.1.lt_of_ne' hline.1, hs.2⟩ hline.2 e.symm
      obtain ⟨t, ⟨hne, -, s', hs', z', hz', e'⟩, hfne⟩ :=
        ((accPt_iff_frequently.1 hacc).and_eventually
          (eventually_nhdsWithin_iff.1 ((hf l hO).differentiableAt.hasDerivAt.eventually_ne
            (c := c l) (hregular l hO hft)))).exists
      exact hfne hne (hcross l (Ioo_subset_Ioc_self hs') hz' e').2.1
  have hfin : Finite (Σ l, Z l) := by
    have := fun l => (hZ l).to_subtype
    infer_instance
  choose sv hsv zv hzv hev using fun e : Σ l, Z l => e.2.2.2
  have htm : ∀ e : Σ l, Z l,
      ∃ t, K.curve t = X.chart e.1 !₂[(X.place e.1).1, (X.place e.1).2, zv e] := fun e =>
    (X.mem_iff e.1 _ (X.line_mem_slab e.1 (by linarith [hzv e]))).2 (by simp)
  choose tm htm using htm
  have hstat : ∀ (e : Σ l, Z l) l, (e.2 : ℝ) ∉ X.moving l := by
    rintro e l ⟨z, hz, hK⟩
    have hα := X.agree l _ ⟨_, X.line_mem_slab l (by linarith), hK⟩
    have hin := slideLine_mem_openSlab (X.place_mem e.1).1 (X.place_mem e.1).2 (hβ e.1)
      (Ioo_subset_Icc_self (hsv e)) (z := zv e) (by linarith [hzv e])
    have h := (X.mem_iff e.1 _ (openSlab_subset_slab hin)).1 ⟨e.2, hα.symm.trans (hev e)⟩
    have hx := congrArg Prod.fst h
    simp only [(slideLine_coord _ _ _ _).1] at hx
    linarith [mul_pos (mul_pos (hsv e).1 (hDpos e.1)) (slideProfile_pos (hzv e))]
  refine ⟨β, hβ, Σ l, Z l, hfin, ⟨{
    coord := fun e => e.1
    value := sv
    branch := fun e b => if b then (e.2 : ℝ) else tm e
    value_mem := hsv
    meet := fun s hs t t' h hne => ?_
    no_triple := fun s hs r t t' => X.slid_no_triple β hβ hs
    apply_eq := fun e b u u' h => ?_
    crossing := fun e s hs he => ?_ }⟩⟩
  · obtain ⟨l, z, hz, hsl, hcase⟩ := X.slid_meet β hβ hs h hne
    have hkey : ∀ {u u'}, X.chart l !₂[(X.place l).1, (X.place l).2, z] = K.curve u →
        α.curve u' = X.chart l (slideLine (X.place l) (β l) (s l) z) →
        ∃ e : Σ l, Z l, s e.1 = sv e ∧ (u : UnitAddCircle) = tm e ∧
          (u' : UnitAddCircle) = (e.2 : ℝ) := by
      intro u u' hK hα
      have hfr : α.curve (Int.fract u') = α.curve u' := by
        have h := (α.periodic_curve.int_mul ⌊u'⌋).sub_eq u'
        rwa [mul_one] at h
      let e : Σ l, Z l := ⟨l, Int.fract u', ⟨Int.fract_nonneg u', Int.fract_lt_one u'⟩,
        s l, hsl, z, hz, hfr.trans hα⟩
      have h := X.chart_injective l ((hev e).symm.trans (hfr.trans hα))
      have hze : zv e = z := by
        have := congrArg (fun p : V => p 2) h
        simpa [(slideLine_coord _ _ _ _).2.2] using this
      have hse : sv e = s l := by
        have := congrArg (fun p : V => p 0) h
        simp only [(slideLine_coord _ _ _ _).1] at this
        rw [hze] at this
        exact mul_right_cancel₀ (hDpos l).ne'
          (mul_right_cancel₀ (slideProfile_pos hz).ne' (sub_right_inj.1 this))
      refine ⟨e, hse.symm, K.coe_eq_of_curve_eq ?_, ?_⟩
      · rw [← hK, htm e, hze]
      · exact α.coe_eq_of_curve_eq hfr.symm
    rcases hcase with ⟨hK, -, hα⟩ | ⟨hK, -, hα⟩
    · obtain ⟨e, he, h1, h2⟩ := hkey hK hα
      exact ⟨e, false, he, by simpa using h1, by simpa using h2⟩
    · obtain ⟨e, he, h1, h2⟩ := hkey hK hα
      exact ⟨e, true, he, by simpa using h2, by simpa using h1⟩
  · cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [X.slid_of_moving β u (hzv e) (htm e).symm, X.slid_of_moving β u' (hzv e) (htm e).symm, h]
    · simp only [if_true]
      rw [X.slid_of_static β u (hstat e), X.slid_of_static β u' (hstat e)]
  · simp only [Bool.false_eq_true, if_false, if_true]
    have hmov : ∀ u, X.slid β u (tm e) =
        X.chart e.1 (slideLine (X.place e.1) (β e.1) (u e.1) (zv e)) :=
      fun u => X.slid_of_moving β u (hzv e) (htm e).symm
    refine ⟨by rw [hmov, X.slid_of_static β s (hstat e), he, hev e], ?_⟩
    set a := X.place e.1
    set z₀ := zv e
    set G := fderiv ℝ (X.chart e.1) (slideLine a (β e.1) (sv e) z₀)
    obtain ⟨hO, hft, hqt⟩ := hcross e.1 (Ioo_subset_Ioc_self (hsv e)) (hzv e) (hev e)
    -- the velocity of the sliding branch
    have hin : (!₂[a.1, a.2, z₀] : V) ∈ openSlab := X.line_mem_openSlab e.1 (hzv e).le
    obtain ⟨d, z₁, hd, hz₁, hu⟩ := X.hasDerivAt_slid β s e.1 (t := tm e)
      ⟨_, hin, (htm e).symm⟩
    obtain rfl : z₁ = z₀ := by
      have := congrArg (fun p : V => p 2) (X.chart_injective e.1 (hz₁.trans (htm e)))
      simpa using this
    rw [he] at hu
    -- the velocity of the other branch
    have hv : deriv (X.slid β s) (e.2 : ℝ) = G (deriv (q e.1) e.2) := by
      have hnm : ∀ᶠ u in 𝓝 (e.2 : ℝ), X.slid β s u = X.chart e.1 (q e.1 u) := by
        have hO' : ∀ᶠ u in 𝓝 (e.2 : ℝ), u ∈ O e.1 := by
          have ho := (X.isOpenEmbedding_chart e.1).isOpenMap _ isOpen_openSlab
          filter_upwards [α.contDiff_curve.continuous.continuousAt.eventually_mem
              (ho.mem_nhds hO.1),
            (hco e.1 0 hO).continuousAt.eventually_lt_const hO.2] with u h1 h2
          exact ⟨h1, h2⟩
        filter_upwards [hO'] with u hu
        rw [(hq e.1 hu).1]
        refine X.slid_of_static β s fun l ⟨z, hz, hK⟩ => ?_
        have hα := X.agree l u ⟨_, X.line_mem_slab l (by linarith), hK⟩
        have hqu : X.chart e.1 (q e.1 u) = K.curve u := (hq e.1 hu).1.trans hα
        obtain ⟨x, hx, hxu⟩ := hu.1
        have hxq : x = q e.1 u := X.chart_injective e.1 (hxu.trans (hq e.1 hu).1.symm)
        have := congrArg Prod.fst
          ((X.mem_iff e.1 _ (openSlab_subset_slab (hxq ▸ hx))).1 ⟨u, hqu.symm⟩)
        exact hu.2.ne this
      rw [EventuallyEq.deriv_eq hnm]
      exact ((((X.contDiff_chart e.1).differentiable (by simp))
        _).hasFDerivAt.comp_hasDerivAt (e.2 : ℝ) (hq e.1 hO).2.hasDerivAt).deriv.trans
          (by rw [hqt])
    -- the velocity of sliding
    have hw : deriv (fun x => X.slid β (update s e.1 x) (tm e) -
        X.slid β (update s e.1 x) (e.2 : ℝ)) (sv e) =
        G !₂[-((a.1 + 9 / 4) * slideProfile z₀), β e.1 * slideProfile z₀, 0] := by
      simp only [hmov, X.slid_of_static β _ (hstat e), update_self]
      have hl : HasDerivAt (fun x => slideLine a (β e.1) x z₀)
          !₂[-((a.1 + 9 / 4) * slideProfile z₀), β e.1 * slideProfile z₀, 0] (sv e) := by
        refine hasDerivAt_of_coord fun i => ?_
        fin_cases i
        · exact ((((hasDerivAt_id (sv e)).mul_const (a.1 + 9 / 4)).mul_const
            (slideProfile z₀)).const_sub a.1).congr_deriv (by simp)
        · exact ((((hasDerivAt_id (sv e)).mul_const (β e.1)).mul_const
            (slideProfile z₀)).const_add a.2).congr_deriv (by simp)
        · exact (hasDerivAt_const (sv e) z₀).congr_deriv (by simp)
      exact (((((X.contDiff_chart e.1).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
        (sv e) hl).sub_const _).deriv
    rw [hu.deriv, hv, hw]
    have hne := hregular e.1 hO hft
    rw [(hf e.1 hO).deriv, hqt, (slideLine_coord _ _ _ _).1, (slideLine_coord _ _ _ _).2.1] at hne
    have hφ := slideProfile_pos (hzv e)
    have htp : tripleProduct (d • !₂[-(sv e * (a.1 + 9 / 4) * deriv slideProfile z₀),
        sv e * β e.1 * deriv slideProfile z₀, 1]) (deriv (q e.1) e.2)
        !₂[-((a.1 + 9 / 4) * slideProfile z₀), β e.1 * slideProfile z₀, 0] ≠ 0 := by
      have hexp : tripleProduct (d • !₂[-(sv e * (a.1 + 9 / 4) * deriv slideProfile z₀),
          sv e * β e.1 * deriv slideProfile z₀, 1]) (deriv (q e.1) e.2)
          !₂[-((a.1 + 9 / 4) * slideProfile z₀), β e.1 * slideProfile z₀, 0] =
          d * slideProfile z₀ *
            (deriv (q e.1) e.2 1 * (a.1 + 9 / 4) + deriv (q e.1) e.2 0 * β e.1) := by
        simp [tripleProduct, Matrix.det_fin_three]
        ring
      rw [hexp]
      refine mul_ne_zero (mul_ne_zero hd hφ.ne') fun h0 => hne ?_
      rw [div_eq_zero_iff]
      left
      linear_combination (sv e * slideProfile z₀) * h0
    refine tripleProduct_ne_zero_of_linearIndependent ?_
    have hli := (linearIndependent_of_tripleProduct_ne_zero htp).map' G.toLinearMap
      (LinearMap.ker_eq_bot.2 (X.bijective_fderiv e.1 _).1)
    convert hli using 1
    · funext i
      fin_cases i <;> simp [G, a]
    · rfl

end StrandBoxes

end Knot

end Canon
