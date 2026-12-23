import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.FlatCap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.StretchedBand
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking

/-!
# Band slides as band sums in normal form

Up to isotopy, and reversal of some components, the two links of a band slide are a link with two
components at the sides of a band in normal form and the band sum of these by two caps. The bits of
the reversals agree away from the band, and at the banded component as soon as it keeps its
direction outside the band.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.exists_sumLink_via`,
  `Canon.SpatialFramedLink.IsBandedAlong.exists_sumLink`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Skein.Slide

/-- The reflection of space in the plane `y = 0`. -/
def bandMirror : E3 → E3 := coordShear 1 fun q => -2 * q 1

/-- The coordinates of a mirrored point. -/
lemma bandMirror_apply (q : E3) :
    bandMirror q 0 = q 0 ∧ bandMirror q 1 = -q 1 ∧ bandMirror q 2 = q 2 := by
  simp [bandMirror, coordShear]
  ring

/-- The mirror is an involution. -/
lemma bandMirror_bandMirror (q : E3) : bandMirror (bandMirror q) = q := by
  obtain ⟨a, b, c⟩ := bandMirror_apply q
  obtain ⟨a', b', c'⟩ := bandMirror_apply (bandMirror q)
  ext k
  fin_cases k
  exacts [a'.trans a, b'.trans ((congrArg Neg.neg b).trans (neg_neg _)), c'.trans c]

/-- The mirror keeps the cube of the band. -/
lemma bandMirror_mem_bandCube {q : E3} : bandMirror q ∈ bandCube ↔ q ∈ bandCube := by
  obtain ⟨a, b, c⟩ := bandMirror_apply q
  simp only [bandCube, mem_ofPred_eq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  simp [a, b, c]

/-- The mirror keeps the sides of the band. -/
lemma bandMirror_mem_bandSide {x : ℝ} {q : E3} : bandMirror q ∈ bandSide x ↔ q ∈ bandSide x := by
  obtain ⟨a, b, c⟩ := bandMirror_apply q
  simp [bandSide, a, b, c]

/-- The displacement of the mirror is smooth. -/
lemma contDiff_mirrorSlope : ContDiff ℝ ∞ fun q : E3 => -2 * q 1 :=
  contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff

/-- The mirror is smooth. -/
lemma contDiff_bandMirror : ContDiff ℝ ∞ bandMirror := contDiff_coordShear contDiff_mirrorSlope

/-- The slope of the displacement of the mirror. -/
lemma fderiv_mirrorSlope (q v : E3) : fderiv ℝ (fun q : E3 => -2 * q 1) q v = -2 * v 1 := by
  have h : HasFDerivAt (fun q : E3 => -2 * q 1)
      ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.const_mul (-2)
  rw [h.fderiv]
  simp

/-- The mirror reverses orientation. -/
lemma det_fderiv_bandMirror (q : E3) : (coordMatrix (fderiv ℝ bandMirror q)).det = -1 := by
  rw [bandMirror, det_coordMatrix_coordShear contDiff_mirrorSlope, fderiv_mirrorSlope]
  simp
  norm_num

/-- The mirror keeps the vertical. -/
lemma fderiv_bandMirror_vertical (q : E3) :
    fderiv ℝ bandMirror q (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
  rw [bandMirror, fderiv_coordShear_apply contDiff_mirrorSlope, fderiv_mirrorSlope]
  simp

/-- The chart of a band has a nonvanishing Jacobian determinant. -/
lemma IsBandChart.det_coordMatrix_ne_zero {φ : E3 → E3} (hφ : IsBandChart φ) (q : E3) :
    (coordMatrix (fderiv ℝ φ q)).det ≠ 0 := fun h => by
  obtain ⟨A, -, hA, -⟩ := hφ.exists_strictFDeriv q
  have e : (fderiv ℝ φ q).comp (A.symm : E3 →L[ℝ] E3) = ContinuousLinearMap.id ℝ E3 :=
    ContinuousLinearMap.ext fun v => by simp [← hA]
  have h1 := det_coordMatrix_comp (fderiv ℝ φ q) (A.symm : E3 →L[ℝ] E3)
  rw [e, h, zero_mul] at h1
  have : coordMatrix (ContinuousLinearMap.id ℝ E3) = 1 := by
    ext k l
    simp [coordMatrix, Matrix.one_apply, PiLp.single_apply]
  simp [this] at h1

namespace SpatialFramedLink

variable {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
  {i j : Fin A.numComponents} {ε : ℝ} {φ : E3 → E3}

/-- A band slide has a positive chart, of a band with the same image. -/
lemma IsBandedAlong.exists_positive (h : A.IsBandedAlong B e i j ε φ) :
    ∃ φ' : E3 → E3, A.IsBandedAlong B e i j ε φ' ∧
      (∀ q, 0 < (coordMatrix (fderiv ℝ φ' q)).det) ∧ φ' '' bandCube = φ '' bandCube := by
  obtain ⟨hij, hw, hs, hi, hd, hsame, havoid, h1, h2, hann, hout, hins, v1, v2, v, k1, k2⟩ := h
  have hφ : IsBandChart φ := ⟨hs, hi, hd⟩
  have hc : Continuous fun q => (coordMatrix (fderiv ℝ φ q)).det :=
    Continuous.matrix_det (continuous_matrix fun k l =>
      (PiLp.continuous_apply 2 _ k).comp ((hs.continuous_fderiv (by simp)).clm_apply
        continuous_const))
  by_cases h0 : ∀ q, 0 < (coordMatrix (fderiv ℝ φ q)).det
  · exact ⟨φ, ⟨hij, hw, hs, hi, hd, hsame, havoid, h1, h2, hann, hout, hins, v1, v2, v, k1, k2⟩,
      h0, rfl⟩
  have hneg : ∀ q, (coordMatrix (fderiv ℝ φ q)).det < 0 := fun q => by
    push Not at h0
    obtain ⟨r, hr⟩ := h0
    by_contra hq
    rw [not_lt] at hq
    obtain ⟨s, hs'⟩ := intermediate_value_univ r q hc ⟨hr, hq⟩
    exact hφ.det_coordMatrix_ne_zero s hs'
  set φ' : E3 → E3 := φ ∘ bandMirror
  have hd' : ∀ q v, fderiv ℝ φ' q v =
      fderiv ℝ φ (bandMirror q) (fderiv ℝ bandMirror q v) := fun q v => by
    rw [fderiv_comp q (hs.differentiable (by simp) _)
      (contDiff_bandMirror.differentiable (by simp) _)]
    rfl
  have hdet : ∀ q, 0 < (coordMatrix (fderiv ℝ φ' q)).det := fun q => by
    rw [fderiv_comp q (hs.differentiable (by simp) _)
      (contDiff_bandMirror.differentiable (by simp) _), det_coordMatrix_comp,
      det_fderiv_bandMirror]
    linarith [hneg (bandMirror q)]
  have him : φ' '' bandCube = φ '' bandCube := by
    ext x
    constructor <;> rintro ⟨q, hq, rfl⟩
    · exact ⟨bandMirror q, bandMirror_mem_bandCube.2 hq, rfl⟩
    · exact ⟨bandMirror q, bandMirror_mem_bandCube.2 hq, congrArg φ (bandMirror_bandMirror q)⟩
  have hpre : ∀ {S : Set E3} {x : ℝ}, φ ⁻¹' S ∩ bandCube = bandSide x →
      φ' ⁻¹' S ∩ bandCube = bandSide x := fun {S x} e => by
    ext q
    rw [← bandMirror_mem_bandSide, ← e, mem_inter_iff, mem_inter_iff, bandMirror_mem_bandCube]
    rfl
  have hvert : ∀ {γ w : ℝ → E3}, IsVerticalInCube φ γ w → IsVerticalInCube φ' γ w :=
    fun hv t q hq e => by
      obtain ⟨c, hc, e'⟩ := hv t _ (bandMirror_mem_bandCube.2 hq) e
      exact ⟨c, hc, by rw [hd', fderiv_bandMirror_vertical, e']⟩
  refine ⟨φ', ⟨hij, hw, hs.comp contDiff_bandMirror,
    hi.comp (Involutive.injective bandMirror_bandMirror),
    fun q => injective_of_det_coordMatrix_ne_zero (hdet q).ne', hsame,
    fun k hk => him ▸ havoid k hk,
    hpre h1, hpre h2, fun s hs t q hq hq2 => hann s hs t _ (bandMirror_mem_bandCube.2 hq)
      ((bandMirror_apply q).2.2.trans hq2), ?_, fun q hq => ?_, hvert v1, hvert v2, hvert v,
    him ▸ k1, him ▸ k2⟩, hdet, him⟩
  · rw [him]
    exact hout
  · obtain ⟨h1', h2'⟩ := hins ⟨hq.1, bandMirror_mem_bandCube.2 hq.2⟩
    obtain ⟨-, b, c⟩ := bandMirror_apply q
    exact ⟨fun h => h1' (by rw [b, h, neg_zero]), c ▸ h2'⟩

/-- Up to isotopy, once some components are reversed, a band slide is a band sum in normal form
component by component. The reversals of corresponding components agree, for the banded one when
it keeps its direction outside the band. -/
theorem IsBandedAlong.exists_sumLink_via (h : A.IsBandedAlong B e i j ε φ) :
    ∃ (L : SpatialFramedLink) (eA : Fin A.numComponents ≃ Fin L.numComponents)
      (D : SlideData (spectators L (eA i) (eA j))) (c d : ℝ → E3) (M : SpatialFramedLink)
      (f : Fin L.numComponents ≃ Fin M.numComponents) (r : Fin A.numComponents → Bool)
      (r' : Fin B.numComponents → Bool),
      IsBandCap c ∧ IsBandCap d ∧ D.a = L.curve (eA i) ∧ D.va = L.framing (eA i) ∧
        D.b = L.curve (eA j) ∧ D.vb = L.framing (eA j) ∧ D.IsSumLink L (eA i) (eA j) c d M f ∧
        (A.reverseComponents r).IsIsotopicVia L eA ∧
        (B.reverseComponents r').IsIsotopicVia M (e.symm.trans (eA.trans f)) ∧
        (∀ k, k ≠ i → r' (e k) = r k) ∧
        (KeepsFraming (φ '' bandCube) (A.curve i) (deriv (A.curve i))
          (B.curve (e i)) (deriv (B.curve (e i))) → r' (e i) = r i) := by
  classical
  obtain ⟨φ₁, h₁, hpos, him⟩ := h.exists_positive
  rw [← him]
  clear him h
  rename' φ => φ₀, φ₁ => φ, h₁ => h
  have H := h.isBandSum
  have h' := h
  obtain ⟨hij, ⟨hε, -, -, hne⟩, hs, hi, hd, hsame, -, h1, h2, -, hout, hins, -, -, v, k1, k2⟩ := h'
  set β := B.curve (e i)
  set P := A.pushOff j ε
  -- the two gaps
  obtain ⟨r, x, y, z, w, hr, hxy, hyz, hzw, hwx, hImA, hImB, hy, hz, hw, hx, hlow, hup⟩ :
      ∃ (r : ℝ → E3) (x y z w : ℝ),
        (ContDiff ℝ ∞ r ∧ Periodic r 1 ∧ (∀ t, deriv r t ≠ 0) ∧
          (∀ s t, r s = r t → ∃ k : ℤ, t = s + k) ∧ range r ⊆ range β) ∧
        x < y ∧ y < z ∧ z < w ∧ w < x + 1 ∧
        r '' Ioo x y = range (A.curve i) \ φ '' bandSquare ∧
        r '' Ioo z w = range P \ φ '' bandSquare ∧
        r y = φ (bandSideEnd (-1) (-2)) ∧ r z = φ (bandSideEnd 1 (-2)) ∧
        r w = φ (bandSideEnd 1 2) ∧ r x = φ (bandSideEnd (-1) 2) ∧
        (∀ t ∈ Icc y z, ∃ q ∈ bandSquare, φ q = r t ∧ q 1 < 0) ∧
        ∀ t ∈ Icc w (x + 1), ∃ q ∈ bandSquare, φ q = r t ∧ 0 < q 1 := by
    obtain ⟨x, y, z, w, σ, hxy, hyz, hzw, hwx, hσ, i1, i2, ey, ez, ew, ex, hA, hB⟩ :=
      H.exists_arcs fun q hq hm => (hins ⟨hm, hq⟩).1
    have hBi : ∀ s t, β s = β t → ∃ k : ℤ, t = s + k := fun s t e => (B.eq_imp _ _ s t e).2
    rcases hσ with rfl | rfl
    · have himg : ∀ {a b : ℝ}, (fun t => β (-t)) '' Ioo a b = β '' Ioo (-b) (-a) := fun {a b} => by
        ext p
        constructor <;> rintro ⟨t, ht, rfl⟩ <;>
          exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
      have hper : ∀ a b : ℝ, β '' Ioo (a - 1) (b - 1) = β '' Ioo a b := fun a b => by
        ext p
        constructor <;> rintro ⟨t, ht, rfl⟩
        · exact ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, B.periodic _ t⟩
        · exact ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (B.periodic _).sub_eq t⟩
      have hper' : ∀ t : ℝ, β (t - 1) = β t := fun t => (B.periodic _).sub_eq t
      refine ⟨fun t => β (-t), -y, -x, 1 - w, 1 - z,
        ⟨(B.smooth _).comp contDiff_neg, fun t => ?_, fun t => ?_, fun s t e => ?_,
          fun p ⟨t, ht⟩ => ⟨-t, ht⟩⟩, by linarith, by linarith, by linarith, by linarith,
        ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
      · simp only [neg_add, ← sub_eq_add_neg, hper']
      · rw [deriv_comp_neg]
        exact neg_ne_zero.2 (B.deriv_ne_zero _ _)
      · obtain ⟨k, hk⟩ := hBi _ _ e
        exact ⟨-k, by push_cast; linarith⟩
      · rw [himg, neg_neg, neg_neg, i1]
      · rw [himg, neg_sub, neg_sub, hper, i2]
      · simpa using ex
      · simpa [hper'] using ew
      · simpa [hper'] using ez
      · simpa using ey
      · obtain ⟨q, hq, eq, hq1⟩ := hB (-t + 1) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨q, hq, eq.trans (B.periodic _ _), by linarith⟩
      · obtain ⟨q, hq, eq, hq1⟩ := hA (-t + 1) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨q, hq, eq.trans (B.periodic _ _), by linarith⟩
    · refine ⟨β, x, y, z, w, ⟨B.smooth _, B.periodic _, B.deriv_ne_zero _, hBi, subset_rfl⟩,
        hxy, hyz, hzw, hwx, i1, i2, ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
      · simpa using ey
      · simpa using ez
      · simpa using ew
      · simpa using ex
      · obtain ⟨q, hq, eq, hq1⟩ := hA t ht
        exact ⟨q, hq, eq, by linarith⟩
      · obtain ⟨q, hq, eq, hq1⟩ := hB t ht
        exact ⟨q, hq, eq, by linarith⟩
  obtain ⟨rs, rp, rd, ri, rsub⟩ := hr
  -- a margin at the middle line
  obtain ⟨m, hm, hlo, hhi⟩ : ∃ m : ℝ, 0 < m ∧
      (∀ t ∈ Icc y z, ∃ q ∈ bandSquare, φ q = r t ∧ q 1 ≤ -m) ∧
      ∀ t ∈ Icc w (x + 1), ∃ q ∈ bandSquare, φ q = r t ∧ m ≤ q 1 := by
    set hφ : IsBandChart φ := ⟨hs, hi, hd⟩
    have hinv := leftInverse_invFun hi
    have hcont : ∀ {a b : ℝ}, (∀ t ∈ Icc a b, ∃ q ∈ bandSquare, φ q = r t) →
        ContinuousOn (fun t => invFun φ (r t) 1) (Icc a b) := fun hin t ht => by
      obtain ⟨q, -, e⟩ := hin t ht
      exact (((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp
        (e ▸ hφ.continuous_invFun q)).comp rs.continuous.continuousAt).continuousWithinAt
    have c1 := hcont fun t ht => (hlow t ht).imp fun q hq => ⟨hq.1, hq.2.1⟩
    have c2 := hcont fun t ht => (hup t ht).imp fun q hq => ⟨hq.1, hq.2.1⟩
    obtain ⟨m₁, hm₁, hm₁'⟩ := isCompact_Icc.exists_forall_le' (a := (0 : ℝ))
      (f := fun t => -invFun φ (r t) 1) c1.neg fun t ht => by
        obtain ⟨q, -, e, hq⟩ := hlow t ht
        simpa [← e, hinv q] using hq
    obtain ⟨m₂, hm₂, hm₂'⟩ := isCompact_Icc.exists_forall_le' (a := (0 : ℝ))
      (f := fun t => invFun φ (r t) 1) c2 fun t ht => by
        obtain ⟨q, -, e, hq⟩ := hup t ht
        simpa [← e, hinv q] using hq
    refine ⟨min m₁ m₂, lt_min hm₁ hm₂, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨q, hq, e, -⟩ := hlow t ht
      have := hm₁' t ht
      simp only [← e, hinv q] at this
      exact ⟨q, hq, e, by linarith [min_le_left m₁ m₂]⟩
    · obtain ⟨q, hq, e, -⟩ := hup t ht
      have := hm₂' t ht
      simp only [← e, hinv q] at this
      exact ⟨q, hq, e, by linarith [min_le_right m₁ m₂]⟩
  obtain ⟨D, hD, raA, vaA, rbP, vbP, bot, vbot⟩ := h.exists_slideData hpos hm
  have hψ : IsBandChart D.φ := ⟨D.smooth_chart, D.injective_chart, D.injective_fderiv⟩
  have hmir : ∀ v : E3, fderiv ℝ (fun q => D.φ (-q)) v =
      (fderiv ℝ D.φ (-v)).comp (-ContinuousLinearMap.id ℝ E3) := fun v =>
    ((D.smooth_chart.differentiable (by simp) _).hasFDerivAt.comp v
      (hasFDerivAt_id v).fun_neg).fderiv
  have hψ' : IsBandChart fun q => D.φ (-q) := ⟨D.smooth_chart.comp contDiff_neg,
    D.injective_chart.comp neg_injective, fun q => by
      rw [hmir]
      exact (D.injective_fderiv _).comp neg_injective⟩
  have hend : ∀ {a y' : ℝ}, |a| ≤ 2 → (y' = 2 ∨ y' = -2) →
      φ (bandSideEnd a y') = D.φ !₂[a, 9 / 32 * y', 0] := by
    intro a y' ha hy'
    have hq : bandSideEnd a y' ∈ bandSquare := ⟨fun k => by
      fin_cases k <;> rcases hy' with rfl | rfl <;> simp [bandSideEnd, ha], by simp [bandSideEnd]⟩
    obtain ⟨u, u0, u2, -, -, -, up, un, e, -⟩ := hD.exists_flat _ hq
    rw [← e]
    congr 1
    ext k
    fin_cases k
    · simp [u0, bandSideEnd]
    · rcases hy' with rfl | rfl
      · simp [up (by simp [bandSideEnd])]; norm_num
      · simp [un (by simp [bandSideEnd])]; norm_num
    · simp [u2]
  -- the points of the sides beyond the band
  have hsideA : ∀ y' ∈ Icc (-2 : ℝ) 2, 9 / 16 < |y'| →
      D.φ !₂[-1, y', 0] ∈ range (A.curve i) \ φ '' bandSquare := fun y' hy' hlt => by
    refine ⟨?_, hD.notMem _ (by simp) (by simpa using hlt)⟩
    rw [← raA]
    refine ⟨(y' + 2) / 16, (D.side_a _ ⟨by linarith [hy'.1], by linarith [hy'.2]⟩).1.trans ?_⟩
    congr 1
    ext k
    fin_cases k <;> simp
    ring
  have hsideB : ∀ y' ∈ Icc (-2 : ℝ) 2, 9 / 16 < |y'| →
      D.φ !₂[1, y', 0] ∈ range P \ φ '' bandSquare := fun y' hy' hlt => by
    refine ⟨?_, hD.notMem _ (by simp) (by simpa using hlt)⟩
    rw [← rbP]
    refine ⟨(2 - y') / 16, (D.side_b _ ⟨by linarith [hy'.2], by linarith [hy'.1]⟩).1.trans ?_⟩
    congr 1
    ext k
    fin_cases k <;> simp
    ring
  -- the two caps
  obtain ⟨c, hc, hcβ⟩ := hψ.exists_isBandCap rs rp rd ri hxy hyz hzw hwx
    (by rw [hy, hend (by norm_num) (.inr rfl)]; norm_num)
    (by rw [hz, hend (by norm_num) (.inr rfl)]; norm_num)
    (fun p hp => hImA ▸ hsideA p ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (lt_of_lt_of_le (by linarith [hp.2]) (neg_le_abs p)))
    (fun p hp => hImB ▸ hsideB p ⟨by linarith [hp.1], by linarith [hp.2]⟩
      (lt_of_lt_of_le (by linarith [hp.2]) (neg_le_abs p)))
    fun t ht => by
      obtain ⟨q, hq, e, hqm⟩ := hlo t ht
      obtain ⟨u, u0, u2, u1, ulo, -, -, -, e', -⟩ := hD.exists_flat q hq
      exact ⟨u, u0 ▸ hq.1 0, (abs_le.1 u1).1, ulo hqm, u2, e'.trans e⟩
  obtain ⟨d, hd, hdβ⟩ := hψ'.exists_isBandCap rs rp rd ri (x := z) (y := w) (z := x + 1)
    (w := y + 1) hzw hwx (by linarith) (by linarith)
    (by rw [hw, hend (by norm_num) (.inl rfl)]; congr 1; ext k; fin_cases k <;> norm_num)
    (by rw [rp x, hx, hend (by norm_num) (.inl rfl)]; congr 1; ext k; fin_cases k <;> norm_num)
    (fun p hp => hImB ▸ by
      have := hsideB (-p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
        (lt_of_lt_of_le (by linarith [hp.2]) (le_abs_self _))
      convert this using 2
      ext k
      fin_cases k <;> simp)
    (fun p hp => by
      have h : D.φ (-!₂[1, p, 0]) ∈ r '' Ioo x y := hImA ▸ by
        have := hsideA (-p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
          (lt_of_lt_of_le (by linarith [hp.2]) (le_abs_self _))
        convert this using 2
        ext k
        fin_cases k <;> simp
      obtain ⟨t, ht, e⟩ := h
      exact ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, (rp t).trans e⟩)
    fun t ht => by
      obtain ⟨q, hq, e, hqm⟩ := hhi t ht
      obtain ⟨u, u0, u2, u1, -, uhi, -, -, e', -⟩ := hD.exists_flat q hq
      exact ⟨-u, by simpa [u0] using hq.1 0, by simpa using (abs_le.1 u1).2,
        by simpa using uhi hqm, by simp [u2], by simpa using e'.trans e⟩
  -- the link before the slide
  have hfitA : FitsAt A i D.a D.va :=
    { smooth := D.smooth_a
      periodic := D.periodic_a
      deriv_ne_zero := fun t => (D.independent_a t).ne_zero 0
      eq_imp := D.injective_a
      ne_curve := fun k hk s t e => by
        obtain ⟨u, hu⟩ := raA ▸ mem_range_self s (f := D.a)
        exact hk (A.eq_imp k i t u (e.symm.trans hu.symm)).1
      isFraming := ⟨D.smooth_va, D.periodic_va, fun t p e => by
        have := (LinearIndependent.pair_iff.1 (D.independent_a t) p (-1) (by rw [e]; module)).2
        norm_num at this⟩ }
  set A₁ := replace hfitA
  set W := D.width
  set C : ℝ → ℝ → E3 := fun u t => D.b t - (Real.smoothTransition u * W) • D.vb t
  have hmem : ∀ u, Real.smoothTransition u * W ∈ Icc 0 W := fun u =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg u) D.width_pos.le,
      mul_le_of_le_one_left D.width_pos.le (Real.smoothTransition.le_one u)⟩
  have hspec : ∀ k, k ≠ i → k ≠ j → range (A.curve k) ⊆ spectators A i j := fun k hki hkj =>
    subset_iUnion (fun k : {k // k ≠ i ∧ k ≠ j} => range (A.curve k.1)) ⟨k, hki, hkj⟩
  have hfit : ∀ u, FitsAt A₁ j (C u) D.vb := fun u =>
    { smooth := D.smooth_b.sub (D.smooth_vb.const_smul _)
      periodic := fun t => by simp only [C, D.periodic_b t, D.periodic_vb t]
      deriv_ne_zero := fun t => (D.independent_b _ (hmem u) t).ne_zero 0
      eq_imp := fun s t h => (D.injective_annulus _ (hmem u) _ (hmem u) s t h).2
      ne_curve := fun k hk s t h => by
        rcases eq_or_ne k i with hki | hki
        · rw [hki, show A₁.curve i = D.a from replace_curve_self hfitA] at h
          exact D.annulus_ne_a _ (hmem u) s t h
        · rw [replace_curve_of_ne hfitA hki] at h
          exact D.spectators_annulus _ (hmem u) s (show C u s ∈ _ by
            rw [h]; exact hspec k hki hk (mem_range_self t))
      isFraming := ⟨D.smooth_vb, D.periodic_vb, fun t c h => by
        have := (LinearIndependent.pair_iff.1 (D.independent_b _ (hmem u) t) c (-1)
          (by rw [show D.vb t = c • deriv (C u) t from h]; module)).2
        norm_num at this⟩ }
  set L := replace (hfit 0)
  set L₂ := replace (hfit 1)
  have hcur : ∀ u k, k ≠ i → k ≠ j → (replace (hfit u)).curve k = A.curve k ∧
      (replace (hfit u)).framing k = A.framing k := fun u k hki hkj =>
    ⟨(replace_curve_of_ne (hfit u) hkj).trans (replace_curve_of_ne hfitA hki),
      (replace_framing_of_ne (hfit u) hkj).trans (replace_framing_of_ne hfitA hki)⟩
  have hati : ∀ u, (replace (hfit u)).curve i = D.a ∧ (replace (hfit u)).framing i = D.va :=
    fun u => ⟨(replace_curve_of_ne (hfit u) hij).trans (replace_curve_self hfitA),
      (replace_framing_of_ne (hfit u) hij).trans (replace_framing_self hfitA)⟩
  have hC0 : C 0 = D.b := funext fun t => by simp [C, Real.smoothTransition.zero]
  have hC1 : C 1 = fun t => D.b t - W • D.vb t := funext fun t => by
    simp [C, Real.smoothTransition.one]
  have hiso : L.IsIsotopicVia L₂ (Equiv.refl _) := isIsotopicVia_replace (C := C)
    (W := fun _ => D.vb)
    ((D.smooth_b.comp contDiff_snd).sub
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
        (D.smooth_vb.comp contDiff_snd)))
    (D.smooth_vb.comp contDiff_snd) hfit (hfit 0) (hfit 1) rfl rfl rfl rfl
  obtain ⟨rA, hA2, hgA⟩ : ∃ rA : Fin A.numComponents → Bool,
      (L₂.reverseComponents rA).IsIsotopicVia A (Equiv.refl _) ∧
      ∀ k : Fin A.numComponents, ∃ g : CircleReparam,
        ∀ t, L₂.curve k (if rA k then -t else t) = A.curve k (g.toFun t) := by
    refine exists_isIsotopicVia_of_range_eq (F := L₂) (G := A) (Equiv.refl (Fin A.numComponents))
      (fun (k : Fin A.numComponents) => ?_) fun (k : Fin A.numComponents) s t he => ?_
    · show range (L₂.curve k) ⊆ range (A.curve k)
      rcases eq_or_ne k i with rfl | hki
      · rw [(hati 1).1, raA]
      rcases eq_or_ne k j with rfl | hkj
      · rintro p ⟨t, rfl⟩
        rw [show L₂.curve k = C 1 from replace_curve_self (hfit 1), hC1]
        exact bot t
      · rw [(hcur 1 k hki hkj).1]
    · replace he : L₂.curve k s = A.curve k t := he
      show ∃ c : ℝ, 0 < c ∧ A.framing k t = c • L₂.framing k s
      have key : ∃ c : ℝ, 0 < c ∧ L₂.framing k s = c • A.framing k t := by
        rcases eq_or_ne k i with rfl | hki
        · rw [(hati 1).1] at he
          rw [(hati 1).2]
          exact vaA s t he
        rcases eq_or_ne k j with rfl | hkj
        · rw [show L₂.curve k = C 1 from replace_curve_self (hfit 1), hC1] at he
          rw [show L₂.framing k = D.vb from replace_framing_self (hfit 1)]
          exact vbot s t he
        · rw [(hcur 1 k hki hkj).1] at he
          rw [(hcur 1 k hki hkj).2]
          obtain ⟨n, rfl⟩ := (A.eq_imp k k s t he).2
          exact ⟨1, one_pos, by simpa using ((A.isFraming k).periodic.int_mul n s).symm⟩
      obtain ⟨c, hc, hv'⟩ := key
      exact ⟨c⁻¹, inv_pos.2 hc, by rw [hv', inv_smul_smul₀ hc.ne']⟩
  -- the band sum
  obtain ⟨M, f, φM, hM, hMc, hMv⟩ := SlideData.exists_isBandedAlong (L := L₂) (i := i) (j := j)
    hij D hc hd (fun k hki hkj => (hcur 1 k hki hkj).1.symm ▸ hspec k hki hkj)
    (hati 1).1.symm (hati 1).2.symm
    (funext fun t => by
      change D.b t = L₂.curve j t + W • L₂.framing j t
      rw [show L₂.curve j = C 1 from replace_curve_self (hfit 1),
        show L₂.framing j = D.vb from replace_framing_self (hfit 1), hC1]
      exact (sub_add_cancel _ _).symm)
    (replace_framing_self (hfit 1)).symm
  obtain ⟨-, -, -, -, -, hMsame, -⟩ := hM
  -- the points and framings of the band sum
  have houter : ∀ {p}, p ∈ range (A.curve i) ∪ range P → p ∉ φ '' bandSquare →
      p ∉ φ '' bandCube := fun {p} hp hn ⟨q, hq, eq⟩ => hn ⟨q, ⟨hq, by
    rcases hp with hp | hp
    · exact (h1 ▸ ⟨by rw [mem_preimage, eq]; exact hp, hq⟩ : q ∈ bandSide (-1)).2.2
    · exact (h2 ▸ ⟨by rw [mem_preimage, eq]; exact hp, hq⟩ : q ∈ bandSide 1).2.2⟩, eq⟩
  have hflat : ∀ {q}, q ∈ bandSquare → ∃ u ∈ bandCube, |u 1| ≤ 9 / 16 ∧ D.φ u = φ q := by
    intro q hq
    obtain ⟨u, u0, u2, u1, -, -, -, -, e', -⟩ := hD.exists_flat q hq
    refine ⟨u, fun k => ?_, u1, e'⟩
    fin_cases k
    · simpa [u0] using hq.1 0
    · exact u1.trans (by norm_num)
    · simp [u2]
  have hlong : ∀ u ∈ Ico (3 / 16 : ℝ) (17 / 16), D.a u ∉ φ '' bandSquare :=
    fun u hu ⟨q, hq, eq⟩ => by
      obtain ⟨u', hu', u1, eu⟩ := hflat hq
      obtain ⟨-, -, hy' | hy'⟩ := D.cube_left hu' hu (eu.trans eq) <;>
        linarith [(abs_le.1 u1).1, (abs_le.1 u1).2]
  have hsum : ∀ t, D.sumCurve c d t ∈ range β ∧ ∀ s, D.sumCurve c d t = β s →
      ∃ p : ℝ, 0 < p ∧ B.framing (e i) s = p • D.sumFraming c d t := by
    have hpiece : ∀ {q}, q ∈ range (A.curve i) ∪ range P → q ∉ φ '' bandSquare → q ∈ range β :=
      fun hp hn => (hout.symm ▸ ⟨hp, houter hp hn⟩ : _ ∈ range β \ φ '' bandCube).1
    have hcap : ∀ (u : E3), u ∈ bandCube → u 2 = 0 → D.φ u ∈ range β → ∀ s, D.φ u = β s →
        ∃ p : ℝ, 0 < p ∧ B.framing (e i) s = p • chartVertical D.φ u := by
      intro u hu hu2 hmem s hs'
      by_cases hQu : D.φ u ∈ φ '' bandSquare
      · obtain ⟨q, hq, eq⟩ := hQu
        obtain ⟨u', -, -, -, -, -, -, -, e', p, hp, hv'⟩ := hD.exists_flat q hq
        obtain rfl := D.injective_chart (e'.trans eq)
        obtain ⟨c', hc', hcv⟩ := v s q hq.1 (eq.trans hs')
        exact ⟨c' / p, div_pos hc' hp, by
          rw [hv', hcv, smul_smul, div_mul_cancel₀ _ hp.ne']⟩
      · have hn : β s ∉ φ '' bandCube := fun ⟨q, hq, eq⟩ => hQu ⟨q, ⟨hq,
          (hins ⟨⟨s, eq.symm⟩, hq⟩).2⟩, eq.trans hs'.symm⟩
        rcases (hout ▸ ⟨mem_range_self s, hn⟩ :
          β s ∈ (range (A.curve i) ∪ range P) \ φ '' bandCube).1 with ⟨t, ht⟩ | ⟨t, ht⟩
        · obtain ⟨t', ht'⟩ := raA.symm ▸ mem_range_self t (f := A.curve i)
          obtain ⟨c₁, hc₁, e₁⟩ := k1 s t hn ht.symm
          obtain ⟨c₂, hc₂, e₂⟩ := vaA t' t ht'
          rw [← D.framing_a_eq hu (hs'.trans (ht.symm.trans ht'.symm)), e₂, e₁]
          exact ⟨c₁ / c₂, div_pos hc₁ hc₂, by rw [smul_smul, div_mul_cancel₀ _ hc₂.ne']⟩
        · obtain ⟨t', ht'⟩ := rbP.symm ▸ mem_range_self t (f := P)
          obtain ⟨c₁, hc₁, e₁⟩ := k2 s t hn ht.symm
          obtain ⟨c₂, hc₂, e₂⟩ := vbP t' t ht'
          rw [← D.framing_b_eq hu (hs'.trans (ht.symm.trans ht'.symm)), e₂, e₁]
          exact ⟨c₁ / c₂, div_pos hc₁ hc₂, by rw [smul_smul, div_mul_cancel₀ _ hc₂.ne']⟩
    intro t
    rcases D.sum_cases hc hd t with ⟨u, hp⟩ | ⟨u, hp⟩ | ⟨u, hp⟩ | ⟨u, hp⟩ <;>
      rw [hp.apply_eq, hp.2.2.2]
    · obtain ⟨t', ht'⟩ := raA ▸ mem_range_self u (f := D.a)
      have hn : D.a u ∉ φ '' bandSquare := hlong u hp.1
      have hmemb : D.a u ∈ range (A.curve i) ∪ range P := .inl ⟨t', ht'⟩
      refine ⟨hpiece hmemb hn, fun s hs' => ?_⟩
      obtain ⟨c₁, hc₁, e₁⟩ := k1 s t' (hs' ▸ houter hmemb hn) (hs'.symm.trans ht'.symm)
      obtain ⟨c₂, hc₂, e₂⟩ := vaA u t' ht'.symm
      exact ⟨c₁ / c₂, div_pos hc₁ hc₂, by rw [e₂, e₁, smul_smul, div_mul_cancel₀ _ hc₂.ne']⟩
    · have := rsub (hcβ u hp.1)
      exact ⟨this, hcap _ (hc.mem_cube hp.1).1 (hc.apply_two u) this⟩
    · obtain ⟨t', ht'⟩ := rbP ▸ mem_range_self u (f := D.b)
      have hn : D.b u ∉ φ '' bandSquare := fun ⟨q, hq, eq⟩ => by
        obtain ⟨u', hu', u1, eu⟩ := hflat hq
        obtain ⟨-, -, hy' | hy'⟩ := D.cube_right hu' hp.1 (eu.trans eq) <;>
          linarith [(abs_le.1 u1).1, (abs_le.1 u1).2]
      have hmemb : D.b u ∈ range (A.curve i) ∪ range P := .inr ⟨t', ht'⟩
      refine ⟨hpiece hmemb hn, fun s hs' => ?_⟩
      obtain ⟨c₁, hc₁, e₁⟩ := k2 s t' (hs' ▸ houter hmemb hn) (hs'.symm.trans ht'.symm)
      obtain ⟨c₂, hc₂, e₂⟩ := vbP u t' ht'.symm
      exact ⟨c₁ / c₂, div_pos hc₁ hc₂, by rw [e₂, e₁, smul_smul, div_mul_cancel₀ _ hc₂.ne']⟩
    · have := rsub (hdβ u hp.1)
      exact ⟨this, hcap _ (hd.mem_cube hp.1).2 (by simp [hd.apply_two]) this⟩
  obtain ⟨rM, hBM, hgM⟩ : ∃ rM : Fin M.numComponents → Bool,
      (M.reverseComponents rM).IsIsotopicVia B (f.symm.trans e) ∧
      ∀ k, ∃ g : CircleReparam,
        ∀ t, M.curve k (if rM k then -t else t) = B.curve (f.symm.trans e k) (g.toFun t) := by
    refine exists_isIsotopicVia_of_range_eq (f.symm.trans e) (fun k => ?_) fun k s t he => ?_
    · obtain ⟨k, rfl⟩ := f.surjective k
      have ek : e (f.symm (f k)) = e k := congrArg e (f.symm_apply_apply k)
      show range (M.curve (f k)) ⊆ range (B.curve (e (f.symm (f k))))
      rw [ek]
      rcases eq_or_ne k i with hki | hki
      · rw [hki, hMc]
        rintro p ⟨t, rfl⟩
        exact (hsum t).1
      rw [(hMsame k hki).1, (hsame k hki).1]
      rcases eq_or_ne k j with hkj | hkj
      · rintro p ⟨t, rfl⟩
        rw [hkj, show L₂.curve j = C 1 from replace_curve_self (hfit 1), hC1]
        exact bot t
      · rw [(hcur 1 k hki hkj).1]
    · obtain ⟨k, rfl⟩ := f.surjective k
      have ek : e (f.symm (f k)) = e k := congrArg e (f.symm_apply_apply k)
      replace he : M.curve (f k) s = B.curve (e (f.symm (f k))) t := he
      show ∃ c : ℝ, 0 < c ∧ B.framing (e (f.symm (f k))) t = c • M.framing (f k) s
      rw [ek] at he ⊢
      rcases eq_or_ne k i with hki | hki
      · rw [hki, hMc] at he
        rw [hki, hMv]
        exact (hsum s).2 t he
      rw [(hMsame k hki).1, (hsame k hki).1] at he
      rw [(hMsame k hki).2, (hsame k hki).2]
      rcases eq_or_ne k j with hkj | hkj
      · rw [hkj, show L₂.curve j = C 1 from replace_curve_self (hfit 1), hC1] at he
        rw [hkj, show L₂.framing j = D.vb from replace_framing_self (hfit 1)]
        obtain ⟨p, hp, e'⟩ := vbot s t he
        exact ⟨p⁻¹, inv_pos.2 hp, by rw [e', inv_smul_smul₀ hp.ne']⟩
      · rw [(hcur 1 k hki hkj).1] at he
        rw [(hcur 1 k hki hkj).2]
        obtain ⟨n, rfl⟩ := (A.eq_imp k k s t he).2
        exact ⟨1, one_pos, by simpa using (A.isFraming k).periodic.int_mul n s⟩
  -- the directions
  have hgM' : ∀ k, ∃ g : CircleReparam,
      ∀ t, M.curve (f k) (if rM (f k) then -t else t) = B.curve (e k) (g.toFun t) := fun k => by
    obtain ⟨g, hg⟩ := hgM (f k)
    rw [show f.symm.trans e (f k) = e k from congrArg e (f.symm_apply_apply k)] at hg
    exact ⟨g, hg⟩
  have hratio : ∀ {u v : E3} {a b : ℝ}, u ≠ 0 → v = a • u → v = b • u → a = b :=
    fun hu ha hb => smul_left_injective ℝ hu (ha.symm.trans hb)
  have hdir : ∀ k, k ≠ i → rM (f k) = rA k := fun k hk => by
    obtain ⟨g, hg⟩ := hgA k
    obtain ⟨g', hg'⟩ := hgM' k
    rw [(hMsame k hk).1, (hsame k hk).1] at hg'
    have h0 : L₂.curve k 0 = A.curve k (g.toFun 0) := by simpa using hg 0
    obtain ⟨a, -, ha, hva⟩ := exists_deriv_eq_smul_of_reparam
      ((A.smooth k).differentiable (by simp)) (A.periodic k) (fun s t h => (A.eq_imp k k s t h).2)
      hg h0
    obtain ⟨b, -, hb, hvb⟩ := exists_deriv_eq_smul_of_reparam
      ((A.smooth k).differentiable (by simp)) (A.periodic k) (fun s t h => (A.eq_imp k k s t h).2)
      hg' h0
    exact Bool.eq_iff_iff.2 (hb.symm.trans (hratio (L₂.deriv_ne_zero k 0) hvb hva ▸ ha))
  have hdiri : KeepsFraming (φ '' bandCube) (A.curve i) (deriv (A.curve i)) β (deriv β) →
      rM (f i) = rA i := fun hkeep => by
    -- a parameter at which the band sum runs along the long part of the first curve
    have hfr : Int.fract (1 / 5 : ℝ) = 1 / 5 := Int.fract_eq_self.2 (by norm_num)
    obtain ⟨t, u, hp⟩ : ∃ t u, D.IsPiece c d D.a D.va (3 / 16) (17 / 16) (-(3 / 16)) t u := by
      refine ⟨1 / 5, ?_⟩
      rcases D.sum_cases hc hd (1 / 5) with h | ⟨v, ⟨h0, h1⟩, e, -⟩ | ⟨v, ⟨h0, h1⟩, e, -⟩ |
        ⟨v, ⟨h0, h1⟩, e, -⟩
      · exact h
      all_goals rw [hfr] at e; linarith
    obtain ⟨s', hs'⟩ := raA ▸ mem_range_self u (f := D.a)
    obtain ⟨s, hs⟩ := (hsum t).1
    have hn : β s ∉ φ '' bandCube := by
      rw [hs, hp.apply_eq]
      exact houter (.inl ⟨s', hs'⟩) (hlong u hp.1)
    obtain ⟨c₀, hc₀, hv₀⟩ := hkeep s s' hn (hs.trans (hp.apply_eq.trans hs'.symm))
    obtain ⟨g, hg⟩ := hgA i
    rw [(hati 1).1] at hg
    obtain ⟨a, -, ha, hva⟩ := exists_deriv_eq_smul_of_reparam
      ((A.smooth i).differentiable (by simp)) (A.periodic i) (fun s t h => (A.eq_imp i i s t h).2)
      hg hs'.symm
    obtain ⟨g', hg'⟩ := hgM' i
    rw [hMc] at hg'
    obtain ⟨b, -, hb, hvb⟩ := exists_deriv_eq_smul_of_reparam
      ((B.smooth _).differentiable (by simp)) (B.periodic _) (fun s t h => (B.eq_imp _ _ s t h).2)
      hg' hs.symm
    rw [hp.deriv_eq (D.smooth_a.differentiable (by simp)), smul_smul] at hvb
    have hne : deriv D.a u ≠ 0 := (D.independent_a u).ne_zero 0
    have key : b * (15 / 8) = c₀ * a := hratio hne hvb
      (hv₀.trans (by rw [hva, smul_smul]))
    refine Bool.eq_iff_iff.2 (hb.symm.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩ ha))
    · nlinarith
    · nlinarith
  have hAL : (A.reverseComponents rA).IsIsotopicVia L₂ (Equiv.refl _) :=
    hA2.symm_reverseComponents
  have hBM' : (B.reverseComponents (rM ∘ (f.symm.trans e).symm)).IsIsotopicVia M
      (f.symm.trans e).symm := hBM.symm_reverseComponents
  have hr' : ∀ k, (rM ∘ (f.symm.trans e).symm) (e k) = rM (f k) := fun k =>
    congrArg (fun x => rM (f x)) (e.symm_apply_apply k)
  -- the band data for the link before the slide
  have hS : spectators L i j = spectators A i j :=
    iUnion_congr fun k => congrArg range (hcur 0 k.1 k.2.1 k.2.2).1
  let D' : SlideData (spectators L i j) :=
    { D with
      isClosed_spectators := by rw [hS]; exact D.isClosed_spectators
      spectators_a := by rw [hS]; exact D.spectators_a
      spectators_annulus := by rw [hS]; exact D.spectators_annulus
      spectators_cube := by rw [hS]; exact D.spectators_cube }
  refine ⟨L, Equiv.refl (Fin A.numComponents), D', c, d, M, f, rA, rM ∘ (f.symm.trans e).symm,
    hc, hd, (hati 0).1.symm, (hati 0).2.symm,
    hC0.symm.trans (replace_curve_self (hfit 0)).symm, (replace_framing_self (hfit 0)).symm,
    ⟨hij, hMc, hMv, ?_, ?_, fun k hki hkj => ?_, fun k hki hkj => ?_⟩,
    hAL.trans hiso.symm, hBM', fun k hk => (hr' k).trans (hdir k hk),
    fun hkeep => (hr' i).trans (hdiri hkeep)⟩
  · exact ((hMsame j hij.symm).1.trans (replace_curve_self (hfit 1))).trans hC1
  · exact (hMsame j hij.symm).2.trans (replace_framing_self (hfit 1))
  · exact (hMsame k hki).1.trans ((hcur 1 k hki hkj).1.trans (hcur 0 k hki hkj).1.symm)
  · exact (hMsame k hki).2.trans ((hcur 1 k hki hkj).2.trans (hcur 0 k hki hkj).2.symm)

/-- Up to isotopy that forgets directions a band slide is a band sum in normal form. -/
theorem IsBandedAlong.exists_sumLink (h : A.IsBandedAlong B e i j ε φ) :
    ∃ (L : SpatialFramedLink) (i' j' : Fin L.numComponents)
      (D : SlideData (spectators L i' j')) (c d : ℝ → E3) (M : SpatialFramedLink)
      (f : Fin L.numComponents ≃ Fin M.numComponents),
      i' ≠ j' ∧ IsBandCap c ∧ IsBandCap d ∧ D.a = L.curve i' ∧ D.va = L.framing i' ∧
        D.b = L.curve j' ∧ D.vb = L.framing j' ∧ D.IsSumLink L i' j' c d M f ∧
        A.IsIsotopicUnoriented L ∧ B.IsIsotopicUnoriented M :=
  let ⟨L, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb, hvb, hM, hA, hB, _⟩ :=
    h.exists_sumLink_via
  ⟨L, eA i, eA j, D, c, d, M, f, hM.1, hc, hd, ha, hva, hb, hvb, hM, ⟨r, _, hA⟩, ⟨r', _, hB⟩⟩

end SpatialFramedLink

end Canon

end
