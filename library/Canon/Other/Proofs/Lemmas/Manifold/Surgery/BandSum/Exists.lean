import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Curve
import Canon.Other.Proofs.Lemmas.Skein.Slide.NormalForm

/-!
# Band slides from band data

When a component `i` of a framed link and the push-off of another component `j` are the two sides
of a band that misses the other components, the band slide of `i` over `j` exists: the slid
component is the band sum, with the chart squashed vertically so that it also misses component
`j`. After an isotopy there is such a band between any two components.

## Main results

* `Canon.Skein.Slide.SlideData.exists_isBandedAlong`: the slide along a given band.
* `Canon.SpatialFramedLink.exists_isHandleSlide`: any component slides over any other one.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The squash of space by the factor `lam` along the third axis. -/
def bandSquash (lam : ℝ) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 +
    (lam - 1) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

@[simp] lemma bandSquash_apply_zero (lam : ℝ) (q : E3) : bandSquash lam q 0 = q 0 := by
  simp [bandSquash]

@[simp] lemma bandSquash_apply_one (lam : ℝ) (q : E3) : bandSquash lam q 1 = q 1 := by
  simp [bandSquash]

@[simp] lemma bandSquash_apply_two (lam : ℝ) (q : E3) : bandSquash lam q 2 = lam * q 2 := by
  simp [bandSquash]
  ring

lemma bandSquash_of_flat {lam : ℝ} {q : E3} (h : q 2 = 0) : bandSquash lam q = q := by
  ext k
  fin_cases k <;> simp [h]

lemma bandSquash_mem_bandCube {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {q : E3}
    (hq : q ∈ bandCube) : bandSquash lam q ∈ bandCube := fun k => by
  fin_cases k
  · simpa using hq 0
  · simpa using hq 1
  · simpa [abs_mul, abs_of_nonneg h0] using
      (mul_le_of_le_one_left (abs_nonneg _) h1).trans (hq 2)

lemma injective_bandSquash {lam : ℝ} (h : lam ≠ 0) : Injective (bandSquash lam) := fun q q' e => by
  have h0 := congrArg (fun p : E3 => p 0) e
  have h1 := congrArg (fun p : E3 => p 1) e
  have h2 := congrArg (fun p : E3 => p 2) e
  simp only [bandSquash_apply_zero, bandSquash_apply_one, bandSquash_apply_two] at h0 h1 h2
  ext k
  fin_cases k
  exacts [h0, h1, mul_left_cancel₀ h h2]

lemma bandSquash_vertical (lam : ℝ) :
    bandSquash lam (EuclideanSpace.single 2 1) = lam • EuclideanSpace.single 2 1 := by
  ext k
  fin_cases k <;> simp

lemma isCompact_bandCube : IsCompact bandCube := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [bandCube, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 4)).subset fun q hq => ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_left
      (by norm_num), Fin.sum_univ_three]
    have h := fun i => sq_le_sq' (abs_le.1 (hq i)).1 (abs_le.1 (hq i)).2
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [h 0, h 1, h 2]

namespace Skein.Slide.SlideData

open SpatialFramedLink

variable {L : SpatialFramedLink} {i j : Fin L.numComponents}

/-- `M` is the link `L` with the component `i` replaced by the band sum along `D` by the caps `c`
and `d`, and `j` placed at the far edge of the annulus of `D`. -/
structure IsSumLink {S : Set E3} (D : SlideData S) (L : SpatialFramedLink)
    (i j : Fin L.numComponents) (c d : ℝ → E3) (M : SpatialFramedLink)
    (e : Fin L.numComponents ≃ Fin M.numComponents) : Prop where
  ne : i ≠ j
  curve_sum : M.curve (e i) = D.sumCurve c d
  framing_sum : M.framing (e i) = D.sumFraming c d
  curve_over : M.curve (e j) = fun t => D.b t - D.width • D.vb t
  framing_over : M.framing (e j) = D.vb
  curve_of_ne : ∀ k, k ≠ i → k ≠ j → M.curve (e k) = L.curve k
  framing_of_ne : ∀ k, k ≠ i → k ≠ j → M.framing (e k) = L.framing k

/-- The band sum misses the spectators. -/
lemma sumCurve_notMem {S : Set E3} (D : SlideData S) {c d : ℝ → E3} (hc : IsBandCap c)
    (hd : IsBandCap d) (s : ℝ) : D.sumCurve c d s ∉ S := fun hm => by
  rcases D.sum_cases hc hd s with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;> rw [h.apply_eq] at hm
  · exact D.spectators_a u hm
  · exact disjoint_left.1 D.spectators_cube ⟨_, (hc.mem_cube h.1).1, rfl⟩ hm
  · exact D.spectators_annulus 0 (left_mem_Icc.2 D.width_pos.le) u (by simpa using hm)
  · exact disjoint_left.1 D.spectators_cube ⟨_, (hd.mem_cube h.1).2, rfl⟩ hm

/-- The band sum misses the annulus below the second curve. -/
lemma sumCurve_ne_annulus {S : Set E3} (D : SlideData S) {c d : ℝ → E3} (hc : IsBandCap c)
    (hd : IsBandCap d) {r : ℝ} (hr : r ∈ Ioc 0 D.width) (s t : ℝ) :
    D.sumCurve c d s ≠ D.b t - r • D.vb t := fun e => by
  rcases D.sum_cases hc hd s with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;> rw [h.apply_eq] at e
  · exact D.annulus_ne_a r (Ioc_subset_Icc_self hr) t u e.symm
  · exact D.annulus_ne_band r hr t _ (hc.mem_cube h.1).1 (hc.apply_two _) e
  · exact hr.1.ne (D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) r
      (Ioc_subset_Icc_self hr) u t (by simpa using e)).1
  · exact D.annulus_ne_band r hr t _ (hd.mem_cube h.1).2 (by simp [hd.apply_two]) e

/-- A band whose sides are a component `i` and the push-off of another component `j` gives, when
its chart squashed by `lam` misses `j`, the slide of `i` over `j` along that chart. -/
theorem exists_isBandedAlong_squash {S : Set E3} (hij : i ≠ j) (D : SlideData S) {c d : ℝ → E3}
    (hc : IsBandCap c) (hd : IsBandCap d)
    (hspec : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S) (ha : D.a = L.curve i)
    (hva : D.va = L.framing i) (hb : D.b = L.pushOff j D.width)
    (hvb : D.vb = L.framing j) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    (hlam : ∀ q ∈ bandCube, |q 2| ≤ 2 * lam → D.φ q ∉ range (L.curve j)) :
    ∃ (B : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin B.numComponents),
      L.IsBandedAlong B e i j D.width (fun q => D.φ (bandSquash lam q)) ∧
        B.curve (e i) = D.sumCurve c d ∧ B.framing (e i) = D.sumFraming c d := by
  set w := D.width
  have hw : 0 < w := D.width_pos
  have hpush : ∀ s, L.pushOff j s = fun t => D.b t - (w - s) • D.vb t := fun s => funext fun t => by
    rw [hb, hvb, pushOff, pushOff]
    module
  have hcj : ∀ t, L.curve j t = D.b t - w • D.vb t := fun t => by
    simpa [pushOff] using congrFun (hpush 0) t
  have hmem : ∀ k, k ≠ i → k ≠ j → ∀ t, L.curve k t ∈ S := fun k h h' t =>
    hspec k h h' (mem_range_self t)
  -- the band sum misses the other components
  have hne : ∀ k, k ≠ i → ∀ s t, D.sumCurve c d s ≠ L.curve k t := by
    intro k hk s t e
    rcases eq_or_ne k j with rfl | hkj
    · exact D.sumCurve_ne_annulus hc hd (right_mem_Ioc.2 hw) s t (e.trans (hcj t))
    · exact D.sumCurve_notMem hc hd s (e ▸ hmem k hk hkj t)
  have hfit : FitsAt L i (D.sumCurve c d) (D.sumFraming c d) :=
    { smooth := D.contDiff_sumCurve hc hd
      periodic := D.periodic_sumCurve
      deriv_ne_zero := fun t => (D.linearIndependent_sum hc hd t).ne_zero 0
      eq_imp := D.sumCurve_eq_imp hc hd
      ne_curve := hne
      isFraming := ⟨D.contDiff_sumFraming hc hd, D.periodic_sumFraming, fun t c e => by
        have := (LinearIndependent.pair_iff.1 (D.linearIndependent_sum hc hd t) c (-1)
          (by rw [e]; module)).2
        norm_num at this⟩ }
  set φ : E3 → E3 := fun q => D.φ (bandSquash lam q)
  have hsq : ∀ {q}, q ∈ bandCube → bandSquash lam q ∈ bandCube :=
    fun hq => bandSquash_mem_bandCube hl0.le hl1 hq
  have hflat : ∀ {q : E3}, q ∈ bandCube → q 2 = 0 → D.φ q ∈ φ '' bandCube := fun {q} hq h2 =>
    ⟨q, hq, by simp only [φ, bandSquash_of_flat h2]⟩
  have hvert : ∀ q, fderiv ℝ φ q (EuclideanSpace.single 2 1) =
      lam • chartVertical D.φ (bandSquash lam q) := fun q => by
    have h : HasFDerivAt φ ((fderiv ℝ D.φ (bandSquash lam q)).comp (bandSquash lam)) q :=
      (D.smooth_chart.differentiable (by simp) _).hasFDerivAt.comp q (bandSquash lam).hasFDerivAt
    rw [h.fderiv, ContinuousLinearMap.comp_apply, bandSquash_vertical, map_smul, chartVertical]
  have hz : ∀ {q : E3}, bandSquash lam q 2 = 0 → q 2 = 0 := fun h => by simpa [hl0.ne'] using h
  have hcap : ∀ {u}, u ∈ Ico (0 : ℝ) (1 / 16) →
      D.φ (c u) ∈ φ '' bandCube ∧ D.φ (-d u) ∈ φ '' bandCube := fun hu =>
    ⟨hflat (hc.mem_cube hu).1 (hc.apply_two _),
      hflat (hd.mem_cube hu).2 (by simp [hd.apply_two])⟩
  have vertical : ∀ {q} {v : E3}, v = chartVertical D.φ (bandSquash lam q) →
      ∃ c : ℝ, 0 < c ∧ v = c • fderiv ℝ φ q (EuclideanSpace.single 2 1) := fun {q v} e =>
    ⟨lam⁻¹, inv_pos.2 hl0, by rw [hvert, inv_smul_smul₀ hl0.ne', e]⟩
  have hC : (replace hfit).curve (Equiv.refl (Fin L.numComponents) i) = (D.sumCurve c d) :=
    replace_curve_self hfit
  have hF : (replace hfit).framing (Equiv.refl (Fin L.numComponents) i) = (D.sumFraming c d) :=
    replace_framing_self hfit
  refine ⟨replace hfit, Equiv.refl _, ⟨hij, ⟨hw, fun s hs t => ?_, fun s hs r hr t u e => ?_,
    fun k hk s hs t u e => ?_⟩, D.smooth_chart.comp (bandSquash lam).contDiff,
    fun q q' e => injective_bandSquash hl0.ne' (D.injective_chart e), fun q => ?_,
    fun k hk => ⟨replace_curve_of_ne hfit hk, replace_framing_of_ne hfit hk⟩, fun k hk => ?_,
    ?_, ?_, fun s hs t q hq h2 e => ?_, ?_, ?_, fun t q hq e => ?_, fun t q hq e => ?_,
    fun t q hq e => ?_, fun t s ht e => ?_, fun t s ht e => ?_⟩,
    replace_curve_self hfit, replace_framing_self hfit⟩
  · rw [hpush, ← hvb]
    exact D.independent_b (w - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t
  · rw [hpush, hpush] at e
    obtain ⟨h1, h2⟩ := D.injective_annulus (w - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (w - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩ t u e
    exact ⟨by linarith, h2⟩
  · simp only [hpush] at e
    have hs' : w - s ∈ Icc 0 w := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rcases eq_or_ne k i with rfl | hki
    · exact D.annulus_ne_a _ hs' t u (by rw [ha]; exact e)
    · exact D.spectators_annulus _ hs' t (e ▸ hmem k hki hk u)
  · rw [show fderiv ℝ φ q = (fderiv ℝ D.φ (bandSquash lam q)).comp (bandSquash lam) from
      ((D.smooth_chart.differentiable (by simp) _).hasFDerivAt.comp q
        (bandSquash lam).hasFDerivAt).fderiv]
    exact (D.injective_fderiv _).comp (injective_bandSquash hl0.ne')
  · refine disjoint_left.2 ?_
    rintro x hx ⟨q, hq, rfl⟩
    rcases eq_or_ne k j with rfl | hkj
    · exact hlam _ (hsq hq) (by simpa [abs_mul, abs_of_pos hl0, mul_comm (2 : ℝ)] using
        mul_le_mul_of_nonneg_left (hq 2) hl0.le) hx
    · exact disjoint_left.1 D.spectators_cube ⟨_, hsq hq, rfl⟩ (hspec k hk hkj hx)
  · rw [← ha]
    ext q
    constructor
    · rintro ⟨⟨t, ht⟩, hq⟩
      obtain ⟨h0, -, h2⟩ := D.cube_a t _ (hsq hq) ht.symm
      exact ⟨by simpa using h0, hq 1, hz h2⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨(q 1 + 2) / 16, ?_⟩, fun k => by fin_cases k <;> simp [h0, h1, h2]⟩
      rw [(D.side_a _ ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩).1]
      show D.φ _ = D.φ (bandSquash lam q)
      rw [bandSquash_of_flat h2]
      congr 1
      ext k
      fin_cases k <;> simp [h0, h2]
      ring
  · rw [← hb]
    ext q
    constructor
    · rintro ⟨⟨t, ht⟩, hq⟩
      obtain ⟨h0, -, h2⟩ := D.cube_b t _ (hsq hq) ht.symm
      exact ⟨by simpa using h0, hq 1, hz h2⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨(2 - q 1) / 16, ?_⟩, fun k => by fin_cases k <;> simp [h0, h1, h2]⟩
      rw [(D.side_b _ ⟨by linarith [(abs_le.1 h1).2], by linarith [(abs_le.1 h1).1]⟩).1]
      show D.φ _ = D.φ (bandSquash lam q)
      rw [bandSquash_of_flat h2]
      congr 1
      ext k
      fin_cases k <;> simp [h0, h2]
      ring
  · rw [hpush] at e
    simp only [φ, bandSquash_of_flat h2] at e
    exact D.annulus_ne_band (w - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t q hq h2 e
  · show range ((replace hfit).curve i) \ _ = _
    rw [replace_curve_self, ← ha, ← hb]
    exact D.range_sumCurve_diff hc hd fun q hq h2 => hflat hq h2
  · show φ ⁻¹' range ((replace hfit).curve i) ∩ _ ⊆ _
    rw [replace_curve_self]
    rintro q ⟨⟨t, ht⟩, hq⟩
    change D.sumCurve c d t = D.φ (bandSquash lam q) at ht
    rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;> rw [h.apply_eq] at ht
    · obtain ⟨-, h2, hy⟩ := D.cube_left (hsq hq) h.1 ht.symm
      rw [bandSquash_apply_one] at hy
      exact ⟨by rcases hy with hy | hy <;> linarith, hz h2⟩
    · have e := D.injective_chart ht
      obtain ⟨-, -, hy, -⟩ := hc.bounds u h.1
      have e1 : c u 1 = q 1 := by rw [e]; simp
      exact ⟨by linarith, hz (by rw [← e]; exact hc.apply_two u)⟩
    · obtain ⟨-, h2, hy⟩ := D.cube_right (hsq hq) h.1 ht.symm
      rw [bandSquash_apply_one] at hy
      exact ⟨by rcases hy with hy | hy <;> linarith, hz h2⟩
    · have e := D.injective_chart ht
      obtain ⟨-, -, hy, -⟩ := hd.bounds u h.1
      have e1 : (-d u) 1 = q 1 := by rw [e]; simp
      rw [PiLp.neg_apply] at e1
      exact ⟨by linarith, hz (by rw [← e]; simp [hd.apply_two])⟩
  · exact vertical (by rw [← hva]; exact D.framing_a_eq (hsq hq) (e.trans (congrFun ha t).symm))
  · exact vertical (by rw [← hvb]; exact D.framing_b_eq (hsq hq) (e.trans (congrFun hb t).symm))
  · replace e : φ q = D.sumCurve c d t := e.trans (congrFun hC t)
    suffices h : ∃ r : ℝ, 0 < r ∧
        D.sumFraming c d t = r • fderiv ℝ φ q (EuclideanSpace.single 2 1) by
      obtain ⟨r, hr, h⟩ := h
      exact ⟨r, hr, (congrFun hF t).trans h⟩
    change D.φ (bandSquash lam q) = D.sumCurve c d t at e
    refine vertical ?_
    rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;>
      rw [h.apply_eq] at e <;> rw [h.2.2.2]
    · exact D.framing_a_eq (hsq hq) e
    · rw [D.injective_chart e]
    · exact D.framing_b_eq (hsq hq) e
    · rw [D.injective_chart e]
  · replace ht : D.sumCurve c d t ∉ φ '' bandCube := fun h =>
      ht ((congrArg (· ∈ φ '' bandCube) (congrFun hC t)).mpr h)
    replace e : D.sumCurve c d t = D.a s :=
      ((congrFun hC t).symm.trans e).trans (congrFun ha s).symm
    refine ⟨1, one_pos, (congrFun hF t).trans ?_⟩
    rw [← hva, one_smul]
    rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;>
      rw [h.apply_eq] at ht e <;> rw [h.2.2.2]
    · obtain ⟨k, rfl⟩ := D.injective_a u s e
      rw [← mul_one (k : ℝ), D.periodic_va.int_mul k u]
    · exact absurd (hcap h.1).1 ht
    · exact absurd e.symm (D.a_ne_b s u)
    · exact absurd (hcap h.1).2 ht
  · replace ht : D.sumCurve c d t ∉ φ '' bandCube := fun h =>
      ht ((congrArg (· ∈ φ '' bandCube) (congrFun hC t)).mpr h)
    replace e : D.sumCurve c d t = D.b s :=
      ((congrFun hC t).symm.trans e).trans (congrFun hb s).symm
    refine ⟨1, one_pos, (congrFun hF t).trans ?_⟩
    rw [← hvb, one_smul]
    rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;>
      rw [h.apply_eq] at ht e <;> rw [h.2.2.2]
    · exact absurd e (D.a_ne_b u s)
    · exact absurd (hcap h.1).1 ht
    · obtain ⟨-, k, rfl⟩ := D.injective_annulus 0 (left_mem_Icc.2 hw.le) 0 (left_mem_Icc.2 hw.le)
        u s (by simpa using e)
      rw [← mul_one (k : ℝ), D.periodic_vb.int_mul k u]
    · exact absurd (hcap h.1).2 ht

/-- A band whose sides are a component `i` and the push-off of another component `j` gives the
slide of `i` over `j` by a chart that agrees with that of the band on its plane. -/
theorem exists_isBandedAlong_flat {S : Set E3} (hij : i ≠ j) (D : SlideData S) {c d : ℝ → E3}
    (hc : IsBandCap c) (hd : IsBandCap d)
    (hspec : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S) (ha : D.a = L.curve i)
    (hva : D.va = L.framing i) (hb : D.b = L.pushOff j D.width)
    (hvb : D.vb = L.framing j) :
    ∃ (B : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin B.numComponents) (φ : E3 → E3),
      L.IsBandedAlong B e i j D.width φ ∧ B.curve (e i) = D.sumCurve c d ∧
        B.framing (e i) = D.sumFraming c d ∧ ∀ q, q 2 = 0 → φ q = D.φ q := by
  set w := D.width
  have hw : 0 < w := D.width_pos
  have hcj : ∀ t, L.curve j t = D.b t - w • D.vb t := fun t => by
    rw [hb, hvb, pushOff]
    simp only [w]
    module
  -- the squash
  obtain ⟨lam, hl0, hl1, hlam⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      ∀ q ∈ bandCube, |q 2| ≤ 2 * lam → D.φ q ∉ range (L.curve j) := by
    set Z := D.φ ⁻¹' range (L.curve j) ∩ bandCube
    have hZ : IsCompact Z := isCompact_bandCube.inter_left
      ((L.toLink.isCompact_range_curve j).isClosed.preimage D.smooth_chart.continuous)
    have hpos : ∀ q ∈ Z, (0 : ℝ) < |q 2| := fun q ⟨⟨t, ht⟩, hq⟩ => abs_pos.2 fun h2 =>
      D.annulus_ne_band w (right_mem_Ioc.2 hw) t q hq h2 (by rw [← hcj]; exact ht.symm)
    obtain ⟨m, hm, hmle⟩ := hZ.exists_forall_le' (f := fun q : E3 => |q 2|) (by fun_prop) hpos
    exact ⟨min 1 (m / 3), lt_min one_pos (by linarith), min_le_left _ _, fun q hq hle hr => by
      have := hmle q ⟨hr, hq⟩
      have := min_le_right 1 (m / 3)
      linarith⟩
  obtain ⟨B, e, h, h₁, h₂⟩ :=
    D.exists_isBandedAlong_squash hij hc hd hspec ha hva hb hvb hl0 hl1 hlam
  exact ⟨B, e, _, h, h₁, h₂, fun q hq => congrArg D.φ (bandSquash_of_flat hq)⟩

/-- A band whose sides are a component `i` and the push-off of another component `j` gives the
slide of `i` over `j`: the band sum of `i` with that push-off, by any caps. -/
theorem exists_isBandedAlong {S : Set E3} (hij : i ≠ j) (D : SlideData S) {c d : ℝ → E3}
    (hc : IsBandCap c) (hd : IsBandCap d)
    (hspec : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S) (ha : D.a = L.curve i)
    (hva : D.va = L.framing i) (hb : D.b = L.pushOff j D.width)
    (hvb : D.vb = L.framing j) :
    ∃ (B : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin B.numComponents) (φ : E3 → E3),
      L.IsBandedAlong B e i j D.width φ ∧ B.curve (e i) = D.sumCurve c d ∧
        B.framing (e i) = D.sumFraming c d := by
  obtain ⟨B, e, φ, h, h₁, h₂, -⟩ := D.exists_isBandedAlong_flat hij hc hd hspec ha hva hb hvb
  exact ⟨B, e, φ, h, h₁, h₂⟩

end Skein.Slide.SlideData

namespace SpatialFramedLink

open Skein.Slide

/-- Up to isotopy, any component of a framed link is banded to a parallel copy of any other
one by a band sum with known chart, sides and caps. -/
theorem exists_isIsotopicVia_bandSum (L : SpatialFramedLink) {i j : Fin L.numComponents}
    (hij : i ≠ j) :
    ∃ (L₂ B : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L₂.numComponents)
      (f : Fin L₂.numComponents ≃ Fin B.numComponents) (φ : E3 → E3) (S : Set E3)
      (D : SlideData S),
      L.IsIsotopicVia L₂ e ∧ L₂.IsBandedAlong B f (e i) (e j) D.width φ ∧
      D.a = L₂.curve (e i) ∧ D.b = L₂.pushOff (e j) D.width ∧
      B.curve (f (e i)) = D.sumCurve bandCap bandCap ∧ ∀ q, q 2 = 0 → φ q = D.φ q := by
  obtain ⟨L₁, e, D, hiso, ha, hva, hb, hvb⟩ := exists_slideData L hij
  have hne : e i ≠ e j := e.injective.ne hij
  set w := D.width
  -- the second component is lowered to the other edge of the annulus
  let C : ℝ → ℝ → E3 := fun u t => D.b t - (Real.smoothTransition u * w) • D.vb t
  have hmem : ∀ u, Real.smoothTransition u * w ∈ Icc 0 w := fun u =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg u) D.width_pos.le,
      mul_le_of_le_one_left D.width_pos.le (Real.smoothTransition.le_one u)⟩
  have hspec : ∀ k, k ≠ e i → k ≠ e j → range (L₁.curve k) ⊆ spectators L₁ (e i) (e j) :=
    fun k h h' => subset_iUnion
      (fun k : {k // k ≠ e i ∧ k ≠ e j} => range (L₁.curve k.1)) ⟨k, h, h'⟩
  have hfit : ∀ u, FitsAt L₁ (e j) (C u) D.vb := fun u =>
    { smooth := D.smooth_b.sub (D.smooth_vb.const_smul _)
      periodic := fun t => by simp only [C, D.periodic_b t, D.periodic_vb t]
      deriv_ne_zero := fun t => (D.independent_b _ (hmem u) t).ne_zero 0
      eq_imp := fun s t h => (D.injective_annulus _ (hmem u) _ (hmem u) s t h).2
      ne_curve := fun k hk s t h => by
        rcases eq_or_ne k (e i) with rfl | hki
        · exact D.annulus_ne_a _ (hmem u) s t (h.trans (congrFun ha t).symm)
        · exact D.spectators_annulus _ (hmem u) s
            (show C u s ∈ _ by rw [h]; exact hspec k hki hk (mem_range_self t))
      isFraming := ⟨D.smooth_vb, D.periodic_vb, fun t c h => by
        have := (LinearIndependent.pair_iff.1 (D.independent_b _ (hmem u) t) c (-1)
          (by rw [show D.vb t = c • deriv (C u) t from h]; module)).2
        norm_num at this⟩ }
  have hiso₂ := L₁.isIsotopicVia_replace_family (C := C) (W := fun _ => D.vb)
    ((D.smooth_b.comp contDiff_snd).sub
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
        (D.smooth_vb.comp contDiff_snd)))
    (D.smooth_vb.comp contDiff_snd) hfit
    (funext fun t => by simp [C, Real.smoothTransition.zero, hb]) hvb
  set L₂ := replace (hfit 1)
  obtain ⟨B, f, φ, hB, hBc, -, hφ⟩ := SlideData.exists_isBandedAlong_flat (L := L₂) (i := e i)
    (j := e j)
    hne D isBandCap_bandCap isBandCap_bandCap (fun k h h' => by
      rw [show L₂.curve k = L₁.curve k from replace_curve_of_ne (hfit 1) h']
      exact hspec k h h')
    (ha.trans (replace_curve_of_ne (hfit 1) hne).symm)
    (hva.trans (replace_framing_of_ne (hfit 1) hne).symm)
    (funext fun t => by
      change D.b t = L₂.curve (e j) t + D.width • L₂.framing (e j) t
      rw [show L₂.curve (e j) = C 1 from replace_curve_self (hfit 1),
        show L₂.framing (e j) = D.vb from replace_framing_self (hfit 1)]
      simp only [C, Real.smoothTransition.one, one_mul]
      exact (sub_add_cancel _ _).symm)
    (replace_framing_self (hfit 1)).symm
  refine ⟨L₂, B, e.trans (Equiv.refl _), f, φ, _, D, hiso.trans hiso₂, hB,
    ha.trans (replace_curve_of_ne (hfit 1) hne).symm, funext fun t => ?_, hBc, hφ⟩
  change D.b t = L₂.curve (e j) t + D.width • L₂.framing (e j) t
  rw [show L₂.curve (e j) = C 1 from replace_curve_self (hfit 1),
    show L₂.framing (e j) = D.vb from replace_framing_self (hfit 1)]
  simp only [C, Real.smoothTransition.one, one_mul]
  exact (sub_add_cancel _ _).symm

/-- Up to isotopy, any component of a framed link is banded to a parallel copy of any other
one. -/
theorem exists_isIsotopicVia_isBandedAlong (L : SpatialFramedLink) {i j : Fin L.numComponents}
    (hij : i ≠ j) :
    ∃ (L₂ B : SpatialFramedLink) (e : Fin L.numComponents ≃ Fin L₂.numComponents)
      (f : Fin L₂.numComponents ≃ Fin B.numComponents) (ε : ℝ) (φ : E3 → E3),
      L.IsIsotopicVia L₂ e ∧ L₂.IsBandedAlong B f (e i) (e j) ε φ := by
  obtain ⟨L₂, B, e, f, φ, S, D, h, hB, -⟩ := L.exists_isIsotopicVia_bandSum hij
  exact ⟨L₂, B, e, f, _, φ, h, hB⟩

/-- Any component of a framed link slides over any other one. -/
theorem exists_isHandleSlide (L : SpatialFramedLink) {i j : Fin L.numComponents} (hij : i ≠ j) :
    ∃ L' : SpatialFramedLink, L.IsHandleSlide L' := by
  obtain ⟨L₂, B, e, f, ε, φ, hL, hB⟩ := L.exists_isIsotopicVia_isBandedAlong hij
  exact ⟨B, L₂, B, (IsIsotopic.isIsotopicUnoriented ⟨e, hL⟩), ⟨f, _, _, _, φ, hB⟩,
    (isIsotopic_refl B).isIsotopicUnoriented⟩

end SpatialFramedLink

end Canon

end
