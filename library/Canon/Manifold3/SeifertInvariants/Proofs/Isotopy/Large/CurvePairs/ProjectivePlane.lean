/-
Unmatched annuli on a projective plane with two cone points.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurvePairs.CoverDetection
import Canon.Lemmas.NormalSurfaces.SeifertClass.DiscChart
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CurvePairs.ProjectiveLifts
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Unmatched annuli on a projective plane with two cones

The plane doubly covers the projective plane, with `0` and `1` over the two cone points.  The
rings round `-1, 0` and round `0, 1` descend to two rings downstairs.  They are told apart by the
representations of the plane less `-1, 0, 1`, read downstairs on the quotient by the largest
normal subgroup inside the image of their common kernel.

## Main results

* `Manifold3.SeifertIsotopy.exists_isUnmatchedPair_projectivePlane`
-/

open Set Function Topology Metric FundamentalGroup
open Matrix (ProjGenLinGroup)
open NormalSurfaces.SeifertClass (centresCompl centresMap diagTwo eq_zero_of_isConj_family)
open Canon.AxisPunctures (complement base lasso span span_trans)
open scoped Manifold MatrixGroups ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The parameter that the chart of the two centres sends to two thirds of its radius. -/
def chartScale : ℂ :=
  Homeomorph.unitBall.symm ⟨(2 / 3 : ℂ), mem_ball_zero_iff.2 (by norm_num)⟩

theorem chartScale_ne_zero : chartScale ≠ 0 := fun h => by
  have h1 : Homeomorph.unitBall chartScale =
      (⟨(2 / 3 : ℂ), mem_ball_zero_iff.2 (by norm_num)⟩ : ball (0 : ℂ) 1) :=
    Homeomorph.apply_symm_apply _ _
  rw [h] at h1
  have := congrArg Subtype.val h1
  rw [Homeomorph.coe_unitBall_apply_zero] at this
  norm_num at this

/-- The chart of the plane round `0` and `1`. -/
def pairChart (z : ℂ) : ℂ :=
  1 / 2 + 3 / 4 * (Homeomorph.unitBall (chartScale * (2 * z - 1)) : ℂ)

theorem pairChart_natCast (k : Fin 2) : pairChart ((k : ℕ) : ℂ) = ((k : ℕ) : ℂ) := by
  have hodd : ∀ w : ℂ, (Homeomorph.unitBall (-w) : ℂ) = -(Homeomorph.unitBall w : ℂ) := fun w => by
    simp [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply]
  have h1 : (Homeomorph.unitBall chartScale : ℂ) = 2 / 3 :=
    congrArg Subtype.val (Homeomorph.apply_symm_apply _ _)
  fin_cases k
  · simp [pairChart, hodd, h1]; norm_num
  · norm_num [pairChart, h1]

theorem isOpenEmbedding_pairChart : IsOpenEmbedding pairChart :=
  (Homeomorph.addLeft (1 / 2 : ℂ)).isOpenEmbedding.comp
    ((Homeomorph.mulLeft₀ (3 / 4 : ℂ) (by norm_num)).isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp
        (Homeomorph.unitBall.isOpenEmbedding.comp
          ((Homeomorph.mulLeft₀ chartScale chartScale_ne_zero).isOpenEmbedding.comp
            ((Homeomorph.subRight (1 : ℂ)).isOpenEmbedding.comp
              (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).isOpenEmbedding)))))

theorem norm_pairChart_sub_lt (z : ℂ) : ‖pairChart z - ((1 / 2 : ℝ) : ℂ)‖ < 3 / 4 := by
  have h := mem_ball_zero_iff.1 (Homeomorph.unitBall (chartScale * (2 * z - 1))).2
  simp only [pairChart, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    add_sub_cancel_left, norm_mul]
  norm_num
  linarith

/-- Discs about `± 1 / 2` of radius at most four fifths contain no antipodal pairs. -/
theorem antipode_not_mem {c s : ℝ} (hc : c ^ 2 = 1 / 4) (hs : s ≤ 4 / 5) {w : ℂ} (hw : w ≠ 0)
    (h : ‖w - c‖ < s) : ¬ ‖antipode w - c‖ < s := fun h' => by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans h.le
  have hcw : conj w ≠ 0 := (_root_.map_ne_zero conj).2 hw
  have e : antipode w - c = -((1 : ℂ) + c * conj w) / conj w := by
    simp only [antipode]
    field_simp
    ring
  rw [e, norm_div, norm_neg, Complex.norm_conj, div_lt_iff₀ (norm_pos_iff.2 hw)] at h'
  have h1 := pow_lt_pow_left₀ h' (norm_nonneg _) two_ne_zero
  have h2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  have hs2 : s ^ 2 ≤ 16 / 25 := by nlinarith
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at h1
  rw [← Complex.normSq_eq_norm_sq] at h2
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im] at h1 h2
  nlinarith [sq_nonneg w.re, sq_nonneg w.im, mul_le_mul_of_nonneg_right hs2
    (add_nonneg (mul_self_nonneg w.re) (mul_self_nonneg w.im)), hc]

/-- A loop and its deck image. -/
def deckPair (l : C(Circle, complement 3)) : Set C(Circle, complement 3) := {l, deckMap.comp l}

section Cover

variable {B : Type*} [TopologicalSpace B] {π : C(ℂ, B)} {Y : Set B} (hπ : IsPlaneCover π)
  (hY : Y = {π 0, π 1}ᶜ) (l : C(Circle, complement 3))

theorem comp_eq_of_mem_deckPair :
    ∀ l' ∈ deckPair l, (hπ.puncturedCover hY).comp l' = (hπ.puncturedCover hY).comp l := by
  rintro l' (rfl | rfl)
  · rfl
  · exact ContinuousMap.ext fun u => hπ.puncturedCover_deckMap hY (l u)

theorem exists_mem_deckPair_of_apply_eq (e : complement 3)
    (he : hπ.puncturedCover hY e = ((hπ.puncturedCover hY).comp l) 1) :
    ∃ l' ∈ deckPair l, l' 1 = e := by
  rcases (hπ.puncturedCover_eq_iff hY (l 1) e).1 he.symm with h | h
  · exact ⟨l, Or.inl rfl, h.symm⟩
  · exact ⟨deckMap.comp l, Or.inr rfl, h.symm⟩

/-- The cover is an open embedding on a ring round one of the midpoints. -/
theorem isOpenEmbedding_cover_ring {c : ℝ} (hc : c = 1 / 2 ∨ c = 3 / 2)
    (h : ∀ (v : ℝ) (z : Circle), (c : ℂ) + ringWidth (3 / 4) (1 / 10) v * (z : ℂ) ∈ complement 3) :
    IsOpenEmbedding ((hπ.puncturedCover hY).comp (circleRing (c : ℂ) (3 / 4) (1 / 10) h)) := by
  have hr := isOpenEmbedding_circleRing (n := 3) (by norm_num) (by norm_num) h
  refine ((hπ.isCoveringMap_puncturedCover hY).isLocalHomeomorph.comp
    hr.isLocalHomeomorph).isOpenEmbedding_of_injective fun p q e => ?_
  rcases (hπ.puncturedCover_eq_iff hY _ _).1 e with e | e
  · exact (hr.injective e).symm
  exfalso
  have hn : ∀ x : Circle × ℝ, ‖((circleRing (c : ℂ) (3 / 4) (1 / 10) h x : complement 3) : ℂ) - 1 -
      ((c - 1 : ℝ) : ℂ)‖ < 4 / 5 := fun x => by
    have hw := ringWidth_mem (a := 3 / 4) (by norm_num : (0 : ℝ) < 1 / 10) x.2
    norm_num at hw
    simp [circleRing, Circle.norm_coe, abs_lt]
    constructor <;> linarith [hw.1, hw.2]
  have e' : ((circleRing (c : ℂ) (3 / 4) (1 / 10) h q : complement 3) : ℂ) - 1 =
      antipode (((circleRing (c : ℂ) (3 / 4) (1 / 10) h p : complement 3) : ℂ) - 1) := by
    rw [e]; simp [deckMap]
  exact antipode_not_mem (by rcases hc with rfl | rfl <;> norm_num) le_rfl
    (mem_complement_three_iff.1 (circleRing (c : ℂ) (3 / 4) (1 / 10) h p).2).2.1 (hn p)
    (e' ▸ hn q)

end Cover

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : SeifertFibration M} [T2Space (Quotient S.fibres)] [ConnectedSpace (Quotient S.fibres)]
  [ChartedSpace ℂ (Quotient S.fibres)]

/-- **A projective plane with two cones.** -/
theorem exists_isUnmatchedPair_projectivePlane
    (hB : Surface.IsNonorientableOfGenus (Quotient S.fibres) 1) {V : Fin (1 + 1) → S.FibredTube}
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    (hc : Injective fun k => S.fibreMk (V k).centre) (hα : ∀ k, 2 ≤ (V k).α) :
    ∃ e₁ e₂, IsUnmatchedPair S e₁ e₂ := by
  have hplanar : ∀ x : Quotient S.fibres, Surface.IsPlanarAt x := fun x =>
    NormalSurfaces.SeifertClass.isPlanarAt_of_charted x
  obtain ⟨π, hπ, h0, h1⟩ := exists_isPlaneCover hB hplanar
    (fun e => zero_ne_one (hc e) : S.fibreMk (V 0).centre ≠ S.fibreMk (V 1).centre)
  let J : ℂ → Quotient S.fibres := π ∘ pairChart
  have hJ : IsOpenEmbedding J := (hπ.isLocalHomeomorph.comp
    isOpenEmbedding_pairChart.isLocalHomeomorph).isOpenEmbedding_of_injective fun z z' e => by
      rcases (hπ.eq_iff _ _).1 e with e | ⟨hne, e⟩
      · exact (isOpenEmbedding_pairChart.injective e).symm
      · exact absurd (e ▸ norm_pairChart_sub_lt z')
          (antipode_not_mem (by norm_num) (by norm_num) hne (norm_pairChart_sub_lt z))
  have hJV : ∀ k : Fin (1 + 1), J ((k : ℕ) : ℂ) = S.fibreMk (V k).centre := fun k => by
    show π (pairChart _) = _
    rw [pairChart_natCast k]
    fin_cases k
    · simpa using h0
    · simpa using h1
  have hY : centresCompl J 1 = {π 0, π 1}ᶜ := by
    rw [centresCompl, h0, h1, ← hJV 0, ← hJV 1]
    congr 1
    ext b
    simp [Fin.exists_fin_two, eq_comm]
  let cm := centresMap hJ.continuous hJ.injective 1
  have hconn : IsConnected (centresCompl J 1) := ⟨⟨_, (cm (base 2)).2⟩,
    Surface.isPreconnected_compl_of_finite hplanar (finite_range _)⟩
  let P := hπ.puncturedCover hY
  have hcov : IsCoveringMap P := hπ.isCoveringMap_puncturedCover hY
  have := NormalSurfaces.SeifertClass.pathConnectedSpace_complement 3
  have : PathConnectedSpace (centresCompl J 1) :=
    (hπ.surjective_puncturedCover hY).pathConnectedSpace P.continuous
  obtain ⟨ρ, Yf, hρ, hρinf, hρ1, hρ2, hYf⟩ := exists_twisted_family (hα 0) (hα 1)
  have hkill : ∀ (j : Fin 3) (a : ℕ) (_ : a = if j = 1 then (V 0).α else (V 1).α)
      (l : C(Circle, complement 3)) (g : FundamentalGroup (complement 3) (base 3)) (d : ℤ),
      RepresentsLoop (g * lasso 3 j ^ d * g⁻¹) l → ∀ x, RepresentsLoop x l → ρ x ^ a = 1 := by
    intro j a ha l g d hg x hx
    obtain ⟨c, hc⟩ := isConj_iff.1 (ρ.map_isConj (hg.isConj hx))
    rw [← hc]
    simp only [map_mul, map_inv, map_zpow, conj_pow]
    rw [← zpow_natCast (ρ (lasso 3 j) ^ d), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha, hρ,
      one_zpow]
    simp
  have hθ : ∀ k : Fin (1 + 1), ∃ g, QuotientGroup.mk' (coverCore P ρ) g ^ (V k).α = 1 ∧
      RepresentsLoop g (cm.comp (centreCircle k)) := fun k => by
    have hmem : ∀ z : complement 2, pairChart (z : ℂ) + 1 ∈ complement 3 := fun z =>
      (hπ.mem_iff hY _).1 (by rw [add_sub_cancel_right]; exact (cm z).2)
    let l₁ : C(Circle, complement 3) := ⟨fun u => ⟨_, hmem (centreCircle k u)⟩,
      ((isOpenEmbedding_pairChart.continuous.comp (continuous_subtype_val.comp
        (centreCircle k).continuous)).add continuous_const).subtype_mk _⟩
    have hl₁ : P.comp l₁ = cm.comp (centreCircle k) := ContinuousMap.ext fun u =>
      Subtype.ext (by
        show π (pairChart _ + 1 - 1) = J _
        rw [add_sub_cancel_right]; rfl)
    obtain ⟨g, hg⟩ := exists_representsLoop (P (base 3)) (cm.comp (centreCircle k))
    refine ⟨g, mk_pow_eq_one_of_lifts hcov (L := deckPair l₁) (fun l hl => ?_) (fun e he => ?_) ?_
      hg, hg⟩
    · rw [comp_eq_of_mem_deckPair hπ hY l₁ l hl, hl₁]
    · exact exists_mem_deckPair_of_apply_eq hπ hY l₁ e (by rw [hl₁]; exact he)
    have hne : ∀ v ∈ closedBall (0 : ℂ) (1 / 8) \ {0}, ((k : ℕ) : ℂ) + v ∈ complement 2 :=
      fun v hv => NormalSurfaces.SeifertClass.mem_complement_of_dist_lt k
        (by simpa using hv.2) (by
          rw [dist_eq_norm, add_sub_cancel_left]
          linarith [mem_closedBall_zero_iff.1 hv.1])
    have hval : ∀ u, (l₁ u : ℂ) = pairChart (((k : ℕ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * u) + 1 :=
      fun u => by simp [l₁, centreCircle]
    let j : Fin 3 := Fin.succ k
    obtain ⟨g₁, d, hg₁⟩ := exists_conj_lasso_of_near j (G := fun v => pairChart (((k : ℕ) : ℂ) + v) + 1)
      (by norm_num : (0 : ℝ) < 1 / 8)
      ((isOpenEmbedding_pairChart.continuous.comp (by fun_prop)).add continuous_const).continuousOn
      (by rw [add_zero, pairChart_natCast]; simp [j]) (fun v hv => hmem ⟨_, hne v hv⟩) l₁ hval
    intro l hl x hx
    have hjk : (V k).α = if j = 1 then (V 0).α else (V 1).α := by
      fin_cases k <;> rfl
    rcases hl with rfl | rfl
    · exact hkill j _ hjk l₁ g₁ d hg₁ x hx
    fin_cases k
    · obtain ⟨c, hc⟩ := isConj_iff.1 (ρ.map_isConj (exists_conj_prod_lasso_deckMap hg₁ hx).symm)
      show ρ x ^ (V 0).α = 1
      rw [← hc, conj_pow, map_zpow, ← zpow_natCast (_ ^ d), ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hρinf, one_zpow, mul_one, mul_inv_cancel]
    · have hne0 : ∀ v ∈ closedBall (0 : ℂ) (1 / 8), pairChart (1 + v) ≠ 0 := fun v hv h => by
        have h' := isOpenEmbedding_pairChart.injective
          (h.trans (by simpa using (pairChart_natCast (0 : Fin 2)).symm) :
            pairChart (1 + v) = pairChart 0)
        have := mem_closedBall_zero_iff.1 hv
        rw [eq_neg_of_add_eq_zero_right h', norm_neg, norm_one] at this
        norm_num at this
      obtain ⟨g₂, d₂, hg₂⟩ := exists_conj_lasso_of_near (0 : Fin 3)
        (G := fun v => 1 + antipode (pairChart (1 + v))) (by norm_num : (0 : ℝ) < 1 / 8)
        (continuousOn_const.add (((Complex.continuous_conj.comp
          (isOpenEmbedding_pairChart.continuous.comp (by fun_prop))).continuousOn.inv₀
            fun v hv => (_root_.map_ne_zero conj).2 (hne0 v hv)).neg))
        (by
          have := pairChart_natCast (1 : Fin 2)
          simp at this
          simp [antipode, this])
        (fun v hv => by
          have hm := (deckMap ⟨_, hmem ⟨_, hne v hv⟩⟩).2
          simpa [deckMap] using hm)
        (deckMap.comp l₁) (fun u => by simp [deckMap, hval])
      exact hkill 0 _ rfl _ g₂ d₂ hg₂ x hx
  have hwidth : ∀ c : ℝ, c = 1 / 2 ∨ c = 3 / 2 → ∀ s ∈ Ioo (1 / 2 : ℝ) (3 / 2), ∀ z : Circle,
      (c : ℂ) + (s : ℂ) * z ∈ complement 3 := fun c hc s hs z =>
    add_mul_circle_mem_complement (by linarith [hs.1]) (fun k => by
      rcases hc with rfl | rfl <;> fin_cases k <;> norm_num <;> intro e <;>
        linarith [hs.1, hs.2]) z
  have hring : ∀ c : ℝ, c = 1 / 2 ∨ c = 3 / 2 → ∀ (v : ℝ) (z : Circle),
      (c : ℂ) + ringWidth (3 / 4) (1 / 10) v * (z : ℂ) ∈ complement 3 := fun c hc v z => by
    have hw := ringWidth_mem (a := 3 / 4) (by norm_num : (0 : ℝ) < 1 / 10) v
    norm_num at hw
    exact hwidth c hc _ ⟨by linarith [hw.1], by linarith [hw.2]⟩ z
  let ℓ : ∀ c : ℝ, (c = 1 / 2 ∨ c = 3 / 2) → C(Circle, complement 3) := fun c hc =>
    annulusLoop (circleRing (c : ℂ) (3 / 4) (1 / 10) (hring c hc)) 0 1
  have hspan : ∀ i j : ℕ, i = j + 2 → ∀ c : ℝ, c = ((i : ℝ) + j - 1) / 2 →
      ∀ hc : c = 1 / 2 ∨ c = 3 / 2, ∀ l ∈ deckPair (ℓ c hc),
      ∀ x, RepresentsLoop x l → IsConj x (span 3 i j) ∨ IsConj x (span 3 i j)⁻¹ := by
    intro i j hij c hc hc' l hl x hx
    subst hij
    have hsp : RepresentsLoop (span 3 (j + 2) j) (ℓ c hc') := by
      refine representsLoop_span_circleRing (by omega) (by rw [hc]) (hring c hc') fun s hs z => ?_
      refine hwidth c hc' s ?_ z
      have h1 : ((((j + 2 : ℕ) : ℝ)) - (j : ℕ)) / 2 = 1 := by push_cast; ring
      rw [h1, uIcc_of_ge (by norm_num)] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases hl with rfl | rfl
    · exact Or.inl (hx.isConj hsp)
    · exact isConj_or_of_deckMap_ring hc' (ℓ c hc')
        (fun u => by simp [ℓ, circleRing, ringWidth_zero]) hsp hx
  obtain ⟨c₁, hc₁⟩ := exists_representsLoop (P (base 3))
    (annulusLoop (P.comp (circleRing _ _ _ (hring (1 / 2) (Or.inl rfl)))) 0 1)
  obtain ⟨c₂, hc₂⟩ := exists_representsLoop (P (base 3))
    (annulusLoop (P.comp (circleRing _ _ _ (hring (3 / 2) (Or.inr rfl)))) 0 1)
  refine ⟨_, _, isUnmatchedPair_of_detection hV hJ hJV hconn (QuotientGroup.mk' (coverCore P ρ)) hθ
    (isOpenEmbedding_cover_ring hπ hY (Or.inl rfl) (hring _ (Or.inl rfl)))
    (isOpenEmbedding_cover_ring hπ hY (Or.inr rfl) (hring _ (Or.inr rfl)))
    hc₁ hc₂ fun n m h => ?_⟩
  obtain ⟨x₁, x₂, l₁, l₂, hl₁, hl₂, hx₁, hx₂, he⟩ := exists_eq_zpow_of_isConj hcov
    (comp_eq_of_mem_deckPair hπ hY (ℓ (1 / 2) (Or.inl rfl)))
    (exists_mem_deckPair_of_apply_eq hπ hY _)
    (comp_eq_of_mem_deckPair hπ hY (ℓ (3 / 2) (Or.inr rfl)))
    (exists_mem_deckPair_of_apply_eq hπ hY _) hc₁ hc₂ h
  refine eq_zero_of_isConj_family fun K => ⟨Yf K, (hYf K).1, (hYf K).2, ?_⟩
  let ev : FundamentalGroup (complement 3) (base 3) →* PGL(2, ℂ) :=
    (Pi.evalMonoidHom (fun _ : ℝ => PGL(2, ℂ)) K).comp ρ
  have hev : ∀ {x y}, IsConj x y ∨ IsConj x y⁻¹ →
      IsConj (ev x) (ev y) ∨ IsConj (ev x) (ev y)⁻¹ := fun h =>
    h.imp ev.map_isConj fun h => by simpa using ev.map_isConj h
  have hD : ev (span 3 2 0) = ProjGenLinGroup.mk diagTwo := by
    rw [show span 3 2 0 = lasso 3 0 * lasso 3 1 from (span_trans 2 1 0).symm]
    exact congrFun hρ1 K
  have hE : ev (span 3 3 1) = ProjGenLinGroup.mk (Yf K) := by
    rw [show span 3 3 1 = lasso 3 1 * lasso 3 2 from (span_trans 3 2 1).symm]
    exact congrFun hρ2 K
  have hp := hev (hspan 2 0 rfl (1 / 2) (by norm_num) (Or.inl rfl) l₁ hl₁ x₁ hx₁)
  have hq := hev (hspan 3 1 rfl (3 / 2) (by norm_num) (Or.inr rfl) l₂ hl₂ x₂ hx₂)
  rw [hD] at hp
  rw [hE] at hq
  exact isConj_zpow_of_isConj_or isConj_mk_diagTwo_inv hp hq (congrFun he K)

end Manifold3.SeifertIsotopy

end
