/-
The flow across the sutures of a cut passes between the two pictures in bounded time.
-/
import Canon.Lemmas.Links5.Proofs.SuturedCut.CutFlow
import Canon.Lemmas.Links5.Proofs.SuturedCut.Matching
import Canon.Lemmas.Links5.Proofs.SuturedCut.Picture

/-!
# The passage between the two pictures of a cut

The flow on the edge of a narrow cut enters the part `R₊` of the rounded cut and that of the cut
with corners.  Between them a function rises along the flow.  So the orbits pass from the complement
of each part `R₋` to each part `R₊` in bounded time.

## Main definitions

* `Links5.SuturedCut.edgeFlow`: the flow on the edge of a cut.

## Main results

* `Links5.SuturedCut.exists_passage`
-/

open scoped Manifold ContDiff Topology
open Set Function Canon Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

section Abstract

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {Φ : Flow ℝ X} {A U B V : Fin 2 → Set X}

/-- Orbits that pass between entered sets do so in bounded time. -/
theorem exists_passageTime (hA : ∀ i, IsEntered Φ (A i) (U i)) (hB : ∀ i, IsEntered Φ (B i) (V i))
    (h : ∀ i, ∀ x ∈ B i, ∃ t, ∀ j, Φ t x ∈ U j) : ∃ T, ∀ i j, ∀ x ∈ B i, Φ T x ∈ A j := by
  obtain ⟨T, hT⟩ := (isClosed_iUnion_of_finite
    fun i => (hB i).isClosed).isCompact.elim_directed_cover (fun t => ⋂ j, Φ t ⁻¹' U j)
    (fun t => isOpen_iInter_of_finite fun j => (hA j).isOpen.preimage (Φ.continuous_toFun t))
    (fun x hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨t, ht⟩ := h i x hi
      exact mem_iUnion.2 ⟨t, mem_iInter.2 ht⟩)
    (directed_of_isDirected_le fun s t hst x hx => mem_iInter.2 fun j => by
      rcases hst.eq_or_lt with rfl | hlt
      · exact mem_iInter.1 hx j
      · exact (hA j).mem_of_lt ((hA j).subset (mem_iInter.1 hx j)) hlt)
  exact ⟨T, fun i j x hx => (hA j).subset (mem_iInter.1 (hT (mem_iUnion.2 ⟨i, hx⟩)) j)⟩

end Abstract

variable {c u g h s κ y a ε δ : ℝ}

/-- Where the part `R₋` of the cut with corners meets the part `R₊` of the rounded one, the edge is
low and near the sheet. -/
theorem low_of_pos (hg : 0 < g) (hh : 0 < h) (hε : g * h = ε) (ha : 0 < a) (hay : 4 * a ≤ y)
    (hεa : 4 * ε < a * κ ^ 2) (h1 : y ≤ h → 0 < u → g * s - h * u < 0)
    (h2 : κ ≤ |u| ∨ c ≤ 0 → κ ^ 2 ≤ g ∧ (s ≤ -δ → g * s - h * u < 0)) (hδ : 0 < δ)
    (hσ : 0 < g * s - h * u) (hm : s < -δ ∧ ¬ (u < 0 ∧ a * g ≤ 4 * ε) ∨ 0 < u ∧ a * g < ε) :
    h ≤ y ∧ |u| < κ ∧ 0 < c := by
  have hnear : (κ ≤ |u| ∨ c ≤ 0 → False) → |u| < κ ∧ 0 < c := fun h =>
    ⟨not_le.1 fun h' => h (.inl h'), not_le.1 fun h' => h (.inr h')⟩
  rcases hm with ⟨hs, hn⟩ | ⟨hu, hag⟩
  · have hu : u < 0 := by
      by_contra hu
      nlinarith [mul_nonneg hh.le (not_lt.1 hu)]
    have hag : 4 * ε < a * g := not_le.1 fun h' => hn ⟨hu, h'⟩
    refine ⟨?_, hnear fun h' => hσ.not_gt ((h2 h').2 hs.le)⟩
    by_contra hy
    nlinarith
  · refine ⟨le_of_not_gt fun h' => hσ.not_gt (h1 h'.le hu), hnear fun h' => ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left (h2 h').1 ha.le, mul_pos hg hh]

/-- Off both parts `R₊` and `R₋` of the cut with corners the edge is low, and near the sheet or near
the sutures of the piece. -/
theorem low_of_notMem (hgc : g = 2 - 2 * c) (hc : c ^ 2 + u ^ 2 = 1) (hg : 0 < g) (hh : 0 < h)
    (hε : g * h = ε) (ha : 0 < a) (hay : 4 * a ≤ y) (hεa : 4 * ε < a * κ ^ 2)
    (h2 : κ ≤ |u| ∨ c ≤ 0 → κ ^ 2 ≤ g)
    (hp : ¬ (δ < s ∧ ¬ (0 < u ∧ a * g ≤ 4 * ε) ∨
      u < 0 ∧ a * g < ε ∧ (-δ < s ∨ 4 * a * g < ε)))
    (hm : ¬ (δ < -s ∧ ¬ (0 < -u ∧ a * g ≤ 4 * ε) ∨
      -u < 0 ∧ a * g < ε ∧ (-δ < -s ∨ 4 * a * g < ε))) :
    h ≤ y ∧ (|u| < κ ∧ 0 < c ∨ |s| ≤ δ) := by
  have hnear : a * g ≤ 4 * ε → |u| < κ ∧ 0 < c := fun h' => by
    have h3 : ¬ (κ ≤ |u| ∨ c ≤ 0) := fun h3 => by
      nlinarith [mul_le_mul_of_nonneg_left (h2 h3) ha.le]
    exact ⟨not_le.1 fun h' => h3 (.inl h'), not_le.1 fun h' => h3 (.inr h')⟩
  have hlow : ε ≤ 4 * a * g := by
    by_contra hn
    have h3 : a * g < ε := by nlinarith [mul_pos ha hg]
    have h4 := (hnear (by nlinarith [mul_pos hg hh])).2
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · exact hp (.inr ⟨hu, h3, .inr (not_le.1 hn)⟩)
    · nlinarith
    · exact hm (.inr ⟨by linarith, h3, .inr (not_le.1 hn)⟩)
  refine ⟨?_, ?_⟩
  · have h3 : g * h ≤ g * (4 * a) := by linarith
    exact (le_of_mul_le_mul_left h3 hg).trans hay
  · by_contra! hn
    obtain ⟨h3, h4⟩ := hn
    have h5 : ¬ a * g ≤ 4 * ε := fun h' => (h3 (hnear h').1).not_gt (hnear h').2
    rcases lt_abs.1 h4 with h6 | h6
    · exact hp (.inl ⟨h6, fun h' => h5 h'.2⟩)
    · exact hm (.inl ⟨h6, fun h' => h5 h'.2⟩)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {Φ : ℝ → N → N} {Z : N → EuclideanSpace ℝ (Fin 3)}

/-- The flow on the edge of a cut. -/
def edgeFlow (hΦ : IsFlowOf Φ Z) {h : N → ℝ} (hh : ∀ t x, h (Φ t x) = h x) :
    Flow ℝ {x // h x = 0} where
  toFun t x := ⟨Φ t x, (hh t x).trans x.2⟩
  cont' := (hΦ.contMDiff.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_add' s t x := Subtype.ext (hΦ.map_add s t x)
  map_zero' x := Subtype.ext (hΦ.map_zero x)

/-- Two functions of which the first rises on a compact set, and does not fall where the second
rises, have a sum that rises in both places. -/
theorem exists_risingSum {r u : N → ℝ} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hΦ : IsFlowOf Φ Z) {κ δ : ℝ} (hδ : δ ∈ Ioo 0 κ) {C : Set N}
    (hC : IsCompact C) (hrC : ∀ x ∈ C, |r x| < κ → 0 < rate r x (Z x)) :
    ∃ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ x ∈ C, 0 < rate u x (Z x) ∨ |r x| ≤ δ → 0 < rate f x (Z x) := by
  have hκ : 0 < κ := hδ.1.trans hδ.2
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t + κ) / (2 * κ))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ' : ∀ t, deriv χ t = deriv Real.smoothTransition ((t + κ) / (2 * κ)) * (1 / (2 * κ)) :=
    fun t => (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      _).hasDerivAt.comp t
      (((hasDerivAt_id' t).add_const κ).div_const (2 * κ))).deriv
  have hpos : ∀ t, |t| < κ → 0 < deriv χ t := fun t ht => by
    rw [hχ']
    refine mul_pos (deriv_smoothTransition_pos (div_pos ?_ (by linarith)) ?_) (by positivity)
    · linarith [(abs_lt.1 ht).1]
    · rw [div_lt_one (by linarith)]
      linarith [(abs_lt.1 ht).2]
  have hzero : ∀ t, κ ≤ |t| → deriv χ t = 0 := fun t ht => by
    rw [hχ', deriv_smoothTransition_eq_zero, zero_mul]
    rcases le_abs.1 ht with h | h
    · exact .inr ((one_le_div (by linarith)).2 (by linarith))
    · exact .inl (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
    fun hf x => (hf x).mdifferentiableAt (by simp)
  have hcZ : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → Continuous fun x => rate f x (Z x) :=
    fun hf => (contMDiff_differential_apply hf (contMDiff_field hΦ)).continuous
  have hp : Continuous fun x => deriv χ (r x) * rate r x (Z x) :=
    ((hχ.continuous_deriv (by simp)).comp hr.continuous).mul (hcZ hr)
  have hC' : IsCompact (C ∩ {x | |r x| ≤ δ}) :=
    hC.inter_right (isClosed_le hr.continuous.abs continuous_const)
  have hp0 : ∀ x ∈ C ∩ {x | |r x| ≤ δ}, 0 < deriv χ (r x) * rate r x (Z x) := fun x hx =>
    have h := lt_of_le_of_lt hx.2 hδ.2
    mul_pos (hpos _ h) (hrC x hx.1 h)
  obtain ⟨K, hK⟩ := hC'.exists_bound_of_continuousOn
    (((hcZ hu).continuousOn).div hp.continuousOn fun x hx => (hp0 x hx).ne')
  have hK0 : 0 ≤ max K 0 + 1 := by positivity
  refine ⟨fun x => (max K 0 + 1) * χ (r x) + u x,
    (contMDiff_const.mul (hχ.contMDiff.comp hr)).add hu, fun x hx h => ?_⟩
  have hrate : rate (fun x => (max K 0 + 1) * χ (r x) + u x) x (Z x) =
      (max K 0 + 1) * (deriv χ (r x) * rate r x (Z x)) + rate u x (Z x) := by
    have h1 := ((hχ.differentiable (by simp) (r x)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp x
      (hd hr x).hasMFDerivAt).const_smul (max K 0 + 1)
    exact (DFunLike.congr_fun (h1.add (hd hu x).hasMFDerivAt).mfderiv (Z x)).trans
      (congrArg (fun t : ℝ => (max K 0 + 1) * t + rate u x (Z x)) (mul_comm _ _))
  rw [hrate]
  by_cases hx' : |r x| ≤ δ
  · have h1 := hp0 x ⟨hx, hx'⟩
    have h2 : -K ≤ rate u x (Z x) / (deriv χ (r x) * rate r x (Z x)) :=
      (abs_le.1 (hK x ⟨hx, hx'⟩)).1
    rw [le_div_iff₀ h1] at h2
    nlinarith [le_max_left K 0, mul_le_mul_of_nonneg_right (le_max_left K 0) h1.le]
  · refine add_pos_of_nonneg_of_pos (mul_nonneg hK0 ?_) (h.resolve_right hx')
    rcases lt_or_ge |r x| κ with h1 | h1
    · exact (mul_pos (hpos _ h1) (hrC x hx h1)).le
    · rw [hzero _ h1, zero_mul]

/-- **The passage between the two pictures of a cut.**  Let a flow keep the edge of a narrow cut and
cross the sutures there, as in `exists_cutFlow`.  If it enters the part `R₊` of the rounded cut and
that of the cut with corners, and the complements of the parts `R₋`, then it passes from each of
these complements to each part `R₊` in bounded time. -/
theorem exists_passage [T2Space N] {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) (hΦ : IsFlowOf Φ Z)
    {κ y δ a ε : ℝ} (hδ : δ ∈ Ioo 0 κ) (ha : 0 < a) (hay : 4 * a ≤ y) (hε : 0 < ε)
    (hεa : 4 * ε < a * κ ^ 2) (hinv : ∀ t x, P.cutHeight φ ε (Φ t x) = P.cutHeight φ ε x)
    (H : ∀ x, P.cutHeight φ ε x = 0 →
      (y ≤ P.height x → |(φ x).im| < κ ∧ 0 < (φ x).re ∧
        ((φ x).im < 0 → 0 < P.cutSign φ x) ∧ (0 < (φ x).im → P.cutSign φ x < 0)) ∧
      (|(φ x).im| < κ → 0 < (φ x).re → P.height x ≤ y → 0 < rate (fun z => (φ z).im) x (Z x)) ∧
      (κ ≤ |(φ x).im| ∨ (φ x).re ≤ 0 → κ ^ 2 ≤ Piece.cutGauge φ x ∧ P.height x < y ∧
        (δ ≤ P.sign x → 0 < P.cutSign φ x) ∧ (P.sign x ≤ -δ → P.cutSign φ x < 0)) ∧
      (|P.sign x| < κ → P.height x ≤ y → 0 < rate P.sign x (Z x)))
    {s : N → ℝ} (hs : Continuous s)
    (hsσ : ∀ x, P.cutHeight φ ε x = 0 →
      (0 < s x ↔ 0 < P.cutSign φ x) ∧ (s x = 0 ↔ P.cutSign φ x = 0)) :
    ∃ δ₀ > 0, ∀ δ' ∈ Ioo 0 δ₀, ∀ A U B V : Fin 2 → Set {x // P.cutHeight φ ε x = 0},
      (∀ i, IsEntered (edgeFlow hΦ hinv) (A i) (U i)) →
      (∀ i, IsEntered (edgeFlow hΦ hinv) (B i) (V i)) → U 0 = Subtype.val ⁻¹' {x | δ' < s x} →
      U 1 = Subtype.val ⁻¹' upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) a ε δ →
      B 0 = Subtype.val ⁻¹' {x | -δ' ≤ s x} →
      B 1 = Subtype.val ⁻¹' (upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) a ε δ)ᶜ →
      ∃ T, ∀ i j, ∀ x ∈ B i, edgeFlow hΦ hinv T x ∈ A j := by
  have hg := Piece.contMDiff_cutGauge hφ.contMDiff
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hgh := fun x => pos_of_cutHeight_eq_zero (P := P) (φ := φ) (x := x) hε
  have hE := isCompact_cutEdge (P := P) hφ.contMDiff.continuous hε
  -- near the sutures of the rounded cut the edge is low
  obtain ⟨δ₀, hδ₀, hlow⟩ := FarFloer.FibredDetection.exists_pos_subset
    (V := {x | P.height x < y ∧ (|(φ x).im| < κ ∧ 0 < (φ x).re ∨ |P.sign x| < δ)})
    ((isOpen_lt P.continuous_height continuous_const).inter
      (((isOpen_lt hu.continuous.abs continuous_const).inter (isOpen_lt continuous_const hre)).union
        (isOpen_lt P.contMDiff_sign.continuous.abs continuous_const))) hE hs.abs fun x hx hx0 => by
      have h0 := (hsσ x hx).2.1 (abs_nonpos_iff.1 hx0)
      obtain ⟨h1, -, h3, -⟩ := H x hx
      obtain ⟨h4, h5⟩ := cutGauge_eq hφ (hgh x hx).2.2.le
      refine ⟨not_le.1 fun h => ?_, or_iff_not_imp_left.2 fun h => ?_⟩
      · obtain ⟨-, h6, h7, h8⟩ := h1 h
        rcases lt_trichotomy (φ x).im 0 with h9 | h9 | h9
        · exact (h7 h9).ne' h0
        · rw [h9] at h5
          nlinarith [(hgh x hx).2.1]
        · exact (h8 h9).ne h0
      · obtain ⟨-, -, h6, h7⟩ := h3 (by
          by_contra! h'
          exact h h')
        exact abs_lt.2 ⟨not_le.1 fun h => (h7 h).ne h0, not_le.1 fun h => (h6 h).ne' h0⟩
  obtain ⟨f, hf, hfr⟩ := exists_risingSum P.contMDiff_sign hu hΦ hδ
    (hE.inter_right (isClosed_le P.continuous_height continuous_const))
    fun x hx h => (H x hx.1).2.2.2 h hx.2
  refine ⟨δ₀, hδ₀, fun δ' hδ' A U B V hA hB hU0 hU1 hB0 hB1 => ?_⟩
  have : CompactSpace {x // P.cutHeight φ ε x = 0} := isCompact_iff_compactSpace.1 hE
  refine exists_passageTime hA hB fun i x hx => ?_
  -- between the two pictures the function rises
  set S : Set {x // P.cutHeight φ ε x = 0} := (⋃ i, B i) ∩ (⋂ j, U j)ᶜ
  have hS : IsClosed S := (isClosed_iUnion_of_finite fun i => (hB i).isClosed).inter
    (isOpen_iInter_of_finite fun j => (hA j).isOpen).isClosed_compl
  have hrise : ∀ z ∈ Subtype.val '' S, 0 < rate f z (Z z) := by
    rintro _ ⟨⟨z, hz⟩, ⟨hzB, hzU⟩, rfl⟩
    obtain ⟨h1, h2, h3, -⟩ := H z hz
    suffices h : P.height z ≤ y ∧ (|(φ z).im| < κ ∧ 0 < (φ z).re ∨ |P.sign z| ≤ δ) from
      hfr z ⟨hz, h.1⟩ (h.2.imp_left fun h' => h2 h'.1 h'.2 h.1)
    have hm : -δ' ≤ s z ∨ z ∉ upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) a ε δ := by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hzB
      fin_cases k
      exacts [.inl (hB0.subset hk), .inr (hB1.subset hk)]
    have hp : s z ≤ δ' ∨ z ∉ upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) a ε δ := by
      by_contra! h
      exact hzU (mem_iInter.2 fun j => by
        fin_cases j
        exacts [hU0.superset h.1, hU1.superset h.2])
    obtain ⟨e1, e2, e3⟩ := hgh z hz
    obtain ⟨e4, e5⟩ := cutGauge_eq hφ e3.le
    obtain ⟨s1, s2⟩ := hsσ z hz
    by_cases hs0 : |s z| ≤ δ'
    · exact (hlow z hz (hs0.trans hδ'.2.le)).imp le_of_lt fun h => h.imp_right le_of_lt
    by_cases hzp : z ∈ upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) a ε δ
    · have h4 : P.cutSign φ z < 0 := lt_of_le_of_ne
        (not_lt.1 fun h => hs0 (abs_le.2 ⟨by linarith [s1.2 h, hδ'.1], hp.resolve_right (· hzp)⟩))
        fun h => hs0 (by rw [s2.2 h, abs_zero]; exact hδ'.1.le)
      obtain ⟨h5, h6⟩ := low_of_pos (u := -(φ z).im) (s := -P.sign z) (c := (φ z).re) (κ := κ)
        (δ := δ) e2 e3 e1 ha hay hεa (fun h h' => by
          have := (h1 h).2.2.1 (neg_pos.1 h')
          rw [Piece.cutSign] at this
          linarith) (fun h => by
          rw [abs_neg] at h
          refine ⟨(h3 h).1, fun h' => ?_⟩
          have := (h3 h).2.2.1 (neg_le_neg_iff.1 h')
          rw [Piece.cutSign] at this
          linarith) hδ.1 (by
          rw [Piece.cutSign] at h4
          linarith) (hzp.imp
            (fun h => ⟨neg_lt_neg h.1, fun h' => h.2 ⟨neg_neg_iff_pos.1 h'.1, h'.2⟩⟩)
            fun h => ⟨neg_pos.2 h.1, h.2.1⟩)
      rw [abs_neg] at h6
      exact ⟨h5, .inl h6⟩
    by_cases hzm : z ∈ upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) a ε δ
    · have h4 : 0 < P.cutSign φ z := s1.1 (hδ'.1.trans (not_le.1 fun h =>
        hs0 (abs_le.2 ⟨hm.resolve_right (· hzm), h⟩)))
      obtain ⟨h5, h6⟩ := low_of_pos (u := (φ z).im) (s := P.sign z) (c := (φ z).re) (κ := κ)
        (δ := δ) e2 e3 e1 ha hay hεa (fun h => (h1 h).2.2.2) (fun h => ⟨(h3 h).1, (h3 h).2.2.2⟩)
        hδ.1 h4 (hzm.imp (fun h => ⟨lt_neg.1 h.1, fun h' => h.2 ⟨neg_pos.2 h'.1, h'.2⟩⟩)
          fun h => ⟨neg_neg_iff_pos.1 h.1, h.2.1⟩)
      exact ⟨h5, .inl h6⟩
    exact low_of_notMem e4 e5 e2 e3 e1 ha hay hεa (fun h => (h3 h).1) hzp hzm
  obtain ⟨⟨t, ht, htS⟩, -⟩ := HandleCalculus.exists_notMem_of_rate_pos (contMDiff_field hΦ) hΦ
    (hS.isCompact.image continuous_subtype_val) isOpen_univ (subset_univ _)
    (hf.of_le (by simp)).contMDiffOn hrise x
  have hB' : edgeFlow hΦ hinv t x ∈ B i := by
    rcases ht.eq_or_lt with rfl | h
    · rwa [Flow.map_zero_apply]
    · exact (hB i).subset ((hB i).flow_mem x hx t h)
  by_contra hn
  exact htS ⟨edgeFlow hΦ hinv t x, ⟨mem_iUnion.2 ⟨i, hB'⟩, fun h => hn ⟨t, mem_iInter.1 h⟩⟩, rfl⟩

end Links5.SuturedCut

end
