/-
The sutures of a rounded cut and those of the cut with corners.
-/
import Canon.Lemmas.Links5.Proofs.SuturedCut.Entering
import Canon.Lemmas.Links5.Proofs.SuturedCut.Passage

/-!
# The sutures of a cut

On the edge of the rounded cut both the sutures of the cut and those of the picture with corners are
crossed by one flow.  So an isotopy of the edge carries one onto the other.

## Main results

* `Links5.SuturedCut.exists_patternIsotopy`
-/

open scoped Manifold ContDiff Topology
open Set Function Canon Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {Φ : ℝ → N → N} {Z : N → EuclideanSpace ℝ (Fin 3)}

/-- A function with positive rate rises along the flow on the edge. -/
theorem isRising_edgeFlow (hΦ : IsFlowOf Φ Z) {h f : N → ℝ} (hh : ∀ t x, h (Φ t x) = h x)
    {x : {x // h x = 0}} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hpos : 0 < rate f x (Z x)) :
    IsRising (edgeFlow hΦ hh) (fun y => f y) x := by
  have h0 := hΦ.map_zero (x : N)
  have h1 := HandleCalculus.eventually_lt_of_rate_pos hΦ (x := (x : N)) (T := 0) (f := f)
    (by rwa [h0]) (by rwa [h0])
  rwa [h0] at h1

/-- **The sutures of the rounded cut** are moved to those of the cut with corners by an isotopy of
the edge.  The suture function of the cut may be any other one with the same signs. -/
theorem exists_patternIsotopy [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}
    (hφ : P.IsSheet φ) : ∃ κ > 0, ∀ δ ∈ Ioo 0 κ, ∀ a ∈ Ioo 0 κ,
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ s : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s →
      (∀ x, P.cutHeight φ ε x = 0 →
        (0 < s x ↔ 0 < P.cutSign φ x) ∧ (s x = 0 ↔ P.cutSign φ x = 0)) →
      (∀ x, P.cutHeight φ ε x = 0 → s x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ ε y, s y)) x)) →
      ∃ δ₀ > 0, ∀ δ' ∈ Ioo 0 δ₀,
        ∃ G : unitInterval → {x // P.cutHeight φ ε x = 0} → {x // P.cutHeight φ ε x = 0},
          Continuous (fun p : unitInterval × {x // P.cutHeight φ ε x = 0} => G p.1 p.2) ∧
          (∀ r, Bijective (G r)) ∧ (∀ x, G 0 x = x) ∧
          ∀ x, ((G 1 x : N) ∈ upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) a ε δ ↔
              δ' < s x) ∧
            ((G 1 x : N) ∈ upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) a ε δ ↔
              s x < -δ') := by
  obtain ⟨κ, hκ, y, hy, Φ, Z, hΦ, hinv, H⟩ := exists_cutFlow hφ
  refine ⟨min κ (y / 4), lt_min hκ.1 (by positivity), fun δ hδ a ha => ?_⟩
  obtain ⟨hδ, hδκ⟩ := hδ
  obtain ⟨ha, haκ⟩ := ha
  rw [lt_min_iff] at hδκ haκ
  obtain ⟨ε₁, hε₁, H⟩ := H δ hδ
  refine ⟨min ε₁ (a * κ ^ 2 / 4), lt_min hε₁ (by have := hκ.1; positivity),
    fun ε hε s hs hss htr => ?_⟩
  obtain ⟨hε, hεlt⟩ := hε
  rw [lt_min_iff] at hεlt
  replace H := H ε ⟨hε, hεlt.1⟩
  have hεa : 4 * ε < a * κ ^ 2 := by linarith [hεlt.2]
  obtain ⟨δ₁, hδ₁, hpass⟩ := exists_passage hφ hΦ ⟨hδ, hδκ.1⟩ ha (by linarith [haκ.2]) hε hεa
    (hinv ε) (fun x hx => ⟨(H x hx).1, (H x hx).2.1, (H x hx).2.2.1, (H x hx).2.2.2.1⟩)
    hs.continuous hss
  have hσ := Piece.contMDiff_cutSign (P := P) hφ.contMDiff
  have hg := Piece.contMDiff_cutGauge hφ.contMDiff
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutHeight φ ε) :=
    (hg.mul P.isCompactSide.contMDiff).sub contMDiff_const
  -- the suture function rises near its zeros
  obtain ⟨δ₂, hδ₂, hrise⟩ := FarFloer.FibredDetection.exists_pos_subset
    (V := {x | 0 < rate s x (Z x)}) (isOpen_lt continuous_const
      (contMDiff_differential_apply hs (contMDiff_field hΦ)).continuous)
    (isCompact_cutEdge hφ.contMDiff.continuous hε) hs.continuous.abs fun x hx hx0 => by
      rw [abs_nonpos_iff] at hx0
      refine rate_pos_of_sign_iff hh hs hσ hss hx hx0 (htr x hx hx0) ?_
        ((H x hx).2.2.2.2 ((hss x hx).2.1 hx0))
      have h0 := hΦ.map_zero x
      have h1 := HandleCalculus.hasDerivAt_comp_flow hΦ x 0
        (hh.mdifferentiable (by simp) (Φ 0 x))
      simp only [hinv, h0] at h1
      exact h1.unique (hasDerivAt_const _ _)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ' hδ' => ?_⟩
  obtain ⟨hδ'0, hδ'lt⟩ := hδ'
  rw [lt_min_iff] at hδ'lt
  set E := {x // P.cutHeight φ ε x = 0}
  set F : Flow ℝ E := edgeFlow hΦ (hinv ε)
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
    fun hf x => hf.mdifferentiable (by simp) x
  have hc : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → Continuous fun x : E => f x :=
    fun hf => hf.continuous.comp continuous_subtype_val
  -- the sutures of the rounded cut
  have hlevel : ∀ c, |c| = δ' → IsEntered F {x | c ≤ s x} {x | c < s x} := fun c h =>
    isEntered_level (hc hs) fun x hx => isRising_edgeFlow hΦ (hinv ε) (hd hs x)
      (hrise x x.2 (by rw [hx, h]; exact hδ'lt.2.le))
  -- the sutures of the cut with corners
  have hlow : ∀ x : E, ε ≤ 4 * a * Piece.cutGauge φ x → P.height x ≤ y := fun x h => by
    obtain ⟨h1, h2, -⟩ := pos_of_cutHeight_eq_zero hε x.2
    have h3 : Piece.cutGauge φ x * P.height x ≤ Piece.cutGauge φ x * (4 * a) := by linarith
    linarith [le_of_mul_le_mul_left h3 h2]
  have hκa : a * κ ^ 2 < a := mul_lt_of_lt_one_right ha (pow_lt_one₀ hκ.1.le hκ.2 two_ne_zero)
  have h0 : ∀ x : E, (φ x).im = 0 → 4 * ε < a * Piece.cutGauge φ x := fun x hx => by
    obtain ⟨-, h2, h3⟩ := pos_of_cutHeight_eq_zero hε x.2
    obtain ⟨h4, h5⟩ := cutGauge_eq hφ h3.le
    rw [hx, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h5
    rcases h5 with h5 | h5
    · rw [h4, h5] at h2
      norm_num at h2
    · rw [h4, h5]
      linarith
  have hsr : ∀ x : E, ε ≤ 4 * a * Piece.cutGauge φ x → |P.sign x| = δ →
      IsRising F (fun x => P.sign x) x := fun x h h' =>
    isRising_edgeFlow hΦ (hinv ε) (hd P.contMDiff_sign x)
      ((H x x.2).2.2.2.1 (h'.trans_lt hδκ.1) (hlow x h))
  have hur : ∀ x : E, ε ≤ 4 * a * Piece.cutGauge φ x → a * Piece.cutGauge φ x ≤ 4 * ε →
      ((φ x).im < 0 → IsRising F (fun y => -(a * Piece.cutGauge φ y)) x) ∧
        (0 < (φ x).im → IsRising F (fun y => a * Piece.cutGauge φ y) x) := fun x h h' => by
    have h1 : ¬ (κ ≤ |(φ x).im| ∨ (φ x).re ≤ 0) := fun h1 => by
      nlinarith [mul_le_mul_of_nonneg_left ((H x x.2).2.2.1 h1).1 ha.le]
    rw [not_or, not_le, not_le] at h1
    have h2 := (H x x.2).2.1 h1.1 h1.2 (hlow x h)
    have h3 := re_mul_rate_cutGauge hφ (pos_of_cutHeight_eq_zero hε x.2).2.2 (Z x)
    have h4 : ∀ c : ℝ, 0 < c * rate (Piece.cutGauge φ) x (Z x) →
        IsRising F (fun y => c * Piece.cutGauge φ y) x := fun c h4 =>
      isRising_edgeFlow hΦ (hinv ε) (f := fun y => c * Piece.cutGauge φ y)
        (hd (contMDiff_const.mul hg) x) (h4.trans_eq (rate_const_mul c (hd hg x) _).symm)
    refine ⟨fun h5 => ?_, fun h5 => h4 a (mul_pos ha ?_)⟩
    · simp only [← neg_mul]
      refine h4 _ (mul_pos_of_neg_of_neg (neg_lt_zero.2 ha) ?_)
      nlinarith
    · nlinarith
  have hplus : IsEntered F (closedUpper (fun x => P.sign x) (fun x => (φ x).im)
      (fun x => Piece.cutGauge φ x) a ε δ) (upper (fun x => P.sign x) (fun x => (φ x).im)
      (fun x => Piece.cutGauge φ x) a ε δ) :=
    isEntered_upper (hc P.contMDiff_sign) (hc hu) (hc hg) hε hδ h0 hsr hur
  have hminus : IsEntered F.reverse (closedUpper (fun x => -P.sign x) (fun x => -(φ x).im)
      (fun x => Piece.cutGauge φ x) a ε δ) (upper (fun x => -P.sign x) (fun x => -(φ x).im)
      (fun x => Piece.cutGauge φ x) a ε δ) :=
    isEntered_upper (hc P.contMDiff_sign).neg (hc hu).neg (hc hg) hε hδ
      (fun x hx => h0 x (neg_eq_zero.1 hx))
      (fun x h h' => (hsr x h (by rwa [abs_neg] at h')).reverse) fun x h h' =>
        ⟨fun h1 => ((hur x h h').2 (neg_lt_zero.1 h1)).reverse, fun h1 => by
          simpa only [neg_neg] using ((hur x h h').1 (neg_pos.1 h1)).reverse⟩
  -- the isotopy
  let A : Fin 2 → Set E := ![{x | δ' ≤ s x}, closedUpper (fun x => P.sign x) (fun x => (φ x).im)
    (fun x => Piece.cutGauge φ x) a ε δ]
  let U : Fin 2 → Set E := ![{x | δ' < s x}, upper (fun x => P.sign x) (fun x => (φ x).im)
    (fun x => Piece.cutGauge φ x) a ε δ]
  let B : Fin 2 → Set E := ![{x | -δ' ≤ s x}, (upper (fun x => -P.sign x) (fun x => -(φ x).im)
    (fun x => Piece.cutGauge φ x) a ε δ)ᶜ]
  let V : Fin 2 → Set E := ![{x | -δ' < s x}, (closedUpper (fun x => -P.sign x)
    (fun x => -(φ x).im) (fun x => Piece.cutGauge φ x) a ε δ)ᶜ]
  have hA : ∀ i, IsEntered F (A i) (U i) :=
    Fin.forall_fin_two.2 ⟨hlevel δ' (abs_of_pos hδ'0), hplus⟩
  have hB : ∀ i, IsEntered F (B i) (V i) :=
    Fin.forall_fin_two.2 ⟨hlevel (-δ') (by rw [abs_neg, abs_of_pos hδ'0]), hminus.compl⟩
  have hAV : ∀ i, A i ⊆ V i := Fin.forall_fin_two.2 ⟨fun x (hx : δ' ≤ s x) =>
    show -δ' < s x by linarith, (closedUpper_disjoint hε hδ h0).subset_compl_right⟩
  obtain ⟨T, hT⟩ := hpass δ' ⟨hδ'0, hδ'lt.1⟩ A U B V hA hB rfl rfl rfl rfl
  obtain ⟨G, hGc, hGb, hG0, hG⟩ := exists_matching F hA hB hAV hT
  refine ⟨G, hGc, hGb, hG0, fun x => ⟨(hG x).2.1, not_iff_not.1 ?_⟩⟩
  rw [not_lt]
  exact (hG x).2.2.1

end Links5.SuturedCut

end
