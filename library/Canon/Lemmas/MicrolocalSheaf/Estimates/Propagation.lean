/-
Propagation along a line on which the system has no conormal direction.
-/
import Canon.Lemmas.MicrolocalSheaf.Estimates.ConvexDeformation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Propagation

If a system on `E × ℝ` is non-characteristic at every covector over `O × J` that is nonzero on the
line, its classes near a point `(x₀, t₀)` extend uniquely to products of a neighbourhood of `x₀`
with the whole interval `J`. For a complex of sheaves this says that it is constant along `J`.

## Main results

* `TopCat.CohomologicalSystem.propagation_injective`,
  `TopCat.CohomologicalSystem.propagation_surjective`.
-/

universe w u

open TopologicalSpace Set Function Filter Topology Microlocal.Estimates

noncomputable section

namespace TopCat.CohomologicalSystem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : CohomologicalSystem.{w} (E × ℝ)} {N : ℕ∞} {O : Opens E} {J : Opens ℝ}

/-- The product of an open set of `E` with an open set of the line. -/
def box (V : Opens E) (J : Opens ℝ) : Opens (E × ℝ) :=
  ⟨(V : Set E) ×ˢ (J : Set ℝ), V.isOpen.prod J.isOpen⟩

/-- An open set containing a product of `V'` with `J` to which restriction from a product of a
smaller interval inside a given neighbourhood of `(x₀, t₀)` is bijective. -/
theorem exists_resBijective_tube (hB : B.IsDeformationInvariant) (hBc : B.IsContinuous)
    (hN : 1 ≤ N) (hJc : (J : Set ℝ).OrdConnected)
    (hnc : B.IsNonCharacteristic N {p | p.1.1 ∈ O ∧ p.1.2 ∈ J ∧ p.2 (0, 1) ≠ 0})
    {x₀ : E} {t₀ : ℝ} (hx : x₀ ∈ O) (ht : t₀ ∈ J) {W : Opens (E × ℝ)} (hW : (x₀, t₀) ∈ W)
    {V : Opens E} (hV : x₀ ∈ V) :
    ∃ (V' : Opens E) (L : Opens ℝ) (D D₀ : Opens (E × ℝ)) (h : D₀ ≤ D),
      x₀ ∈ V' ∧ V' ≤ V ∧ t₀ ∈ L ∧ L ≤ J ∧ B.ResBijective h ∧ box V' J ≤ D ∧ D ≤ box V J ∧
        box V' L ≤ D₀ ∧ D₀ ≤ W := by
  have hN' : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hN).ne'
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (W.isOpen.mem_nhds hW)
    (prod_mem_nhds ((V.isOpen.inter O.isOpen).mem_nhds ⟨hV, hx⟩) (J.isOpen.mem_nhds ht)))
  set ε := r / 2 with hε
  have hεr : ∀ {x t}, x ∈ Metric.ball x₀ r → |t - t₀| ≤ ε →
      (x, t) ∈ W ∧ (x ∈ V ∧ x ∈ O) ∧ t ∈ J := fun {x t} hx ht => by
    obtain ⟨h₁, h₂, h₃⟩ := hrsub (show ((x, t) : E × ℝ) ∈ Metric.ball (x₀, t₀) r by
      rw [← ball_prod_same]
      exact ⟨hx, by
        rw [Metric.mem_ball, Real.dist_eq]
        linarith⟩)
    exact ⟨h₁, h₂, h₃⟩
  -- an exhaustion of `J` by intervals
  have : LocallyCompactSpace (J : Set ℝ) := J.isOpen.locallyCompactSpace
  let e := CompactExhaustion.choice (J : Set ℝ)
  let Q : ℕ → Set ℝ := fun n => Subtype.val '' e n ∪ Icc (t₀ - ε) (t₀ + ε)
  have hQc : ∀ n, IsCompact (Q n) := fun n =>
    ((e.isCompact n).image continuous_subtype_val).union isCompact_Icc
  have hQJ : ∀ n, Q n ⊆ J := fun n => union_subset (fun _ ⟨t, _, h⟩ => h ▸ t.2) fun t h =>
    (hεr (Metric.mem_ball_self hr) (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)).2.2
  have hQm : ∀ n, t₀ - ε ∈ Q n ∧ t₀ + ε ∈ Q n := fun n =>
    ⟨Or.inr ⟨le_rfl, by linarith⟩, Or.inr ⟨by linarith, le_rfl⟩⟩
  let α : ℕ → ℝ := fun n => sInf (Q n)
  let β : ℕ → ℝ := fun n => sSup (Q n)
  have hα : ∀ n, α n ≤ t₀ - ε ∧ α n ∈ (J : Set ℝ) := fun n =>
    ⟨csInf_le (hQc n).bddBelow (hQm n).1, hQJ n ((hQc n).sInf_mem ⟨_, (hQm n).1⟩)⟩
  have hβ : ∀ n, t₀ + ε ≤ β n ∧ β n ∈ (J : Set ℝ) := fun n =>
    ⟨le_csSup (hQc n).bddAbove (hQm n).2, hQJ n ((hQc n).sSup_mem ⟨_, (hQm n).1⟩)⟩
  have hcover : ∀ t ∈ J, ∃ n, α n < t ∧ t < β n := by
    intro t ht
    obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 J.isOpen t ht
    have h₁ : t - δ / 2 ∈ J := hδJ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h₂ : t + δ / 2 ∈ J := hδJ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    obtain ⟨m, hm⟩ := e.exists_mem ⟨_, h₁⟩
    obtain ⟨k, hk⟩ := e.exists_mem ⟨_, h₂⟩
    exact ⟨max m k,
      (csInf_le (hQc _).bddBelow (Or.inl ⟨_, e.subset (le_max_left m k) hm, rfl⟩)).trans_lt
        (show t - δ / 2 < t by linarith),
      (show t < t + δ / 2 by linarith).trans_le
        (le_csSup (hQc _).bddAbove (Or.inl ⟨_, e.subset (le_max_right m k) hk, rfl⟩))⟩
  have hQmono : ∀ {m n}, m ≤ n → α n ≤ α m ∧ β m ≤ β n := fun {m n} h => by
    have hsub : Q m ⊆ Q n := union_subset_union_left _ (image_mono (e.subset h))
    exact ⟨csInf_le_csInf (hQc n).bddBelow ⟨_, (hQm m).1⟩ hsub,
      csSup_le_csSup (hQc n).bddAbove ⟨_, (hQm m).1⟩ hsub⟩
  -- the family
  let b : ContDiffBump x₀ := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let lo : ℕ → E → ℝ := fun n x => (1 - b x) * (t₀ - ε) + b x * α n
  let hi : ℕ → E → ℝ := fun n x => (1 - b x) * (t₀ + ε) + b x * β n
  have hlo : ∀ n x, α n ≤ lo n x ∧ lo n x ≤ t₀ - ε := fun n x => by
    have := (hα n).1
    have h₀ : (0 : ℝ) ≤ b x := b.nonneg
    have h₁ : (b x : ℝ) ≤ 1 := b.le_one
    constructor <;> simp only [lo] <;> nlinarith
  have hhi : ∀ n x, t₀ + ε ≤ hi n x ∧ hi n x ≤ β n := fun n x => by
    have := (hβ n).1
    have h₀ : (0 : ℝ) ≤ b x := b.nonneg
    have h₁ : (b x : ℝ) ≤ 1 := b.le_one
    constructor <;> simp only [hi] <;> nlinarith
  let B₀ : Opens (E × ℝ) := box ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ J
  let φ₀ : E × ℝ → ℝ := fun p => (p.2 - t₀) ^ 2 - ε ^ 2
  let φ₁ : ℕ → E × ℝ → ℝ := fun n p => (p.2 - lo n p.1) * (p.2 - hi n p.1)
  have hφ₀ : ContDiff ℝ N φ₀ := by fun_prop
  have hbd : ContDiff ℝ N fun p : E × ℝ => b p.1 :=
    ((b.contDiff (n := (⊤ : ℕ∞))).of_le (by exact_mod_cast le_top)).comp contDiff_fst
  have hφ₁ : ∀ n, ContDiff ℝ N (φ₁ n) := fun n =>
    ((contDiff_snd.sub (((contDiff_const.sub hbd).mul contDiff_const).add
      (hbd.mul contDiff_const))).mul
    (contDiff_snd.sub (((contDiff_const.sub hbd).mul contDiff_const).add
      (hbd.mul contDiff_const))))
  have hin : ∀ n p, φ₁ n p < 0 ↔ lo n p.1 < p.2 ∧ p.2 < hi n p.1 := by
    intro n p
    have := (hlo n p.1).2
    have := (hhi n p.1).1
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => mul_neg_of_pos_of_neg (sub_pos.2 h.1) (sub_neg.2 h.2)⟩
    · by_contra hc
      exact absurd h (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (by linarith [not_lt.1 hc])
        (by linarith [not_lt.1 hc])))
    · by_contra hc
      exact absurd h (not_lt.2 (mul_nonneg (by linarith [not_lt.1 hc]) (by linarith [not_lt.1 hc])))
  have hin₀ : ∀ p, φ₀ p < 0 ↔ t₀ - ε < p.2 ∧ p.2 < t₀ + ε := by
    intro p
    simp only [φ₀, sub_neg, sq_lt_sq, abs_of_pos (show (0 : ℝ) < ε by linarith), abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hbij : ∀ n, ∃ h : below B₀ φ₀ ≤ below B₀ (φ₁ n), B.ResBijective h := fun n => by
    refine hnc.resBijective_of_segment hB hN'
      (K := Metric.closedBall x₀ (3 * r / 4) ×ˢ Icc (α n) (β n))
      ((isCompact_closedBall _ _).prod isCompact_Icc) ?_ hφ₀.contDiffOn (hφ₁ n).contDiffOn ?_ ?_ ?_
    · exact prod_mono (Metric.closedBall_subset_ball (by linarith))
        fun t ht => hJc.out (hα n).2 (hβ n).2 ht
    · intro p _ hp
      obtain ⟨h₁, h₂⟩ := (hin₀ p).1 hp
      exact (hin n p).2 ⟨(hlo n p.1).2.trans_lt h₁, h₂.trans_le (hhi n p.1).1⟩
    · intro p _ h₀ h₁
      obtain ⟨h₂, h₃⟩ := (hin n p).1 h₁
      refine ⟨not_not.1 fun hc => h₀.not_gt ((hin₀ p).2 ?_),
        ((hlo n p.1).1.trans_lt h₂).le, h₃.le.trans (hhi n p.1).2⟩
      have hb0 : b p.1 = 0 := b.zero_of_le_dist (not_le.1 hc).le
      simp only [lo, hi, hb0] at h₂ h₃
      constructor <;> linarith
    · intro p hp c hc hzero
      obtain ⟨x, t⟩ := p
      have hxB : x ∈ Metric.ball x₀ r := Metric.closedBall_subset_ball (by linarith) hp.1
      refine ⟨(hεr (t := t₀) hxB (by rw [sub_self, abs_zero]; linarith)).2.1.2,
        hJc.out (hα n).2 (hβ n).2 hp.2, ?_⟩
      have hd₀ : fderiv ℝ φ₀ (x, t) (0, 1) = 2 * (t - t₀) := by
        have := ((hφ₀.differentiable hN') (x, t)).hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
        have h' : HasDerivAt (fun v => φ₀ (x, v)) (2 * (t - t₀)) t := by
          simpa [φ₀] using (((hasDerivAt_id t).sub_const t₀).pow 2).sub_const (ε ^ 2)
        exact this.unique h'
      have hd₁ : fderiv ℝ (φ₁ n) (x, t) (0, 1) = (t - hi n x) + (t - lo n x) := by
        have := (((hφ₁ n).differentiable hN') (x, t)).hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
        have h' : HasDerivAt (fun v => φ₁ n (x, v)) ((t - hi n x) + (t - lo n x)) t := by
          simpa [φ₁] using
            ((hasDerivAt_id t).sub_const (lo n x)).fun_mul ((hasDerivAt_id t).sub_const (hi n x))
        exact this.unique h'
      simp only [add_apply, smul_apply, hd₀, hd₁, smul_eq_mul]
      intro hd
      -- a monic quadratic that is negative at `t₀` has simple roots
      have hneg : (1 - c) * φ₀ (x, t₀) + c * φ₁ n (x, t₀) < 0 := by
        have h₁ : φ₁ n (x, t₀) < 0 := (hin n (x, t₀)).2
          ⟨(hlo n x).2.trans_lt (show t₀ - ε < t₀ by linarith),
            (show t₀ < t₀ + ε by linarith).trans_le (hhi n x).1⟩
        have h₀ : φ₀ (x, t₀) < 0 := (hin₀ (x, t₀)).2
          ⟨show t₀ - ε < t₀ by linarith, show t₀ < t₀ + ε by linarith⟩
        rcases eq_or_lt_of_le hc.1 with h | h
        · simpa [← h] using h₀
        · nlinarith [hc.2]
      have hexp : (1 - c) * φ₀ (x, t₀) + c * φ₁ n (x, t₀) =
          ((1 - c) * φ₀ (x, t) + c * φ₁ n (x, t)) +
            (t₀ - t) * ((1 - c) * (2 * (t - t₀)) + c * ((t - hi n x) + (t - lo n x))) +
            (t₀ - t) ^ 2 := by
        simp only [φ₀, φ₁]
        ring
      rw [hexp, hzero, hd] at hneg
      nlinarith [sq_nonneg (t₀ - t)]
  let D : ℕ → Opens (E × ℝ) := fun n => below B₀ (φ₁ n)
  have hmem : ∀ {n p}, p ∈ D n ↔ p ∈ B₀ ∧ φ₁ n p < 0 := fun {n p} =>
    mem_below (hφ₁ n).continuous.continuousOn
  have hDm : Monotone D := fun m n hmn p hp => by
    obtain ⟨hpB, hp⟩ := hmem.1 hp
    obtain ⟨h₁, h₂⟩ := (hin m p).1 hp
    have h₀ : (0 : ℝ) ≤ b p.1 := b.nonneg
    refine hmem.2 ⟨hpB, (hin n p).2 ⟨lt_of_le_of_lt ?_ h₁, h₂.trans_le ?_⟩⟩
    · simp only [lo]
      nlinarith [(hQmono hmn).1]
    · simp only [hi]
      nlinarith [(hQmono hmn).2]
  refine ⟨⟨Metric.ball x₀ (r / 2), Metric.isOpen_ball⟩, ⟨Ioo (t₀ - ε) (t₀ + ε), isOpen_Ioo⟩,
    ⨆ n, D n, below B₀ φ₀, (hbij 0).1.trans (le_iSup D 0), Metric.mem_ball_self (by linarith),
    fun x hxb => ?_, ⟨by linarith, by linarith⟩, fun t ht => ?_,
    hBc.resBijective_iSup hDm (fun n => (hbij n).1) fun n => (hbij n).2, ?_, ?_, ?_, ?_⟩
  · exact (hεr (t := t₀) (Metric.ball_subset_ball (by linarith) hxb)
      (by rw [sub_self, abs_zero]; linarith)).2.1.1
  · exact (hεr (Metric.mem_ball_self hr) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2
  · rintro ⟨x, t⟩ ⟨hxb, htJ⟩
    obtain ⟨n, h₁, h₂⟩ := hcover t htJ
    refine Opens.mem_iSup.2 ⟨n, hmem.2 ⟨⟨Metric.ball_subset_ball (by linarith) hxb, htJ⟩,
      (hin n _).2 ?_⟩⟩
    have hb1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)
    simp only [lo, hi, hb1]
    constructor <;> linarith
  · exact iSup_le fun n => (below_le _ _).trans fun p hp =>
      ⟨(hεr (t := t₀) hp.1 (by rw [sub_self, abs_zero]; linarith)).2.1.1, hp.2⟩
  · rintro ⟨x, t⟩ ⟨hxb, ht⟩
    exact (mem_below hφ₀.continuous.continuousOn).2 ⟨⟨Metric.ball_subset_ball (by linarith) hxb,
      (hεr (Metric.mem_ball_self hr) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2.2⟩,
      (hin₀ _).2 ht⟩
  · intro p hp
    obtain ⟨⟨hpb, -⟩, hp⟩ := (mem_below hφ₀.continuous.continuousOn).1 hp
    obtain ⟨h₁, h₂⟩ := (hin₀ p).1 hp
    exact (hεr hpb (abs_le.2 ⟨by linarith, by linarith⟩)).1

/-- A class on a product with `J` that vanishes near `(x₀, t₀)` vanishes on a smaller product with
`J`. -/
theorem propagation_injective (hB : B.IsDeformationInvariant) (hBc : B.IsContinuous) (hN : 1 ≤ N)
    (hJc : (J : Set ℝ).OrdConnected)
    (hnc : B.IsNonCharacteristic N {p | p.1.1 ∈ O ∧ p.1.2 ∈ J ∧ p.2 (0, 1) ≠ 0})
    {x₀ : E} {t₀ : ℝ} (hx : x₀ ∈ O) (ht : t₀ ∈ J) {i : ℤ} {V : Opens E} (hV : x₀ ∈ V)
    (a : B.H i (box V J)) {W : Opens (E × ℝ)} (hW : W ≤ box V J) (hxW : (x₀, t₀) ∈ W)
    (ha : B.res i hW a = 0) :
    ∃ (V' : Opens E) (h : box V' J ≤ box V J), x₀ ∈ V' ∧ B.res i h a = 0 := by
  obtain ⟨V', L, D, D₀, hle, hxV', -, -, -, hbij, hV'D, hDV, -, hD₀W⟩ :=
    exists_resBijective_tube hB hBc hN hJc hnc hx ht hxW hV
  refine ⟨V', hV'D.trans hDV, hxV', ?_⟩
  have h0 : B.res i hDV a = 0 := (hbij i).injective <| by
    rw [B.res_res, map_zero, ← B.res_res _ hD₀W hW, ha, map_zero]
  rw [← B.res_res _ hV'D hDV, h0, map_zero]

/-- A class near `(x₀, t₀)` extends, near that point, to a product with `J`. -/
theorem propagation_surjective (hB : B.IsDeformationInvariant) (hBc : B.IsContinuous) (hN : 1 ≤ N)
    (hJc : (J : Set ℝ).OrdConnected)
    (hnc : B.IsNonCharacteristic N {p | p.1.1 ∈ O ∧ p.1.2 ∈ J ∧ p.2 (0, 1) ≠ 0})
    {x₀ : E} {t₀ : ℝ} (hx : x₀ ∈ O) (ht : t₀ ∈ J) {i : ℤ} {W : Opens (E × ℝ)}
    (hxW : (x₀, t₀) ∈ W) (b : B.H i W) {V : Opens E} (hV : x₀ ∈ V) :
    ∃ (V' : Opens E) (a : B.H i (box V' J)) (W' : Opens (E × ℝ)) (h : W' ≤ W)
      (h' : W' ≤ box V' J), V' ≤ V ∧ (x₀, t₀) ∈ W' ∧ B.res i h' a = B.res i h b := by
  obtain ⟨V', L, D, D₀, hle, hxV', hV'V, htL, hLJ, hbij, hV'D, -, hLD₀, hD₀W⟩ :=
    exists_resBijective_tube hB hBc hN hJc hnc hx ht hxW hV
  obtain ⟨c, hc⟩ := (hbij i).surjective (B.res i hD₀W b)
  have hLJ' : box V' L ≤ box V' J := fun p hp => ⟨hp.1, hLJ hp.2⟩
  refine ⟨V', B.res i hV'D c, box V' L, hLD₀.trans hD₀W, hLJ', hV'V, ⟨hxV', htL⟩, ?_⟩
  rw [B.res_res, ← B.res_res _ hLD₀ hle, hc, B.res_res]

end TopCat.CohomologicalSystem
