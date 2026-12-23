/-
Straightening a germ of a band which leaves a vertical line of ℂ × ℝ.
-/
import Canon.Lemmas.Analysis.LogCutoff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Straightening a band at a vertical line

Let `(z, h)` be a band of `ℂ × ℝ` on the rectangle `[0, δ] × [-1, 1]` whose end `t = 0` is a
segment of the line over the origin, run through upwards, and whose velocity there has nearly
constant horizontal part `ζ`.  With a logarithmic cut-off `κ`, for which `t κ' t` is small, the
interpolation between `(z, h)` and the straight band `(t ζ, m + w s)` stays an embedded band that
leaves the line only at its end: the horizontal part of a chord is nearly `Δt ζ` up to `O(t Δs)`,
so `Δt = O(t |Δs|)` on a chord with equal horizontal parts, and the height then increases with
`Δs`.  No division by `t` is needed.

## Main definitions and results

* `Skein.RogerYang.Straighten.endRect δ`: the rectangle `[0, δ] × [-1, 1]`.
* `Skein.RogerYang.Straighten.blend κ f g`: the interpolation from `f` to `g` along `κ`.
* `Skein.RogerYang.Straighten.exists_cutoff_straighten`: the straightening.
-/

open scoped ContDiff Topology NNReal
open Set Filter

noncomputable section

namespace Skein.RogerYang.Straighten

/-- The rectangle `[0, δ] × [-1, 1]`, the part of a band next to its end `t = 0`. -/
def endRect (δ : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 δ ×ˢ Icc (-1) 1

theorem mk_mem_endRect {δ t s : ℝ} :
    ((t, s) : ℝ × ℝ) ∈ endRect δ ↔ t ∈ Icc (0 : ℝ) δ ∧ s ∈ Icc (-1 : ℝ) 1 :=
  Iff.rfl

theorem endRect_mono {δ δ' : ℝ} (h : δ ≤ δ') : endRect δ ⊆ endRect δ' :=
  prod_mono (Icc_subset_Icc_right h) le_rfl

theorem isCompact_endRect (δ : ℝ) : IsCompact (endRect δ) :=
  isCompact_Icc.prod isCompact_Icc

theorem convex_endRect (δ : ℝ) : Convex ℝ (endRect δ) :=
  (convex_Icc 0 δ).prod (convex_Icc (-1) 1)

theorem uniqueDiffOn_endRect {δ : ℝ} (hδ : 0 < δ) : UniqueDiffOn ℝ (endRect δ) :=
  (uniqueDiffOn_Icc hδ).prod (uniqueDiffOn_Icc (by norm_num))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interpolation from `f` to `g` with the weight `κ` of the first variable. -/
def blend (κ : ℝ → ℝ) (f g : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  f p + κ p.1 • (g p - f p)

theorem hasFDerivWithinAt_blend {κ : ℝ → ℝ} {κ' : ℝ} {f g : ℝ × ℝ → E} {f' g' : ℝ × ℝ →L[ℝ] E}
    {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hκ : HasDerivAt κ κ' p.1) (hf : HasFDerivWithinAt f f' S p)
    (hg : HasFDerivWithinAt g g' S p) :
    HasFDerivWithinAt (blend κ f g) (f' + (κ p.1 • (g' - f') +
      (κ' • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (g p - f p))) S p := by
  have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => κ q.1) (κ' • ContinuousLinearMap.fst ℝ ℝ ℝ) S p :=
    (hκ.comp_hasFDerivAt p hasFDerivAt_fst).hasFDerivWithinAt
  exact hf.add (h1.smul (hg.sub hf))

/-- The increment of a function of the rectangle along a segment of the first variable. -/
theorem norm_sub_sub_smul_le_fst {δ : ℝ} {f : ℝ × ℝ → E} {f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E}
    (hf : ∀ p ∈ endRect δ, HasFDerivWithinAt f (f' p) (endRect δ) p) {s t t' : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ δ) {v : E} {C : ℝ}
    (hb : ∀ τ ∈ Icc t t', ‖f' (τ, s) (1, 0) - v‖ ≤ C) :
    ‖f (t', s) - f (t, s) - (t' - t) • v‖ ≤ C * (t' - t) := by
  have hmem : ∀ τ ∈ Icc t t', ((τ, s) : ℝ × ℝ) ∈ endRect δ := fun τ hτ =>
    ⟨⟨ht.trans hτ.1, hτ.2.trans ht'⟩, hs⟩
  have hd : ∀ τ ∈ Icc t t', HasDerivWithinAt (fun τ => f (τ, s) - τ • v)
      (f' (τ, s) (1, 0) - v) (Icc t t') τ := fun τ hτ => by
    have h1 : HasDerivWithinAt (fun τ => f (τ, s)) (f' (τ, s) (1, 0)) (Icc t t') τ :=
      (hf (τ, s) (hmem τ hτ)).comp_hasDerivWithinAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s)).hasDerivWithinAt hmem
    simpa using h1.fun_sub ((hasDerivAt_id τ).smul_const v).hasDerivWithinAt
  have h := (convex_Icc t t').norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.2 htt') (right_mem_Icc.2 htt')
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htt')] at h
  refine le_of_eq_of_le (congrArg _ ?_) h
  rw [sub_smul]
  abel

/-- The increment of a function of the rectangle along a segment of the second variable. -/
theorem norm_sub_le_snd {δ : ℝ} {f : ℝ × ℝ → E} {f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E}
    (hf : ∀ p ∈ endRect δ, HasFDerivWithinAt f (f' p) (endRect δ) p) {t s s' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) δ) (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) {C : ℝ}
    (hb : ∀ σ ∈ Icc (-1 : ℝ) 1, ‖f' (t, σ) (0, 1)‖ ≤ C) :
    ‖f (t, s') - f (t, s)‖ ≤ C * |s' - s| := by
  have hd : ∀ σ ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun σ => f (t, σ)) (f' (t, σ) (0, 1)) (Icc (-1) 1) σ := fun σ hσ =>
    (hf (t, σ) ⟨ht, hσ⟩).comp_hasDerivWithinAt σ
      ((hasDerivAt_const σ t).prodMk (hasDerivAt_id σ)).hasDerivWithinAt fun τ hτ => ⟨ht, hτ⟩
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs hs'

/-- A height with positive derivative across the band grows at least linearly across it. -/
theorem mul_abs_sub_le_snd {δ : ℝ} {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ}
    (hf : ∀ p ∈ endRect δ, HasFDerivWithinAt f (f' p) (endRect δ) p) {t s s' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) δ) (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) {c : ℝ}
    (hb : ∀ σ ∈ Icc (-1 : ℝ) 1, c ≤ f' (t, σ) (0, 1)) :
    c * |s' - s| ≤ |f (t, s') - f (t, s)| := by
  wlog hss : s ≤ s' generalizing s s' with H
  · rw [abs_sub_comm, abs_sub_comm (f (t, s'))]
    exact H hs' hs (le_of_not_ge hss)
  have hd : ∀ σ ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun σ => f (t, σ)) (f' (t, σ) (0, 1)) (Icc (-1) 1) σ := fun σ hσ =>
    (hf (t, σ) ⟨ht, hσ⟩).comp_hasDerivWithinAt σ
      ((hasDerivAt_const σ t).prodMk (hasDerivAt_id σ)).hasDerivWithinAt fun τ hτ => ⟨ht, hτ⟩
  have hm : MonotoneOn (fun σ => f (t, σ) - c * σ) (Icc (-1 : ℝ) 1) := by
    have hd' : ∀ σ ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun σ => f (t, σ) - c * σ)
        (f' (t, σ) (0, 1) - c * 1) (Icc (-1) 1) σ := fun σ hσ =>
      (hd σ hσ).sub ((hasDerivAt_id σ).const_mul c).hasDerivWithinAt
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun σ hσ => (hd' σ hσ).continuousWithinAt)
      (fun σ hσ => (hd' σ (interior_subset hσ)).mono interior_subset) fun σ hσ => ?_
    linarith [hb σ (interior_subset hσ)]
  have := hm hs hs' hss
  rw [abs_of_nonneg (sub_nonneg.2 hss)]
  exact le_trans (by simp only at this; linarith) (le_abs_self _)

/-- A vector, or a chord, whose horizontal part nearly vanishes is zero when the height grows
across the band faster than it can change along it. -/
theorem eq_zero_of_nearly_radial {a c M A ρ t x y : ℝ} (ha : 0 < a) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (ht : 0 ≤ t) (hsmall : M * (A * t + ρ) < a * c) (hA : 0 ≤ A) (hx : a * |x| ≤ M * t * |y|)
    (hy : 0 < t → c * |y| ≤ (A + ρ / t) * |x|) (hy0 : x = 0 → c * |y| ≤ 0) : x = 0 ∧ y = 0 := by
  have hy' : |y| = 0 := by
    rcases ht.lt_or_eq with h0 | h0
    · have h1 := mul_le_mul_of_nonneg_left (hy h0) ha.le
      have h2 : (A + ρ / t) * (a * |x|) ≤ (A + ρ / t) * (M * t * |y|) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have e : (A + ρ / t) * (M * t * |y|) = M * (A * t + ρ) * |y| := by
        field_simp
      rw [e] at h2
      have h3 : 0 < a * c - M * (A * t + ρ) := sub_pos.2 hsmall
      have h4 : (a * c - M * (A * t + ρ)) * |y| ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right h4 h3) (abs_nonneg y)
    · rw [← h0, mul_zero, zero_mul] at hx
      have hx0 : |x| = 0 := le_antisymm (nonpos_of_mul_nonpos_right hx ha) (abs_nonneg x)
      exact le_antisymm (nonpos_of_mul_nonpos_right (hy0 (abs_eq_zero.1 hx0)) hc) (abs_nonneg y)
  refine ⟨abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg x)), abs_eq_zero.1 hy'⟩
  rw [hy', mul_zero] at hx
  exact nonpos_of_mul_nonpos_right hx ha

/-- A band of `ℂ × ℝ` over `[0, δ₁] × [-1, 1]` whose horizontal part is nearly radial, that is
has velocity near `ζ` and varies across the band by at most `M t`, and whose height grows across
it at least at the rate `c`. -/
structure IsNearlyRadial (δ δ₁ : ℝ) (Z : ℝ × ℝ → ℂ) (H : ℝ × ℝ → ℝ)
    (Z' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ) (H' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) (ζ : ℂ) (c M A ρ : ℝ) :
    Prop where
  le : δ₁ ≤ δ
  hasFDeriv_fst : ∀ p ∈ endRect δ, HasFDerivWithinAt Z (Z' p) (endRect δ) p
  hasFDeriv_snd : ∀ p ∈ endRect δ, HasFDerivWithinAt H (H' p) (endRect δ) p
  zero : ∀ s ∈ Icc (-1 : ℝ) 1, Z (0, s) = 0
  velocity : ∀ p ∈ endRect δ₁, ‖Z' p (1, 0) - ζ‖ ≤ ‖ζ‖ / 2
  across : ∀ p ∈ endRect δ₁, ‖Z' p (0, 1)‖ ≤ M * p.1
  growth : ∀ p ∈ endRect δ₁, c ≤ H' p (0, 1)
  along : ∀ p ∈ endRect δ₁, 0 < p.1 → |H' p (1, 0)| ≤ A + ρ / p.1
  pos : 0 < c ∧ 0 ≤ A ∧ 0 ≤ ρ ∧ 0 ≤ M
  small : M * (A * δ₁ + ρ) < ‖ζ‖ / 2 * c

namespace IsNearlyRadial

variable {δ δ₁ : ℝ} {Z : ℝ × ℝ → ℂ} {H : ℝ × ℝ → ℝ} {Z' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ}
  {H' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {ζ : ℂ} {c M A ρ : ℝ}

theorem norm_pos (hn : IsNearlyRadial δ δ₁ Z H Z' H' ζ c M A ρ) (hδ₁ : 0 ≤ δ₁) : 0 < ‖ζ‖ / 2 := by
  have h1 : 0 ≤ M * (A * δ₁ + ρ) :=
    mul_nonneg hn.pos.2.2.2 (add_nonneg (mul_nonneg hn.pos.2.1 hδ₁) hn.pos.2.2.1)
  exact pos_of_mul_pos_left (h1.trans_lt hn.small) hn.pos.1.le

theorem small_le (hn : IsNearlyRadial δ δ₁ Z H Z' H' ζ c M A ρ) {t : ℝ} (ht : t ≤ δ₁) :
    M * (A * t + ρ) < ‖ζ‖ / 2 * c :=
  (mul_le_mul_of_nonneg_left (by nlinarith [hn.pos.2.1]) hn.pos.2.2.2).trans_lt hn.small

/-- The band is embedded. -/
theorem injOn (hn : IsNearlyRadial δ δ₁ Z H Z' H' ζ c M A ρ) :
    InjOn (fun p => (Z p, H p)) (endRect δ₁) := by
  rintro ⟨t, s⟩ hp ⟨t', s'⟩ hp' he
  wlog htt : t ≤ t' generalizing t t' s s' with HW
  · exact (HW t' s' hp' t s hp he.symm (le_of_not_ge htt)).symm
  obtain ⟨ht, hs⟩ := mk_mem_endRect.1 hp
  obtain ⟨ht', hs'⟩ := mk_mem_endRect.1 hp'
  have htR : t ∈ Icc (0 : ℝ) δ := ⟨ht.1, ht.2.trans hn.le⟩
  have eZ : Z (t, s) = Z (t', s') := congrArg Prod.fst he
  have eH : H (t, s) = H (t', s') := congrArg Prod.snd he
  have hmem : ∀ τ ∈ Icc t t', ((τ, s') : ℝ × ℝ) ∈ endRect δ₁ := fun τ hτ =>
    ⟨⟨ht.1.trans hτ.1, hτ.2.trans ht'.2⟩, hs'⟩
  have a1 := norm_sub_sub_smul_le_fst (f' := Z') hn.hasFDeriv_fst hs' ht.1 htt
    (ht'.2.trans hn.le) (v := ζ) fun τ hτ => hn.velocity _ (hmem τ hτ)
  have a2 := norm_sub_le_snd (f' := Z') hn.hasFDeriv_fst htR hs hs' (C := M * t)
    fun σ hσ => hn.across (t, σ) ⟨ht, hσ⟩
  have a3 := mul_abs_sub_le_snd (f' := H') hn.hasFDeriv_snd htR hs hs' (c := c)
    fun σ hσ => hn.growth (t, σ) ⟨ht, hσ⟩
  rw [← eZ] at a1
  have h1 : ‖(t' - t) • ζ‖ ≤ ‖Z (t, s) - Z (t, s') - (t' - t) • ζ‖ + ‖Z (t, s') - Z (t, s)‖ := by
    refine le_of_eq_of_le ?_ (norm_add_le _ _)
    rw [← norm_neg]
    congr 1
    abel
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 htt)] at h1
  obtain ⟨hx, hy⟩ := eq_zero_of_nearly_radial (x := t' - t) (y := s' - s)
    (hn.norm_pos (ht.1.trans ht.2)) hn.pos.1 hn.pos.2.2.1 ht.1 (hn.small_le ht.2) hn.pos.2.1
    (by rw [abs_of_nonneg (sub_nonneg.2 htt)]; linarith)
    (fun h0 => by
      have a4 := norm_sub_sub_smul_le_fst (f' := H') hn.hasFDeriv_snd hs' ht.1 htt
        (ht'.2.trans hn.le) (v := (0 : ℝ)) (C := A + ρ / t) fun τ hτ => by
          rw [sub_zero, Real.norm_eq_abs]
          exact (hn.along _ (hmem τ hτ) (h0.trans_le hτ.1)).trans
            (add_le_add le_rfl (div_le_div_of_nonneg_left hn.pos.2.2.1 h0 hτ.1))
      rw [smul_zero, sub_zero, Real.norm_eq_abs, ← eH, abs_sub_comm] at a4
      rw [abs_of_nonneg (sub_nonneg.2 htt)]
      exact a3.trans a4)
    (fun hx0 => by
      refine a3.trans (le_of_eq ?_)
      rw [sub_eq_zero.1 hx0] at eH
      rw [eH, sub_self, abs_zero])
  exact Prod.ext (sub_eq_zero.1 hx).symm (sub_eq_zero.1 hy).symm

/-- The band is immersed. -/
theorem injective_fderivWithin (hn : IsNearlyRadial δ δ₁ Z H Z' H' ζ c M A ρ) (hδ : 0 < δ)
    {p : ℝ × ℝ} (hp : p ∈ endRect δ₁) :
    Function.Injective (fderivWithin ℝ (fun q => (Z q, H q)) (endRect δ) p) := by
  have hpR := endRect_mono hn.le hp
  rw [((hn.hasFDeriv_fst p hpR).prodMk (hn.hasFDeriv_snd p hpR)).fderivWithin
    (uniqueDiffOn_endRect hδ p hpR), injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ he
  have eZ : Z' p (x, y) = 0 := congrArg Prod.fst he
  have eH : H' p (x, y) = 0 := congrArg Prod.snd he
  have hxy : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hxy, map_add, map_smul, map_smul] at eZ eH
  simp only [smul_eq_mul] at eH
  have hxz : x * ‖ζ‖ ≤ ‖x • ζ‖ ∧ ‖x • ζ‖ = |x| * ‖ζ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact ⟨mul_le_mul_of_nonneg_right (le_abs_self x) (norm_nonneg ζ), rfl⟩
  have h1 : ‖x • ζ‖ ≤ ‖x • (Z' p (1, 0) - ζ)‖ + ‖y • Z' p (0, 1)‖ := by
    refine le_of_eq_of_le ?_ (norm_add_le _ _)
    rw [← norm_neg]
    congr 1
    rw [eq_neg_of_add_eq_zero_right eZ, smul_sub]
    abel
  simp only [norm_smul, Real.norm_eq_abs] at h1
  obtain ⟨hx, hy⟩ := eq_zero_of_nearly_radial (x := x) (y := y)
    (hn.norm_pos (hp.1.1.trans hp.1.2)) hn.pos.1 hn.pos.2.2.1 hp.1.1 (hn.small_le hp.1.2)
    hn.pos.2.1
    (by
      have a1 := mul_le_mul_of_nonneg_left (hn.velocity p hp) (abs_nonneg x)
      have a2 := mul_le_mul_of_nonneg_left (hn.across p hp) (abs_nonneg y)
      linarith)
    (fun h0 => by
      have a3 := mul_le_mul_of_nonneg_left (hn.growth p hp) (abs_nonneg y)
      have a4 := mul_le_mul_of_nonneg_left (hn.along p hp h0) (abs_nonneg x)
      have e : |y| * |H' p (0, 1)| = |x| * |H' p (1, 0)| := by
        rw [← abs_mul, ← abs_mul, eq_neg_of_add_eq_zero_right eH, abs_neg]
      rw [abs_of_nonneg (hn.pos.1.le.trans (hn.growth p hp))] at e
      linarith)
    (fun hx0 => by
      rw [hx0, zero_mul, zero_add, mul_eq_zero] at eH
      rcases eH with hy | hy
      · simp [hy]
      · linarith [hn.pos.1, hn.growth p hp])
  simp [hx, hy]

/-- The band meets the vertical line over the origin in its end only. -/
theorem fst_eq_zero_iff (hn : IsNearlyRadial δ δ₁ Z H Z' H' ζ c M A ρ) {p : ℝ × ℝ}
    (hp : p ∈ endRect δ₁) : Z p = 0 ↔ p.1 = 0 := by
  obtain ⟨t, s⟩ := p
  obtain ⟨ht, hs⟩ := mk_mem_endRect.1 hp
  refine ⟨fun e => ?_, fun e => by subst e; exact hn.zero s hs⟩
  have a1 := norm_sub_sub_smul_le_fst (f' := Z') hn.hasFDeriv_fst hs le_rfl ht.1
    (ht.2.trans hn.le) (v := ζ) fun τ hτ => hn.velocity (τ, s) ⟨⟨hτ.1, hτ.2.trans ht.2⟩, hs⟩
  rw [e, hn.zero s hs, sub_self, zero_sub, norm_neg, norm_smul, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg ht.1] at a1
  have h0 := hn.norm_pos (ht.1.trans ht.2)
  change t = 0
  nlinarith [ht.1]

/-- The horizontal part is at most `2 ‖ζ‖ t`. -/
theorem norm_fst_le (hn : IsNearlyRadial δ δ₁ Z H Z' H' ζ c M A ρ) {p : ℝ × ℝ}
    (hp : p ∈ endRect δ₁) : ‖Z p‖ ≤ 2 * ‖ζ‖ * p.1 := by
  obtain ⟨t, s⟩ := p
  obtain ⟨ht, hs⟩ := mk_mem_endRect.1 hp
  have a1 := norm_sub_sub_smul_le_fst (f' := Z') hn.hasFDeriv_fst hs le_rfl ht.1
    (ht.2.trans hn.le) (v := ζ) fun τ hτ => hn.velocity (τ, s) ⟨⟨hτ.1, hτ.2.trans ht.2⟩, hs⟩
  rw [hn.zero s hs, sub_zero, sub_zero] at a1
  have h1 := norm_le_norm_sub_add (Z (t, s)) (t • ζ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
  change ‖Z (t, s)‖ ≤ 2 * ‖ζ‖ * t
  nlinarith [mul_nonneg ht.1 (norm_nonneg ζ)]

end IsNearlyRadial

/-- The straight band in the direction `ζ` is the model of an end. -/
def straightFst (ζ : ℂ) (p : ℝ × ℝ) : ℂ :=
  p.1 • ζ

/-- The height of the straight band with centre `m` and half-width `w`. -/
def straightSnd (m w : ℝ) (p : ℝ × ℝ) : ℝ :=
  m + w * p.2

/-- The interpolation of a band with the straight one by a slow cut-off is nearly radial. -/
theorem isNearlyRadial_blend {δ δ₁ : ℝ} (hδ₁ : δ₁ ≤ δ) {z : ℝ × ℝ → ℂ} {h : ℝ × ℝ → ℝ}
    {z' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ} {h' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {ζ : ℂ} {m w c M A D η : ℝ}
    {k k' : ℝ → ℝ} (hzd : ∀ p ∈ endRect δ, HasFDerivWithinAt z (z' p) (endRect δ) p)
    (hhd : ∀ p ∈ endRect δ, HasFDerivWithinAt h (h' p) (endRect δ) p)
    (hz0 : ∀ s ∈ Icc (-1 : ℝ) 1, z (0, s) = 0)
    (hzt : ∀ p ∈ endRect δ₁, ‖z' p (1, 0) - ζ‖ ≤ 3 / 8 * ‖ζ‖)
    (hzs : ∀ p ∈ endRect δ₁, ‖z' p (0, 1)‖ ≤ M * p.1)
    (hhs : ∀ p ∈ endRect δ₁, c ≤ h' p (0, 1)) (hw : c ≤ w)
    (hA : ∀ p ∈ endRect δ₁, |h' p (1, 0)| ≤ A)
    (hD : ∀ p ∈ endRect δ₁, |straightSnd m w p - h p| ≤ D)
    (hk : ∀ t, HasDerivAt k (k' t) t) (hkI : ∀ t, 0 ≤ k t ∧ k t ≤ 1)
    (hkd : ∀ t, 0 ≤ t → |k' t| * t ≤ η) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 4)
    (hpos : 0 < c ∧ 0 ≤ A ∧ 0 ≤ D ∧ 0 ≤ M) (hsmall : M * (A * δ₁ + η * D) < ‖ζ‖ / 2 * c) :
    ∃ Z' H', IsNearlyRadial δ δ₁ (blend k z (straightFst ζ)) (blend k h (straightSnd m w)) Z' H'
      ζ c M A (η * D) := by
  have hzp : ∀ p ∈ endRect δ₁, ‖straightFst ζ p - z p‖ ≤ 3 / 8 * ‖ζ‖ * p.1 := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have := norm_sub_sub_smul_le_fst (δ := δ) hzd hs le_rfl ht.1 (ht.2.trans hδ₁) (v := ζ)
      fun τ hτ => hzt (τ, s) ⟨⟨hτ.1, hτ.2.trans ht.2⟩, hs⟩
    simpa [hz0 s hs, straightFst, norm_sub_rev] using this
  refine ⟨_, _, ⟨hδ₁, fun p hp => hasFDerivWithinAt_blend (hk p.1) (hzd p hp)
      ((hasFDerivAt_fst.smul_const ζ).hasFDerivWithinAt),
    fun p hp => hasFDerivWithinAt_blend (hk p.1) (hhd p hp)
      (((hasFDerivAt_snd.const_mul w).const_add m).hasFDerivWithinAt),
    fun s hs => by simp [blend, straightFst, hz0 s hs], ?_, ?_, ?_, ?_,
    ⟨hpos.1, hpos.2.1, mul_nonneg hη hpos.2.2.1, hpos.2.2.2⟩, hsmall⟩⟩
  · intro p hp
    have e : ∀ (a : ℂ) (b : ℂ), a + (k p.1 • (ζ - a) + k' p.1 • b) - ζ =
        (1 - k p.1) • (a - ζ) + k' p.1 • b := fun a b => by
      simp only [smul_sub, sub_smul, one_smul]
      abel
    simp only [add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', one_smul, smul_eq_mul,
      mul_one]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hkI _).2)]
    have h1 : (1 - k p.1) * ‖z' p (1, 0) - ζ‖ ≤ 3 / 8 * ‖ζ‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hkI p.1).1)).trans (hzt p hp)
    have h2 : |k' p.1| * ‖straightFst ζ p - z p‖ ≤ η * (3 / 8 * ‖ζ‖) := by
      refine (mul_le_mul_of_nonneg_left (hzp p hp) (abs_nonneg _)).trans ?_
      rw [mul_comm (3 / 8 * ‖ζ‖) p.1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hkd _ hp.1.1) (by positivity)
    have h3 : η * (3 / 8 * ‖ζ‖) ≤ 1 / 4 * (3 / 8 * ‖ζ‖) :=
      mul_le_mul_of_nonneg_right hη1 (by positivity)
    linarith [norm_nonneg ζ]
  · intro p hp
    simp only [add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', zero_smul, smul_eq_mul,
      mul_zero, add_zero, zero_sub, smul_neg]
    rw [← sub_eq_add_neg, show z' p (0, 1) - k p.1 • z' p (0, 1) = (1 - k p.1) • z' p (0, 1) by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hkI _).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hkI p.1).1)).trans (hzs p hp)
  · intro p hp
    simp only [add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, zero_mul, add_zero]
    linarith [mul_le_mul_of_nonneg_left (hhs p hp) (sub_nonneg.2 (hkI p.1).2),
      mul_le_mul_of_nonneg_left hw (hkI p.1).1]
  · intro p hp hp0
    simp only [add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero]
    rw [show h' p (1, 0) + (k p.1 * (0 - h' p (1, 0)) + k' p.1 * (straightSnd m w p - h p)) =
      (1 - k p.1) * h' p (1, 0) + k' p.1 * (straightSnd m w p - h p) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hkI _).2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hkI p.1).1)).trans (hA p hp)
    · rw [abs_mul, le_div_iff₀ hp0, mul_right_comm]
      exact mul_le_mul (hkd _ hp0.le) (hD p hp) (abs_nonneg _) hη

/-- A height between two bounds stays there when interpolated with another one. -/
theorem add_smul_sub_mem_Ioo {lo hi x y k : ℝ} (hk : 0 ≤ k ∧ k ≤ 1) (hx : x ∈ Ioo lo hi)
    (hy : y ∈ Ioo lo hi) : x + k • (y - x) ∈ Ioo lo hi := by
  have h := convex_Ioo lo hi hx hy (sub_nonneg.2 hk.2) hk.1 (sub_add_cancel 1 k)
  rwa [show x + k • (y - x) = (1 - k) • x + k • y by simp only [smul_eq_mul]; ring]

/-- The partial differential of a smooth family on the end rectangle. -/
theorem hasFDerivWithinAt_partial {δ : ℝ} {f : ℝ → ℝ × ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => f q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ endRect δ)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ endRect δ) :
    HasFDerivWithinAt (f τ)
      ((fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => f q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ endRect δ) (τ, p)).comp
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)))) (endRect δ) p :=
  ((hf.differentiableOn (by simp)) (τ, p) ⟨hτ, hp⟩).hasFDerivWithinAt.comp p
    ((hasFDerivAt_const τ p).prodMk (hasFDerivAt_id p)).hasFDerivWithinAt fun q hq => ⟨hτ, hq⟩

/-- The partial differential is the total one on vectors without a component in the parameter. -/
theorem fderivWithin_partial {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ × ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => f q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ endRect δ)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ endRect δ) (v : ℝ × ℝ) :
    fderivWithin ℝ (f τ) (endRect δ) p v =
      fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => f q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ endRect δ) (τ, p) (0, v) := by
  rw [(hasFDerivWithinAt_partial hf hτ hp).fderivWithin (uniqueDiffOn_endRect hδ _ hp)]
  rfl

/-- For a smooth family on the end rectangle the partial differentials are continuous and vary at
most linearly away from the end, uniformly in the parameter. -/
theorem exists_partial_bounds {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ × ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => f q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ endRect δ)) :
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ endRect δ,
      HasFDerivWithinAt (f τ) (fderivWithin ℝ (f τ) (endRect δ) p) (endRect δ) p) ∧
    (∀ v : ℝ × ℝ, ContinuousOn (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ (f q.1) (endRect δ) q.2 v)
      (Icc (0 : ℝ) 1 ×ˢ endRect δ)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ endRect δ, ∀ v : ℝ × ℝ, ‖v‖ = 1 →
      ‖fderivWithin ℝ (f τ) (endRect δ) p v - fderivWithin ℝ (f τ) (endRect δ) (0, p.2) v‖ ≤
        K * p.1 := by
  set S : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ endRect δ
  have hU : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_endRect hδ)
  have he : ∀ q ∈ S, ∀ v, fderivWithin ℝ (f q.1) (endRect δ) q.2 v =
      fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => f q.1 q.2) S q (0, v) := fun q hq v =>
    fderivWithin_partial hδ hf hq.1 hq.2 v
  refine ⟨fun τ hτ p hp =>
      (hasFDerivWithinAt_partial hf hτ hp).differentiableWithinAt.hasFDerivWithinAt,
    fun v => ?_, ?_⟩
  · refine ContinuousOn.congr ?_ fun q hq => he q hq v
    exact ((ContinuousLinearMap.apply ℝ E ((0, v) : ℝ × ℝ × ℝ)).continuous.comp_continuousOn
      (hf.continuousOn_fderivWithin hU (by simp)))
  · obtain ⟨K, hK⟩ := (hf.fderivWithin hU (m := ∞) le_rfl).exists_lipschitzOnWith (by simp)
      ((convex_Icc 0 1).prod (convex_endRect δ)) (isCompact_Icc.prod (isCompact_endRect δ))
    refine ⟨K, K.2, fun τ hτ p hp v hv => ?_⟩
    have hp0 : ((0 : ℝ), p.2) ∈ endRect δ := ⟨left_mem_Icc.2 hδ.le, hp.2⟩
    have h1 := hK.norm_sub_le (x := (τ, p)) (y := (τ, ((0 : ℝ), p.2))) ⟨hτ, hp⟩ ⟨hτ, hp0⟩
    have h2 : ‖((τ, p) : ℝ × ℝ × ℝ) - (τ, ((0 : ℝ), p.2))‖ = p.1 := by
      simp [Prod.norm_def, abs_of_nonneg hp.1.1, hp.1.1]
    rw [h2] at h1
    rw [he (τ, p) ⟨hτ, hp⟩ v, he (τ, ((0 : ℝ), p.2)) ⟨hτ, hp0⟩ v, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [show ‖((0, v) : ℝ × ℝ × ℝ)‖ = 1 by simp [Prod.norm_def, ← hv], mul_one]
    exact h1

/-- **Straightening a family of bands at a vertical line.**  Below a positive size `δ₁` every
sufficiently slow cut-off `κ` interpolates every band of a compact family with its straight one
through bands which are immersed, injective, meet the line over the origin only in the end and stay
near the end on the support of the cut-off. -/
theorem exists_cutoff_straighten {δ : ℝ} (hδ : 0 < δ) {z : ℝ → ℝ × ℝ → ℂ} {h : ℝ → ℝ × ℝ → ℝ}
    (hz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => z q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ endRect δ))
    (hh : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => h q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ endRect δ))
    (hz0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, z τ (0, s) = 0)
    (hh0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 < fderivWithin ℝ (h τ) (endRect δ) (0, s) (0, 1))
    {ζ : ℝ → ℂ} (hζc : ContinuousOn ζ (Icc 0 1)) (hζ : ∀ τ ∈ Icc (0 : ℝ) 1, ζ τ ≠ 0)
    (hdir : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      ‖fderivWithin ℝ (z τ) (endRect δ) (0, s) (1, 0) - ζ τ‖ ≤ ‖ζ τ‖ / 4) :
    let m : ℝ → ℝ := fun τ => (h τ (0, 1) + h τ (0, -1)) / 2
    let w : ℝ → ℝ := fun τ => (h τ (0, 1) - h τ (0, -1)) / 2
    (∀ τ ∈ Icc (0 : ℝ) 1, 0 < w τ) ∧ ∃ δ₁ ∈ Ioc (0 : ℝ) δ, ∀ {r ε : ℝ}, 0 < r → 0 < ε →
      ∃ (σ δ₂ : ℝ) (κ : ℝ → ℝ), δ₂ ∈ Ioo (0 : ℝ) σ ∧ σ < δ₁ ∧
      ContDiff ℝ ∞ κ ∧ (∀ t, t ≤ δ₂ → κ t = 1) ∧ (∀ t, σ ≤ t → κ t = 0) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        let F : ℝ × ℝ → ℂ × ℝ := fun p =>
          (blend (fun t => u * κ t) (z τ) (straightFst (ζ τ)) p,
            blend (fun t => u * κ t) (h τ) (straightSnd (m τ) (w τ)) p)
        InjOn F (endRect δ₁) ∧
        (∀ p ∈ endRect δ₁, Function.Injective (fderivWithin ℝ F (endRect δ) p)) ∧
        (∀ p ∈ endRect δ₁, (F p).1 = 0 ↔ p.1 = 0) ∧
        StrictMonoOn (fun s => (F (0, s)).2) (Icc (-1) 1) ∧
        ∀ p ∈ endRect σ, ‖(F p).1‖ < r ∧
          (F p).2 ∈ Ioo (h τ (0, -1) - ε) (h τ (0, 1) + ε) := by
  intro m w
  obtain ⟨hzd, hz'c, Kz, hKz0, hlipz⟩ := exists_partial_bounds hδ hz
  obtain ⟨hhd, hh'c, Kh, hKh0, hliph⟩ := exists_partial_bounds hδ hh
  set R := endRect δ
  set z' := fun τ => fderivWithin ℝ (z τ) R
  set h' := fun τ => fderivWithin ℝ (h τ) R
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) δ := left_mem_Icc.2 hδ.le
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  have hcS : IsCompact (Icc (0 : ℝ) 1 ×ˢ R) := isCompact_Icc.prod (isCompact_endRect δ)
  have hsec : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → ∀ τ ∈ Icc (0 : ℝ) 1,
      ((τ, 0, s) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ R := fun hs τ hτ => ⟨hτ, h00, hs⟩
  -- the height grows uniformly at the end
  obtain ⟨q₀, hq₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (hne.prod (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)))
    ((hh'c (0, 1)).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun q hq => hsec hq.2 q.1 hq.1)
  set c := h' q₀.1 (0, q₀.2) (0, 1)
  have hc0 : 0 < c := hh0 _ hq₀.1 _ hq₀.2
  have hcs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, c ≤ h' τ (0, s) (0, 1) :=
    fun τ hτ s hs => hmin (show (τ, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨hτ, hs⟩)
  obtain ⟨τ₀, hτ₀, hminζ⟩ := isCompact_Icc.exists_isMinOn hne
    (continuous_norm.comp_continuousOn hζc)
  set z₀ := ‖ζ τ₀‖
  have hz₀ : 0 < z₀ := norm_pos_iff.2 (hζ τ₀ hτ₀)
  have hzle : ∀ τ ∈ Icc (0 : ℝ) 1, z₀ ≤ ‖ζ τ‖ := fun τ hτ => hminζ hτ
  obtain ⟨Z₁, hZ₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hζc
  have hZ₁0 : 0 ≤ Z₁ := (norm_nonneg _).trans (hZ₁ τ₀ hτ₀)
  have hmono0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, s ≤ s' →
      c * (s' - s) ≤ h τ (0, s') - h τ (0, s) := by
    intro τ hτ s hs s' hs' hss
    have hd : ∀ σ ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt (fun σ => h τ (0, σ) - c * σ)
        (h' τ (0, σ) (0, 1) - c * 1) (Icc (-1) 1) σ := fun σ hσ =>
      ((hhd τ hτ (0, σ) ⟨h00, hσ⟩).comp_hasDerivWithinAt σ
        ((hasDerivAt_const σ (0 : ℝ)).prodMk (hasDerivAt_id σ)).hasDerivWithinAt
        fun τ' hτ' => ⟨h00, hτ'⟩).sub ((hasDerivAt_id σ).const_mul c).hasDerivWithinAt
    have hm : MonotoneOn (fun σ => h τ (0, σ) - c * σ) (Icc (-1 : ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun σ hσ => (hd σ hσ).continuousWithinAt)
        (fun σ hσ => (hd σ (interior_subset hσ)).mono interior_subset)
        fun σ hσ => by linarith [hcs τ hτ σ (interior_subset hσ)]
    have := hm hs hs' hss
    simp only at this
    linarith
  have hwc : ∀ τ ∈ Icc (0 : ℝ) 1, c ≤ w τ := by
    intro τ hτ
    have := hmono0 τ hτ (-1) hm1 1 hp1 (by norm_num)
    change c ≤ (h τ (0, 1) - h τ (0, -1)) / 2
    linarith
  -- bounds on the rectangle
  obtain ⟨A, hA⟩ := hcS.exists_bound_of_continuousOn (hh'c (1, 0))
  obtain ⟨D, hD⟩ := hcS.exists_bound_of_continuousOn
    (show ContinuousOn (fun q : ℝ × ℝ × ℝ => straightSnd (m q.1) (w q.1) q.2 - h q.1 q.2)
        (Icc (0 : ℝ) 1 ×ˢ R) by
      have he : ∀ s ∈ Icc (-1 : ℝ) 1,
          ContinuousOn (fun q : ℝ × ℝ × ℝ => h q.1 (0, s)) (Icc (0 : ℝ) 1 ×ˢ R) := fun s hs =>
        hh.continuousOn.comp
          (continuous_fst.prodMk (continuous_const (y := ((0 : ℝ), s)))).continuousOn
          fun q hq => hsec hs q.1 hq.1
      exact (((((he 1 hp1).add (he (-1) hm1)).div_const 2)).add
        ((((he 1 hp1).sub (he (-1) hm1)).div_const 2).mul
          (continuous_snd.comp continuous_snd).continuousOn)).sub hh.continuousOn)
  set M : ℝ := max Kz Kh + 1
  have hM : 0 < M := by positivity
  have hp00 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ R :=
    hsec (by norm_num) 0 (left_mem_Icc.2 zero_le_one)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA _ hp00)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD _ hp00)
  -- the derivatives near the end
  have hv01 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hv10 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hMz : ∀ x : ℝ, 0 ≤ x → Kz * x ≤ M * x := fun x hx =>
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hx
  have hMh : ∀ x : ℝ, 0 ≤ x → Kh * x ≤ M * x := fun x hx =>
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) hx
  have hzs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ R, ‖z' τ p (0, 1)‖ ≤ M * p.1 := by
    intro τ hτ p hp
    have hd0 : z' τ (0, p.2) (0, 1) = 0 := by
      have h1 : HasDerivWithinAt (fun σ => z τ (0, σ)) (z' τ (0, p.2) (0, 1)) (Icc (-1) 1) p.2 :=
        (hzd τ hτ (0, p.2) ⟨h00, hp.2⟩).comp_hasDerivWithinAt p.2
          ((hasDerivAt_const p.2 (0 : ℝ)).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
          fun τ hτ => ⟨h00, hτ⟩
      have h2 : HasDerivWithinAt (fun σ => z τ (0, σ)) (0 : ℂ) (Icc (-1) 1) p.2 :=
        (hasDerivWithinAt_const p.2 (Icc (-1 : ℝ) 1) (0 : ℂ)).congr (fun σ hσ => hz0 τ hτ σ hσ)
          (hz0 τ hτ _ hp.2)
      exact ((uniqueDiffOn_Icc (by norm_num)) p.2 hp.2).eq_deriv (s := Icc (-1 : ℝ) 1) h1 h2
    have h1 := hlipz τ hτ p hp (0, 1) hv01
    rw [show fderivWithin ℝ (z τ) R (0, p.2) (0, 1) = 0 from hd0, sub_zero] at h1
    exact h1.trans (hMz _ hp.1.1)
  have hzt : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ R, M * p.1 ≤ z₀ / 8 →
      ‖z' τ p (1, 0) - ζ τ‖ ≤ 3 / 8 * ‖ζ τ‖ := by
    intro τ hτ p hp h3
    have h1 : ‖z' τ p (1, 0) - z' τ (0, p.2) (1, 0)‖ ≤ M * p.1 :=
      (hlipz τ hτ p hp (1, 0) hv10).trans (hMz _ hp.1.1)
    have := norm_sub_le_norm_sub_add_norm_sub (z' τ p (1, 0)) (z' τ (0, p.2) (1, 0)) (ζ τ)
    linarith [hdir τ hτ p.2 hp.2, hzle τ hτ]
  have hhs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ R, M * p.1 ≤ c / 2 → c / 2 ≤ h' τ p (0, 1) := by
    intro τ hτ p hp h3
    have h2 : ‖h' τ p (0, 1) - h' τ (0, p.2) (0, 1)‖ ≤ M * p.1 :=
      (hliph τ hτ p hp (0, 1) hv01).trans (hMh _ hp.1.1)
    rw [Real.norm_eq_abs] at h2
    linarith [(abs_le.1 h2).1, hcs τ hτ p.2 hp.2]
  have hsum : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, M * A * x < z₀ * c / 16 → M * D * y < z₀ * c / 16 →
      M * (A * x + y * D) < ‖ζ τ‖ / 2 * (c / 2) := fun τ hτ x y h1 h2 => by
    nlinarith [hzle τ hτ, hc0, hz₀]
  -- the size
  have hcζ : 0 < z₀ * c := mul_pos hz₀ hc0
  have hsmall : ∀ (K L : ℝ), 0 ≤ K → 0 < L → ∀ᶠ x in 𝓝 (0 : ℝ), K * x < L := fun K L _ hL =>
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using hL)
  obtain ⟨δ₁, hδ₁, hδ₁δ, hδ₁a, hδ₁b, hδ₁c⟩ :=
    ((eventually_le_nhds hδ).and ((hsmall M (z₀ / 8) hM.le (by positivity)).and
      ((hsmall M (c / 2) hM.le (by positivity)).and
        (hsmall (M * A) (z₀ * c / 16) (mul_nonneg hM.le hA0) (by positivity))))).exists_gt
  obtain ⟨η, hη, hη1, hη2⟩ := ((eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)).and
    (hsmall (M * D) (z₀ * c / 16) (mul_nonneg hM.le hD0) (by positivity))).exists_gt
  refine ⟨fun τ hτ => hc0.trans_le (hwc τ hτ), δ₁, ⟨hδ₁, hδ₁δ⟩, fun {r ε} hr hε => ?_⟩
  obtain ⟨σ, hσ, hσ1, hσr, hσε⟩ := ((eventually_lt_nhds hδ₁).and
    ((hsmall (2 * (Z₁ + 1)) r (by positivity) hr).and (hsmall A ε hA0 hε))).exists_gt
  obtain ⟨δ₂, κ, hδ₂, hδ₂1, hκ, hκI, hκ1, hκ0, hκd⟩ := exists_logCutoff hη hσ
  refine ⟨σ, δ₂, κ, ⟨hδ₂, hδ₂1⟩, hσ1, hκ, hκ1, hκ0, ?_⟩
  intro τ hτ u hu F
  set k : ℝ → ℝ := fun t => u * κ t
  have hk : ∀ t, HasDerivAt k (u * deriv κ t) t := fun t =>
    ((hκ.differentiable (by simp) t).hasDerivAt).const_mul u
  have hkI : ∀ t, 0 ≤ k t ∧ k t ≤ 1 := fun t =>
    ⟨mul_nonneg hu.1 (hκI t).1, mul_le_one₀ hu.2 (hκI t).1 (hκI t).2⟩
  have hkd : ∀ t, 0 ≤ t → |u * deriv κ t| * t ≤ η := by
    intro t ht
    rw [abs_mul, abs_of_nonneg hu.1, mul_assoc, ← abs_of_nonneg ht, ← abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans ?_
    rw [abs_of_nonneg ht, mul_comm, abs_le]
    exact ⟨(hκd t ht).1, (hκd t ht).2.trans hη.le⟩
  -- the interpolation is nearly radial
  have hsubR : endRect δ₁ ⊆ R := endRect_mono hδ₁δ
  obtain ⟨Z', H', hn⟩ := isNearlyRadial_blend (m := m τ) (k := k) hδ₁δ (hzd τ hτ) (hhd τ hτ)
    (hz0 τ hτ)
    (fun p hp => hzt τ hτ p (hsubR hp)
      ((mul_le_mul_of_nonneg_left hp.1.2 hM.le).trans hδ₁a.le)) (fun p hp => hzs τ hτ p (hsubR hp))
    (fun p hp => hhs τ hτ p (hsubR hp) ((mul_le_mul_of_nonneg_left hp.1.2 hM.le).trans hδ₁b.le))
    ((half_le_self hc0.le).trans (hwc τ hτ))
    (fun p hp => hA (τ, p) ⟨hτ, hsubR hp⟩) (fun p hp => hD (τ, p) ⟨hτ, hsubR hp⟩) hk hkI hkd hη.le hη1
    ⟨half_pos hc0, hA0, hD0, hM.le⟩ (hsum τ hτ δ₁ η hδ₁c hη2)
  refine ⟨hn.injOn, fun p hp => hn.injective_fderivWithin hδ hp,
    fun p hp => hn.fst_eq_zero_iff hp, ?_, ?_⟩
  · -- the end is run through upwards
    intro s hs s' hs' hlt
    exact lt_of_mul_lt_mul_left (a := (1 : ℝ)) (by
      simp only [one_mul, F, blend, straightSnd, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (hmono0 τ hτ s hs s' hs' hlt.le) (sub_nonneg.2 (hkI 0).2),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hwc τ hτ) (sub_nonneg.2 hlt.le)) (hkI 0).1,
        mul_pos hc0 (sub_pos.2 hlt)]) zero_le_one
  · -- the band stays near the end
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have htδ : t ≤ δ₁ := ht.2.trans hσ1.le
    refine ⟨(hn.norm_fst_le ⟨⟨ht.1, htδ⟩, hs⟩).trans_lt
      ((mul_le_mul (by linarith [hZ₁ τ hτ] : 2 * ‖ζ τ‖ ≤ 2 * (Z₁ + 1)) ht.2 ht.1
        (by positivity)).trans_lt hσr), ?_⟩
    have a4 := norm_sub_sub_smul_le_fst (δ := δ) (hhd τ hτ) hs le_rfl ht.1 (htδ.trans hδ₁δ)
      (v := (0 : ℝ)) (C := A) fun t' ht' => by
        rw [sub_zero]
        exact hA (τ, t', s) ⟨hτ, ⟨ht'.1, ht'.2.trans (htδ.trans hδ₁δ)⟩, hs⟩
    rw [smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, abs_le] at a4
    have hA1 : A * t < ε := (mul_le_mul_of_nonneg_left ht.2 hA0).trans_lt hσε
    have b1 := hmono0 τ hτ (-1) hm1 s hs hs.1
    have b2 := hmono0 τ hτ s hs 1 hp1 hs.2
    have b4 := mul_nonneg hc0.le (sub_nonneg.2 hs.1)
    have b5 := mul_nonneg hc0.le (sub_nonneg.2 hs.2)
    have b6 := mul_le_mul_of_nonneg_left hs.1 (hc0.trans_le (hwc τ hτ)).le
    have b7 := mul_le_mul_of_nonneg_left hs.2 (hc0.trans_le (hwc τ hτ)).le
    refine add_smul_sub_mem_Ioo (hkI t) ⟨by linarith, by linarith⟩ ?_
    simp only [straightSnd, m, w, mem_Ioo] at b6 b7 ⊢
    constructor <;> linarith

end Skein.RogerYang.Straighten
