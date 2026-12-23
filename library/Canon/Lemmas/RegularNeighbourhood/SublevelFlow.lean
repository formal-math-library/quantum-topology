/-
Sublevel sets of a smooth function between which there is no critical point are isotopic.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Surface.Intersection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The flow between two levels of a smooth function

Let `ρ` be a smooth function on a Euclidean space and let `{a ≤ ρ ≤ b}` be compact and free of
critical points.  The flow of the gradient, divided by the square of its length and cut off outside
a neighbourhood of this set, raises the value of `ρ` with speed one as long as the value lies in
`[a, b]` (Milnor, *Morse theory*, Theorem 3.1).  So it carries `{ρ ≤ a}` onto `{ρ ≤ b}`, and it
makes `{a ≤ ρ ≤ b}` the product of any of its levels with the interval.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.exists_levelFlow`: the flow.
* `ComparisonTheorems.RegularNeighbourhood.isotopic_sublevel`: the sublevel sets are isotopic.
* `ComparisonTheorems.RegularNeighbourhood.exists_levelHomeomorph`: the product.
-/

open Set Function Filter Topology
open scoped ContDiff InnerProductSpace unitInterval

noncomputable section

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gradient of a smooth function, divided by the square of its length and cut off near a
compact set without critical points, is a smooth field with compact support along which the
function grows with speed `χ`, and `χ = 1` on the given set. -/
theorem exists_gradientField {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) {K O : Set E} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hreg : ∀ x ∈ K, fderiv ℝ ρ x ≠ 0) :
    ∃ (v : E → E) (χ : E → ℝ), ContDiff ℝ ∞ v ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, χ x = 1) ∧
      (∃ C, IsCompact C ∧ C ⊆ O ∧ ∀ x ∉ C, v x = 0) ∧ ∀ x, fderiv ℝ ρ x (v x) = χ x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
  set U : Set E := O ∩ {x | fderiv ℝ ρ x ≠ 0}
  have hU : IsOpen U := hO.inter (isOpen_ne_fun hd.continuous continuous_const)
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCU, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hK hU fun x hx => ⟨hKO hx, hreg x hx⟩
  let G : E → E := fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ x)
  have hG : ContDiff ℝ ∞ G :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hd
  have hGρ : ∀ x, fderiv ℝ ρ x (G x) = ‖G x‖ ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)]
    simp [G]
  have hG0 : ∀ x ∈ U, ‖G x‖ ^ 2 ≠ 0 := fun x hx => by
    have : G x ≠ 0 := fun h => hx.2 (by simpa [G] using h)
    positivity
  refine ⟨fun x => (χ x / ‖G x‖ ^ 2) • G x, χ, ?_, hχI, fun x hx => hχ1.self_of_nhdsSet x hx,
    ⟨C, hC, hCU.trans inter_subset_left, fun x hx => by simp [hχ0 x hx]⟩, fun x => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact (hχ.contDiffAt.div (hG.norm_sq ℝ).contDiffAt (hG0 x hx)).smul hG.contDiffAt
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCU h)] with y hy
      simp [hχ0 y hy]
  · by_cases hx : x ∈ U
    · rw [map_smul, hGρ, smul_eq_mul, div_mul_cancel₀ _ (hG0 x hx)]
    · simp [hχ0 x fun h => hx (hCU h)]

/-- **The flow of a function between two levels.**  If `{a ≤ ρ ≤ b}` is compact and free of
critical points, then some flow with support near this set raises the value of `ρ` with speed one
between the levels `a` and `b`, and nowhere with a larger one. -/
theorem exists_levelFlow {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) {a b : ℝ} {O : Set E}
    (hK : IsCompact (ρ ⁻¹' Icc a b)) (hO : IsOpen O) (hKO : ρ ⁻¹' Icc a b ⊆ O)
    (hreg : ∀ x, ρ x ∈ Icc a b → fderiv ℝ ρ x ≠ 0) :
    ∃ Θ : ℝ → E → E, Manifold.IsSupportedFamily O Θ ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ x s t, s ≤ t → ρ (Θ t x) ∈ Icc (ρ (Θ s x)) (ρ (Θ s x) + (t - s))) ∧
      ∀ x t, ρ x ∈ Icc a b → ρ x + t ∈ Icc a b → ρ (Θ t x) = ρ x + t := by
  obtain ⟨v, χ, hv, hχI, hχ1, ⟨C, hC, hCO, hv0⟩, hρv⟩ := exists_gradientField hρ hK hO hKO hreg
  obtain ⟨Θ, hΘ, hΘ0, hΘv, hΘa, hΘf⟩ := SmoothFlow.exists_contDiff_flow hv
    (.of_support_subset_isCompact hC fun x hx => by_contra fun h => hx (hv0 x h))
  have hinv : ∀ t x, Θ (-t) (Θ t x) = x := fun t x => by rw [← hΘa, neg_add_cancel, hΘ0]
  have hinv' : ∀ t x, Θ t (Θ (-t) x) = x := fun t x => by rw [← hΘa, add_neg_cancel, hΘ0]
  have hg : ∀ x t, HasDerivAt (fun s => ρ (Θ s x)) (χ (Θ t x)) t := fun x t => by
    have h := (hρ.differentiable (by simp) (Θ t x)).hasFDerivAt.comp_hasDerivAt t (hΘv t x)
    rwa [hρv] at h
  have hgd : ∀ x, Differentiable ℝ fun s => ρ (Θ s x) := fun x t => (hg x t).differentiableAt
  have hmono : ∀ x, Monotone fun s => ρ (Θ s x) := fun x =>
    monotone_of_deriv_nonneg (hgd x) fun t => by rw [(hg x t).deriv]; exact (hχI _).1
  have hslow : ∀ x, Monotone fun s => s - ρ (Θ s x) := fun x =>
    monotone_of_deriv_nonneg (differentiable_id.sub (hgd x)) fun t => by
      rw [((hasDerivAt_id' t).fun_sub (hg x t)).deriv]
      linarith [(hχI (Θ t x)).2]
  refine ⟨Θ, ⟨hΘ, hΘ0, ⟨fun t => Θ (-t), hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd),
    fun t x => ⟨hinv t x, hinv' t x⟩⟩, C, hC, hCO, fun t x hx => hΘf t x (hv0 x hx)⟩, hΘa,
    fun x s t hst => ⟨hmono x hst, by linarith [hslow x hst]⟩, fun x t hx hxt => ?_⟩
  -- between times `0` and `t` the value stays in `[a, b]`, so the speed is one
  have hmem : ∀ s ∈ uIcc 0 t, ρ (Θ s x) ∈ Icc a b := fun s hs => by
    have h0 : ρ (Θ 0 x) = ρ x := by rw [hΘ0]
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      have h1 := hmono x hs.1
      have h2 := hslow x hs.1
      simp only [h0] at h1 h2
      exact ⟨hx.1.trans h1, by linarith [hxt.2, hs.2]⟩
    · rw [uIcc_of_ge ht] at hs
      have h1 := hmono x hs.2
      have h2 := hslow x hs.2
      simp only [h0] at h1 h2
      exact ⟨by linarith [hxt.1, hs.1], h1.trans hx.2⟩
  have hc : ∀ s ∈ uIcc 0 t, ρ (Θ s x) - s = ρ (Θ (min 0 t) x) - min 0 t :=
    constant_of_has_deriv_right_zero ((hgd x).continuous.sub continuous_id).continuousOn
      fun s hs => by
        have h := (hg x s).fun_sub (hasDerivAt_id' s)
        rw [hχ1 _ (hmem s (Ico_subset_Icc_self hs)), sub_self] at h
        exact h.hasDerivWithinAt
  have h1 := hc 0 left_mem_uIcc
  rw [← hc t right_mem_uIcc, hΘ0] at h1
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A family of diffeomorphisms with compact support moves each set to an isotopic one. -/
theorem isotopic_image_of_isSupportedFamily [NormedSpace ℝ E] {O : Set E} {Θ : ℝ → E → E}
    (hΘ : Manifold.IsSupportedFamily O Θ) (t : ℝ) (A : Set E) :
    Surface.IsotopicWithCompactSupport A (Θ t '' A) := by
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, -, h5⟩ := hΘ
  let h : I → E ≃ₜ E := fun s =>
    { toFun := Θ (s * t)
      invFun := Θ' (s * t)
      left_inv := fun x => (h4 _ x).1
      right_inv := fun x => (h4 _ x).2
      continuous_toFun := h1.continuous.comp
        (by fun_prop : Continuous fun x : E => ((s : ℝ) * t, x))
      continuous_invFun :=
        h3.continuous.comp (by fun_prop : Continuous fun x : E => ((s : ℝ) * t, x)) }
  have := Surface.IsotopicWithCompactSupport.of_family h
    (h1.continuous.comp (by fun_prop : Continuous fun p : I × E => ((p.1 : ℝ) * t, p.2)))
    (Homeomorph.ext fun x => by simp [h, h2]) hC (fun s x hx => h5 _ x hx) A
  simpa [h] using this

/-- **Sublevel sets without a critical point between them are isotopic** (Milnor, *Morse theory*,
Theorem 3.1). -/
theorem isotopic_sublevel {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) {a b : ℝ} (hab : a ≤ b)
    (hK : IsCompact (ρ ⁻¹' Icc a b)) (hreg : ∀ x, ρ x ∈ Icc a b → fderiv ℝ ρ x ≠ 0) :
    Surface.IsotopicWithCompactSupport {x | ρ x ≤ a} {x | ρ x ≤ b} := by
  obtain ⟨Θ, hΘ, hadd, hslow, hlev⟩ := exists_levelFlow hρ hK isOpen_univ (subset_univ _) hreg
  have h0 : ∀ x, Θ 0 x = x := hΘ.2.1
  convert! isotopic_image_of_isSupportedFamily hΘ (b - a) {x | ρ x ≤ a} using 1
  ext y
  constructor
  · intro hy
    have hy' : ρ y ≤ b := hy
    refine ⟨Θ (a - b) y, ?_, by rw [← hadd, sub_add_sub_cancel, sub_self, h0]⟩
    rcases le_total (ρ y) a with hya | hya
    · have h1 := (hslow y (a - b) 0 (by linarith)).1
      rw [h0] at h1
      exact h1.trans hya
    · have h1 := (hslow y (a - b) (a - ρ y) (by linarith)).1
      rw [hlev y (a - ρ y) ⟨hya, hy'⟩ (by rw [add_sub_cancel]; exact ⟨le_rfl, hab⟩),
        add_sub_cancel] at h1
      exact h1
  · rintro ⟨x, hx, rfl⟩
    have h1 := hslow x 0 (b - a) (by linarith)
    rw [h0] at h1
    have hx' : ρ x ≤ a := hx
    exact h1.2.trans (by linarith)

/-- **The product structure between two levels.**  If `{a ≤ ρ ≤ b}` is compact and free of critical
points, then it is the product of each of its levels with the interval `[a, b]`. -/
theorem exists_levelHomeomorph {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) {a b c : ℝ} (hc : c ∈ Icc a b)
    (hK : IsCompact (ρ ⁻¹' Icc a b)) (hreg : ∀ x, ρ x ∈ Icc a b → fderiv ℝ ρ x ≠ 0) :
    ∃ H : ↥(ρ ⁻¹' {c}) × Icc a b ≃ₜ ↥(ρ ⁻¹' Icc a b), (∀ p, ρ (H p) = p.2) ∧
      ∀ x, (H (x, ⟨c, hc⟩) : E) = x := by
  obtain ⟨Θ, hΘ, hadd, -, hlev⟩ := exists_levelFlow hρ hK isOpen_univ (subset_univ _) hreg
  have h0 : ∀ x, Θ 0 x = x := hΘ.2.1
  have hΘc : Continuous fun p : ℝ × E => Θ p.1 p.2 := hΘ.1.continuous
  have h1 : ∀ (x : ↥(ρ ⁻¹' {c})) (s : Icc a b), ρ (Θ (s - c) x) = s := fun x s => by
    have hx : ρ x = c := x.2
    rw [hlev x _ (by rwa [hx]) (by rw [hx, add_sub_cancel]; exact s.2), hx, add_sub_cancel]
  have h2 : ∀ y : ↥(ρ ⁻¹' Icc a b), Θ (c - ρ y) y ∈ ρ ⁻¹' {c} := fun y => by
    rw [mem_preimage, hlev y _ y.2 (by rw [add_sub_cancel]; exact hc), add_sub_cancel]
    rfl
  refine ⟨{ toFun := fun p => ⟨Θ (p.2 - c) p.1, by rw [mem_preimage, h1]; exact p.2.2⟩
            invFun := fun y => (⟨Θ (c - ρ y) y, h2 y⟩, ⟨ρ y, y.2⟩)
            left_inv := fun p => ?_
            right_inv := fun y => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun p => h1 p.1 p.2,
    fun x => (?_ : Θ (c - c) x = x)⟩
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext (h1 p.1 p.2))
    simp only [h1, ← hadd, sub_add_sub_cancel, sub_self, h0]
  · refine Subtype.ext (?_ : Θ (ρ y - c) (Θ (c - ρ y) y) = y)
    rw [← hadd, sub_add_sub_cancel, sub_self, h0]
  · exact (hΘc.comp (by fun_prop :
      Continuous fun p : ↥(ρ ⁻¹' {c}) × Icc a b => ((p.2 : ℝ) - c, (p.1 : E)))).subtype_mk _
  · have hρc : Continuous fun y : ↥(ρ ⁻¹' Icc a b) => ρ y :=
      hρ.continuous.comp continuous_subtype_val
    exact ((hΘc.comp ((continuous_const.sub hρc).prodMk continuous_subtype_val)).subtype_mk
      _).prodMk (hρc.subtype_mk _)
  · rw [sub_self, h0]

end ComparisonTheorems.RegularNeighbourhood
