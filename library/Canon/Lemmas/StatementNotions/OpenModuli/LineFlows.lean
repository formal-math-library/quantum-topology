/-
Flows of the line acting on the half plane and on the half-open cylinder.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.StableMappingClass.EarleEells.PlaneMove
import Canon.Lemmas.StatementNotions.OpenModuli.HalfDiscs

/-!
# Flows of the line on half discs and collars

A flow of the line that is fixed near the origin and far out acts on the norms of the points of the
half plane and on the heights of the points of the half-open cylinder.

## Main definitions and results

* `StatementNotions.OpenModuli.IsLineFlow`
* `StatementNotions.OpenModuli.exists_isLineFlow`: the flow squeezes an interval.
* `StatementNotions.OpenModuli.IsLineFlow.exists_move_halfPlane`
* `StatementNotions.OpenModuli.IsLineFlow.exists_move_cylinder`
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- A smooth flow of the line, increasing at each time and fixed outside `[l, r]`. -/
structure IsLineFlow (l r : ℝ) (Θ : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ p.1 p.2
  zero : ∀ x, Θ 0 x = x
  add : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)
  eq_self : ∀ t, ∀ x ∉ Icc l r, Θ t x = x
  strictMono : ∀ t, StrictMono (Θ t)

/-- A flow that is fixed up to `a` and from `R` on carries `b` below `s` in time `1`. -/
theorem exists_isLineFlow {a s b R : ℝ} (has : a < s) (hsb : s ≤ b) (hbR : b < R) :
    ∃ (l r : ℝ) (Θ : ℝ → ℝ → ℝ), a < l ∧ r < R ∧ IsLineFlow l r Θ ∧
      (∀ t, 0 ≤ t → ∀ x ∈ Icc s b, Θ t x ≤ x) ∧ Θ 1 b < s := by
  obtain ⟨r, hr, hrR⟩ := exists_between hbR
  obtain ⟨c, hac, hcs⟩ := exists_between has
  obtain ⟨l, hal, hlc⟩ := exists_between hac
  obtain ⟨T, hT⟩ := exists_nat_gt ((b - c) / (s - c))
  obtain ⟨Θ, hΘ, hΘ0, hadd, hfix, hmono, hexp⟩ :=
    StableMappingClass.EarleEells.exists_squeeze (l := l) (A := c) (c := c) (B := b) (r := r)
      hlc le_rfl (by linarith) hr
  refine ⟨l, r, fun t => Θ (T * t), hal, hrR,
    ⟨hΘ.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T * p.1, p.2)), fun x => ?_,
      fun s t x => ?_, fun t => hfix _, fun t => hmono _⟩, fun t ht x hx => ?_, ?_⟩
  · rw [mul_zero, hΘ0]
  · rw [mul_add, hadd]
  · have h1 : Real.exp (-(T * t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h2 := hexp (T * t) x (by positivity) ⟨hcs.le.trans hx.1, hx.2⟩
    have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hcs.le.trans hx.1))
    show Θ (T * t) x ≤ x
    linarith
  · show Θ (T * 1) b < s
    rw [mul_one, hexp _ _ (by positivity) ⟨by linarith, le_rfl⟩]
    have h1 : (b - c) * Real.exp (-T) < s - c := by
      rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
      rw [div_lt_iff₀' (by linarith)] at hT
      nlinarith [Real.add_one_le_exp (T : ℝ)]
    linarith

/-- A flow of the line acts on the norms of vectors. -/
def radialFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Θ : ℝ → ℝ → ℝ) (t : ℝ)
    (x : E) : E :=
  (Θ t ‖x‖ / ‖x‖) • x

namespace IsLineFlow

variable {l r : ℝ} {Θ : ℝ → ℝ → ℝ}

/-- The flow is undone by the flow in the other direction. -/
theorem neg_apply (h : IsLineFlow l r Θ) (t x : ℝ) : Θ (-t) (Θ t x) = x := by
  rw [← h.add, neg_add_cancel, h.zero]

/-- The points before `l` stay. -/
theorem eq_of_lt (h : IsLineFlow l r Θ) (t : ℝ) {x : ℝ} (hx : x < l) : Θ t x = x :=
  h.eq_self t x fun h' => hx.not_ge h'.1

/-- If the origin stays, nonnegative numbers stay nonnegative. -/
theorem nonneg (h : IsLineFlow l r Θ) (hl : 0 < l) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Θ t x :=
  (h.eq_of_lt t hl).symm.trans_le ((h.strictMono t).monotone hx)

section Radial

variable {E : Type*} [NormedAddCommGroup E]

/-- The norms follow the flow. -/
theorem norm_radialFlow [NormedSpace ℝ E] (h : IsLineFlow l r Θ) (hl : 0 < l) (t : ℝ) (x : E) :
    ‖radialFlow Θ t x‖ = Θ t ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialFlow, h.eq_of_lt t hl]
  · rw [radialFlow, norm_smul, Real.norm_of_nonneg (div_nonneg (h.nonneg hl _ (norm_nonneg x))
      (norm_nonneg x)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]

/-- The vectors whose norm stays are fixed. -/
theorem radialFlow_eq_self [NormedSpace ℝ E] {t : ℝ} {x : E} (h : Θ t ‖x‖ = ‖x‖) :
    radialFlow Θ t x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact smul_zero _
  · rw [radialFlow, h, div_self (norm_ne_zero_iff.2 hx), one_smul]

/-- The action on vectors is a flow. -/
theorem radialFlow_add [NormedSpace ℝ E] (h : IsLineFlow l r Θ) (hl : 0 < l) (s t : ℝ) (x : E) :
    radialFlow Θ s (radialFlow Θ t x) = radialFlow Θ (s + t) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialFlow]
  have h1 : Θ t ‖x‖ ≠ 0 := ((h.eq_of_lt t hl).symm.trans_lt
    (h.strictMono t (norm_pos_iff.2 hx))).ne'
  rw [radialFlow, h.norm_radialFlow hl, ← h.add]
  simp only [radialFlow, smul_smul]
  rw [div_mul_div_cancel₀ h1]

/-- The action on vectors is smooth. -/
theorem contDiff_radialFlow [InnerProductSpace ℝ E] (h : IsLineFlow l r Θ) (hl : 0 < l) :
    ContDiff ℝ ∞ fun p : ℝ × E => radialFlow Θ p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.2 = 0
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ p' : ℝ × E in 𝓝 p, ‖p'.2‖ < l :=
      continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simpa [hp] using hl)
    filter_upwards [h1] with p' hp'
    exact radialFlow_eq_self (h.eq_of_lt _ hp')
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E => ‖p.2‖) p :=
      (contDiffAt_norm ℝ hp).comp p contDiffAt_snd
    exact ((h.contDiff.contDiffAt.comp p (contDiffAt_fst.prodMk h1)).div h1
      (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd

end Radial

/-- The flow acts on the norms of the points of the half plane. -/
theorem exists_move_halfPlane (h : IsLineFlow l r Θ) (hl : 0 < l) :
    ∃ f : Move (𝓡∂ 2) ℝ (EuclideanHalfSpace 2), (∀ t z, ‖(f.toFun (t, z)).1‖ = Θ t ‖z.1‖) ∧
      ∀ t z, Θ t ‖z.1‖ = ‖z.1‖ → f.toFun (t, z) = z := by
  have hs : ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        fun q : ℝ × EuclideanSpace ℝ (Fin 2) => radialFlow Θ (σ q.1) q.2 := fun σ hσ => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((h.contDiff_radialFlow hl).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
  let F : Move 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun q => radialFlow Θ q.1 q.2
      invFun := fun q => radialFlow Θ (-q.1) q.2
      contMDiff_toFun := hs _ contDiff_id
      contMDiff_invFun := hs _ contDiff_neg
      left_inv := fun t x => by
        rw [h.radialFlow_add hl, neg_add_cancel]
        exact radialFlow_eq_self (h.zero _)
      right_inv := fun t x => by
        rw [h.radialFlow_add hl, add_neg_cancel]
        exact radialFlow_eq_self (h.zero _)
      exists_support := ⟨_, isCompact_closedBall 0 r, fun t x hx =>
        radialFlow_eq_self (h.eq_self _ _ fun h' => hx (mem_closedBall_zero_iff.2 h'.2))⟩ }
  obtain ⟨f, hf⟩ := exists_halfPlane_move F fun t x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨1, one_pos, (smul_zero _).trans (smul_zero _).symm⟩
    · exact ⟨_, div_pos ((h.eq_of_lt t hl).symm.trans_lt (h.strictMono t (norm_pos_iff.2 hx)))
        (norm_pos_iff.2 hx), rfl⟩
  exact ⟨f, fun t z => (congrArg norm (hf t z)).trans (h.norm_radialFlow hl t z.1),
    fun t z hz => Subtype.ext ((hf t z).trans (radialFlow_eq_self hz))⟩

/-- The flow acts on the heights of the points of the half-open cylinder. -/
theorem exists_move_cylinder (h : IsLineFlow l r Θ) (hl : 0 < l) :
    ∃ f : Move ((𝓡∂ 1).prod (𝓡 1)) ℝ (EuclideanHalfSpace 1 × Circle),
      ∀ t z, f.toFun (t, z) = (halfLineMk (Θ t (halfLineCoord z.1)), z.2) := by
  have hs : ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞
        fun q : ℝ × (EuclideanHalfSpace 1 × Circle) =>
          ((halfLineMk (Θ (σ q.1) (halfLineCoord q.2.1)), q.2.2) :
            EuclideanHalfSpace 1 × Circle) := fun σ hσ =>
    (contMDiff_halfLineMk_comp (f := fun q : ℝ × (EuclideanHalfSpace 1 × Circle) =>
      Θ (σ q.1) (halfLineCoord q.2.1)) (h.contDiff.contMDiff.comp
        ((hσ.contMDiff.comp contMDiff_fst).prodMk_space
          (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd))))
      fun q => h.nonneg hl _ (halfLineCoord_nonneg _)).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hinv : ∀ s t (z : EuclideanHalfSpace 1 × Circle), s + t = 0 →
      ((halfLineMk (Θ s (halfLineCoord (halfLineMk (Θ t (halfLineCoord z.1))))), z.2) :
        EuclideanHalfSpace 1 × Circle) = z := fun s t z hst => by
    rw [halfLineCoord_mk_of_nonneg (h.nonneg hl _ (halfLineCoord_nonneg _)), ← h.add, hst, h.zero,
      halfLineMk_coord]
  exact ⟨
    { toFun := fun q => (halfLineMk (Θ q.1 (halfLineCoord q.2.1)), q.2.2)
      invFun := fun q => (halfLineMk (Θ (-q.1) (halfLineCoord q.2.1)), q.2.2)
      contMDiff_toFun := hs _ contDiff_id
      contMDiff_invFun := hs _ contDiff_neg
      left_inv := fun t z => hinv _ _ z (neg_add_cancel t)
      right_inv := fun t z => hinv _ _ z (add_neg_cancel t)
      exists_support := ⟨_, (isCompact_halfLineCoord_le r).prod isCompact_univ, fun t z hz => by
        refine Prod.ext ?_ rfl
        show halfLineMk (Θ t (halfLineCoord z.1)) = z.1
        rw [h.eq_self t _ fun h' => hz ⟨h'.2, mem_univ _⟩, halfLineMk_coord]⟩ }, fun _ _ => rfl⟩

end IsLineFlow

end StatementNotions.OpenModuli
