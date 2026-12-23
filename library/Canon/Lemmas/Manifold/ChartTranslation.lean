/-
Translations read in a parametrised ball, and families of diffeomorphisms corrected by them.
-/
import Canon.Lemmas.Analysis.BumpTranslation
import Canon.Lemmas.Manifold.ChartImplant
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Translations in a chart

Let `χ` parametrise an open subset of a manifold by a whole vector space.  The translations by
bounded vectors, cut off far away and read through `χ`, are a smooth family of diffeomorphisms.
A smooth family of diffeomorphisms from the identity which keeps one point inside a bounded part
of the parametrised set becomes, when corrected by these translations, a family which fixes the
point `χ 0`.

## Main results

* `Manifold.exists_supported_chartTranslations`: the translations, with compact support.
* `Manifold.exists_chartTranslations`: the translations.
* `Manifold.exists_family_fixing`: the corrected family.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {χ : E' → M}

/-- An injective local diffeomorphism has a left inverse which is smooth on the image. -/
theorem contMDiffAt_invFun_of_isLocalDiffeomorph (hχ : IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ χ)
    (hinj : Injective χ) {x : M} (hx : x ∈ range χ) :
    ContMDiffAt I 𝓘(ℝ, E') ∞ (invFun χ) x := by
  obtain ⟨q, rfl⟩ := hx
  refine (hχ q).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(hχ q).localInverse_eventuallyEq_right] with x hx
  replace hx : χ ((hχ q).localInverse x) = x := hx
  exact (congrArg (invFun χ) hx.symm).trans (leftInverse_invFun hinj _)

/-- **Translations in a chart.** There is a smooth family of diffeomorphisms, the identity at the
vector zero and outside a compact set, which translate the image of a given ball by the vectors of
the ball. -/
theorem exists_supported_chartTranslations [FiniteDimensional ℝ E'] [T2Space M]
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ χ) (hinj : Injective χ) (R : ℝ) :
    ∃ T : E' → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, E').prod I) I ∞ (fun p : E' × M => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
        (∀ v, ‖v‖ ≤ R → ∀ q, ‖q‖ ≤ R → T v (χ q) = χ (q + v)) ∧
          ∃ S : Set M, IsCompact S ∧ ∀ v, ∀ x ∉ S, T v x = x := by
  obtain ⟨ε, T, hε, hT, hT', hid, htr, h0⟩ :=
    BumpTranslation.exists_family (0 : E') one_pos
  set l := |R| / min 1 ε + 1 with hldef
  have hl : 0 < l := by positivity
  have hsmall : ∀ v : E', ‖v‖ ≤ R → ‖l⁻¹ • v‖ ≤ min 1 ε := fun v hv => by
    have hmin : 0 < min 1 ε := lt_min one_pos hε
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl]
    calc ‖v‖ ≤ |R| := hv.trans (le_abs_self R)
      _ = |R| / min 1 ε * min 1 ε := (div_mul_cancel₀ _ hmin.ne').symm
      _ ≤ l * min 1 ε := by gcongr; linarith
  have hfix : ∀ v q : E', q ∉ closedBall (0 : E') (2 * l) → l • T (l⁻¹ • v) (l⁻¹ • q) = q :=
    fun v q hq => by
      rw [hid _ _ fun hm => hq ?_, smul_inv_smul₀ hl.ne']
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hl.le,
        inv_mul_lt_iff₀ hl, mul_one] at hm
      exact mem_closedBall_zero_iff.2 (by linarith)
  obtain ⟨φ, hφ, hφv⟩ := exists_diffeomorph_implant (I := I) (g := invFun χ) hχ.contMDiff
    hχ.isOpen_range (leftInverse_invFun hinj)
    (fun x hx => contMDiffAt_invFun_of_isLocalDiffeomorph hχ hinj hx)
    (isCompact_closedBall (0 : E') (2 * l))
    (h := fun p : E' × E' => l • T (l⁻¹ • p.1) (l⁻¹ • p.2))
    (contDiff_const.smul (hT.comp ((contDiff_const.smul contDiff_fst).prodMk
      (contDiff_const.smul contDiff_snd)))) hfix
    (fun v => ⟨fun q => l • (T (l⁻¹ • v)).symm (l⁻¹ • q),
      contDiff_const.smul (hT'.comp (contDiff_const.prodMk (contDiff_const.smul contDiff_id))),
      fun q => by simp [inv_smul_smul₀ hl.ne', smul_inv_smul₀ hl.ne'],
      fun q => by simp [inv_smul_smul₀ hl.ne', smul_inv_smul₀ hl.ne']⟩)
  refine ⟨φ, hφ, fun x => ?_, fun v hv q hq => ?_, χ '' closedBall 0 (2 * l),
    (isCompact_closedBall _ _).image hχ.contMDiff.continuous, fun v x hx => ?_⟩
  · rw [hφv]
    by_cases hx : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hx
      simp [implant_apply (leftInverse_invFun hinj), h0, smul_inv_smul₀ hl.ne']
    · exact implant_of_notMem _ hx
  · rw [hφv, implant_apply (leftInverse_invFun hinj)]
    rw [htr _ ((hsmall v hv).trans (min_le_right _ _)) _
      (mem_closedBall_zero_iff.2 ((hsmall q hq).trans (min_le_left _ _))), ← smul_add,
      smul_inv_smul₀ hl.ne']
  · rw [hφv]
    by_cases hxr : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hxr
      rw [implant_apply (leftInverse_invFun hinj), hfix v q fun hq => hx ⟨q, hq, rfl⟩]
    · exact implant_of_notMem _ hxr

/-- Translations in a chart, without regard to the compact set outside which they are the
identity. -/
theorem exists_chartTranslations [FiniteDimensional ℝ E'] [T2Space M]
    (hχ : IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ χ) (hinj : Injective χ) (R : ℝ) :
    ∃ T : E' → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, E').prod I) I ∞ (fun p : E' × M => T p.1 p.2) ∧ (∀ x, T 0 x = x) ∧
        ∀ v, ‖v‖ ≤ R → ∀ q, ‖q‖ ≤ R → T v (χ q) = χ (q + v) :=
  let ⟨T, hT, hT0, hTq, _⟩ := exists_supported_chartTranslations hχ hinj R
  ⟨T, hT, hT0, hTq⟩

/-- **A family corrected to fix a point.** A smooth family from the identity which keeps the point
`p` in the image of a ball becomes, composed with translations of the chart, one fixing `χ 0`.
The corrected end is the end conjugated by the translations which carry the two places of `p` to
`χ 0`. -/
theorem exists_family_fixing (hχ : IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ χ) (hinj : Injective χ)
    {T : E' → M ≃ₘ⟮I, I⟯ M} (hT : ContMDiff (𝓘(ℝ, E').prod I) I ∞ fun p : E' × M => T p.1 p.2)
    {R : ℝ} (hTR : ∀ v, ‖v‖ ≤ R → ∀ q, ‖q‖ ≤ R → T v (χ q) = χ (q + v))
    {Ψ : ℝ → M ≃ₘ⟮I, I⟯ M} (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Ψ p.1 p.2)
    (h0 : ∀ x, Ψ 0 x = x) {p : M} (hp : ∀ t, Ψ t p ∈ χ '' closedBall 0 R) :
    ∃ Ψ' : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Ψ' q.1 q.2) ∧ (∀ x, Ψ' 0 x = x) ∧
        (∀ t, Ψ' t (χ 0) = χ 0) ∧
        ∀ x, Ψ' 1 (T (-invFun χ p) x) = T (-invFun χ (Ψ 1 p)) (Ψ 1 x) := by
  have hinv := leftInverse_invFun hinj
  have hto : ∀ y ∈ χ '' closedBall 0 R, T (-invFun χ y) y = χ 0 := by
    rintro - ⟨q, hq, rfl⟩
    rw [mem_closedBall_zero_iff] at hq
    rw [hinv q, hTR _ (by rwa [norm_neg]) q hq, add_neg_cancel]
  have hp0 : p ∈ χ '' closedBall 0 R := by simpa [h0] using hp 0
  refine ⟨fun t => ((T (-invFun χ p)).symm.trans (Ψ t)).trans (T (-invFun χ (Ψ t p))),
    ?_, fun x => ?_, fun t => ?_, fun x => ?_⟩
  · have hc : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E') ∞
        fun q : ℝ × M => -invFun χ (Ψ q.1 p) := by
      intro q
      have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => Ψ q.1 p :=
        hΨ.comp (contMDiff_fst.prodMk contMDiff_const)
      have h₂ : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E') ∞
          (fun q : ℝ × M => invFun χ (Ψ q.1 p)) q :=
        (contMDiffAt_invFun_of_isLocalDiffeomorph hχ hinj
          (image_subset_range _ _ (hp q.1))).comp q (f := fun q : ℝ × M => Ψ q.1 p) (h₁ q)
      exact contDiff_neg.contMDiff.contMDiffAt.comp q h₂
    exact hT.comp (hc.prodMk (hΨ.comp (contMDiff_fst.prodMk
      ((T (-invFun χ p)).symm.contMDiff.comp contMDiff_snd))))
  · show T (-invFun χ (Ψ 0 p)) (Ψ 0 ((T (-invFun χ p)).symm x)) = x
    rw [h0, h0, Diffeomorph.apply_symm_apply]
  · show T (-invFun χ (Ψ t p)) (Ψ t ((T (-invFun χ p)).symm (χ 0))) = χ 0
    rw [← hto p hp0, Diffeomorph.symm_apply_apply, hto p hp0]
    exact hto _ (hp t)
  · show T (-invFun χ (Ψ 1 p)) (Ψ 1 ((T (-invFun χ p)).symm (T (-invFun χ p) x))) = _
    rw [Diffeomorph.symm_apply_apply]

end Manifold

end
