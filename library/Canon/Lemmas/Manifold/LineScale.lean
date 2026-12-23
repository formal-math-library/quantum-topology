/-
Scalings of the normal coordinate of a hyperplane with support in a thin slab.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Scaling along a line

The maps `u ↦ u (1 - b χ u)` of the line, `b ∈ [0, 1)`, for an even cut-off function `χ` which
decreases away from `0`, are diffeomorphisms with derivative `1 - b` at `0`.  A quotient of two of
them has any prescribed positive derivative there, so on a product with a line there is a family
which moves only along the lines, fixes the hyperplane and scales the normal vectors over a
compact set by a given positive function.

## Main results

* `Manifold.exists_supportedFamily_flatten`: the maps of the line.
* `Manifold.exists_supportedFamily_scaleNormal`: the family on the product.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

/-- **Flattenings of the line**: a family supported in a given interval about `0` whose stage `p`
fixes `0` and has the derivative `1 / (1 + p²)` there. -/
theorem exists_supportedFamily_flatten {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : ℝ → ℝ → ℝ, IsSupportedFamily (Ioo (-ε) ε) Φ ∧
      ∀ p, Φ p 0 = 0 ∧ HasDerivAt (Φ p) (1 / (1 + p ^ 2)) 0 := by
  set a := ε / 2 with ha
  have ha0 : 0 < a := half_pos hε
  let σ : ℝ → ℝ := Real.smoothTransition
  let χ : ℝ → ℝ := fun u => σ (2 - 2 * u ^ 2 / a ^ 2)
  let b : ℝ → ℝ := fun p => p ^ 2 / (1 + p ^ 2)
  let h : ℝ → ℝ → ℝ := fun p u => u * (1 - b p * χ u)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hχ : ContDiff ℝ ∞ χ :=
    hσ.comp (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const _))
  have hb : ∀ p, b p ∈ Ico (0 : ℝ) 1 := fun p =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (lt_add_of_pos_left _ zero_lt_one)⟩
  have hbs : ContDiff ℝ ∞ b :=
    (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun p =>
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg p)).ne'
  have hs : ContDiff ℝ ∞ (uncurry h) :=
    contDiff_snd.mul (contDiff_const.sub ((hbs.comp contDiff_fst).mul (hχ.comp contDiff_snd)))
  have hχ' : ∀ u, u * deriv χ u ≤ 0 := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => 2 - 2 * u ^ 2 / a ^ 2) (-(4 * u / a ^ 2)) u := by
      refine ((((hasDerivAt_pow 2 u).const_mul 2).div_const (a ^ 2)).const_sub 2).congr_deriv ?_
      norm_num
      ring
    have h2 : HasDerivAt χ (deriv σ (2 - 2 * u ^ 2 / a ^ 2) * -(4 * u / a ^ 2)) u :=
      ((hσ.differentiable (by simp)) _).hasDerivAt.comp u h1
    rw [h2.deriv]
    have h3 : 0 ≤ deriv σ (2 - 2 * u ^ 2 / a ^ 2) := Real.smoothTransition.monotone.deriv_nonneg
    have h4 : 0 ≤ deriv σ (2 - 2 * u ^ 2 / a ^ 2) * (4 * (u * u) / a ^ 2) := by
      have := mul_self_nonneg u
      positivity
    calc u * (deriv σ (2 - 2 * u ^ 2 / a ^ 2) * -(4 * u / a ^ 2))
        = -(deriv σ (2 - 2 * u ^ 2 / a ^ 2) * (4 * (u * u) / a ^ 2)) := by ring
      _ ≤ 0 := neg_nonpos.2 h4
  have hd : ∀ p u, HasDerivAt (h p) (1 - b p * (χ u + u * deriv χ u)) u := fun p u => by
    have h1 := (hasDerivAt_id u).mul
      ((((hχ.differentiable (by simp)) u).hasDerivAt.const_mul (b p)).const_sub 1)
    refine h1.congr_deriv ?_
    simp
    ring
  have hpos : ∀ p u, 0 < 1 - b p * (χ u + u * deriv χ u) := fun p u => by
    have h1 : χ u + u * deriv χ u ≤ 1 := by
      have : χ u ≤ 1 := Real.smoothTransition.le_one _
      exact add_le_of_le_of_nonpos this (hχ' u)
    obtain ⟨h2, h3⟩ := hb p
    exact sub_pos.2 ((mul_le_of_le_one_right h2 h1).trans_lt h3)
  have hfix : ∀ p u, u ∉ Icc (-a) a → h p u = u := fun p u hu => by
    have h1 : a ^ 2 < u ^ 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu | hu <;> nlinarith
    have h2 : 2 - 2 * u ^ 2 / a ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1.le zero_le_two
    simp [h, χ, σ, Real.smoothTransition.zero_of_nonpos h2]
  have hbij : ∀ p, Bijective (h p) := fun p => by
    refine ⟨(strictMono_of_hasDerivAt_pos (hd p) (hpos p)).injective,
      (continuous_iff_continuousAt.2 fun u => (hd p u).continuousAt).surjective ?_ ?_⟩
    · exact tendsto_id.congr' ((eventually_gt_atTop a).mono fun u hu =>
        (hfix p u fun hm => hu.not_ge hm.2).symm)
    · exact tendsto_id.congr' ((eventually_lt_atBot (-a)).mono fun u hu =>
        (hfix p u fun hm => hu.not_ge hm.1).symm)
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hs hbij fun p u =>
    ⟨_, (hd p u).hasFDerivAt_equiv (hpos p u).ne'⟩
  let k : ℝ → ℝ → ℝ := fun p u => (G.symm (p, u)).2
  have hks : ContDiff ℝ ∞ (uncurry k) := by
    obtain ⟨g', hg', hgs'⟩ : ∃ g', (G.symm : ℝ × ℝ → ℝ × ℝ) = g' ∧
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ g' :=
      ⟨_, rfl, G.symm.contMDiff⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff, ← hg'] at hgs'
    exact contDiff_snd.comp hgs'
  have hkh : ∀ p u, k p (h p u) = u := fun p u => by
    show (G.symm (p, h p u)).2 = u
    rw [← hG p u, Diffeomorph.symm_apply_apply]
  refine ⟨h, ⟨hs, fun u => by simp [h, b], ⟨k, hks, fun p u => ⟨hkh p u, ?_⟩⟩, Icc (-a) a,
    isCompact_Icc, fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩, hfix⟩, fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := (hbij p).2 u
    rw [hkh]
  · simp [h]
  · refine (hd p 0).congr_deriv ?_
    have hp : (1 + p ^ 2) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg p)).ne'
    rw [show χ 0 = 1 from Real.smoothTransition.one_of_one_le (by norm_num)]
    simp only [b, zero_mul, add_zero, mul_one]
    field_simp
    exact add_sub_cancel_right _ _

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Scaling of the normal vectors of a hyperplane.**  In linear coordinates `(x, u)` the family
changes only `u`, stays in a slab `|u| < ε` and at time `1` multiplies the normal vectors at the
points `(x, 0)`, `x ∈ K`, by `a x`. -/
theorem exists_supportedFamily_scaleNormal (e : (A × ℝ) ≃L[ℝ] E) {K V : Set A} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) {a : A → ℝ} (ha : ContDiffOn ℝ ∞ a V) (ha0 : ∀ x ∈ V, 0 < a x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily (e '' (V ×ˢ Ioo (-ε) ε)) Θ ∧
      (∀ t y, (e.symm (Θ t y)).1 = (e.symm y).1) ∧ (∀ t x, Θ t (e (x, 0)) = e (x, 0)) ∧
      ∀ x ∈ K, ∀ v c, fderiv ℝ (Θ 1) (e (x, 0)) (e (v, c)) = e (v, a x * c) := by
  by_contra hG
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCV, hχ0⟩ := exists_contDiff_eq_one_near hK hV hKV
  -- the two times
  let β : (A → ℝ) → A → ℝ := fun f x => χ x * Real.sqrt (f x)
  have hβ : ∀ {f : A → ℝ}, ContDiffOn ℝ ∞ f V → (∀ x ∈ V, 0 < f x) →
      ContDiff ℝ ∞ (β f) ∧ ∀ x ∉ C, β f x = 0 := fun {f} hf hf0 => by
    refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => by simp [β, hχ0 x hx]⟩
    by_cases hx : x ∈ V
    · exact hχ.contDiffAt.mul ((hf.contDiffAt (hV.mem_nhds hx)).sqrt (hf0 x hx).ne')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun hm => hx (hCV hm)] with y hy
      simp [β, hχ0 y hy]
  obtain ⟨hβ₁, hβ₁0⟩ := hβ (f := fun x => (a x)⁻¹) (ha.inv fun x hx => (ha0 x hx).ne')
    fun x hx => inv_pos.2 (ha0 x hx)
  obtain ⟨hβ₂, hβ₂0⟩ := hβ ha ha0
  obtain ⟨Φ, hΦ, hΦ0⟩ := exists_supportedFamily_flatten hε
  have h₁ := hΦ.fibre_snd hβ₁ hC hCV hβ₁0
  obtain ⟨Θ₂, h₂, hinv⟩ := (hΦ.fibre_snd hβ₂ hC hCV hβ₂0).exists_inverse
  let Ψ : ℝ → A × ℝ → A × ℝ := fun t p => Θ₂ t (p.1, Φ (t * β (fun x => (a x)⁻¹) p.1) p.2)
  have hΨ : IsSupportedFamily (V ×ˢ Ioo (-ε) ε) Ψ := h₂.comp h₁
  have h2fst : ∀ t p, (Θ₂ t p).1 = p.1 := fun t p => (congrArg Prod.fst (hinv t p).2 :)
  have h2fix : ∀ t x, Θ₂ t (x, 0) = (x, 0) := fun t x => by
    have h := (hinv t (x, 0)).1
    simpa [(hΦ0 _).1] using h
  have hfix : ∀ t x, Ψ t (x, 0) = (x, 0) := fun t x => by
    simp [Ψ, (hΦ0 _).1, h2fix]
  have hder : ∀ {β' : A → ℝ}, ContDiff ℝ ∞ β' → ∀ x v c,
      fderiv ℝ (fun p : A × ℝ => (p.1, Φ (1 * β' p.1) p.2)) (x, 0) (v, c) =
        (v, 1 / (1 + β' x ^ 2) * c) := fun {β'} hβ' x v c => by
    have hd : HasFDerivAt (uncurry Φ) (fderiv ℝ (uncurry Φ) (β' x, 0)) (β' x, 0) :=
      ((hΦ.1.differentiable (by simp)) _).hasFDerivAt
    have hp : fderiv ℝ (uncurry Φ) (β' x, 0) (1, 0) = 0 :=
      (hd.comp_hasDerivAt_of_eq (f := fun p : ℝ => (p, (0 : ℝ))) (β' x)
        (HasDerivAt.prodMk (hasDerivAt_id (β' x)) (hasDerivAt_const (β' x) (0 : ℝ)))
        rfl).unique ((hasDerivAt_const (β' x) (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun p => show uncurry Φ (p, 0) = 0 from (hΦ0 p).1))
    have hu : fderiv ℝ (uncurry Φ) (β' x, 0) (0, 1) = 1 / (1 + β' x ^ 2) :=
      (hd.comp_hasDerivAt_of_eq (f := fun u : ℝ => (β' x, u)) (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (β' x)) (hasDerivAt_id (0 : ℝ)))
        rfl).unique (hΦ0 _).2
    have hb := (hβ'.differentiable (by simp) x).hasFDerivAt
    have hin : HasFDerivAt (fun p : A × ℝ => (1 * β' p.1, p.2))
        (((fderiv ℝ β' x).comp (ContinuousLinearMap.fst ℝ A ℝ)).prod
          (ContinuousLinearMap.snd ℝ A ℝ)) (x, 0) := by
      refine ((hb.comp (x, (0 : ℝ)) hasFDerivAt_fst).prodMk hasFDerivAt_snd).congr_of_eventuallyEq
        (Eventually.of_forall fun p => ?_)
      simp
    have hd' : HasFDerivAt (uncurry Φ) (fderiv ℝ (uncurry Φ) (β' x, 0))
        ((fun p : A × ℝ => (1 * β' p.1, p.2)) (x, 0)) := by simpa only [one_mul] using hd
    have h : HasFDerivAt (fun p : A × ℝ => (p.1, Φ (1 * β' p.1) p.2)) _ (x, (0 : ℝ)) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ)))).prodMk
        (HasFDerivAt.comp (g := uncurry Φ) (f := fun p : A × ℝ => (1 * β' p.1, p.2))
          (x, (0 : ℝ)) hd' hin)
    rw [h.fderiv]
    refine Prod.ext rfl ?_
    show fderiv ℝ (uncurry Φ) (β' x, 0) (fderiv ℝ β' x v, c) = _
    rw [show ((fderiv ℝ β' x v, c) : ℝ × ℝ) = fderiv ℝ β' x v • (1, 0) + c • (0, 1) by simp,
      map_add, map_smul, map_smul, hp, hu]
    simp [mul_comm]
  have hΨd : ∀ x ∈ K, ∀ v c, fderiv ℝ (Ψ 1) (x, 0) (v, c) = (v, a x * c) := fun x hx v c => by
    have hc : χ x = 1 := (eventually_nhdsSet_iff_forall.1 hχ1 x hx).self_of_nhds
    have hax := ha0 x (hKV hx)
    have d1 := (h₁.contDiff 1).differentiable (by simp) (x, 0)
    have d2 := (h₂.contDiff 1).differentiable (by simp)
    rw [show Ψ 1 = Θ₂ 1 ∘ fun p : A × ℝ => (p.1, Φ (1 * β (fun x => (a x)⁻¹) p.1) p.2) from rfl,
      fderiv_comp (x, (0 : ℝ)) (d2 _) d1, ContinuousLinearMap.comp_apply, hder hβ₁]
    simp only [(hΦ0 _).1]
    have hb := fderiv_comp (x, (0 : ℝ))
      (d2 ((fun p : A × ℝ => (p.1, Φ (1 * β a p.1) p.2)) (x, 0)))
      (((hΦ.fibre_snd hβ₂ hC hCV hβ₂0).contDiff 1).differentiable (by simp) (x, 0))
    rw [show Θ₂ 1 ∘ (fun p : A × ℝ => (p.1, Φ (1 * β a p.1) p.2)) = id from
      funext fun p => (hinv 1 p).1, fderiv_id] at hb
    simp only [(hΦ0 _).1] at hb
    have key := congrArg (fun D => D (v, a x * c)) hb
    simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.comp_apply, hder hβ₂] at key
    have e : 1 / (1 + β a x ^ 2) * (a x * c) =
        1 / (1 + β (fun x => (a x)⁻¹) x ^ 2) * c := by
      simp only [β, hc, one_mul, Real.sq_sqrt hax.le, Real.sq_sqrt (inv_pos.2 hax).le]
      field_simp
      ring
    rw [← e]
    exact key.symm
  -- in the linear coordinates
  obtain ⟨Ψ', hΨ', hΨi⟩ := hΨ.exists_inverse
  obtain ⟨-, -, -, C', hC', hC'V, hid⟩ := id hΨ
  refine hG ⟨fun t y => e (Ψ t (e.symm y)), ⟨?_, fun y => by simp [hΨ.2.1], ⟨fun t y =>
    e (Ψ' t (e.symm y)), ?_, fun t y => by simp [(hΨi _ _).1, (hΨi _ _).2]⟩, e '' C',
    hC'.image e.continuous, image_mono hC'V, fun t y hy => ?_⟩, fun t y => ?_, fun t x => ?_,
    fun x hx v c => ?_⟩
  · exact e.contDiff.comp (hΨ.1.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
  · exact e.contDiff.comp (hΨ'.1.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
  · show e (Ψ t (e.symm y)) = y
    rw [hid t _ fun hm => hy ⟨_, hm, e.apply_symm_apply y⟩, e.apply_symm_apply]
  · simp [Ψ, h2fst]
  · simp [hfix]
  · have h := (e.hasFDerivAt.comp (e (x, (0 : ℝ)))
      ((((hΨ.contDiff 1).differentiable (by simp)) _).hasFDerivAt.comp _
        (e.symm.hasFDerivAt (x := e (x, 0)))))
    show fderiv ℝ (e ∘ Ψ 1 ∘ e.symm) _ _ = _
    rw [h.fderiv]
    simp [hΨd x hx]

end Manifold
