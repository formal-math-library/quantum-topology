/-
The curve in which two transverse sheets cross, at nearby times.
-/
import Canon.Lemmas.SurfaceKnot.SheetAgree
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The curve in which two sheets cross

Two transverse sheets over one point of three-space cross at nearby times in a curve, which is
parametrised by the inner product with any vector transverse to both of them.

## Main definitions

* `SurfaceKnot.Family.DoubleLine`: the parametrised curves at nearby times.

## Main results

* `SurfaceKnot.Family.exists_doubleLine`: they exist.
* `SurfaceKnot.Family.DoubleLine.eventually_hasDerivAt`: they are differentiable along themselves,
  with tangents orthogonal to both normals.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

/-- Three-space has no non-zero vector orthogonal to three independent ones. -/
theorem eq_zero_of_inner_eq_zero {a b c d : E3} (h : det₃ a b c ≠ 0) (ha : ⟪a, d⟫ = 0)
    (hb : ⟪b, d⟫ = 0) (hc : ⟪c, d⟫ = 0) : d = 0 := by
  by_contra hd
  refine h (Matrix.exists_mulVec_eq_zero_iff.1
    ⟨⇑d, fun h0 => hd (WithLp.ofLp_injective 2 h0), ?_⟩)
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at ha hb hc
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A}

/-- The curve in which the sheets of `Sa` and `Sb` cross at nearby times, parametrised by the
inner product with `ξ`. -/
structure DoubleLine {t : ℝ} {a b : M} (Sa : e.SheetData t a) (Sb : e.SheetData t b) (ξ : E3) where
  /-- The point at a time and parameter. -/
  point : ℝ × ℝ → E3
  /-- The base point. -/
  point_self : point (t, ⟪ξ, e.shadow t a⟫) = e.shadow t a
  /-- It is continuous. -/
  point_continuous : ∀ᶠ q in 𝓝 (t, ⟪ξ, e.shadow t a⟫), ContinuousAt point q
  /-- It runs on both sheets with the given parameter. -/
  eventually_point : ∀ᶠ q in 𝓝 (t, ⟪ξ, e.shadow t a⟫), Sa.side (q.1, point q) = 0 ∧
    Sb.side (q.1, point q) = 0 ∧ ⟪ξ, point q⟫ = q.2
  /-- There are no other points on both sheets. -/
  eventually_unique : ∀ᶠ p in 𝓝 (t, e.shadow t a), Sa.side p = 0 → Sb.side p = 0 →
    point (p.1, ⟪ξ, p.2⟫) = p.2
  /-- At the base it is differentiable along itself, with tangent orthogonal to both normals. -/
  exists_hasDerivAt : ∃ v, HasDerivAt (fun u => point (t, u)) v ⟪ξ, e.shadow t a⟫ ∧
    ⟪e.normal t a, v⟫ = 0 ∧ ⟪e.normal t b, v⟫ = 0 ∧ ⟪ξ, v⟫ = 1

/-- Two sheets over one point cross in a curve that is transverse to the planes orthogonal to
`ξ`. -/
theorem exists_doubleLine {t : ℝ} {a b : M} (Sa : e.SheetData t a) (Sb : e.SheetData t b)
    (hab : e.shadow t b = e.shadow t a) {ξ : E3}
    (hdet : det₃ (e.normal t a) (e.normal t b) ξ ≠ 0) : Nonempty (DoubleLine Sa Sb ξ) := by
  obtain ⟨Da, ca, hca, hDa, hDaη⟩ := Sa.side_deriv
  obtain ⟨Db, cb, hcb, hDb, hDbη⟩ := Sb.side_deriv
  rw [hab] at hDb
  set x₀ := e.shadow t a
  let Ψ : ℝ × E3 → ℝ × ℝ × ℝ × ℝ := fun p => (p.1, Sa.side p, Sb.side p, ⟪ξ, p.2⟫)
  let L : (ℝ × E3) →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ E3).prod (Da.prod (Db.prod
      ((innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ ℝ E3))))
  have hΨ : HasStrictFDerivAt Ψ L (t, x₀) :=
    hasStrictFDerivAt_fst.prodMk (hDa.prodMk (hDb.prodMk
      ((innerSL ℝ ξ).comp (ContinuousLinearMap.snd ℝ ℝ E3)).hasStrictFDerivAt))
  have hinj : Function.Injective (L : ℝ × E3 →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨τ, η⟩ h
    simp only [ContinuousLinearMap.coe_coe, L, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', Prod.mk_eq_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', innerSL_apply_apply] at h
    obtain ⟨rfl, h1, h2, h3⟩ := h
    rw [hDaη, mul_eq_zero, or_iff_right hca.ne'] at h1
    rw [hDbη, mul_eq_zero, or_iff_right hcb.ne'] at h2
    rw [eq_zero_of_inner_eq_zero hdet h1 h2 h3]
    rfl
  have hdim : Module.finrank ℝ (ℝ × E3) = Module.finrank ℝ (ℝ × ℝ × ℝ × ℝ) := by simp
  let Φ : (ℝ × E3) ≃L[ℝ] ℝ × ℝ × ℝ × ℝ :=
    (LinearEquiv.ofBijective (L : ℝ × E3 →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        hinj⟩).toContinuousLinearEquiv
  have hΨ' : HasStrictFDerivAt Ψ (Φ : ℝ × E3 →L[ℝ] ℝ × ℝ × ℝ × ℝ) (t, x₀) := hΨ
  let ψ := hΨ'.localInverse Ψ Φ (t, x₀)
  have hΨ₀ : Ψ (t, x₀) = (t, 0, 0, ⟪ξ, x₀⟫) := by
    have h := Sb.side_self
    rw [hab] at h
    simp only [Ψ, Sa.side_self, x₀, h]
  have hψ : HasStrictFDerivAt ψ (Φ.symm : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × E3) (t, 0, 0, ⟪ξ, x₀⟫) := by
    rw [← hΨ₀]; exact hΨ'.to_localInverse
  have hψ₀ : ψ (t, 0, 0, ⟪ξ, x₀⟫) = (t, x₀) := by
    rw [← hΨ₀]; exact hΨ'.localInverse_apply_image
  let inc : ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun q => (q.1, 0, 0, q.2)
  have hinc : Continuous inc := by fun_prop
  have hincT : Tendsto inc (𝓝 (t, ⟪ξ, x₀⟫)) (𝓝 (t, 0, 0, ⟪ξ, x₀⟫)) := hinc.tendsto _
  have hψc : ∀ᶠ q in 𝓝 (t, ⟪ξ, x₀⟫), ContinuousAt (fun q => (ψ (inc q)).2) q := by
    have hsrc : (t, (0 : ℝ), (0 : ℝ), ⟪ξ, x₀⟫) ∈ (hΨ'.toOpenPartialHomeomorph Ψ).target := by
      rw [← hΨ₀]; exact hΨ'.image_mem_toOpenPartialHomeomorph_target
    filter_upwards [hincT ((hΨ'.toOpenPartialHomeomorph Ψ).open_target.mem_nhds hsrc)] with q hq
    exact continuousAt_snd.comp
      (((hΨ'.toOpenPartialHomeomorph Ψ).continuousAt_symm hq).comp hinc.continuousAt)
  have hpoint : ∀ᶠ q in 𝓝 (t, ⟪ξ, x₀⟫), Ψ (ψ (inc q)) = inc q := by
    have h := hΨ'.eventually_right_inverse
    rw [hΨ₀] at h
    exact hincT.eventually h
  refine ⟨{
    point := fun q => (ψ (inc q)).2
    point_self := by simp [inc, hψ₀, x₀]
    point_continuous := hψc
    eventually_point := hpoint.mono fun q hq => ?_
    eventually_unique := hΨ'.eventually_left_inverse.mono fun p hp h1 h2 => ?_
    exists_hasDerivAt := ?_ }⟩
  · obtain ⟨h1, h2, h3, h4⟩ : (ψ (inc q)).1 = q.1 ∧ Sa.side (ψ (inc q)) = 0 ∧
        Sb.side (ψ (inc q)) = 0 ∧ ⟪ξ, (ψ (inc q)).2⟫ = q.2 := by
      simpa [Ψ, inc, Prod.ext_iff] using hq
    have e1 : ((q.1, (ψ (inc q)).2) : ℝ × E3) = ψ (inc q) := Prod.ext h1.symm rfl
    rw [e1]
    exact ⟨h2, h3, h4⟩
  · show (ψ (inc (p.1, ⟪ξ, p.2⟫))).2 = p.2
    have e1 : inc (p.1, ⟪ξ, p.2⟫) = Ψ p := by simp [inc, Ψ, h1, h2]
    rw [e1]
    exact congrArg Prod.snd hp
  · have hincd : HasDerivAt (fun u : ℝ => ((t, 0, 0, u) : ℝ × ℝ × ℝ × ℝ)) (0, 0, 0, 1)
        ⟪ξ, x₀⟫ :=
      (hasDerivAt_const _ t).prodMk ((hasDerivAt_const _ 0).prodMk
        ((hasDerivAt_const _ 0).prodMk (hasDerivAt_id _)))
    have hd : HasDerivAt (fun u : ℝ => (ψ (t, 0, 0, u)).2) (Φ.symm (0, 0, 0, 1)).2 ⟪ξ, x₀⟫ :=
      (ContinuousLinearMap.snd ℝ ℝ E3).hasFDerivAt.comp_hasDerivAt
        (f := ψ ∘ fun u : ℝ => ((t, 0, 0, u) : ℝ × ℝ × ℝ × ℝ)) ⟪ξ, x₀⟫
        (hψ.hasFDerivAt.comp_hasDerivAt ⟪ξ, x₀⟫ hincd)
    refine ⟨_, hd, ?_⟩
    have h := Φ.apply_symm_apply (0, 0, 0, 1)
    set w := Φ.symm (0, 0, 0, 1)
    change L w = _ at h
    obtain ⟨h0, h1, h2, h3⟩ : w.1 = 0 ∧ Da w = 0 ∧ Db w = 0 ∧ ⟪ξ, w.2⟫ = 1 := by
      simpa [L, Prod.ext_iff] using h
    have e1 : w = (0, w.2) := Prod.ext h0 rfl
    rw [e1, hDaη, mul_eq_zero, or_iff_right hca.ne'] at h1
    rw [e1, hDbη, mul_eq_zero, or_iff_right hcb.ne'] at h2
    exact ⟨h1, h2, h3⟩

variable [CompactSpace M] [T2Space M] {t : ℝ} {a b : M} {Sa : e.SheetData t a}
  {Sb : e.SheetData t b} {ξ : E3}

/-- Near its base the curve is differentiable along itself, with tangent orthogonal to the normals
of both sheets and of inner product one with `ξ`. -/
theorem DoubleLine.eventually_hasDerivAt (L : DoubleLine Sa Sb ξ)
    (hab : e.shadow t b = e.shadow t a) (ha : e.IsImmersedAt t a) (hb : e.IsImmersedAt t b)
    (hdet : ∀ᶠ p : ℝ × M × M in 𝓝 (t, a, b),
      det₃ (e.normal p.1 p.2.1) (e.normal p.1 p.2.2) ξ ≠ 0) :
    ∀ᶠ q in 𝓝 (t, ⟪ξ, e.shadow t a⟫), ∃ v, HasDerivAt (fun u => L.point (q.1, u)) v q.2 ∧
      ⟪e.normal q.1 (Sa.point (q.1, L.point q)), v⟫ = 0 ∧
      ⟪e.normal q.1 (Sb.point (q.1, L.point q)), v⟫ = 0 ∧ ⟪ξ, v⟫ = 1 := by
  have hx : Tendsto (fun q => (q.1, L.point q)) (𝓝 (t, ⟪ξ, e.shadow t a⟫))
      (𝓝 (t, e.shadow t a)) := by
    have := (continuousAt_fst.prodMk L.point_continuous.self_of_nhds).tendsto
    rwa [L.point_self] at this
  have hpa : Tendsto (fun q => (q.1, Sa.point (q.1, L.point q))) (𝓝 (t, ⟪ξ, e.shadow t a⟫))
      (𝓝 (t, a)) := by
    have h := (continuousAt_fst.prodMk Sa.point_continuous).tendsto
    rw [Sa.point_self] at h
    exact h.comp hx
  have hpb : Tendsto (fun q => (q.1, Sb.point (q.1, L.point q))) (𝓝 (t, ⟪ξ, e.shadow t a⟫))
      (𝓝 (t, b)) := by
    have h := (continuousAt_fst.prodMk Sb.point_continuous).tendsto
    rw [Sb.point_self, hab] at h
    exact h.comp hx
  have hSb := Sb.eventually_shadow
  rw [hab] at hSb
  filter_upwards [hpa.eventually (Sa.eventually_agree ha), hpb.eventually (Sb.eventually_agree hb),
    hpa.eventually (eventually_isImmersedAt_prod ha),
    hpb.eventually (eventually_isImmersedAt_prod hb),
    L.eventually_point, L.point_continuous, hx.eventually Sa.eventually_shadow,
    hx.eventually hSb, ((continuous_fst.tendsto (t, ⟪ξ, e.shadow t a⟫)).prodMk_nhds
      ((hpa.snd_nhds).prodMk_nhds hpb.snd_nhds) :
        Tendsto (fun q => (q.1, Sa.point (q.1, L.point q), Sb.point (q.1, L.point q))) _ _).eventually
      hdet, hx.eventually L.eventually_unique.eventually_nhds]
    with ⟨τ, u⟩ hagA hagB himA himB hpt hcL hshA hshB hdet' huniq
  obtain ⟨Sa'⟩ := e.exists_sheetData himA
  obtain ⟨Sb'⟩ := e.exists_sheetData himB
  obtain ⟨h1, h2, h3⟩ := hpt
  have hsa : e.shadow τ (Sa.point (τ, L.point (τ, u))) = L.point (τ, u) := (hshA h1).1
  have hsb : e.shadow τ (Sb.point (τ, L.point (τ, u))) = L.point (τ, u) := (hshB h2).1
  obtain ⟨L'⟩ := exists_doubleLine Sa' Sb' (hsb.trans hsa.symm) hdet'
  obtain ⟨v, hv, hva, hvb, hvξ⟩ := L'.exists_hasDerivAt
  have hu : ⟪ξ, e.shadow τ (Sa.point (τ, L.point (τ, u)))⟫ = u := by rw [hsa]; exact h3
  rw [hu] at hv
  refine ⟨v, hv.congr_of_eventuallyEq ?_, hva, hvb, hvξ⟩
  have hin : Tendsto (fun u' : ℝ => (τ, u')) (𝓝 u) (𝓝 (τ, u)) := by
    exact tendsto_const_nhds.prodMk_nhds tendsto_id
  have hc' : Tendsto (fun u' => L'.point (τ, u')) (𝓝 u) (𝓝 (L.point (τ, u))) := by
    have h := L'.point_continuous.self_of_nhds.tendsto
    rw [L'.point_self, hu, hsa] at h
    exact h.comp hin
  have hA := hagA Sa'
  have hB := hagB Sb'
  rw [hsa] at hA
  rw [hsb] at hB
  have hpt' : ∀ᶠ u' in 𝓝 u, Sa'.side (τ, L'.point (τ, u')) = 0 ∧
      Sb'.side (τ, L'.point (τ, u')) = 0 ∧ ⟪ξ, L'.point (τ, u')⟫ = u' := by
    have h := L'.eventually_point
    rw [hu] at h
    exact hin.eventually h
  filter_upwards [hpt', hc'.eventually hA, hc'.eventually hB,
    (tendsto_const_nhds.prodMk_nhds hc' : Tendsto (fun u' => (τ, L'.point (τ, u'))) (𝓝 u)
      (𝓝 (τ, L.point (τ, u)))).eventually huniq] with u' ⟨k1, k2, k3⟩ kA kB kU
  rw [k1, sign_zero] at kA
  rw [k2, sign_zero] at kB
  have := kU (sign_eq_zero_iff.1 kA.symm) (sign_eq_zero_iff.1 kB.symm)
  rw [k3] at this
  exact this

end Family

end SurfaceKnot
