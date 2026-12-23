import Canon.Other.Proofs.FiniteType.SingularKnot
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Resolutions of singular knots

Every sign vector on the double points of a singular knot is realised by a resolution, and all
its resolutions have one knot type.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A map with injective strict derivative at a point is injective near it. -/
theorem eventually_injective_of_hasStrictFDerivAt {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {L : X →L[ℝ] Y} {x : X} (hf : HasStrictFDerivAt f L x) (hL : Injective L) :
    ∀ᶠ p : X × X in 𝓝 (x, x), f p.1 = f p.2 → p.1 = p.2 := by
  obtain ⟨K, hK0, hK⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
  have hc : (0 : ℝ) < 1 / (2 * K) := by positivity
  filter_upwards [hf.isLittleO.def hc] with p hp he
  rw [he, sub_self, zero_sub, norm_neg] at hp
  have h1 : ‖p.1 - p.2‖ ≤ K * ‖L (p.1 - p.2)‖ := by
    simpa [dist_eq_norm, map_sub] using hK.le_mul_dist p.1 p.2
  have h2 : (K : ℝ) * ‖L (p.1 - p.2)‖ ≤ K * (1 / (2 * K) * ‖p.1 - p.2‖) :=
    mul_le_mul_of_nonneg_left hp K.2
  have h3 : (K : ℝ) * (1 / (2 * K) * ‖p.1 - p.2‖) = ‖p.1 - p.2‖ / 2 := by
    field_simp
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

/-- A vector triple with non-zero determinant is linearly independent. -/
theorem linearIndependent_of_tripleProduct_ne_zero {u v w : Space} (h : tripleProduct u v w ≠ 0) :
    LinearIndependent ℝ ![u, v, w] := by
  have h1 := Matrix.linearIndependent_rows_of_det_ne_zero h
  refine LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ?_
  rw [show ⇑(WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ ![u, v, w] =
    (Matrix.of ![u.ofLp, v.ofLp, w.ofLp]).row from funext fun i => by fin_cases i <;> rfl]
  exact h1

/-- The determinant does not change when the branches are exchanged. -/
theorem tripleProduct_swap (u v w : Space) : tripleProduct v u (-w) = tripleProduct u v w := by
  simp [tripleProduct, Matrix.det_fin_three]
  ring

theorem tripleProduct_add (u v w w' : Space) :
    tripleProduct u v (w + w') = tripleProduct u v w + tripleProduct u v w' := by
  simp [tripleProduct, Matrix.det_fin_three]
  ring

theorem tripleProduct_smul (u v w : Space) (c : ℝ) :
    tripleProduct u v (c • w) = c * tripleProduct u v w := by
  simp [tripleProduct, Matrix.det_fin_three]
  ring

/-- In a family of closed curves through a curve with transverse double points, whose branches
separate at first order, the curves at small positive times are embedded. -/
theorem eventually_embedded_of_separating {H : ℝ × ℝ × ℝ → Space} (hH : ContDiff ℝ ∞ H)
    {γ : ℝ → Space}
    (hbase : ∀ l t, H (l, 0, t) = γ t)
    (hper : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun t => H (l, s, t)) 1)
    (hreg : ∀ t, deriv γ t ≠ 0)
    (hsep : ∀ l ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, γ t = γ t' → (t : UnitAddCircle) ≠ t' →
      LinearIndependent ℝ ![deriv γ t, deriv γ t',
        deriv (fun s => H (l, s, t) - H (l, s, t')) 0]) :
    ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 → ∀ l ∈ Icc (0 : ℝ) 1,
      (∀ t t' : ℝ, H (l, s, t) = H (l, s, t') → (t : UnitAddCircle) = t') ∧
        ∀ t, deriv (fun u => H (l, s, u)) t ≠ 0 := by
  have hd : Differentiable ℝ H := hH.differentiable (by simp)
  have hst : ∀ l s t, HasDerivAt (fun u => H (l, s, u)) (fderiv ℝ H (l, s, t) (0, 0, 1)) t :=
    fun l s t => (hd (l, s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t l).prodMk ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))
  have hss : ∀ l s t, HasDerivAt (fun u => H (l, u, t)) (fderiv ℝ H (l, s, t) (0, 1, 0)) s :=
    fun l s t => (hd (l, s, t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s l).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))
  have hT : ∀ l t, fderiv ℝ H (l, 0, t) (0, 0, 1) = deriv γ t := fun l t => by
    rw [← (hst l 0 t).deriv]; simp only [hbase]
  have hL : ∀ l t, fderiv ℝ H (l, 0, t) (1, 0, 0) = 0 := fun l t => by
    have h : HasDerivAt (fun u => H (u, 0, t)) (fderiv ℝ H (l, 0, t) (1, 0, 0)) l :=
      (hd (l, 0, t)).hasFDerivAt.comp_hasDerivAt l
        ((hasDerivAt_id l).prodMk ((hasDerivAt_const l (0 : ℝ)).prodMk (hasDerivAt_const l t)))
    simp only [hbase] at h
    exact h.unique (hasDerivAt_const l (γ t))
  have hdec : ∀ (x : ℝ × ℝ × ℝ) (a b c : ℝ), fderiv ℝ H x (a, b, c) =
      a • fderiv ℝ H x (1, 0, 0) + b • fderiv ℝ H x (0, 1, 0) + c • fderiv ℝ H x (0, 0, 1) :=
    fun x a b c => by simp only [← map_smul, ← map_add]; simp
  have hS : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in
      𝓝 ((0 : ℝ), p), z.1 ∈ Ioc (0 : ℝ) 1 → z.2.1 ∈ Icc (0 : ℝ) 1 →
        H (z.2.1, z.1, z.2.2.1) = H (z.2.1, z.1, z.2.2.2) →
          (z.2.2.1 : UnitAddCircle) = z.2.2.2 := by
    rintro ⟨l, t, t'⟩ ⟨hl, -, -⟩
    by_cases hne : γ t = γ t'
    swap
    · have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ =>
          H (z.2.1, z.1, z.2.2.1) - H (z.2.1, z.1, z.2.2.2)) ((0 : ℝ), l, t, t') := by
        have := hH.continuous
        fun_prop
      filter_upwards [hc.eventually_ne (show H (l, 0, t) - H (l, 0, t') ≠ 0 from
          sub_ne_zero.mpr (by rw [hbase, hbase]; exact hne))] with z hz _ _ he
      exact absurd (sub_eq_zero.mpr he) hz
    by_cases hcong : (t : UnitAddCircle) = t'
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp hcong)
      simp at hk
      set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × Space := fun x => (x.1, x.2.1, H x) with hΦ
      have hΦd : HasStrictFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ _).prod
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
            (fderiv ℝ H (l, 0, t)))) (l, 0, t) :=
        hasStrictFDerivAt_fst.prodMk ((hasStrictFDerivAt_fst.comp (x := (l, (0 : ℝ), t))
          hasStrictFDerivAt_snd).prodMk (hH.hasStrictFDerivAt (by simp)))
      have hinj := eventually_injective_of_hasStrictFDerivAt hΦd (by
        refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
        obtain ⟨a, b, c⟩ := v
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, Prod.mk_eq_zero] at hv
        obtain ⟨rfl, rfl, hv⟩ := hv
        rw [hdec] at hv
        simp [hT, hreg t] at hv
        simp [hv])
      have hg : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ =>
          (((z.2.1, z.1, z.2.2.1) : ℝ × ℝ × ℝ), ((z.2.1, z.1, z.2.2.2 - k) : ℝ × ℝ × ℝ)))
          ((0 : ℝ), l, t, t') := by
        fun_prop
      have hlim := hg.tendsto
      rw [show ((((l, (0 : ℝ), t) : ℝ × ℝ × ℝ), ((l, (0 : ℝ), t' - k) : ℝ × ℝ × ℝ))) =
        ((l, 0, t), (l, 0, t)) by rw [show t' - k = t by linarith]] at hlim
      filter_upwards [hlim.eventually hinj] with z hz hs hzl he
      have hp : H (z.2.1, z.1, z.2.2.2 - k) = H (z.2.1, z.1, z.2.2.2) := by
        have h := ((hper z.2.1 hzl z.1 ⟨hs.1.le, hs.2⟩).int_mul k).sub_eq z.2.2.2
        simpa using h
      have h := hz (by simp [hΦ, he, hp])
      simp only [Prod.mk.injEq, true_and] at h
      rw [h, AddCircle.coe_sub]
      simp [show ((k : ℝ) : UnitAddCircle) = 0 from
        (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨k, by simp⟩]
    · set Ψ : ℝ × ℝ × ℝ × ℝ → ℝ × Space :=
        fun z => (z.2.1, H (z.2.1, z.1, z.2.2.1) - H (z.2.1, z.1, z.2.2.2)) with hΨ
      let P₁ : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
        (((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))).prod
          ((ContinuousLinearMap.fst ℝ ℝ _).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))
      let P₂ : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
        (((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))).prod
          ((ContinuousLinearMap.fst ℝ ℝ _).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))))
      let L : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ × Space :=
        ((ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
          ((fderiv ℝ H (l, 0, t)).comp P₁ - (fderiv ℝ H (l, 0, t')).comp P₂)
      have hΨd : HasStrictFDerivAt Ψ L ((0 : ℝ), l, t, t') :=
        ((ContinuousLinearMap.fst ℝ ℝ _).comp
          (ContinuousLinearMap.snd ℝ ℝ _)).hasStrictFDerivAt.prodMk
          (((hH.hasStrictFDerivAt (by simp)).comp ((0 : ℝ), l, t, t') P₁.hasStrictFDerivAt).sub
            ((hH.hasStrictFDerivAt (by simp)).comp ((0 : ℝ), l, t, t') P₂.hasStrictFDerivAt))
      have hinj := eventually_injective_of_hasStrictFDerivAt hΨd (by
        refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
        obtain ⟨b, a, c, d⟩ := v
        simp only [L, P₁, P₂, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
          sub_apply, Prod.mk_eq_zero] at hv
        obtain ⟨rfl, hv⟩ := hv
        rw [hdec, hdec (l, 0, t')] at hv
        simp only [hT, zero_smul, zero_add] at hv
        set W := deriv (fun s => H (l, s, t) - H (l, s, t')) 0 with hW
        rw [show deriv (fun s => H (l, s, t) - H (l, s, t')) 0 = fderiv ℝ H (l, 0, t) (0, 1, 0) -
          fderiv ℝ H (l, 0, t') (0, 1, 0) from ((hss l 0 t).sub (hss l 0 t')).deriv] at hW
        have hz : ∑ i, (![c, -d, b] : Fin 3 → ℝ) i • ![deriv γ t, deriv γ t', W] i = 0 := by
          rw [Fin.sum_univ_three, hW, ← hv]
          simp [smul_sub, neg_smul]
          abel
        have h := Fintype.linearIndependent_iff.mp (hsep l hl t t' hne hcong) _ hz
        have h0 := h 0
        have h1 := h 1
        have h2 := h 2
        simp at h0 h1 h2
        simp [h0, h1, h2])
      have hg : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ =>
          (z, (((0 : ℝ), z.2.1, t, t') : ℝ × ℝ × ℝ × ℝ))) ((0 : ℝ), l, t, t') := by
        fun_prop
      filter_upwards [hg.tendsto.eventually hinj] with z hz hs _ he
      have h := hz (by simp [hΨ, hbase, hne, he])
      exact absurd (congrArg Prod.fst h) hs.1.ne'
  have hR : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), p),
      fderiv ℝ H (z.2.1, z.1, z.2.2) (0, 0, 1) ≠ 0 := by
    rintro ⟨l, t⟩ -
    have hc : Continuous fun z : ℝ × ℝ × ℝ => fderiv ℝ H (z.2.1, z.1, z.2.2) (0, 0, 1) :=
      ((hH.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    exact hc.continuousAt.eventually_ne (by simpa [hT] using hreg t)
  filter_upwards [(isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      ).eventually_forall_of_forall_eventually (P := fun (s : ℝ) (p : ℝ × ℝ × ℝ) =>
        s ∈ Ioc (0 : ℝ) 1 → p.1 ∈ Icc (0 : ℝ) 1 → H (p.1, s, p.2.1) = H (p.1, s, p.2.2) →
          (p.2.1 : UnitAddCircle) = p.2.2) hS,
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun (s : ℝ) (p : ℝ × ℝ) => fderiv ℝ H (p.1, s, p.2) (0, 0, 1) ≠ 0) hR]
    with s hs hs' hmem l hl
  have hp : ∀ t, H (l, s, Int.fract t) = H (l, s, t) := fun t => by
    have h := ((hper l hl s ⟨hmem.1.le, hmem.2⟩).int_mul ⌊t⌋).sub_eq t
    rw [mul_one] at h
    exact h
  have hc : ∀ t : ℝ, ((Int.fract t : ℝ) : UnitAddCircle) = t := fun t => by
    rw [Int.fract, AddCircle.coe_sub]
    simp [show ((⌊t⌋ : ℝ) : UnitAddCircle) = 0 from
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨⌊t⌋, by simp⟩]
  refine ⟨fun t t' he => ?_, fun t => ?_⟩
  · rw [← hc t, ← hc t']
    exact hs (l, Int.fract t, Int.fract t')
      ⟨hl, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        ⟨Int.fract_nonneg t', (Int.fract_lt_one t').le⟩⟩ hmem hl (by rw [hp, hp, he])
  · have h := hs' (l, Int.fract t) ⟨hl, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hshift : deriv (fun u => H (l, s, u)) t = deriv (fun u => H (l, s, u)) (Int.fract t) := by
      have hf : (fun u => H (l, s, u)) = fun u => H (l, s, u - ⌊t⌋) := funext fun u => by
        have h := ((hper l hl s ⟨hmem.1.le, hmem.2⟩).int_mul ⌊t⌋).sub_eq u
        simpa using h.symm
      conv_lhs => rw [hf, deriv_comp_sub_const (f := fun u => H (l, s, u))]
      rfl
    rw [hshift, (hst l s _).deriv]
    exact h

namespace SingularKnot

variable {S : SingularKnot} {ε : S.doublePoints → ℤˣ}

theorem mem_doublePoints {p : Space} : p ∈ S.doublePoints ↔
    ∃ s t : ℝ, (s : UnitAddCircle) ≠ t ∧ S.toFun s = p ∧ S.toFun t = p :=
  Set.Finite.mem_toFinset _

/-- All resolutions of one sign vector have the same knot type. -/
theorem IsResolution.unique {k k' : KnotType} (h : S.IsResolution ε k)
    (h' : S.IsResolution ε k') : k = k' := by
  obtain ⟨H, ⟨hH, hH0, hHk, hHs⟩, K, hK, rfl⟩ := h
  obtain ⟨H', ⟨hH', hH0', hHk', hHs'⟩, K', hK', rfl⟩ := h'
  set G : ℝ × ℝ × ℝ → Space := fun x => (1 - x.1) • H x.2.1 x.2.2 + x.1 • H' x.2.1 x.2.2 with hG
  have hGs : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub contDiff_fst).smul (hH.comp contDiff_snd)).add
      (contDiff_fst.smul (hH'.comp contDiff_snd))
  have hper : ∀ {F : ℝ → ℝ → Space}, F 0 = S.toFun →
      (∀ u ∈ Ioc (0 : ℝ) 1, ∃ K : Knot, K.curve = F u) →
        ∀ u ∈ Icc (0 : ℝ) 1, Periodic (F u) 1 := by
    intro F h0 hF u hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact h0 ▸ S.periodic
    · obtain ⟨L, hL⟩ := hF u ⟨hu0, hu.2⟩
      exact hL ▸ L.periodic_curve
  have hGper : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun t => G (l, s, t)) 1 :=
    fun l _ s hs t => by simp [hG, hper hH0 hHk s hs t, hper hH0' hHk' s hs t]
  have hev := eventually_embedded_of_separating hGs (γ := S.toFun)
    (fun l t => by simp [hG, hH0, hH0', ← add_smul]) hGper S.deriv_ne_zero (by
      intro l hl t t' he hne
      have hp : S.toFun t ∈ S.doublePoints := mem_doublePoints.mpr ⟨t, t', hne, rfl, he.symm⟩
      have a := hHs ⟨_, hp⟩ t t' rfl he.symm hne
      have a' := hHs' ⟨_, hp⟩ t t' rfl he.symm hne
      have hd : ∀ {F : ℝ → ℝ → Space}, ContDiff ℝ ∞ (uncurry F) → ∀ x,
          DifferentiableAt ℝ (fun u => F u x) 0 := fun hF x =>
        ((hF.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt
      have hderiv : deriv (fun s => G (l, s, t) - G (l, s, t')) 0 =
          (1 - l) • deriv (fun u => H u t - H u t') 0 +
            l • deriv (fun u => H' u t - H' u t') 0 := by
        rw [show (fun s => G (l, s, t) - G (l, s, t')) =
          (fun s => (1 - l) • (H s t - H s t') + l • (H' s t - H' s t')) from
            funext fun s => by simp [hG, smul_sub]; abel]
        exact (((((hd hH t).sub (hd hH t')).hasDerivAt).const_smul (1 - l)).add
          ((((hd hH' t).sub (hd hH' t')).hasDerivAt).const_smul l)).deriv
      refine linearIndependent_of_tripleProduct_ne_zero fun h0 => ?_
      rw [hderiv, tripleProduct_add, tripleProduct_smul, tripleProduct_smul] at h0
      rcases hl.1.eq_or_lt with rfl | hl0
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at h0
        simp [h0] at a
      · have h1 := mul_nonneg (sub_nonneg.mpr hl.2) a.le
        have h2 := mul_pos hl0 a'
        have h3 : (1 - l) * (((ε ⟨_, hp⟩ : ℤ) : ℝ) * tripleProduct (deriv S.toFun t)
            (deriv S.toFun t') (deriv (fun u => H u t - H u t') 0)) +
            l * (((ε ⟨_, hp⟩ : ℤ) : ℝ) * tripleProduct (deriv S.toFun t) (deriv S.toFun t')
            (deriv (fun u => H' u t - H' u t') 0)) = 0 := by
          linear_combination (((ε ⟨_, hp⟩ : ℤ) : ℝ)) * h0
        linarith)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set d := min (δ / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hGd := hball (y := d) (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hd0]
    linarith [min_le_left (δ / 2) 1]) ⟨hd0, hd1⟩
  have hknot : ∀ l ∈ Icc (0 : ℝ) 1, ∃ L : Knot, L.curve = fun t => G (l, d, t) := fun l hl =>
    ⟨Knot.ofCurve _ (hGs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))
      (hGper l hl d ⟨hd0.le, hd1⟩) (hGd l hl).2 (hGd l hl).1, rfl⟩
  obtain ⟨A, hA⟩ := hknot 0 (by simp)
  obtain ⟨B, hB⟩ := hknot 1 (by simp)
  have hsub : uIcc d 1 ⊆ Ioc (0 : ℝ) 1 := fun u hu => by
    rw [uIcc_of_le hd1] at hu
    exact ⟨lt_of_lt_of_le hd0 hu.1, hu.2⟩
  calc K.type = A.type := (Knot.type_eq_of_family hH (fun u hu => hHk u (hsub hu))
        (by rw [hA]; funext t; simp [hG]) hK).symm
    _ = B.type := Knot.type_eq_of_family (H := fun l t => G (l, d, t))
        (hGs.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
        (by rw [uIcc_of_le zero_le_one]; exact hknot) hA hB
    _ = K'.type := Knot.type_eq_of_family hH' (fun u hu => hHk' u (hsub hu))
        (by rw [hB]; funext t; simp [hG]) hK'

/-- A smooth curve of period one with prescribed values at finitely many parameters that differ
modulo the period. -/
theorem exists_periodic_eq {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : Injective fun i => (a i : UnitAddCircle)) (v : ι → Space) :
    ∃ φ : ℝ → Space, ContDiff ℝ ∞ φ ∧ Periodic φ 1 ∧
      ∀ i, ∀ x : ℝ, (x : UnitAddCircle) = a i → φ x = v i := by
  classical
  let w : ι → ℝ → ℝ := fun i t =>
    ∏ j ∈ Finset.univ.erase i, Real.sin (Real.pi * (t - a j)) ^ 2 /
      Real.sin (Real.pi * (a i - a j)) ^ 2
  have hw : ∀ i, ContDiff ℝ ∞ (w i) := fun i => contDiff_prod fun j _ => by fun_prop
  have hsin : ∀ x y : ℝ, Real.sin (Real.pi * (x + 1 - y)) ^ 2 =
      Real.sin (Real.pi * (x - y)) ^ 2 := fun x y => by
    rw [show Real.pi * (x + 1 - y) = Real.pi * (x - y) + Real.pi by ring, Real.sin_add_pi, neg_sq]
  have hzero : ∀ x y : ℝ, (x : UnitAddCircle) ≠ y → Real.sin (Real.pi * (x - y)) ≠ 0 := by
    intro x y hne h0
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    refine hne ((QuotientAddGroup.eq).mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, ?_⟩))
    have : (n : ℝ) = x - y := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    simp
    linarith
  have hper : Periodic (fun t => ∑ i, w i t • v i) 1 := fun t => by simp [w, hsin]
  refine ⟨fun t => ∑ i, w i t • v i, ContDiff.sum fun i _ => (hw i).smul contDiff_const, hper,
    fun i x hx => ?_⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp hx)
  simp at hk
  rw [show x = a i - k by linarith]
  have h := (hper.int_mul k).sub_eq (a i)
  simp only [mul_one] at h
  refine h.trans ?_
  rw [Finset.sum_eq_single i]
  · have h1 : w i (a i) = 1 := Finset.prod_eq_one fun j hj => by
      have hne : (a i : UnitAddCircle) ≠ a j := fun e => (Finset.mem_erase.mp hj).1 (ha e).symm
      exact div_self (pow_ne_zero 2 (hzero _ _ hne))
    rw [h1, one_smul]
  · intro j _ hj
    have h0 : w j (a i) = 0 := Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ i⟩) (by simp)
    rw [h0, zero_smul]
  · simp

theorem deriv_eq_of_coe_eq (S : SingularKnot) {x y : ℝ} (h : (x : UnitAddCircle) = y) :
    deriv S.toFun x = deriv S.toFun y := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp h)
  simp at hk
  have hf : S.toFun = fun u => S.toFun (u + k) :=
    funext fun u => by simpa using (S.periodic.int_mul k u).symm
  conv_lhs => rw [hf, deriv_comp_add_const]
  rw [show x + k = y by linarith]

theorem tripleProduct_crossProduct_pos {u v : Space} (h : LinearIndependent ℝ ![u, v]) :
    0 < tripleProduct u v (WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)) := by
  have h' : LinearIndependent ℝ ![u.ofLp, v.ofLp] := by
    rw [linearIndependent_fin2] at h ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h ⊢
    exact ⟨fun h0 => h.1 (WithLp.ofLp_injective 2 (by simpa using h0)),
      fun c hc => h.2 c (WithLp.ofLp_injective 2 (by simpa using hc))⟩
  have hcp := crossProduct_ne_zero_iff_linearIndependent.mpr h'
  have hq : tripleProduct u v (WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)) =
      crossProduct u.ofLp v.ofLp 0 ^ 2 + crossProduct u.ofLp v.ofLp 1 ^ 2 +
        crossProduct u.ofLp v.ofLp 2 ^ 2 := by
    simp [tripleProduct, Matrix.det_fin_three, cross_apply]
    ring
  rw [hq]
  by_contra h0
  apply hcp
  funext i
  fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (crossProduct u.ofLp v.ofLp 0), sq_nonneg (crossProduct u.ofLp v.ofLp 1),
      sq_nonneg (crossProduct u.ofLp v.ofLp 2)]

/-- A displacement that separates the two branches at every double point to the prescribed
side. -/
theorem exists_separating (S : SingularKnot) (ε : S.doublePoints → ℤˣ) :
    ∃ φ : ℝ → Space, ContDiff ℝ ∞ φ ∧ Periodic φ 1 ∧ ∀ (p : S.doublePoints) (s t : ℝ),
      S.toFun s = p → S.toFun t = p → (s : UnitAddCircle) ≠ t → 0 < ((ε p : ℤ) : ℝ) *
        tripleProduct (deriv S.toFun s) (deriv S.toFun t) (φ s - φ t) := by
  choose a b hab ha hb using fun p : S.doublePoints => mem_doublePoints.mp p.2
  have himg : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → S.toFun x = S.toFun y := by
    intro x y h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp h)
    simp at hk
    rw [← (show x + k = y by linarith)]
    simpa using (S.periodic.int_mul k x).symm
  obtain ⟨φ, hφ, hper, hval⟩ := exists_periodic_eq (Sum.elim a b)
    (by
      rintro (p | p) (q | q) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
        have e := himg h <;> simp only [ha, hb] at e <;> obtain rfl := Subtype.ext e
      · rfl
      · exact absurd h (hab p)
      · exact absurd h.symm (hab p)
      · rfl)
    (Sum.elim (fun p => ((ε p : ℤ) : ℝ) •
      WithLp.toLp 2 (crossProduct (deriv S.toFun (a p)).ofLp (deriv S.toFun (b p)).ofLp))
      (fun _ => 0))
  have hva := fun p => hval (Sum.inl p)
  have hvb := fun p => hval (Sum.inr p)
  simp only [Sum.elim_inl, Sum.elim_inr] at hva hvb
  refine ⟨φ, hφ, hper, fun p s t hs ht hne => ?_⟩
  have hloc : ∀ x, S.toFun x = p →
      (x : UnitAddCircle) = a p ∨ (x : UnitAddCircle) = b p := fun x hx => by
    rcases S.eq_or_eq x (a p) (b p) (hx.trans (ha p).symm) (hx.trans (hb p).symm) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hab p)
  have hε : ((ε p : ℤ) : ℝ) * ((ε p : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hpos := tripleProduct_crossProduct_pos
    (S.transverse _ _ ((ha p).trans (hb p).symm) (hab p))
  rcases hloc s hs with h | h <;> rcases hloc t ht with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · rw [hva p s h, hvb p t h', sub_zero, S.deriv_eq_of_coe_eq h, S.deriv_eq_of_coe_eq h',
      tripleProduct_smul, ← mul_assoc, hε, one_mul]
    exact hpos
  · rw [hvb p s h, hva p t h', zero_sub, S.deriv_eq_of_coe_eq h, S.deriv_eq_of_coe_eq h',
      tripleProduct_swap, tripleProduct_smul, ← mul_assoc, hε, one_mul]
    exact hpos
  · exact absurd (h.trans h'.symm) hne

/-- Every sign vector has a resolution. -/
theorem exists_isResolution (S : SingularKnot) (ε : S.doublePoints → ℤˣ) :
    ∃ k, S.IsResolution ε k := by
  obtain ⟨φ, hφs, hφp, hsign⟩ := S.exists_separating ε
  set G : ℝ × ℝ × ℝ → Space := fun x => S.toFun x.2.2 + x.2.1 • φ x.2.2 with hG
  have hGs : ContDiff ℝ ∞ G := (S.smooth.comp (contDiff_snd.comp contDiff_snd)).add
    ((contDiff_fst.comp contDiff_snd).smul (hφs.comp (contDiff_snd.comp contDiff_snd)))
  have hGper : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun t => G (l, s, t)) 1 :=
    fun l _ s _ t => by simp [hG, S.periodic t, hφp t]
  have hGd : ∀ s t : ℝ, HasDerivAt (fun u : ℝ => S.toFun t + u • φ t) (φ t) s := fun s t => by
    simpa using ((hasDerivAt_id s).smul_const (φ t)).const_add (S.toFun t)
  have hev := eventually_embedded_of_separating hGs (γ := S.toFun) (fun l t => by simp [hG]) hGper
    S.deriv_ne_zero (by
      intro l _ t t' he hne
      refine linearIndependent_of_tripleProduct_ne_zero fun h0 => ?_
      have hp : S.toFun t ∈ S.doublePoints := mem_doublePoints.mpr ⟨t, t', hne, rfl, he.symm⟩
      have h := hsign ⟨_, hp⟩ t t' rfl he.symm hne
      rw [show deriv (fun s => G (l, s, t) - G (l, s, t')) 0 = φ t - φ t' from
        ((hGd 0 t).sub (hGd 0 t')).deriv] at h0
      simp [h0] at h)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set d := min (δ / 2) 1 with hd
  have hd0 : 0 < d := lt_min (by linarith) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hknot : ∀ u ∈ Ioc (0 : ℝ) 1, ∃ K : Knot,
      K.curve = fun t => S.toFun t + (d * u) • φ t := by
    intro u hu
    have hdu : 0 < d * u := mul_pos hd0 hu.1
    have hdu1 : d * u ≤ d := mul_le_of_le_one_right hd0.le hu.2
    have h := hball (y := d * u) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hdu]
      linarith [min_le_left (δ / 2) 1]) ⟨hdu, hdu1.trans hd1⟩ 0 (by simp)
    simp only [hG] at h
    have hs : ContDiff ℝ ∞ fun t => S.toFun t + (d * u) • φ t := S.smooth.add (hφs.const_smul _)
    have hp : Periodic (fun t => S.toFun t + (d * u) • φ t) 1 := fun t => by
      simp [S.periodic t, hφp t]
    exact ⟨Knot.ofCurve (fun t => S.toFun t + (d * u) • φ t) hs hp h.2 h.1, rfl⟩
  obtain ⟨K, hK⟩ := hknot 1 (by simp)
  have hH : ContDiff ℝ ∞ fun x : ℝ × ℝ => S.toFun x.2 + (d * x.1) • φ x.2 :=
    (S.smooth.comp contDiff_snd).add
      ((contDiff_const.mul contDiff_fst).smul (hφs.comp contDiff_snd))
  refine ⟨K.type, fun u t => S.toFun t + (d * u) • φ t, ⟨hH,
    by funext t; simp, hknot, fun p s t hs ht hne => ?_⟩, K, hK, rfl⟩
  have hdd : ∀ t, HasDerivAt (fun u => S.toFun t + (d * u) • φ t) (d • φ t) 0 := fun t => by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul d).smul_const (φ t)).const_add (S.toFun t)
  rw [show deriv (fun u => (S.toFun s + (d * u) • φ s) - (S.toFun t + (d * u) • φ t)) 0 =
    d • (φ s - φ t) from ((hdd s).sub (hdd t)).deriv.trans (smul_sub d (φ s) (φ t)).symm,
    tripleProduct_smul,
    mul_left_comm]
  exact mul_pos hd0 (hsign p s t hs ht hne)

end SingularKnot

end Canon
