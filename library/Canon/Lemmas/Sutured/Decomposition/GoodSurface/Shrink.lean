/-
Decomposing surfaces with shorter fibres.
-/
import Canon.Lemmas.Analysis.PointPush
import Canon.Lemmas.Sutured.Decomposition.FibreExtension
import Canon.Lemmas.Sutured.Decomposition.FibreShift
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Reaching
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Squeeze
import Canon.Lemmas.Sutured.Decomposition.MoveDecomposition

/-!
# Shrunk product neighbourhoods

The fibres of a decomposing surface may be shortened by any factor in `(0, 1]` without changing
the surface, its decompositions, its outer structures or its bad curves: after the fibres have
been continued past width one, two widths below it differ by a motion along the fibres.

## Main definitions

* `Sutured.DecomposingSurface.shrink`: the surface with shortened fibres.

## Main results

* `Sutured.DecomposingSurface.isDecomposition_shrink_iff`: the same decompositions.
* `Sutured.DecomposingSurface.isOuter_shrink_iff`: the same outer structures.
* `Sutured.GoodSurface.badCurves_shrink`: the same bad curves.
* `Sutured.GoodSurface.hasReachingCurves_shrink_iff`: the same reaching property.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A change of height, the identity outside `(-1, 1)`, switched on along every fibre alike is a
fibre motion. -/
theorem isFibreMotion_heightStage {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hd : ∀ t, 0 < deriv θ t) (hfar : ∀ t, 1 ≤ |t| → θ t = t) :
    IsFibreMotion fun u (p : S × ℝ) => GoodSurface.heightStage θ u p.2 where
  contMDiff := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => GoodSurface.heightStage θ p.1 p.2 :=
      contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hθ.comp contDiff_snd).sub contDiff_snd))
    exact hs.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))
  zero p := by
    simp [GoodSurface.heightStage, Real.smoothTransition.zero_of_nonpos le_rfl]
  deriv_pos u x t := by
    have hD : HasDerivAt (GoodSurface.heightStage θ u)
        (1 + Real.smoothTransition u * (deriv θ t - 1)) t :=
      (hasDerivAt_id t).add (((hθ.differentiable (by simp) t).hasDerivAt.sub
        (hasDerivAt_id t)).const_mul _)
    show 0 < deriv (GoodSurface.heightStage θ u) t
    rw [hD.deriv]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    nlinarith [hd t, mul_nonneg h0 (hd t).le]
  eq_self u x t ht := by
    simp [GoodSurface.heightStage, hfar t ht]

namespace DecomposingSurface

variable (S : DecomposingSurface γ) (hT : γ.tori = ∅) {κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1)

include hT hκ in
/-- Shortened fibres are fibres of a decomposing surface. -/
theorem isDecomposingTube_shrink : IsDecomposingTube γ fun p => S.tube (p.1, κ * p.2) :=
  let D : (S.Surface × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ S.Surface × ℝ :=
    { toFun := fun a => (a.1, κ * a.2)
      invFun := fun a => (a.1, κ⁻¹ * a.2)
      left_inv := fun a => Prod.ext rfl (inv_mul_cancel_left₀ hκ.1.ne' _)
      right_inv := fun a => Prod.ext rfl (mul_inv_cancel_left₀ hκ.1.ne' _)
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd) }
  S.isDecomposingTube_comp_diffeomorph hT D (fun _ => Iff.rfl) hκ.1 one_pos
    (fun _ _ _ => rfl) fun x hx t ht => S.isDecomposingTube.2.2.2.2.2.1 x hx (κ * t) (abs_le.1 <| by
      rw [abs_mul, abs_of_pos hκ.1]
      exact mul_le_one₀ hκ.2 (abs_nonneg _) (abs_le.2 ht))

/-- The surface with its fibres shortened by the factor `κ`. -/
def shrink : DecomposingSurface γ :=
  S.withTube _ (S.isDecomposingTube_shrink hT hκ)

theorem shrink_tube (x : S.Surface) (t : ℝ) :
    (S.shrink hT hκ).tube (x, t) = S.tube (x, κ * t) :=
  rfl

theorem carrier_shrink : (S.shrink hT hκ).carrier = S.carrier := by
  refine image_congr fun p hp => ?_
  obtain ⟨x, t⟩ := p
  obtain rfl : t = 0 := hp
  exact congrArg (fun r => S.tube (x, r)) (mul_zero κ)

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

/-- Only the fibres up to width one matter for the decompositions. -/
theorem isDecomposition_withTube_congr {T₁ T₂ : S.Surface × ℝ → M}
    (h₁ : IsDecomposingTube γ T₁) (h₂ : IsDecomposingTube γ T₂)
    (h : ∀ p : S.Surface × ℝ, |p.2| ≤ 1 → T₁ p = T₂ p) :
    (S.withTube T₁ h₁).IsDecomposition γ' ↔ (S.withTube T₂ h₂).IsDecomposition γ' :=
  (S.withTube T₂ h₂).isDecomposition_congr (S' := S.withTube T₁ h₁)
    (congrArg compl (image_congr fun p hp => h p (abs_lt.2 hp).le))
    fun σ => image_congr fun p (hp : p.2 = _) => h p (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hp])

/-- Two widths below one give the same decompositions. -/
private theorem isDecomposition_shrink_shrink_iff {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    (S.shrink hT (Ioo_subset_Ioc_self ha)).IsDecomposition γ' ↔
      (S.shrink hT (Ioo_subset_Ioc_self hb)).IsDecomposition γ' := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have hmono : ∀ {c : ℝ}, 0 < c → StrictMono ![-c, 0, c] := fun {c} hc =>
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [hc]
  obtain ⟨θ, hθ, hθd, hθl, hθr, hθp⟩ := SmoothReparam.exists_contDiff_deriv_pos_apply_eq
    (hmono ha0) (hmono hb0) (a := -1) (b := 1)
    (fun i => by fin_cases i <;> simp <;> linarith) (fun i => by fin_cases i <;> simp <;> linarith)
    (fun i => by fin_cases i <;> simp <;> linarith) (fun i => by fin_cases i <;> simp <;> linarith)
  have hm : θ (-a) = -b := hθp 0
  have h0 : θ 0 = 0 := hθp 1
  have hp : θ a = b := hθp 2
  have hφ := isFibreMotion_heightStage (S := S.Surface) hθ hθd fun t ht => by
    rcases le_abs.1 ht with h | h
    · exact hθr t h
    · exact hθl t (by linarith)
  set Sa := S.shrink hT (Ioo_subset_Ioc_self ⟨ha0, ha1⟩)
  set Sb := S.shrink hT (Ioo_subset_Ioc_self ⟨hb0, hb1⟩)
  obtain ⟨G, hG, hGt⟩ := S.exists_fibreIsotopy hφ
  have hG1 : ∀ x t, G 1 (S.tube (x, t)) = S.tube (x, θ t) := fun x t => by
    simp only [hGt, GoodSurface.heightStage_one]
  have hTube : IsDecomposingTube γ fun p => G 1 (Sa.tube p) := by
    refine Sa.isDecomposingTube_comp hG hT ?_
    rintro _ ⟨⟨x, t⟩, (rfl : t = 0), rfl⟩ i z -
    show G 1 (S.tube (x, a * 0)) = S.tube (x, a * 0)
    refine (hG1 x (a * 0)).trans ?_
    simp only [mul_zero, h0]
  rw [← Sa.isDecomposition_withTube_iff hG hT hTube fun _ => rfl]
  have hmono' := strictMono_of_deriv_pos hθd
  refine Sb.isDecomposition_congr (S' := Sa.withTube _ hTube) (congrArg compl ?_)
    fun σ => image_congr fun p hp' => ?_
  · ext q
    constructor
    · rintro ⟨⟨x, t⟩, ⟨ht, ht'⟩, rfl⟩
      refine ⟨(x, θ (a * t) / b), ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hb0, neg_one_mul, ← hm]
        exact hmono' (by nlinarith)
      · rw [div_lt_one hb0, ← hp]
        exact hmono' (by nlinarith)
      · show S.tube (x, b * (θ (a * t) / b)) = G 1 (S.tube (x, a * t))
        refine Eq.trans ?_ (hG1 x (a * t)).symm
        exact congrArg (fun r => S.tube (x, r)) (mul_div_cancel₀ _ hb0.ne')
    · rintro ⟨⟨x, t⟩, ⟨ht, ht'⟩, rfl⟩
      obtain ⟨r, ⟨hr, hr'⟩, hrt⟩ := intermediate_value_Ioo (by linarith : -a ≤ a)
        hθ.continuous.continuousOn
        (show b * t ∈ Ioo (θ (-a)) (θ a) from ⟨by rw [hm]; nlinarith, by rw [hp]; nlinarith⟩)
      refine ⟨(x, r / a), ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ ha0, neg_one_mul]
        exact hr
      · rw [div_lt_one ha0]
        exact hr'
      · show G 1 (S.tube (x, a * (r / a))) = S.tube (x, b * t)
        refine (hG1 x (a * (r / a))).trans (congrArg (fun s => S.tube (x, s)) ?_)
        rw [mul_div_cancel₀ _ ha0.ne', hrt]
  · obtain ⟨x, t⟩ := p
    show G 1 (S.tube (x, a * t)) = S.tube (x, b * t)
    refine (hG1 x (a * t)).trans (congrArg (fun r => S.tube (x, r)) ?_)
    obtain rfl : t = -((σ : ℤ) : ℝ) := hp'
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hm, hp]

include hT hκ in
/-- **Shorter fibres give the same decompositions.** -/
theorem isDecomposition_shrink_iff :
    (S.shrink hT hκ).IsDecomposition γ' ↔ S.IsDecomposition γ' := by
  obtain ⟨l, hl, T', hT', hTl⟩ := S.exists_longer_tube hT
  have hl0 : 0 < l := zero_lt_one.trans hl
  have hκl : κ / l ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hκ.1 hl0, (div_lt_one hl0).2 (hκ.2.trans_lt hl)⟩
  have h1l : 1 / l ∈ Ioo (0 : ℝ) 1 := ⟨one_div_pos.2 hl0, (div_lt_one hl0).2 hl⟩
  have key := (S.withTube T' hT').isDecomposition_shrink_shrink_iff (γ' := γ') hT hκl h1l
  refine (S.isDecomposition_withTube_congr _ ((S.withTube T' hT').isDecomposingTube_shrink hT
    (Ioo_subset_Ioc_self hκl)) fun p hp => ?_).trans (key.trans
    (S.isDecomposition_withTube_congr _ S.isDecomposingTube fun p hp => ?_))
  · have h : l * (κ / l * p.2) = κ * p.2 := by field_simp
    show S.tube (p.1, κ * p.2) = T' (p.1, κ / l * p.2)
    rw [hTl (p.1, κ / l * p.2) (by
      show |l * (κ / l * p.2)| ≤ 1
      rw [h, abs_mul, abs_of_pos hκ.1]
      exact mul_le_one₀ hκ.2 (abs_nonneg _) hp)]
    exact congrArg (fun r => S.tube (p.1, r)) h.symm
  · have h : l * (1 / l * p.2) = p.2 := by field_simp
    show T' (p.1, 1 / l * p.2) = S.tube p
    rw [hTl (p.1, 1 / l * p.2) (by show |l * (1 / l * p.2)| ≤ 1; rwa [h])]
    exact congrArg (fun r => S.tube (p.1, r)) h

/-- A positive normal needs the middle of the neighbourhood only. -/
private theorem isPositiveNormal_withTube_iff {T : S.Surface × ℝ → M} (h : IsDecomposingTube γ T)
    (hmid : ∀ x, T (x, 0) = S.tube (x, 0))
    (hd : ∀ (x : S.Surface) (w : EuclideanSpace ℝ (Fin 3)),
      (∃ a : EuclideanSpace ℝ (Fin 2) × ℝ, a ∈ positiveSide ∧
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) T (x, 0) a = w) ↔
      ∃ a : EuclideanSpace ℝ (Fin 2) × ℝ, a ∈ positiveSide ∧
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) a = w)
    (ν : S.Surface → EuclideanSpace ℝ (Fin 3)) :
    (S.withTube T h).IsPositiveNormal ν ↔ S.IsPositiveNormal ν := by
  have hm : (fun x => T (x, 0)) = fun x => S.tube (x, 0) := funext hmid
  refine and_congr (iff_of_eq ?_) (and_congr (forall_congr' fun x => hd x (ν x))
    (forall₂_congr fun x _ => iff_of_eq ?_))
  · exact congrArg (fun q : S.Surface → M =>
      Continuous fun x => (⟨q x, ν x⟩ : TangentBundle (𝓡∂ 3) M)) hm
  · exact congrArg (fun q : M => ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (ν x) ∧
      (q ∈ γ.surfaceR \ γ.annuli → ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (-ν x)) ∧
        ∀ (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ), t = 1 ∨ t = -1 → γ.collar i (z, t) = q →
          ∃ c : ℝ, ν x = c • (show EuclideanSpace ℝ (Fin 3) from
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)))
      (hmid x)

include hT hκ in
/-- **Shorter fibres give the same outer structures.** -/
theorem isOuter_shrink_iff {s : γ.Spinc} : (S.shrink hT hκ).IsOuter s ↔ S.IsOuter s := by
  have hmid : ∀ x, S.tube (x, κ * 0) = S.tube (x, 0) := fun x => by rw [mul_zero]
  have key := S.isPositiveNormal_withTube_iff (S.isDecomposingTube_shrink hT hκ) hmid fun x w => by
    have hD : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (fun a : S.Surface × ℝ => (a.1, κ * a.2)) (x, 0)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
          (κ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) :=
      (hasMFDerivAt_fst _).prodMk ((hasMFDerivAt_snd _).const_smul κ)
    have hS := ((S.isDecomposingTube.1 (x, κ * 0)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hc := (hS.comp (f := fun a : S.Surface × ℝ => (a.1, κ * a.2)) (x, 0) hD).mfderiv
    constructor
    · rintro ⟨a, ha, haw⟩
      refine ⟨(a.1, κ * a.2), mul_pos hκ.1 ha, ?_⟩
      rw [← haw]
      erw [hc]
      rw [mul_zero]
      rfl
    · rintro ⟨a, ha, haw⟩
      refine ⟨(a.1, κ⁻¹ * a.2), mul_pos (inv_pos.2 hκ.1) ha, ?_⟩
      rw [← haw]
      erw [hc]
      rw [mul_zero]
      show mfderiv _ _ S.tube (x, 0) (a.1, κ * (κ⁻¹ * a.2)) = _
      rw [mul_inv_cancel_left₀ hκ.1.ne']
  refine exists_congr fun v => exists_congr fun hv => and_congr_right fun _ => ?_
  refine exists_congr fun ν => and_congr (key ν) (forall_congr' fun x => iff_of_eq ?_)
  exact congrArg (fun q : M => ¬ SuturedManifold.IsPositiveMultiple
    (show EuclideanSpace ℝ (Fin 3) from v q) (-(show EuclideanSpace ℝ (Fin 3) from ν x))) (hmid x)

end DecomposingSurface

namespace GoodSurface

variable (S : DecomposingSurface γ) (hT : γ.tori = ∅) {κ : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) 1)

theorem curvePoint_shrink (x : (𝓡∂ 2).boundary S.Surface) :
    curvePoint (S.shrink hT hκ) x = curvePoint S x :=
  congrArg (fun r => S.tube (x.1, r)) (mul_zero κ)

theorem curve_shrink (x : (𝓡∂ 2).boundary S.Surface) :
    curve (S.shrink hT hκ) x = curve S x :=
  image_congr fun y _ => curvePoint_shrink S hT hκ y

/-- Shorter fibres give the same bad curves. -/
theorem badCurves_shrink : badCurves (S.shrink hT hκ) = badCurves S := by
  ext C
  exact exists_congr fun x => by rw [← curve_shrink S hT hκ x]

/-- Shorter fibres reach the edges likewise. -/
theorem hasReachingCurves_shrink_iff :
    HasReachingCurves (S.shrink hT hκ) ↔ HasReachingCurves S := by
  have hmap : map (fun t => κ * t) (𝓝[>] (0 : ℝ)) = 𝓝[>] 0 := by
    have h := (Homeomorph.mulLeft₀ κ hκ.1.ne').isEmbedding.map_nhdsWithin_eq (Ioi (0 : ℝ)) 0
    simpa [image_mul_left_Ioi hκ.1] using h
  have hreach : ∀ σ F C, Reaches (S.shrink hT hκ) σ F C ↔ Reaches S σ F C := fun σ F C =>
    exists_congr fun x => by
      refine and_congr (by rw [← curvePoint_shrink S hT hκ x]) ?_
      conv_rhs => rw [← hmap, eventually_map]
      refine eventually_congr (Eventually.of_forall fun t => ?_)
      rw [show -((σ : ℤ) : ℝ) * (κ * t) = κ * (-((σ : ℤ) : ℝ) * t) by ring]
      exact Iff.rfl
  simp only [HasReachingCurves, badCurves_shrink, hreach]

end GoodSurface

end Sutured
