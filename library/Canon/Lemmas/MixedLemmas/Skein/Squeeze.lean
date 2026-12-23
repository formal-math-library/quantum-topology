/-
Relative framed links in the products of a surface with the line and with the unit interval.
-/
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.FurtherTheory.RelEmbedding
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.ChartFamily
import Canon.Lemmas.Skein.Relative.OffCocores
import Canon.Lemmas.Surface.IntervalCircle
import Canon.Skein.Algebra
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Relative links in the product with the line and with the unit interval

The squeeze `(x, h) ↦ (x, σ h)`, with the sigmoid function `σ`, embeds the thickened surface
`F × ℝ` in `F × [0, 1]`.  For framed points on the level `0` it carries the relative framed links of
`F × ℝ` to those of `F × [0, 1]`, every one of these is such an image, and the relative skein
modules are isomorphic.

## Main results

* `MixedLemmas.Skein.exists_isRelLinkParam_squeeze`: every relative link is an image.
* `MixedLemmas.Skein.exists_linearEquiv_squeeze`: the isomorphism of relative skein modules.
-/

open scoped Manifold ContDiff
open Set Function Metric Skein FurtherTheory

noncomputable section

namespace MixedLemmas.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A relative framed link meets the boundary in its framed points. -/
theorem exists_eq_of_mem_regionBoundary {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {L : Set W}
    (hL : Directed.IsRelLink I N ξ L) {x : W} (hx : x ∈ L) (hb : x ∈ regionBoundary I N) :
    ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, x = ξ i t := by
  obtain ⟨n, m, b, a, h, rfl⟩ := hL
  obtain ⟨i, s, t, ht, rfl⟩ | ⟨i, s, t, hs0, hs1, ht, rfl⟩ := hx
  · exact absurd hb (mem_diff_regionBoundary_iff.2 ⟨h.2.1 i s t ht, h.1.2.2.2.2 i s t ht⟩).2
  · obtain ⟨l, l', hl⟩ := h.2.2.2.2.2.2.2.1 i
    have ht' := abs_le.1 ht
    rcases (h.2.2.2.2.2.2.1 i (s, t) ⟨⟨hs0, hs1⟩, ht'⟩).2.1 hb with h0 | h1
    · exact ⟨l, -t, abs_le.1 (by rwa [abs_neg]), by rw [show s = 0 from h0, (hl t ht').1]⟩
    · exact ⟨l', t, ht', by rw [show s = 1 from h1, (hl t ht').2]⟩

/-- An embedding which carries boundary points to boundary points carries framed points to framed
points. -/
theorem isFramedPoints_comp {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
    [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W']
    [ChartedSpace H' W'] [T2Space W'] [IsManifold I' ∞ W'] {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) {j : W → W'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (hd : ∀ x, Injective (mfderiv I I' j x))
    (hb : ∀ x ∈ regionBoundary I (univ : Set W), j x ∈ regionBoundary I' (univ : Set W')) :
    IsFramedPoints I' univ fun i t => j (ξ i t) := by
  refine ⟨fun i => hj.comp_contMDiffOn (hξ.1 i), fun i t ht h0 => hξ.2.1 i t ht ?_,
    fun i i' t ht t' ht' h => hξ.2.2.1 i i' t ht t' ht' (hinj h),
    fun i t ht => hb _ (hξ.2.2.2 i t ht)⟩
  have hc : mfderivWithin 𝓘(ℝ, ℝ) I' (fun t => j (ξ i t)) (Icc (-1) 1) t =
      (mfderiv I I' j (ξ i t)).comp (mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) t) :=
    mfderiv_comp_mfderivWithin t (hj.mdifferentiableAt (by simp))
      ((hξ.1 i t ht).mdifferentiableWithinAt (by simp))
      ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht)
  rw [hc] at h0
  refine ContinuousLinearMap.ext fun v => hd _ ?_
  rw [zero_apply, map_zero]
  exact DFunLike.congr_fun h0 v

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The squeeze is smooth. -/
theorem contMDiff_squeeze : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod (𝓡∂ 1)) ∞
    (Prod.map (id : F → F) unitInterval.sigmoid) :=
  contMDiff_id.prodMap (contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨unitInterval.continuous_sigmoid, (contDiff_sigmoid.of_le le_top).contMDiff⟩)

variable [IsManifold I ∞ F]

/-- The squeeze preserves orientation. -/
theorem preserves_squeeze [FiniteDimensional ℝ E] (o : Manifold.Orientation I F) :
    (thickenedOrientation o).Preserves (o.prod (Manifold.Orientation.icc 0 1))
      (Prod.map (id : F → F) unitInterval.sigmoid) := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ unitInterval.sigmoid :=
    contMDiff_iff_comp_subtypeVal_Icc.2
      ⟨unitInterval.continuous_sigmoid, (contDiff_sigmoid.of_le le_top).contMDiff⟩
  refine Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id o)
    (fun t => Manifold.Orientation.PreservesAt.of_comp_left
      (Manifold.Orientation.preserves_subtypeVal_Icc _)
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
        (Real.hasDerivAt_sigmoid t) ?_ _)
      (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero _) (hs.mdifferentiable (by simp) t))
    mdifferentiable_id (hs.mdifferentiable (by simp))
  have := sub_pos.2 (Real.sigmoid_lt_one t)
  have := Real.sigmoid_pos t
  positivity

variable [T2Space F] {k : ℕ} {ξ : Fin k → ℝ → F × ℝ}

/-- Every relative framed link of `F × [0, 1]` whose framed points are squeezed framed points of
`F × ℝ` is a squeezed relative framed link, with the same parameters on the bands. -/
theorem exists_isRelLinkParam_squeeze (hξ : IsFramedPoints (I.prod 𝓘(ℝ, ℝ)) univ ξ) {n m : ℕ}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (hp : IsRelLinkParam (I.prod (𝓡∂ 1)) univ
      (fun i t => Prod.map id unitInterval.sigmoid (ξ i t)) b a) :
    ∃ g : F × unitInterval → F × ℝ,
      IsRelLinkParam (I.prod 𝓘(ℝ, ℝ)) univ ξ (fun i p => g (b i p)) (fun j p => g (a j p)) ∧
      ∀ q ∈ bandSet b ∪ arcSet a, Prod.map id unitInterval.sigmoid (g q) = q := by
  have hL : Directed.IsRelLink (I.prod (𝓡∂ 1)) univ
      (fun i t => Prod.map id unitInterval.sigmoid (ξ i t))
      (bandSet b ∪ arcSet a) := ⟨n, m, b, a, hp, rfl⟩
  -- the heights of the points of the link lie in a smaller interval
  have h01 : ∀ q ∈ bandSet b ∪ arcSet a, (q.2 : ℝ) ∈ ball (1 / 2 : ℝ) (1 / 2) := by
    intro q hq
    have key : (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      by_cases hb : q ∈ regionBoundary (I.prod (𝓡∂ 1)) univ
      · obtain ⟨i, t, -, rfl⟩ := exists_eq_of_mem_regionBoundary hL hq hb
        exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
      · rw [regionBoundary_univ_eq_boundary, ModelWithCorners.boundary_prod, boundary_Icc] at hb
        have h2 : q.2 ∉ ({⊥, ⊤} : Set unitInterval) := fun h => hb (Or.inl ⟨mem_univ _, h⟩)
        rw [mem_insert_iff, mem_singleton_iff, not_or] at h2
        exact ⟨unitInterval.pos_iff_ne_zero.2 h2.1, unitInterval.lt_one_iff_ne_one.2 h2.2⟩
    rw [Real.ball_eq_Ioo]
    norm_num
    exact key
  have hc : IsCompact ((fun q : F × unitInterval => (q.2 : ℝ)) '' (bandSet b ∪ arcSet a)) :=
    hp.isCompact_union.image (by fun_prop)
  obtain ⟨r, ⟨hr0, hr⟩, hLr⟩ := exists_pos_lt_subset_ball (by norm_num) hc.isClosed
    (image_subset_iff.2 h01)
  -- the inverse of the sigmoid function there, extended to the line
  have hlog : ContDiffOn ℝ ∞ (fun s : ℝ => -Real.log (s⁻¹ - 1)) (ball (1 / 2) (1 / 2)) := by
    intro s hs
    rw [Real.ball_eq_Ioo] at hs
    norm_num at hs
    have h1 : s⁻¹ - 1 ≠ 0 := (sub_pos.2 ((one_lt_inv₀ hs.1).2 hs.2)).ne'
    exact (((contDiffAt_inv ℝ hs.1.ne').sub contDiffAt_const).log h1).neg.contDiffWithinAt
  obtain ⟨l, hl, hll, -⟩ := FlatPrimitive.exists_contDiff_eqOn_ball hr0 hr hlog
  have hls : ∀ h : ℝ, Real.sigmoid h ∈ ball (1 / 2 : ℝ) r → l (Real.sigmoid h) = h := by
    intro h hh
    rw [hll (ball_subset_closedBall hh), Real.sigmoid_def]
    simp
  have hsl : ∀ s ∈ ball (1 / 2 : ℝ) r, Real.sigmoid (l s) = s := by
    intro s hs
    obtain ⟨h, rfl⟩ : s ∈ range Real.sigmoid := by
      have hs' := ball_subset_ball hr.le hs
      rw [Real.ball_eq_Ioo] at hs'
      norm_num at hs'
      rwa [Real.range_sigmoid]
    rw [hls h hs]
  let g : F × unitInterval → F × ℝ := fun q => (q.1, l q.2)
  have hg : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞ g :=
    contMDiff_fst.prodMk (hl.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have hsg : ∀ q : F × unitInterval, (q.2 : ℝ) ∈ ball (1 / 2 : ℝ) r →
      Prod.map id unitInterval.sigmoid (g q) = q := fun q hq =>
    Prod.ext rfl (Subtype.ext (hsl _ hq))
  have hgs : ∀ q : F × ℝ, Prod.map id unitInterval.sigmoid q ∈ bandSet b ∪ arcSet a →
      g (Prod.map id unitInterval.sigmoid q) = q := fun q hq =>
    Prod.ext rfl (hls _ (hLr (mem_image_of_mem _ hq)))
  have hLs : ∀ q ∈ bandSet b ∪ arcSet a, Prod.map id unitInterval.sigmoid (g q) = q := fun q hq =>
    hsg q (hLr (mem_image_of_mem _ hq))
  refine ⟨g, hp.comp_left hg (LeftInvOn.injOn hLs) (fun q hq => ?_) (fun q hq hb => ?_)
    (fun q hq hb => ?_) fun i t _ hi _ => hgs _ hi, hLs⟩
  · refine injective_mfderiv_of_eventually_leftInverse (hg.mdifferentiableAt (by simp))
      (contMDiff_squeeze.mdifferentiableAt (by simp)) ?_
    filter_upwards [(isOpen_ball.preimage (by fun_prop : Continuous fun q : F × unitInterval =>
      (q.2 : ℝ))).mem_nhds (hLr (mem_image_of_mem _ hq))] with p hp using hsg p hp
  · rw [regionBoundary_univ_eq_boundary, ModelWithCorners.boundary_prod] at hb ⊢
    exact ⟨mem_univ _, fun h => h.elim (fun h => by
      simpa [ModelWithCorners.Boundaryless.boundary_eq_empty] using h.2) fun h => hb (Or.inr h)⟩
  · obtain ⟨i, t, ht, rfl⟩ := exists_eq_of_mem_regionBoundary hL hq hb
    rw [hgs _ hq]
    exact ⟨mem_univ _, hξ.2.2.2 i t ht⟩

/-- **The squeeze.**  For framed points on the level `0` of `F × ℝ`, the relative skein module of
`F × ℝ` is that of `F × [0, 1]` with the squeezed framed points; the class of a relative framed link
goes to the class of the squeezed link. -/
theorem exists_linearEquiv_squeeze [FiniteDimensional ℝ E] (o : Manifold.Orientation I F)
    (hξ : IsFramedPoints (I.prod 𝓘(ℝ, ℝ)) univ ξ) (h0 : ∀ i t, (ξ i t).2 = 0) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ e : Directed.RelSkeinModule (thickenedOrientation o) univ ξ R A ≃ₗ[R]
        Directed.RelSkeinModule (o.prod (Manifold.Orientation.icc 0 1)) univ
          (fun i t => Prod.map id unitInterval.sigmoid (ξ i t)) R A,
      ∀ L, Directed.IsRelLink (I.prod 𝓘(ℝ, ℝ)) univ ξ L →
        e (Directed.RelSkeinModule.mk _ univ ξ R A L) =
          Directed.RelSkeinModule.mk _ univ _ R A (Prod.map id unitInterval.sigmoid '' L) := by
  have hinj : Injective (Prod.map (id : F → F) unitInterval.sigmoid) :=
    injective_id.prodMap unitInterval.sigmoid_injective
  have hξ' := isFramedPoints_comp hξ contMDiff_squeeze hinj
    (injective_mfderiv_of_preserves (preserves_squeeze o)) fun x hx => by
      rw [regionBoundary_univ_eq_boundary, ModelWithCorners.boundary_prod] at hx ⊢
      exact hx.elim (fun h => by
        simpa [ModelWithCorners.Boundaryless.boundary_eq_empty] using h.2) Or.inr
  obtain ⟨f, hf⟩ := RelEmbedding.exists_linearMap contMDiff_squeeze hinj (preserves_squeeze o)
    (mapsTo_univ _ univ) hξ' R A
  -- the shift of the levels, an inverse up to isotopy
  have hs : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) fun s : unitInterval => (s : ℝ) - 1 / 2 :=
    (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero).sub mdifferentiable_const
  let c : F × unitInterval → F × ℝ := Prod.map id fun s => (s : ℝ) - 1 / 2
  have hc : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞ c :=
    contMDiff_id.prodMap (contMDiff_subtypeVal_Icc.sub contMDiff_const)
  have hcinj : Injective c := injective_id.prodMap ((sub_left_injective).comp Subtype.val_injective)
  have hco : (o.prod (Manifold.Orientation.icc 0 1)).Preserves (thickenedOrientation o) c :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id o)
      (fun s => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
          ((hasDerivAt_id (s : ℝ)).sub_const (1 / 2)) one_pos _)
        (Manifold.Orientation.preserves_subtypeVal_Icc s)
        (by fun_prop : Differentiable ℝ fun s : ℝ => s - 1 / 2).mdifferentiable.mdifferentiableAt
        (contMDiff_subtypeVal_Icc.mdifferentiable one_ne_zero s)) mdifferentiable_id hs
  have e : (fun i t => c (Prod.map id unitInterval.sigmoid (ξ i t))) = ξ := by
    funext i t
    refine Prod.ext rfl ?_
    change Real.sigmoid (ξ i t).2 - 1 / 2 = (ξ i t).2
    rw [h0, Real.sigmoid_zero]
    norm_num
  have hg := RelEmbedding.exists_linearMap hc hcinj hco (mapsTo_univ _ univ) (e.symm ▸ hξ) R A
  rw [e] at hg
  obtain ⟨g, hg⟩ := hg
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine Directed.RelSkeinModule.hom_ext fun L hL => ?_
    rw [LinearMap.comp_apply, hf L hL, hg _ (RelEmbedding.isRelLink_image contMDiff_squeeze hinj
      (preserves_squeeze o) (mapsTo_univ _ univ) hξ' hL), LinearMap.id_apply]
    -- the composite moves the levels increasingly and fixes the level `0`
    let τ : ℝ → ℝ → ℝ := fun u h => (1 - u) * h + u * (Real.sigmoid h - 1 / 2)
    have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => τ q.1 q.2 :=
      ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
        (contDiff_fst.mul (((contDiff_sigmoid.of_le le_top).comp contDiff_snd).sub contDiff_const))
    have hder : ∀ u h, HasDerivAt (τ u)
        ((1 - u) * 1 + u * (Real.sigmoid h * (1 - Real.sigmoid h))) h := fun u h =>
      ((hasDerivAt_id h).const_mul (1 - u)).add
        (((Real.hasDerivAt_sigmoid h).sub_const (1 / 2)).const_mul u)
    have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ h, 0 < deriv (τ u) h := by
      intro u hu h
      rw [(hder u h).deriv]
      have := mul_pos (Real.sigmoid_pos h) (sub_pos.2 (Real.sigmoid_lt_one h))
      rcases hu.1.eq_or_lt with rfl | hu'
      · norm_num
      · nlinarith [hu.2]
    have hJ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        fun z : ℝ × F × ℝ => Prod.map (id : F → F) (τ z.1) z.2 :=
      (contMDiff_fst.comp contMDiff_snd).prodMk
        (hτ.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)))
    have hJo : ∀ u ∈ Icc (0 : ℝ) 1, (thickenedOrientation o).Preserves (thickenedOrientation o)
        (Prod.map (id : F → F) (τ u)) := fun u hu =>
      thickenedOrientation_preserves_prodMap_id o (fun h => (hder u h).differentiableAt) (hpos u hu)
    have hiso := hL.relBandIsotopic_image_of_fixed (fun u => Prod.map (id : F → F) (τ u)) hJ
      (fun u hu => (injective_id.prodMap (strictMono_of_deriv_pos (hpos u hu)).injective).injOn)
      (fun u hu x _ => injective_mfderiv_of_preserves (hJo u hu) x)
      (fun u hu x _ hx => RelEmbedding.mem_sdiff_regionBoundary
        (hJ.comp (contMDiff_const.prodMk contMDiff_id)) (hJo u hu) (mapsTo_univ _ _)
        ⟨mem_univ _, hx⟩) fun u hu x hx hb => by
      obtain ⟨i, t, -, rfl⟩ := exists_eq_of_mem_regionBoundary hL hx hb
      refine Prod.ext rfl ?_
      simp [τ, h0]
    have h1 :=
      Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic (thickenedOrientation o) univ ξ R A hiso
    have e0 : Prod.map (id : F → F) (τ 0) = id := funext fun x => Prod.ext rfl (by simp [τ])
    have e1 : Prod.map (id : F → F) (τ 1) = fun x => c (Prod.map id unitInterval.sigmoid x) :=
      funext fun x => Prod.ext rfl (by
        change (1 - 1) * x.2 + 1 * (Real.sigmoid x.2 - 1 / 2) = Real.sigmoid x.2 - 1 / 2
        ring)
    rw [e0, e1, image_id] at h1
    rw [image_image, h1]
  refine ⟨LinearEquiv.ofBijective f ⟨LeftInverse.injective (DFunLike.congr_fun hgf),
    LinearMap.range_eq_top.1 (eq_top_iff.2 fun y _ => ?_)⟩, hf⟩
  induction y using Directed.RelSkeinModule.induction_on with
  | mk L hL =>
    obtain ⟨n, m, b, a, hp, rfl⟩ := hL
    obtain ⟨g, hg, hgs⟩ := exists_isRelLinkParam_squeeze hξ hp
    refine ⟨_, (hf _ ⟨n, m, _, _, hg, rfl⟩).trans ?_⟩
    rw [bandSet_comp, arcSet_map, ← image_union, image_image, image_congr hgs, image_id']
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | smul r x hx => exact Submodule.smul_mem _ r (hx trivial)

end MixedLemmas.Skein
