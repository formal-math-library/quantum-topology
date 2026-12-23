import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Handle
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.TorusLift
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Translation

/-!
# Straightening a point by the torus trick

An open embedding `h` of space is made a local diffeomorphism at the origin by a change inside a
compact set, given an immersion `F` near the origin and a homeomorphism `f` of the torus such that
`h ∘ F` is, through `f`, a local diffeomorphism of the standard torus: the bounded lift of `f` is
squeezed into a ball, and the germ of `F` is extended to a diffeomorphism of compact support.

## Main results

* `Canon.Smoothing.exists_regular_origin`
* `Canon.Smoothing.exists_regular_origin_of_diffeomorph`
-/

noncomputable section

open Set Filter Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A supported diffeotopy ends at a homeomorphism of compact support, everywhere a local
diffeomorphism. -/
theorem exists_homeomorph_of_isSupportedDiffeotopic {G : E3 → E3}
    (hG : IsSupportedDiffeotopic G) :
    ∃ β : E3 ≃ₜ E3, (∀ x, β x = G x) ∧ (∃ C, IsCompact C ∧ ∀ x ∉ C, β x = x) ∧
      ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ β x := by
  obtain ⟨g, C, hC, hg, hgC, -, rfl, hgi, hgd⟩ := hG
  have hgt : ∀ t, ContDiff ℝ ∞ (g t) := fun t => hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨ψ, hψ, hψg, hgψ⟩ := exists_inverse_family hg
    (fun t => ⟨hgi t, surjective_of_eq_id_outside (hgt t) (hgd t) hC (hgC t)⟩) hgd
  have hψ1 : ContDiff ℝ ∞ (ψ 1) := hψ.comp (contDiff_const.prodMk contDiff_id)
  let d : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    { toFun := g 1
      invFun := ψ 1
      left_inv := hψg 1
      right_inv := hgψ 1
      contMDiff_toFun := (hgt 1).contMDiff
      contMDiff_invFun := hψ1.contMDiff }
  exact ⟨d.toHomeomorph, fun _ => rfl, ⟨C, hC, hgC 1⟩, d.isLocalDiffeomorph⟩

/-- A homeomorphism of compact support carries the origin to any point and is a local
diffeomorphism there. -/
theorem exists_homeomorph_apply_zero (p : E3) :
    ∃ S : E3 ≃ₜ E3, S 0 = p ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, S x = x) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ S 0 := by
  set c : ℝ := (‖p‖ + 1)⁻¹
  have hc : 0 < c := by positivity
  let Q : E3 →L[ℝ] E3 := c • ContinuousLinearMap.id ℝ E3
  have hQ : ∀ x, Q x = c • x := fun x => rfl
  have hp : p ∈ slab Q := by
    change ‖Q p‖ < 1
    rw [hQ, norm_smul, Real.norm_of_nonneg hc.le, inv_mul_lt_one₀ (by positivity)]
    linarith
  set v := expand Q p
  let T : E3 ≃ₜ E3 := Homeomorph.addRight v
  have hR : ∀ x, T x ≠ x → ‖x‖ ≤ c⁻¹ * shrinkFactor Q x := fun x _ => by
    rw [le_inv_mul_iff₀ hc]
    have h := norm_map_le_shrinkFactor Q x
    rwa [hQ, norm_smul, Real.norm_of_nonneg hc.le] at h
  have hCb : ∀ x, ‖T x - x‖ ≤ ‖v‖ := fun x => by simp [T]
  have h0 : shrink Q 0 = 0 := by simp [shrink]
  have h0' : (0 : E3) ∈ slab Q := by simp [slab]
  refine ⟨squeeze Q T hCb hR, ?_, ⟨closedBall 0 c⁻¹, isCompact_closedBall _ _, fun x hx =>
    squeeze_of_lt_norm Q T hCb hR (by simpa using hx)⟩, ?_⟩
  · conv_lhs => rw [← h0]
    rw [squeeze_shrink]
    simp [T, v, shrink_expand Q hp]
  · have hT : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => x + v) (expand Q 0) :=
      (⟨Equiv.addRight v, (contDiff_id.add contDiff_const).contMDiff,
        (contDiff_id.add contDiff_const).contMDiff⟩ :
        Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞).isLocalDiffeomorph (expand Q 0)
    refine ((isLocalDiffeomorphAt_expand Q h0').comp (K := 𝓡 3) (P := E3)
      (hT.comp (K := 𝓡 3) (P := E3) (isLocalDiffeomorphAt_shrink Q _))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_slab Q).mem_nhds h0'] with z hz
    exact if_pos hz

/-- The core of the torus trick, for an immersion with the identity as differential at the origin
fixed by it. -/
theorem exists_regular_origin_aux {h : E3 → E3} (hh : IsOpenEmbedding h) {F : E3 → E3}
    {U : Set E3} (hU : IsOpen U) (h0U : 0 ∈ U) (hF : ContDiffOn ℝ ∞ F U) (hF0 : F 0 = 0)
    (hFd : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ E3) {g : E3 ≃ₜ E3} {C : ℝ}
    (hC : ∀ x, ‖g x - x‖ ≤ C)
    (hreg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => h (F (g.symm y))) (g 0)) :
    ∃ h' : E3 → E3, IsOpenEmbedding h' ∧ range h' = range h ∧
      (∃ K : Set E3, IsCompact K ∧ EqOn h' h Kᶜ) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h' 0 := by
  let I₁ : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3
  have hI0 : (0 : E3) ∈ slab I₁ := by simp [slab]
  have hV : IsOpen (slab I₁ ∩ expand I₁ ⁻¹' U) :=
    (continuousOn_expand I₁).isOpen_inter_preimage (isOpen_slab I₁) hU
  have hexp0 : expand I₁ (0 : E3) = 0 := by simp [expand]
  have hf : ContDiffOn ℝ ∞ (F ∘ expand I₁) (slab I₁ ∩ expand I₁ ⁻¹' U) :=
    hF.comp ((contDiffOn_expand I₁).mono inter_subset_left) fun z hz => hz.2
  have hexpd : fderiv ℝ (expand I₁) (0 : E3) = ContinuousLinearMap.id ℝ E3 := by
    have hc : DifferentiableAt ℝ (fun z : E3 => (√(1 - ‖I₁ z‖ ^ 2))⁻¹) 0 :=
      ((((contDiffAt_const (c := (1 : ℝ))).sub (I₁.contDiff.contDiffAt.norm_sq ℝ)).sqrt
        (by simp)).inv (by simp)).differentiableAt (n := (∞ : WithTop ℕ∞)) (by simp)
    exact (hc.hasFDerivAt.smul (hasFDerivAt_id (0 : E3))).fderiv.trans (by ext v; simp)
  have hdet : 0 < LinearMap.det (fderiv ℝ (F ∘ expand I₁) 0).toLinearMap := by
    rw [fderiv_comp, hexp0, hFd, hexpd]
    · simp
    · rw [hexp0]
      exact (hF.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)
    · exact ((contDiffOn_expand I₁).contDiffAt ((isOpen_slab I₁).mem_nhds hI0)).differentiableAt
        (by simp)
  obtain ⟨δ, ⟨G, hG, hGe⟩, hδ : 0 < δ⟩ := ((LocalDiffeotopy.exists_isSupportedDiffeotopic_germ hV
    ⟨hI0, by simpa [hexp0] using h0U⟩ hf (by simp [hexp0, hF0]) hdet one_pos).and
      self_mem_nhdsWithin).exists
  obtain ⟨β, hβG, ⟨Cβ, hCβ, hβC⟩, -⟩ := exists_homeomorph_of_isSupportedDiffeotopic hG
  let Q : E3 →L[ℝ] E3 := δ • ContinuousLinearMap.id ℝ E3
  have hQ : ∀ x, Q x = δ • x := fun x => rfl
  let s : E3 ≃ₜ E3 := Homeomorph.smulOfNeZero δ hδ.ne'
  let m : E3 ≃ₜ E3 := ((s.trans (Homeomorph.addRight (g 0))).trans g.symm).trans s.symm
  have hm : ∀ x, m x = δ⁻¹ • g.symm (δ • x + g 0) := fun x => rfl
  have hCm : ∀ x, ‖m x - x‖ ≤ δ⁻¹ * (C + ‖g 0‖) := fun x => by
    set y := δ • x + g 0
    have e : m x - x = δ⁻¹ • (g.symm y - y + g 0) := by
      rw [hm, smul_add, smul_sub, smul_add δ⁻¹ (δ • x), smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ le_rfl))
      (inv_pos.2 hδ).le
    rw [norm_sub_rev]
    simpa using hC (g.symm y)
  have hRm : ∀ x, m x ≠ x → ‖x‖ ≤ δ⁻¹ * shrinkFactor Q x := fun x _ => by
    rw [le_inv_mul_iff₀ hδ]
    have h := norm_map_le_shrinkFactor Q x
    rwa [hQ, norm_smul, Real.norm_of_nonneg hδ.le] at h
  let q := squeeze Q m hCm hRm
  refine ⟨fun x => h (β (q x)), hh.comp (β.isOpenEmbedding.comp q.isOpenEmbedding), ?_,
    ⟨Cβ ∪ closedBall 0 δ⁻¹, hCβ.union (isCompact_closedBall _ _), fun x hx => ?_⟩, ?_⟩
  · exact (range_comp h (β ∘ q)).trans (by rw [range_comp, q.range_coe, image_univ, β.range_coe,
      image_univ])
  · simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    change h (β (squeeze Q m hCm hRm x)) = h x
    rw [squeeze_of_lt_norm Q m hCm hRm hx.2, hβC x hx.1]
  have h0Q : (0 : E3) ∈ slab Q := by simp [slab]
  have hexpQ : expand Q (0 : E3) = 0 := by simp [expand]
  have hm0 : m 0 = 0 := by simp [hm]
  have hq0 : q 0 = 0 := by
    have h := squeeze_shrink Q m hCm hRm 0
    rwa [hm0, show shrink Q (0 : E3) = 0 by simp [shrink]] at h
  have hT : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => δ • x + g 0) (expand Q 0) :=
    (⟨(s.trans (Homeomorph.addRight (g 0))).toEquiv,
      ((contDiff_id.const_smul δ).add contDiff_const).contMDiff,
      ((contDiff_id.add contDiff_const).const_smul δ⁻¹).contMDiff⟩ : Diffeomorph (𝓡 3)
        (𝓡 3) E3 E3 ∞)
      |>.isLocalDiffeomorph (expand Q 0)
  refine ((isLocalDiffeomorphAt_expand Q h0Q).comp (K := 𝓡 3) (P := E3)
    (hT.comp (K := 𝓡 3) (P := E3) (f := fun x => δ • x + g 0)
      (g := fun y => h (F (g.symm y))) (by rwa [hexpQ, smul_zero,
        zero_add]))).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ x in 𝓝 (0 : E3), q x ∈ closedBall (0 : E3) 1 :=
    q.continuous.continuousAt.preimage_mem_nhds (by rw [hq0]; exact closedBall_mem_nhds _ one_pos)
  filter_upwards [hnear, (isOpen_slab Q).mem_nhds h0Q] with x hx hxs
  set y := g.symm (δ • expand Q x + g 0)
  have hqx : q x = shrink Q (δ⁻¹ • y) := (if_pos hxs).trans (congrArg (shrink Q) (hm _))
  have key : δ • shrink Q (δ⁻¹ • y) = shrink I₁ y := by
    simp only [shrink, shrinkFactor, hQ, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    rw [mul_left_comm, mul_inv_cancel₀ hδ.ne', mul_one]
    rfl
  show h (β (q x)) = _
  rw [hβG, hGe _ hx, hqx, comp_apply, key, expand_shrink]
  rfl

/-- An open embedding of space is made a local diffeomorphism at the origin inside a compact set,
given an immersion `F` near the origin and a homeomorphism `f` of the torus through which `h ∘ F`
is a local diffeomorphism. -/
theorem exists_regular_origin {h : E3 → E3} (hh : IsOpenEmbedding h) {F : E3 → E3}
    (hF : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F 0)
    (f : FlatTorus.Space 3 ≃ₜ FlatTorus.Space 3) {χ : FlatTorus.Space 3 → E3}
    (hχ : ∀ᶠ x in 𝓝 0, χ (FlatTorus.quot x) = h (F x))
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (χ ∘ f.symm) (f (FlatTorus.quot 0))) :
    ∃ h' : E3 → E3, IsOpenEmbedding h' ∧ range h' = range h ∧
      (∃ K : Set E3, IsCompact K ∧ EqOn h' h Kᶜ) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h' 0 := by
  obtain ⟨L, g, hq, -, C, hC⟩ := exists_bounded_lift f
  obtain ⟨Φ, h0Φ, hΦ⟩ := hF
  have hFU : ContDiffOn ℝ ∞ F Φ.source := Φ.contMDiffOn.contDiffOn.congr hΦ
  have hF' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F 0 := ⟨Φ, h0Φ, hΦ⟩
  let D : E3 ≃L[ℝ] E3 := (hF'.mfderivToContinuousLinearEquiv (by simp) :)
  have hD : (D : E3 →L[ℝ] E3) = fderiv ℝ F 0 := by
    ext v : 1
    change mfderiv (𝓡 3) (𝓡 3) F 0 v = _
    rw [mfderiv_eq_fderiv]
    rfl
  let A : E3 ≃ₜ E3 := D.toHomeomorph.trans (Homeomorph.addRight (F 0))
  have hA : ∀ x, A x = D x + F 0 := fun x => rfl
  have hAs : ∀ x, A.symm x = D.symm (x + -F 0) := fun x => rfl
  have hFd : HasFDerivAt F (D : E3 →L[ℝ] E3) 0 := by
    rw [hD]
    exact ((hFU.contDiffAt (Φ.open_source.mem_nhds h0Φ)).differentiableAt (by simp)).hasFDerivAt
  have hF'd : fderiv ℝ (fun x => A.symm (F x)) 0 = ContinuousLinearMap.id ℝ E3 :=
    ((D.symm : E3 →L[ℝ] E3).hasFDerivAt.comp (0 : E3) (hFd.add_const (-F 0))).fderiv.trans
      (by ext v; simp)
  have hev : (fun y => h (A (A.symm (F (g.symm y))))) =ᶠ[𝓝 (g 0)]
      fun y => χ (f.symm (FlatTorus.quot (L y))) := by
    have hg : Tendsto g.symm (𝓝 (g 0)) (𝓝 0) := by
      simpa using g.symm.continuous.tendsto (g 0)
    filter_upwards [hg.eventually hχ] with y hy
    rw [A.apply_symm_apply, ← hy]
    congr 1
    rw [← f.symm_apply_apply (FlatTorus.quot (g.symm y)), ← hq, g.apply_symm_apply]
  have hLq : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun y => FlatTorus.quot (L y)) (g 0) :=
    (L.toDiffeomorph.isLocalDiffeomorph (g 0)).comp (K := 𝓡 3) (P := FlatTorus.Space 3)
      (TorusTranslation.isLocalDiffeomorph_quot (L (g 0)))
  have hreg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun y => h (A (A.symm (F (g.symm y))))) (g 0) :=
    (hLq.comp (K := 𝓡 3) (P := E3) (f := fun y => FlatTorus.quot (L y))
      (g := χ ∘ f.symm) (by rw [hq]; exact hf)).congr_of_eventuallyEq hev
  obtain ⟨h₁, hh₁, hr₁, ⟨K, hK, hKeq⟩, hd₁⟩ := exists_regular_origin_aux
    (hh.comp A.isOpenEmbedding) Φ.open_source h0Φ
    ((D.symm : E3 →L[ℝ] E3).contDiff.comp_contDiffOn (hFU.add contDiffOn_const) :
      ContDiffOn ℝ ∞ (fun x => A.symm (F x)) Φ.source)
    (by change D.symm (F 0 + -F 0) = 0; simp) hF'd hC hreg
  obtain ⟨S, hS0, ⟨K', hK', hK'eq⟩, hSd⟩ := exists_homeomorph_apply_zero (F 0)
  refine ⟨fun x => h₁ (A.symm (S x)), hh₁.comp (A.symm.isOpenEmbedding.comp S.isOpenEmbedding),
    ?_, ⟨A '' K ∪ K', (hK.image A.continuous).union hK', fun x hx => ?_⟩, ?_⟩
  · exact (range_comp h₁ (A.symm ∘ S)).trans (by rw [range_comp, S.range_coe, image_univ,
      A.symm.range_coe, image_univ, hr₁, range_comp, A.range_coe, image_univ])
  · simp only [compl_union, mem_inter_iff, mem_compl_iff] at hx
    change h₁ (A.symm (S x)) = h x
    rw [hK'eq x hx.2, hKeq fun hk => hx.1 ⟨_, hk, A.apply_symm_apply x⟩, comp_apply,
      A.apply_symm_apply]
  · have hAd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ A.symm (S 0) :=
      (⟨A.symm.toEquiv, ((D.symm : E3 →L[ℝ] E3).contDiff.comp
          (contDiff_id.add contDiff_const)).contMDiff,
        ((D : E3 →L[ℝ] E3).contDiff.add contDiff_const).contMDiff⟩ :
          Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞) |>.isLocalDiffeomorph (S 0)
    exact hSd.comp (K := 𝓡 3) (P := E3)
      (hAd.comp (K := 𝓡 3) (P := E3) (g := h₁) (by rwa [hS0, hAs, add_neg_cancel, map_zero]))

/-- If a manifold `X` homeomorphic to the torus carries near the base point the smooth structure
pulled back by `h ∘ F`, and is diffeomorphic to the standard torus, then `h` can be made a local
diffeomorphism at the origin inside a compact set. -/
theorem exists_regular_origin_of_diffeomorph {h : E3 → E3} (hh : IsOpenEmbedding h) {F : E3 → E3}
    (hF : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F 0) {X : Type*} [TopologicalSpace X]
    [ChartedSpace E3 X] (e : FlatTorus.Space 3 ≃ₜ X) {χ : X → E3}
    (hχ : ∀ᶠ x in 𝓝 0, χ (e (FlatTorus.quot x)) = h (F x))
    (hreg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ (e (FlatTorus.quot 0)))
    (Φ : Diffeomorph (𝓡 3) (𝓡 3) X (FlatTorus.Space 3) ∞) :
    ∃ h' : E3 → E3, IsOpenEmbedding h' ∧ range h' = range h ∧
      (∃ K : Set E3, IsCompact K ∧ EqOn h' h Kᶜ) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h' 0 := by
  refine exists_regular_origin hh hF (e.trans Φ.toHomeomorph) (χ := χ ∘ e) hχ ?_
  have he : (χ ∘ e) ∘ (e.trans Φ.toHomeomorph).symm = χ ∘ Φ.symm := funext fun x => by simp
  rw [he]
  exact (Φ.symm.isLocalDiffeomorph _).comp (K := 𝓡 3) (P := E3) (by simpa using hreg)

end Canon.Smoothing

end
