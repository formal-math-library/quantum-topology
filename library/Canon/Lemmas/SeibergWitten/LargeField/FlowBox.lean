/-
Flow boxes of a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormCount
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SliceVolume

/-!
# Flow boxes

Let `f (w, s)` be coordinates of a piece of a three-manifold `M`, with `w` in the plane and `s` on
the line. The product of a two-form `τ` on `ℝ × M` with the differential of `s` is a density. Its
integral is the one of `τ` over the discs of constant `s`, up to the sign of the coordinates.

## Main definition

* `SeibergWitten.LargeField.lineBox f`: the coordinates of the product with the line.

## Main results

* `SeibergWitten.LargeField.exists_isSmoothFunctionFamily_comp_symm`: functions of the coordinates.
* `SeibergWitten.LargeField.abs_integral_lineBox`: integrals over a flow box.
* `SeibergWitten.LargeField.abs_integral_sq_mul_sum_eq`: the integral over the discs.
-/

open scoped ContDiff Manifold Topology
open Complex Set Manifold MeasureTheory EmbeddedContact FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Functions of the coordinates** of a flow box, as functions on the product with the line. -/
theorem exists_isSmoothFunctionFamily_comp_symm [T2Space M] {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target) {g : ℝ × ℂ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hgf : ∀ p ∈ tsupport g, p.2 ∈ f.source) :
    ∃ η : ℝ → M → ℝ, IsSmoothFunctionFamily η ∧
      (∀ t, ∀ y ∈ f.target, η t y = g (t, f.symm y)) ∧ (∀ t, ∀ y ∉ f.target, η t y = 0) ∧
      tsupport (fun p : ℝ × M => η p.1 p.2) ⊆ (fun p => (p.1, f p.2)) '' tsupport g := by
  classical
  have hA : IsCompact ((fun p : ℝ × ℂ × ℝ => (p.1, f p.2)) '' tsupport g) :=
    hgc.isCompact.image_of_continuousOn (continuousOn_fst.prodMk
      (f.continuousOn.comp continuousOn_snd hgf))
  set η : ℝ → M → ℝ := fun t y => if y ∈ f.target then g (t, f.symm y) else 0
  have hη : tsupport (fun p : ℝ × M => η p.1 p.2) ⊆ (fun p => (p.1, f p.2)) '' tsupport g := by
    refine closure_minimal (fun p hp => ?_) hA.isClosed
    by_cases h : p.2 ∈ f.target
    · have h1 : g (p.1, f.symm p.2) ≠ 0 := fun h1 => hp ((if_pos h).trans h1)
      exact ⟨_, subset_tsupport g h1, Prod.ext rfl (f.right_inv h)⟩
    · exact (hp (if_neg h)).elim
  refine ⟨η, contMDiff_of_tsupport fun p hp => ?_, fun t y h => if_pos h, fun t y h => if_neg h, hη⟩
  obtain ⟨q, hq, rfl⟩ := hη hp
  have h1 := f.map_source (hgf q hq)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℂ × ℝ) ∞
      (fun p : ℝ × M => (p.1, f.symm p.2)) (q.1, f q.2) :=
    contMDiffAt_fst.prodMk_space ((hf.contMDiffAt (f.open_target.mem_nhds h1)).comp (q.1, f q.2)
      contMDiffAt_snd)
  refine (hg.contMDiff.contMDiffAt.comp _ h2).congr_of_eventuallyEq ?_
  filter_upwards [(f.open_target.preimage continuous_snd).mem_nhds h1] with p hp using if_pos hp

/-- The last coordinate near a compact set of the flow box is a function on the whole manifold. -/
theorem exists_contMDiff_comp_eq_snd [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M]
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target)
    {P : Set (ℂ × ℝ)} (hP : IsCompact P) (hPf : P ⊆ f.source) :
    ∃ H : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ H ∧ ∀ p ∈ P, ∀ᶠ q in 𝓝 p, H (f q) = q.2 := by
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    f.open_target.isClosed_compl (hP.image_of_continuousOn (f.continuousOn.mono hPf)).isClosed
    (disjoint_compl_left_iff_subset.2 (f.mapsTo.mono_left hPf).image_subset)
  refine ⟨fun y => ρ y * (f.symm y).2, contMDiff_of_tsupport fun y hy => ?_, fun p hp => ?_⟩
  · have hyf : y ∈ f.target := by
      by_contra h1
      exact notMem_tsupport_iff_eventuallyEq.2 (hρ0.filter_mono (nhds_le_nhdsSet h1))
        (tsupport_mul_subset_left hy)
    exact ρ.contMDiff.contMDiffAt.mul (contDiff_snd.contMDiff.contMDiffAt.comp y
      (hf.contMDiffAt (f.open_target.mem_nhds hyf)))
  · filter_upwards [(f.continuousAt (hPf hp)).eventually (hρ1.filter_mono
      (nhds_le_nhdsSet (mem_image_of_mem f hp))), f.open_source.mem_nhds (hPf hp)] with q hq hqs
    rw [hq, one_mul, f.left_inv hqs]

variable {f : ℂ × ℝ → M} {H : M → ℝ}

/-- The differential of the last coordinate. -/
theorem mfderiv_mfderiv_of_eventually {p : ℂ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p) (hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ) H (f p))
    (hHf : ∀ᶠ p in 𝓝 p, H (f p) = p.2) (x : ℂ × ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ) H (f p) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p x) = x.2 := by
  have h2 := mfderiv_comp p hH hf
  have h3 : H ∘ f =ᶠ[𝓝 p] Prod.snd := hHf
  rw [h3.mfderiv_eq, mfderiv_eq_fderiv, fderiv_snd] at h2
  exact (DFunLike.congr_fun h2 x).symm

/-- Coordinates on the product of the line with a piece of a three-manifold. The last coordinate of
the piece is the second part of the first one here. -/
def lineBox (f : ℂ × ℝ → M) (q : ℂ × ℂ) : ℝ × M := (q.1.re, f (q.2, q.1.im))

variable {q : ℂ × ℂ}

theorem boxDeriv_lineBox (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (q.2, q.1.im)) (x : ℂ × ℂ) :
    boxDeriv (lineBox f) q x =
      (x.1.re, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (q.2, q.1.im) (x.2, x.1.im)) := by
  let A : ℂ × ℂ →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  have h1 : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (lineBox f q).2) q =
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (A q)).comp (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℝ) A q) :=
    mfderiv_comp q hf A.differentiableAt.mdifferentiableAt
  have h2 : fderiv ℝ (fun q => (lineBox f q).1) q = reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) :=
    (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).fderiv
  rw [mfderiv_eq_fderiv, A.fderiv] at h1
  exact Prod.ext (DFunLike.congr_fun h2 x) (DFunLike.congr_fun h1 x)

theorem contMDiffAt_lineBox (hf : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f (q.2, q.1.im)) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (lineBox f) q :=
  (reCLM.contDiff.comp contDiff_fst).contMDiff.contMDiffAt.prodMk (hf.comp q
    (contDiff_snd.prodMk (imCLM.contDiff.comp contDiff_fst)).contMDiff.contMDiffAt)

variable [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {τ : ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- The product of the differential of the last coordinate with a two-form. -/
theorem det_boxMatrix_lineBox_mul_sum
    (hf : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f (q.2, q.1.im))
    (hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ) H (f (q.2, q.1.im)))
    (hHf : ∀ᶠ p in 𝓝 (q.2, q.1.im), H (f p) = p.2) :
    (boxMatrix he (lineBox f) q).det * ∑ k, frameDeriv e k H (lineBox f q).2 *
      τ (lineBox f q) ![(0, e (k + 1) (lineBox f q).2), (0, e (k + 2) (lineBox f q).2)] =
        discDensity τ (fun w => (q.1.re, f (w, q.1.im))) q.2 := by
  have hfd := hf.mdifferentiableAt (by simp)
  set φ := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (q.2, q.1.im)
  have h0 (x : ℂ × ℂ) : boxDeriv (lineBox f) q x = (x.1.re, φ (x.2, x.1.im)) :=
    boxDeriv_lineBox hfd x
  let a : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := ContinuousAlternatingMap.ofSubsingleton ℝ
    (EuclideanSpace ℝ (Fin 3)) ℝ 0 (mfderiv (𝓡 3) 𝓘(ℝ) H (f (q.2, q.1.im)))
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
    (τ (lineBox f q)).compContinuousLinearMap (.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  have ha (x : ℂ × ℝ) : a ![φ x] = x.2 := mfderiv_mfderiv_of_eventually hfd hH hHf x
  have h2 := det_boxMatrix_mul_sum he (Φ := lineBox f) (p := q)
    (by rw [h0]; exact Prod.ext rfl (map_zero φ)) a η
    (u := φ (0, 1)) (v := φ (1, 0)) (w := φ (I, 0))
    (by rw [h0]; rfl) (by rw [h0]; rfl) (by rw [h0]; rfl)
  rw [ha, ha, ha, one_mul, zero_mul, zero_mul, sub_zero, add_zero] at h2
  have hη (x y : EuclideanSpace ℝ (Fin 3)) : η ![x, y] = τ (lineBox f q) ![(0, x), (0, y)] :=
    congrArg (τ (lineBox f q)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have h3 := discDensity_comp (τ := τ) (Φ := lineBox f) (Ψ := fun w => (q.1, w)) (z := q.2)
    ((contMDiffAt_lineBox hf).of_le (by simp)) (by fun_prop)
  have h4 : fderiv ℝ (fun w => (q.1, w)) q.2 = .inr ℝ ℂ ℂ := (hasFDerivAt_prodMk_right _ _).fderiv
  rw [h4] at h3
  refine (congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => congrArg (_ * ·)
    (hη _ _).symm)).trans (h2.trans ((hη _ _).trans (Eq.trans ?_ h3.symm)))
  refine congrArg (τ (lineBox f q)) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · exact (h0 (0, 1)).symm
  · exact (h0 (0, I)).symm

/-- The coordinates keep volumes. -/
theorem integral_comp_re_im (G : ℝ × ℂ × ℝ → ℝ) :
    ∫ q : ℂ × ℂ, G (q.1.re, q.2, q.1.im) = ∫ p, G p := by
  let T : ℂ × ℂ ≃ᵐ ℝ × ℂ × ℝ := (measurableEquivRealProd.prodCongr (.refl ℂ)).trans
    (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl ℝ).prodCongr .prodComm))
  have hT : MeasurePreserving T := ((MeasurePreserving.id volume).prod
    Measure.measurePreserving_swap).comp ((MeasurePreserving.mk MeasurableEquiv.prodAssoc.measurable
      Measure.prodAssoc_prod).comp (volume_preserving_equiv_real_prod.prod (.id volume)))
  exact hT.integral_comp' G

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **Integrals over a flow box.** -/
theorem abs_integral_lineBox {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f f.source)
    (hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target) {Q : Set (ℂ × ℝ)}
    (hQ : IsPreconnected Q) (hQf : Q ⊆ f.source) {F : ℝ × M → ℝ} (hF : Continuous F)
    (hFQ : ∀ t, ∀ y ∉ f '' Q, F (t, y) = 0) {G : ℝ × ℂ × ℝ → ℝ} (hGQ : ∀ t, ∀ y ∉ Q, G (t, y) = 0)
    (h : ∀ q : ℂ × ℂ, (q.2, q.1.im) ∈ Q →
      (boxMatrix he (lineBox f) q).det * F (lineBox f q) = G (q.1.re, q.2, q.1.im)) :
    |∫ q, F q ∂(volume.prod (frameVolume e))| = |∫ p, G p| := by
  let W : Set (ℂ × ℂ) := {q | (q.2, q.1.im) ∈ f.source}
  have hc : Continuous fun q : ℂ × ℂ => (q.2, q.1.im) := by fun_prop
  have hW : IsOpen W := f.open_source.preimage hc
  have hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (lineBox f) W := fun q hq =>
    (contMDiffAt_lineBox (hf.contMDiffAt (f.open_source.mem_nhds hq))).contMDiffWithinAt
  have hinj : InjOn (lineBox f) W := fun q hq q' hq' h => by
    have h1 := f.injOn hq hq' (congrArg Prod.snd h)
    exact Prod.ext (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h1)) (congrArg Prod.fst h1)
  have himm : ∀ q ∈ W, Function.Injective (boxDeriv (lineBox f) q) := fun q hq x y hxy => by
    have h1 : f.MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
      ⟨hf.mdifferentiableOn (by simp), hf'.mdifferentiableOn (by simp)⟩
    have h3 := boxDeriv_lineBox (h1.mdifferentiableAt hq)
    rw [h3, h3] at hxy
    have h2 := h1.mfderiv_injective hq (congrArg Prod.snd hxy)
    exact Prod.ext (Complex.ext (congrArg Prod.fst hxy) (congrArg Prod.snd h2))
      (congrArg Prod.fst h2)
  have h1 := setIntegral_image_eq he hW hΦ hW.measurableSet subset_rfl hinj himm (g := F)
    hF.aestronglyMeasurable
  -- the determinant has one sign
  have hQ' : IsPreconnected ((fun q : ℂ × ℂ => (q.2, q.1.im)) ⁻¹' Q) := by
    have h2 : Continuous fun p : ℝ × ℂ × ℝ => (equivRealProdCLM.symm (p.1, p.2.2), p.2.1) := by
      fun_prop
    convert (isPreconnected_univ.prod hQ).image _ h2.continuousOn using 1
    refine Subset.antisymm (fun q hq => ?_) ?_
    · exact ⟨(q.1.re, q.2, q.1.im), ⟨mem_univ _, hq⟩, Prod.ext (Complex.ext rfl rfl) rfl⟩
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact hp
  have hd := (continuousOn_det_boxMatrix he hW hΦ).mono (preimage_mono hQf)
  have h2 := hQ'.eq_or_eq_neg_of_sq_eq hd.abs hd (fun q _ => sq_abs _) fun {q} hq =>
    (isUnit_det_boxMatrix he (himm q (hQf hq))).ne_zero
  obtain ⟨ε, hε, h3⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ q : ℂ × ℂ, (q.2, q.1.im) ∈ Q →
      |(boxMatrix he (lineBox f) q).det| = ε * (boxMatrix he (lineBox f) q).det :=
    h2.elim (fun h => ⟨1, abs_one, fun q hq => (h hq).trans (one_mul _).symm⟩) fun h =>
      ⟨-1, by simp, fun q hq => (h hq).trans (neg_one_mul _).symm⟩
  have h4 (q : ℂ × ℂ) (hq : q ∈ W) : |(boxMatrix he (lineBox f) q).det| • F (lineBox f q) =
      ε * G (q.1.re, q.2, q.1.im) := by
    by_cases hqQ : (q.2, q.1.im) ∈ Q
    · rw [h3 q hqQ, smul_eq_mul, mul_assoc, h q hqQ]
    · rw [hGQ _ _ hqQ, mul_zero]
      refine (congrArg _ (hFQ _ _ ?_)).trans (smul_zero _)
      rintro ⟨p, hp, hpq⟩
      exact hqQ (f.injOn (hQf hp) hq hpq ▸ hp)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := lineBox f '' W) fun x hx =>
    hFQ x.1 x.2 ?_, h1, setIntegral_congr_fun hW.measurableSet h4,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_, integral_const_mul, abs_mul, hε,
    one_mul, integral_comp_re_im]
  · rw [hGQ _ _ fun h => hq (hQf h), mul_zero]
  · rintro ⟨p, hp, hpx⟩
    exact hx ⟨(⟨x.1, p.2⟩, p.1), hQf hp, Prod.ext rfl hpx⟩

include he in
/-- **The product of a two-form with the differential of the last coordinate**: its integral is the
one over the discs across the lines, up to the sign. -/
theorem abs_integral_sq_mul_sum_eq {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f f.source)
    (hf' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ f.symm f.target) {Q : Set (ℂ × ℝ)}
    (hQ : IsPreconnected Q) (hQf : Q ⊆ f.source) {g : ℝ × ℂ × ℝ → ℝ}
    (hgQ : ∀ p ∈ tsupport g, p.2 ∈ Q) {η : ℝ → M → ℝ}
    (hη : ∀ t, ∀ y ∈ f.target, η t y = g (t, f.symm y)) (hη0 : ∀ t, ∀ y ∉ f.target, η t y = 0)
    {H : M → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ H)
    (hHf : ∀ p ∈ tsupport g, ∀ᶠ q in 𝓝 p.2, H (f q) = q.2)
    (hF : Continuous fun p : ℝ × M => η p.1 p.2 ^ 2 *
      ∑ k, frameDeriv e k H p.2 * τ p ![(0, e (k + 1) p.2), (0, e (k + 2) p.2)]) :
    |∫ p : ℝ × M, η p.1 p.2 ^ 2 * ∑ k, frameDeriv e k H p.2 *
      τ p ![(0, e (k + 1) p.2), (0, e (k + 2) p.2)] ∂(volume.prod (frameVolume e))| =
        |∫ p, g p ^ 2 * discDensity τ (fun w => (p.1, f (w, p.2.2))) p.2.1| := by
  have hg0 (t : ℝ) (q : ℂ × ℝ) (hq : q ∉ Q) : g (t, q) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hq (hgQ _ h)
  have hηf (t : ℝ) (q : ℂ × ℝ) (hq : q ∈ f.source) : η t (f q) = g (t, q) := by
    rw [hη t _ (f.map_source hq), f.left_inv hq]
  refine abs_integral_lineBox he hf hf' hQ hQf hF (fun t y hy => ?_) (fun t q hq => ?_)
    fun q hq => ?_
  · have h1 : η t y = 0 := by
      by_cases h : y ∈ f.target
      · rw [hη t y h]
        exact hg0 t _ fun h2 => hy ⟨_, h2, f.right_inv h⟩
      · exact hη0 t y h
    simp only [h1, zero_pow two_ne_zero, zero_mul]
  · rw [hg0 t q hq, zero_pow two_ne_zero, zero_mul]
  · by_cases h : (q.1.re, q.2, q.1.im) ∈ tsupport g
    · have h1 := det_boxMatrix_lineBox_mul_sum he (τ := τ)
        (hf.contMDiffAt (f.open_source.mem_nhds (hQf hq))) (hH.mdifferentiableAt (by simp))
        (hHf _ h)
      rw [← h1, mul_left_comm]
      exact congrArg (· ^ 2 * _) (hηf _ _ (hQf hq))
    · have h1 := image_eq_zero_of_notMem_tsupport h
      rw [h1, zero_pow two_ne_zero, zero_mul]
      refine mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
      exact (congrArg (· ^ 2) ((hηf _ _ (hQf hq)).trans h1)).trans (zero_pow two_ne_zero)

end SeibergWitten.LargeField
