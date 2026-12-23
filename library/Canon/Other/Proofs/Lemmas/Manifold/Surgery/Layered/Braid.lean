import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CurveWord

/-!
# Two twists exchange curves crossing once

The twists of equal sign along two positive bands whose cores cross once carry, one after the
other, the core of one to that of the other, up to an isotopy which fixes every point outside a
given open set.

## Main results

* `SignedBand.IsPositive.exists_isotopy_twist`: positive bands with one core and one sign have
  isotopic twists;
* `SignedBand.IsPositive.exists_isotopy_image_eq`: the exchange.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The orientation of the plane of band coordinates. -/
private abbrev planeOrientation : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  ManifoldOrientation.ofVectorSpace (prodOrientation realOrientation realOrientation)

namespace SignedBand

omit [IsManifold (𝓡 2) ∞ F] in
/-- The band with the other sign twists back. -/
theorem twist_inverse_apply (b : SignedBand F) (x : F) : b.inverse.twist x = b.twist.symm x := by
  change Band.twist b.band ((-b.sign : ℤˣ) : ℤ) x = Band.twist b.band (-(b.sign : ℤ)) x
  rw [Units.val_neg]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A twist moves no point outside an open set holding its band. -/
theorem eqOn_twist_compl (b : SignedBand F) {U : Set F} (hU : range b.band ⊆ U) :
    EqOn b.twist id Uᶜ := fun _ hx => Band.twist_of_notMem (fun h => hx (hU h)) _

/-- Positive bands with one core and one sign have twists which differ by an isotopy. -/
theorem IsPositive.exists_isotopy_twist [CompactSpace F] {o : ManifoldOrientation (𝓡 2) F}
    {a b : SignedBand F} (ha : a.IsPositive o) (hb : b.IsPositive o)
    (hr : a.core.range = b.core.range) (hs : a.sign = b.sign) :
    ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ ⇑b.twist = h ∘ a.twist := by
  have := IsManifold.of_le (I := 𝓡 2) (M := F) (m := 1) (n := ∞) (by simp)
  have hcl := Band.twistClass_eq_of_range_eq (o := o)
    (prodOrientation realOrientation realOrientation) (by simp) hr a.isAnnularBand ha
    (fun _ => rfl) b.isAnnularBand hb (fun _ => rfl) (a.sign : ℤ)
  obtain ⟨Φ, Ψ, hΦ, hΨ, hl, hr', -, h0, h1⟩ := MappingClassGroup.mk_eq_mk_iff.1 hcl
  have hk : IsCompactlyIsotopicToId (𝓡 2) (a.twist.symm ∘ b.twist) :=
    ⟨fun t =>
      { toFun := fun x => Φ (t, x)
        invFun := fun x => Ψ (t, x)
        left_inv := hl t
        right_inv := hr' t
        contMDiff_toFun := hΦ.comp (contMDiff_const.prodMk contMDiff_id)
        contMDiff_invFun := hΨ.comp (contMDiff_const.prodMk contMDiff_id) },
      hΦ, hΨ, h0, funext fun x => (h1 x).trans (by
        change Band.twist a.band (-(a.sign : ℤ)) (Band.twist b.band (a.sign : ℤ) x) = _
        rw [hs]
        change Band.twist a.band (-(b.sign : ℤ)) (b.twist x) = _
        rw [← hs]
        rfl),
      univ, isCompact_univ, fun _ x hx => absurd (mem_univ x) hx⟩
  exact ⟨_, hk.conj a.twist, funext fun x => by
    simp only [comp_apply, Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]⟩

end SignedBand

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The differential at a crossing of a band about `b` whose cross line runs along `a`. -/
private lemma differential_band_zero {a b : SimpleClosedCurve (𝓡 2) F} {β : ℝ × ℝ → F}
    (hβ : IsAnnularBand (𝓡 2) β) {r : ℝ} (h0 : ∀ x, β (x, 0) = b x)
    (hs : ∀ s, β (0, s) = a (squeezeLine r s)) (v : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) β 0 v =
      v.1 • b.velocity 0 + (v.2 * (r * (2 / Real.pi))) • a.velocity 0 := by
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) β 0
  have hline : ∀ (f : ℝ → ℝ × ℝ) (w : ℝ × ℝ), HasDerivAt f w 0 → f 0 = 0 →
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (β ∘ f) 0 (1 : ℝ) = D w := fun f w hf hf0 => by
    rw [mfderiv_comp (0 : ℝ) (hβ.contMDiff.mdifferentiableAt (by simp))
      hf.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv, hf0]
    exact congrArg D (one_smul ℝ w)
  have hb : D (1, 0) = b.velocity 0 := by
    rw [← hline (fun u => (u, 0)) (1, 0) ((hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _)) rfl]
    exact congrArg (fun f => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 (1 : ℝ)) (funext h0 : _ = b.toFun)
  have ha : D (0, 1) = (r * (2 / Real.pi)) • a.velocity 0 := by
    rw [← hline (fun u => (0, u)) (0, 1) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' 0)) rfl]
    have hq : HasDerivAt (squeezeLine r) (r * (2 / Real.pi)) 0 := by
      have h := (Real.hasDerivAt_arctan 0).const_mul (r * (2 / Real.pi))
      exact h.congr_deriv (by simp)
    rw [show β ∘ (fun u : ℝ => ((0 : ℝ), u)) = a.toFun ∘ squeezeLine r from funext hs,
      mfderiv_comp (0 : ℝ) (a.contMDiff_toFun.mdifferentiableAt (by simp))
        hq.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hq.hasFDerivAt.fderiv,
      show squeezeLine r 0 = 0 by simp [squeezeLine]]
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) a.toFun 0) (by simp :
      (1 : ℝ) • (r * (2 / Real.pi)) = (r * (2 / Real.pi)) • (1 : ℝ))).trans
        (ContinuousLinearMap.map_smul _ _ _)
  calc D v = D (v.1 • (1, 0) + v.2 • (0, 1)) := by simp
    _ = _ := by rw [map_add, map_smul, map_smul, hb, ha, smul_smul]

omit [T2Space F] in
/-- Bands through one point whose differentials there differ by a map of negative determinant are
not both positive there. -/
private lemma not_preservesOrientationAt {o : ManifoldOrientation (𝓡 2) F} {f g : ℝ × ℝ → F}
    (h0 : g 0 = f 0) (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (hA : LinearMap.det A < 0)
    (hD : ∀ v, differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0 v = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f 0 (A v))
    (hf : PreservesOrientationAt planeOrientation o f 0) :
    ¬PreservesOrientationAt planeOrientation o g 0 := by
  set p := prodOrientation realOrientation realOrientation
  have hneg : PreservesOrientation A p (-p) := by
    refine (preservesOrientation_or_neg ?_ p p).resolve_left fun h => ?_
    · exact (LinearMap.equivOfDetNeZero A hA.ne).bijective
    · exact not_lt.2 hA.le ((preservesOrientation_self_iff_det_pos A p).1 h)
  intro hg
  have h := hneg.comp ((preservesOrientation_neg_iff.2 hf) :
    PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f 0).toLinearMap (-p) (-o.orient (f 0)))
  refine PreservesOrientation.not_neg (A := (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f 0).toLinearMap ∘ₗ A)
    (o := p) (o' := o.orient (f 0)) ?_ h
  have key : (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0).toLinearMap =
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f 0).toLinearMap ∘ₗ A := LinearMap.ext fun v => hD v
  have hg' : PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0).toLinearMap p
      (o.orient (g 0)) := hg
  rw [key, show o.orient (g 0) = o.orient (f 0) from congrArg o.orient h0] at hg'
  exact hg'

/-- The exchange for chosen bands, when the twists are positive. -/
private lemma exists_bands_of_positive {o : ManifoldOrientation (𝓡 2) F} {U : Set F}
    {a b : SimpleClosedCurve (𝓡 2) F} (h0 : a 0 = b 0) {β β' : ℝ × ℝ → F} {r : ℝ}
    {k k' : F → F} (hr : 0 < r) (hβ : IsAnnularBand (𝓡 2) β) (hβU : range β ⊆ U)
    (hβ0 : ∀ x, β (x, 0) = b x) (hβs : ∀ s, β (0, s) = a (squeezeLine r s))
    (hβ' : IsAnnularBand (𝓡 2) β') (hβU' : range β' ⊆ U) (hβ0' : ∀ x, β' (x, 0) = a x)
    (hβs' : ∀ s, β' (0, s) = b (squeezeLine r s))
    (hk : IsIsotopicToIdIn (𝓡 2) U k) (hk' : IsIsotopicToIdIn (𝓡 2) U k')
    (heq : k '' (Band.twist β 1 '' a.range) = k' '' (Band.twist β' 1 '' b.range))
    (hpos : PreservesOrientationAt planeOrientation o β 0) :
    ∃ A B : SignedBand F, A.IsPositive o ∧ B.IsPositive o ∧ range A.band ⊆ U ∧
      range B.band ⊆ U ∧ A.sign = 1 ∧ B.sign = 1 ∧ A.core.range = a.range ∧
      B.core.range = b.range ∧ ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ EqOn h id Uᶜ ∧
        h '' (A.twist '' (B.twist '' a.range)) = b.range := by
  obtain ⟨B, hB, hBr, hBc, hBt, hBs⟩ := SignedBand.exists_isPositive o hβ 1
  obtain ⟨A, hA, hAr, hAc, hAt, hAs⟩ := SignedBand.exists_isPositive o hβ' 1
  set K := r * (2 / Real.pi)
  have hK : 0 < K := mul_pos hr (div_pos two_pos Real.pi_pos)
  have hAneg : A.sign = -1 := by
    refine (Int.units_eq_one_or A.sign).resolve_left fun h => ?_
    refine not_preservesOrientationAt (f := β) (g := β') ?_
      ((K • LinearMap.snd ℝ ℝ ℝ).prod (K⁻¹ • LinearMap.fst ℝ ℝ ℝ)) ?_ (fun v => ?_) hpos (hAs.1 h)
    · exact ((hβ0' 0).trans h0).trans (hβ0 0).symm
    · rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hK.ne']
    · rw [differential_band_zero hβ hβ0 hβs, differential_band_zero hβ' hβ0' hβs']
      simp only [LinearMap.prod_apply, Function.prod, LinearMap.smul_apply, LinearMap.snd_apply,
        LinearMap.fst_apply, smul_eq_mul]
      rw [show K⁻¹ * v.1 * (r * (2 / Real.pi)) = v.1 from by
        change K⁻¹ * v.1 * K = v.1; field_simp, mul_comm K v.2, add_comm]
  obtain ⟨l, hl, hlk, -⟩ := hk'.exists_inverse
  obtain ⟨φ, hφ⟩ := (hl.comp hk).exists_diffeomorph
  have hAU : range A.inverse.band ⊆ U := hAr ▸ hβU'
  refine ⟨A.inverse, B, hA.inverse, hB, hAU, hBr ▸ hβU, by simp [SignedBand.inverse, hAneg],
    hBs.2 hpos, hAc.trans (congrArg range (funext hβ0')),
    hBc.trans (congrArg range (funext hβ0)), A.inverse.twist ∘ φ ∘ A.inverse.twist.symm,
    IsCompactlyIsotopicToId.conj (hφ ▸ (hl.comp hk).isCompactlyIsotopicToId) _, ?_, ?_⟩
  · intro x hx
    have hfix := A.inverse.eqOn_twist_compl hAU hx
    have hsym : A.inverse.twist.symm x = x := A.inverse.twist.symm_apply_eq.2 hfix.symm
    simp only [comp_apply, hsym, hφ, hk.apply_of_notMem hx, hl.apply_of_notMem hx]
    exact hfix
  · simp only [image_image, comp_apply, Diffeomorph.symm_apply_apply]
    rw [← image_image (g := fun x => A.inverse.twist (φ x)) (f := B.twist),
      ← image_image (g := A.inverse.twist) (f := φ), hφ, image_comp,
      show ⇑B.twist = Band.twist β 1 from funext fun p => by simpa using hBt p, heq,
      hlk.image_image]
    exact LeftInverse.image_image (fun x => by
      rw [A.twist_inverse_apply, show Band.twist β' 1 x = A.twist x by simpa using (hAt x).symm]
      exact A.twist.symm_apply_apply x) _

/-- The exchange for chosen bands with positive signs. -/
private lemma exists_bands (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1) :
    ∃ A B : SignedBand F, A.IsPositive o ∧ B.IsPositive o ∧ range A.band ⊆ U ∧
      range B.band ⊆ U ∧ A.sign = 1 ∧ B.sign = 1 ∧ A.core.range = a.range ∧
      B.core.range = b.range ∧ ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ EqOn h id Uᶜ ∧
        h '' (A.twist '' (B.twist '' a.range)) = b.range := by
  obtain ⟨a', b', hra, hrb, h0, ht', hone⟩ := exists_shift_crossing ht h1
  rw [← hra] at ha ⊢
  rw [← hrb] at hb ⊢
  obtain ⟨β, β', r, k, k', hr, hβ, hβU, hβ0, hβs, hβ', hβU', hβ0', hβs', hk, hk', heq⟩ :=
    exists_bands_twist_eq o hU ha hb h0 ht' hone
  rcases preservesOrientationAt_or_neg (o := planeOrientation) (o' := o)
    (hβ.bijective_mfderiv 0) with hpos | hneg
  · exact exists_bands_of_positive h0 hr hβ hβU hβ0 hβs hβ' hβU' hβ0' hβs' hk hk' heq hpos
  -- otherwise the first curve is run backwards
  set a₂ := a'.reparam _ SimpleClosedCurve.isParameterChange_neg
  have hr₂ : a₂.range = a'.range := a'.range_reparam SimpleClosedCurve.isParameterChange_neg
  have hv : ∀ t, a₂.velocity t = -a'.velocity (-t) := fun t => a'.velocity_reparam_neg t
  have h0₂ : a₂ 0 = b' 0 := (show a' (-0) = b' 0 by rwa [neg_zero])
  have ht₂ : a₂.IsTransverse b' := fun s t h => by
    rw [hv]
    refine eq_top_iff.2 ((ht' (-s) t h) ▸ Submodule.span_le.2 ?_)
    rintro w (rfl | rfl)
    · rw [← neg_neg (a'.velocity (-s))]
      exact neg_mem (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp)
  rw [← hr₂] at ha ⊢
  obtain ⟨γ, γ', r₂, l, l', hr', hγ, hγU, hγ0, hγs, hγ', hγU', hγ0', hγs', hl, hl', heq₂⟩ :=
    exists_bands_twist_eq o hU ha hb h0₂ ht₂ fun s t h => by
      obtain ⟨⟨m, hm⟩, hn⟩ := hone (-s) t h
      exact ⟨⟨-m, by push_cast; linarith⟩, hn⟩
  refine exists_bands_of_positive h0₂ hr' hγ hγU hγ0 hγs hγ' hγU' hγ0' hγs' hl hl' heq₂ ?_
  refine (preservesOrientationAt_or_neg (o := planeOrientation) (o' := o)
    (hγ.bijective_mfderiv 0)).resolve_right ?_
  refine not_preservesOrientationAt (f := β) ((hγ0 0).trans (hβ0 0).symm)
    ((LinearMap.fst ℝ ℝ ℝ).prod (-(r₂ / r) • LinearMap.snd ℝ ℝ ℝ)) ?_ (fun v => ?_) hneg
  · rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, div_pos hr' hr]
  · rw [differential_band_zero hγ hγ0 hγs, differential_band_zero hβ hβ0 hβs, hv, neg_zero,
      smul_neg, ← neg_smul]
    simp only [LinearMap.prod_apply, Function.prod, LinearMap.smul_apply, LinearMap.snd_apply,
      LinearMap.fst_apply, smul_eq_mul]
    congr 2
    field_simp

/-- The twists of equal sign along two positive bands whose cores cross once inside an open set,
both moving no point outside it, carry the core of one to that of the other, up to an isotopy
which fixes the points outside the set. -/
theorem SignedBand.IsPositive.exists_isotopy_image_eq [CompactSpace F]
    {o : ManifoldOrientation (𝓡 2) F} {a b : SignedBand F} (ha : a.IsPositive o)
    (hb : b.IsPositive o) (hs : a.sign = b.sign) (h1 : a.core.MeetsOnce b.core) {U : Set F}
    (hU : IsOpen U) (haU : a.core.range ⊆ U) (hbU : b.core.range ⊆ U)
    (haf : EqOn a.twist id Uᶜ) (hbf : EqOn b.twist id Uᶜ) :
    ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ EqOn h id Uᶜ ∧
      h '' (a.twist '' (b.twist '' a.core.range)) = b.core.range := by
  have hcomp : ∀ {g k : F → F}, IsCompactlyIsotopicToId (𝓡 2) g →
      IsCompactlyIsotopicToId (𝓡 2) k → IsCompactlyIsotopicToId (𝓡 2) (g ∘ k) := fun hg hk =>
    (hg.isIsotopicToIdIn_univ.comp hk.isIsotopicToIdIn_univ).isCompactlyIsotopicToId
  have hinv : ∀ {c : SignedBand F}, EqOn c.twist id Uᶜ → EqOn c.inverse.twist id Uᶜ :=
    fun {c} hc x hx => (c.twist_inverse_apply x).trans (c.twist.symm_apply_eq.2 (hc hx).symm)
  have main : ∀ {a b : SignedBand F}, a.IsPositive o → b.IsPositive o → a.sign = 1 → b.sign = 1 →
      a.core.range ⊆ U → b.core.range ⊆ U → EqOn a.twist id Uᶜ → EqOn b.twist id Uᶜ →
      a.core.MeetsOnce b.core →
      ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧ EqOn h id Uᶜ ∧
        h '' (a.twist '' (b.twist '' a.core.range)) = b.core.range := by
    intro a b ha hb hsa hsb haU hbU haf hbf h1
    obtain ⟨A, B, hA, hB, hAU, hBU, hAs, hBs, hAc, hBc, h, hh, hhU, heq⟩ :=
      exists_bands o hU haU hbU h1.1 h1.2
    obtain ⟨p, hp, hpA⟩ := ha.exists_isotopy_twist hA hAc.symm (hsa.trans hAs.symm)
    obtain ⟨q, hq, hqB⟩ := hb.exists_isotopy_twist hB hBc.symm (hsb.trans hBs.symm)
    have hoff : ∀ {c C : SignedBand F} {g : F → F}, EqOn c.twist id Uᶜ → range C.band ⊆ U →
        ⇑C.twist = g ∘ c.twist → EqOn g id Uᶜ := fun {c C g} hc hC hg x hx => by
      have h := congrFun hg x
      rw [C.eqOn_twist_compl hC hx, comp_apply, hc hx] at h
      exact h.symm
    refine ⟨h ∘ p ∘ (a.twist ∘ q ∘ a.twist.symm), hcomp hh (hcomp hp (hq.conj _)),
      fun x hx => ?_, ?_⟩
    · simp only [comp_apply, show a.twist.symm x = x from a.twist.symm_apply_eq.2 (haf hx).symm,
        show q x = x from hoff hbf hBU hqB hx, show a.twist x = x from haf hx,
        show p x = x from hoff haf hAU hpA hx]
      exact hhU hx
    · rw [hqB, hpA] at heq
      simp only [image_image, comp_apply, Diffeomorph.symm_apply_apply] at heq ⊢
      exact heq
  rcases Int.units_eq_one_or a.sign with hsa | hsa
  · exact main ha hb hsa (hs ▸ hsa) haU hbU haf hbf h1
  obtain ⟨h, hh, hhU, heq⟩ := main hb.inverse ha.inverse (by simp [SignedBand.inverse, ← hs, hsa])
    (by simp [SignedBand.inverse, hsa]) hbU haU (hinv hbf) (hinv haf)
    (show b.core.MeetsOnce a.core from ⟨h1.1.symm, by rw [inter_comm]; exact h1.2⟩)
  change h '' (b.inverse.twist '' (a.inverse.twist '' b.core.range)) = a.core.range at heq
  obtain ⟨g, hg, hgl, -⟩ := hh.isIsotopicToIdIn_univ.exists_inverse
  obtain ⟨φ, rfl⟩ := hg.exists_diffeomorph
  have hφU : ∀ x ∈ Uᶜ, φ x = x := fun x hx => by
    conv_lhs => rw [show x = h x from (hhU hx).symm]
    exact hgl x
  set P := b.twist.trans a.twist
  have hP : ∀ x ∈ Uᶜ, P x = x ∧ P.symm x = x := fun x hx => by
    have h : P x = x := by
      change a.twist (b.twist x) = x
      rw [show b.twist x = x from hbf hx]
      exact haf hx
    exact ⟨h, P.symm_apply_eq.2 h.symm⟩
  refine ⟨P ∘ φ ∘ P.symm, hg.isCompactlyIsotopicToId.conj P, fun x hx => ?_, ?_⟩
  · simp [(hP x hx).1, (hP x hx).2, hφU x hx]
  · rw [← heq]
    simp only [image_image, comp_apply]
    refine (image_congr fun x _ => ?_).trans (image_id _)
    rw [show ∀ y, P.symm (a.twist (b.twist y)) = y from P.symm_apply_apply, hgl,
      b.twist_inverse_apply, a.twist_inverse_apply]
    simp [P]

end Canon
