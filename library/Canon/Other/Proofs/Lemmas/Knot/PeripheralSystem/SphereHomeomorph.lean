import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SphereMotion
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointHandle

/-!
# Homeomorphisms of the sphere that are isotopic to the identity

A homeomorphism of the sphere that fixes the points near some point is isotopic to the identity by
the Alexander trick, so is one that has, near some point, a smooth germ of positive Jacobian: the
germ is the restriction of a motion of space with compact support.

## Main results

* `Canon.areIsotopic_refl_of_eventuallyEq_id`
* `Canon.areIsotopic_refl_of_germ`
-/

noncomputable section

open Set Metric Topology Filter
open scoped ContDiff

namespace Canon

open SphereThree LocalDiffeotopy

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A homeomorphism of the sphere that fixes the north pole is, in stereographic coordinates, a
homeomorphism of space. -/
theorem exists_homeomorph_space (K : SphereThree ≃ₜ SphereThree) (hKN : K northPole = northPole) :
    ∃ G : E3 ≃ₜ E3, ∀ p, K (toSphereThree p) = toSphereThree (G p) := by
  have hK : ∀ p, K (toSphereThree p) ≠ northPole := fun p h =>
    toSphereThree_ne_northPole p (K.injective (h.trans hKN.symm))
  have hK' : ∀ p, K.symm (toSphereThree p) ≠ northPole := fun p h =>
    toSphereThree_ne_northPole p
      ((K.apply_symm_apply _).symm.trans ((congrArg K h).trans hKN))
  exact ⟨{
    toFun := fun p => ofSphereThree (K (toSphereThree p))
    invFun := fun p => ofSphereThree (K.symm (toSphereThree p))
    left_inv := fun p => by
      simp only [toSphereThree_ofSphereThree (hK p), K.symm_apply_apply,
        ofSphereThree_toSphereThree]
    right_inv := fun p => by
      simp only [toSphereThree_ofSphereThree (hK' p), K.apply_symm_apply,
        ofSphereThree_toSphereThree]
    continuous_toFun := continuousOn_ofSphereThree.comp_continuous
      (K.continuous.comp continuous_toSphereThree) hK
    continuous_invFun := continuousOn_ofSphereThree.comp_continuous
      (K.symm.continuous.comp continuous_toSphereThree) hK' },
    fun p => (toSphereThree_ofSphereThree (hK p)).symm⟩

/-- A homeomorphism of the sphere which fixes every point near some point is isotopic to the
identity. -/
theorem areIsotopic_refl_of_eventuallyEq_id (H : SphereThree ≃ₜ SphereThree) {q : SphereThree}
    (hq : ∀ᶠ x in 𝓝 q, H x = x) : AreIsotopic (Homeomorph.refl SphereThree) H := by
  obtain ⟨P, hPi, hP⟩ := exists_areIsotopic_apply_eq_northPole q
  set K : SphereThree ≃ₜ SphereThree := (P.symm.trans H).trans P with hK
  have hKev : ∀ᶠ y in 𝓝 northPole, K y = y := by
    have hP' : P.symm northPole = q := by rw [← hP, P.symm_apply_apply]
    have h := P.symm.continuous.continuousAt (x := northPole)
    rw [ContinuousAt, hP'] at h
    filter_upwards [h.eventually hq] with y hy
    simp [hK, hy]
  obtain ⟨W, hW, hWo, hNW⟩ := _root_.eventually_nhds_iff.1 hKev
  have hKN : K northPole = northPole := hW _ hNW
  obtain ⟨G, hKG⟩ := exists_homeomorph_space K hKN
  have hD : IsCompact (ofSphereThree '' Wᶜ) :=
    hWo.isClosed_compl.isCompact.image_of_continuousOn
      (continuousOn_ofSphereThree.mono fun y hy (h : y = northPole) => hy (h ▸ hNW))
  have hG : EqOn G id (ofSphereThree '' Wᶜ)ᶜ := fun p hp => by
    refine toSphereThree_injective ((hKG p).symm.trans ?_)
    exact hW _ (not_not.1 fun h => hp ⟨_, h, ofSphereThree_toSphereThree p⟩)
  obtain ⟨Φ, hΦi, hΦ, hΦid⟩ := exists_areIsotopic_extension G hD hG
  have hΦK : Φ = K := Homeomorph.ext fun y => by
    by_cases hy : y = northPole
    · subst hy
      rw [hKN, hΦid]
      rintro ⟨p, -, hp⟩
      exact toSphereThree_ne_northPole p hp
    · conv_lhs => rw [← toSphereThree_ofSphereThree hy]
      rw [hΦ, ← hKG, toSphereThree_ofSphereThree hy]
  subst hΦK
  have h := AreIsotopic.trans_congr (AreIsotopic.trans_congr hPi hΦi)
    (AreIsotopic.symm_congr hPi)
  rwa [show ((Homeomorph.refl SphereThree).trans (Homeomorph.refl SphereThree)).trans
      (Homeomorph.refl SphereThree).symm = Homeomorph.refl SphereThree from rfl,
    show (P.trans K).trans P.symm = H from Homeomorph.ext fun x => by simp [hK]] at h

/-- A translation agrees on any ball with a homeomorphism of compact support. -/
theorem exists_homeomorph_translation (v : E3) (R : ℝ) :
    ∃ T : E3 ≃ₜ E3, (∃ C, IsCompact C ∧ ∀ x ∉ C, T x = x) ∧
      ∀ x ∈ closedBall (0 : E3) R, T x = x + v := by
  let χ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv (by simp)
    ).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set r := |R| + 2 * (M * ‖v‖) + 1 with hr
  have hr0 : 0 < r := by positivity
  set X : E3 → E3 := fun x => χ (r⁻¹ • x) • v with hX
  have hXs : ContDiff ℝ ∞ X :=
    (χ.contDiff.comp (contDiff_id.const_smul r⁻¹)).smul contDiff_const
  have hsupp : HasCompactSupport X :=
    HasCompactSupport.intro (isCompact_closedBall 0 (2 * r)) fun x hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx
      have : (2 : ℝ) ≤ dist (r⁻¹ • x) 0 := by
        rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_eq_div,
          le_div_iff₀ hr0]
        exact hx.le
      simp [hX, χ.zero_of_le_dist this]
  have hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2 := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    have hd : HasFDerivAt X
        (((fderiv ℝ χ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E3)).smulRight v) x :=
      ((((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt).comp x
        ((hasFDerivAt_id x).const_smul r⁻¹)).smul_const v
    rw [hd.fderiv, ContinuousLinearMap.norm_smulRight_apply]
    calc _ ≤ M * r⁻¹ * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hM _) ?_ (norm_nonneg _) hM0)) (norm_nonneg _)
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]
          exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      _ = M * ‖v‖ / r := by ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hr0]
          nlinarith [abs_nonneg R]
  obtain ⟨T, hT, hTC, -⟩ :=
    Smoothing.exists_homeomorph_of_isSupportedDiffeotopic (isSupportedDiffeotopic_add hXs hsmall
      hsupp)
  refine ⟨T, hTC, fun x hx => ?_⟩
  have h1 : r⁻¹ • x ∈ closedBall (0 : E3) χ.rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
      inv_mul_le_iff₀ hr0]
    have := (mem_closedBall_zero_iff.1 hx).trans (le_abs_self R)
    nlinarith [show χ.rIn = 1 from rfl, mul_nonneg hM0 (norm_nonneg v)]
  rw [hT, hX]
  simp [χ.one_of_mem_closedBall h1]

/-- A homeomorphism of the sphere with a smooth germ of positive Jacobian at some point is
isotopic to the identity. -/
theorem areIsotopic_refl_of_germ (H : SphereThree ≃ₜ SphereThree) {a : E3} {U : Set E3}
    (hU : IsOpen U) (ha : a ∈ U) (hN : ∀ x ∈ U, H (toSphereThree x) ≠ northPole)
    (hf : ContDiffOn ℝ ∞ (fun x => ofSphereThree (H (toSphereThree x))) U)
    (hdet : 0 < LinearMap.det
      (fderiv ℝ (fun x => ofSphereThree (H (toSphereThree x))) a).toLinearMap) :
    AreIsotopic (Homeomorph.refl SphereThree) H := by
  set f : E3 → E3 := fun x => ofSphereThree (H (toSphereThree x)) with hfdef
  set b := f a with hb
  set g : E3 → E3 := fun y => f (a + y) - b with hg
  have hU' : IsOpen ((fun y => a + y) ⁻¹' U) := hU.preimage (continuous_const_add a)
  have h0U : (0 : E3) ∈ (fun y => a + y) ⁻¹' U := by simpa using ha
  have hgs : ContDiffOn ℝ ∞ g ((fun y => a + y) ⁻¹' U) :=
    (hf.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => hy).sub contDiffOn_const
  have hg0 : g 0 = 0 := by simp [hg, hb]
  have hgd : fderiv ℝ g 0 = fderiv ℝ f a := by
    rw [hg, fderiv_sub_const, fderiv_comp_add_left, add_zero]
  have hdet' : 0 < LinearMap.det (fderiv ℝ g 0).toLinearMap := by rw [hgd]; exact hdet
  have hid : 0 < LinearMap.det (fderiv ℝ (id : E3 → E3) 0).toLinearMap := by
    rw [fderiv_id]
    simp
  obtain ⟨δ, ⟨⟨G, hG, hGe⟩, G₀, hG₀, hG₀e⟩, hδ0⟩ :=
    (((exists_isSupportedDiffeotopic_germ hU' h0U hgs hg0 hdet' one_pos).and
      (exists_isSupportedDiffeotopic_germ isOpen_univ (mem_univ _) contDiffOn_id rfl hid one_pos)
      ).and (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ)).exists
  obtain ⟨β, hβ, ⟨C, hC, hβC⟩, -⟩ := Smoothing.exists_homeomorph_of_isSupportedDiffeotopic hG
  obtain ⟨β₀, hβ₀, ⟨C₀, hC₀, hβ₀C⟩, -⟩ :=
    Smoothing.exists_homeomorph_of_isSupportedDiffeotopic hG₀
  have hloc : ∀ y ∈ closedBall (0 : E3) δ, β (β₀.symm y) = g y := fun y hy => by
    have hx : δ⁻¹ • y ∈ closedBall (0 : E3) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le,
        inv_mul_le_iff₀ hδ0, mul_one]
      exact mem_closedBall_zero_iff.1 hy
    have h0 : β₀ (δ⁻¹ • y) = y := by
      rw [hβ₀, hG₀e _ hx, id_eq, smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul]
    conv_lhs => rw [show β₀.symm y = δ⁻¹ • y from β₀.symm_apply_eq.2 h0.symm]
    rw [hβ, hGe _ hx, smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul]
  obtain ⟨S, ⟨CS, hCS, hSC⟩, hS⟩ := exists_homeomorph_translation (-a) (‖a‖ + δ)
  obtain ⟨C', hC'⟩ := (isCompact_closedBall (0 : E3) δ).exists_bound_of_continuousOn
    (β₀.symm.trans β).continuous.continuousOn
  obtain ⟨T, ⟨CT, hCT, hTC⟩, hT⟩ := exists_homeomorph_translation b C'
  have hK : ∀ x ∈ closedBall a δ, T (β (β₀.symm (S x))) = f x := fun x hx => by
    have hn : ‖x - a‖ ≤ δ := mem_closedBall_iff_norm.1 hx
    have hy : x - a ∈ closedBall (0 : E3) δ := mem_closedBall_zero_iff.2 hn
    rw [hS x (mem_closedBall_zero_iff.2 (by linarith [norm_le_norm_add_norm_sub' x a])),
      ← sub_eq_add_neg,
      hT _ (mem_closedBall_zero_iff.2 (show ‖β (β₀.symm (x - a))‖ ≤ C' from hC' _ hy)),
      hloc _ hy, hg]
    simp
  let K : E3 ≃ₜ E3 := ((S.trans β₀.symm).trans β).trans T
  have hKid : EqOn K id (CS ∪ C₀ ∪ C ∪ CT)ᶜ := fun x hx => by
    simp only [mem_compl_iff, mem_union, not_or] at hx
    show T (β (β₀.symm (S x))) = x
    rw [hSC _ hx.1.1.1, β₀.symm_apply_eq.2 (hβ₀C _ hx.1.1.2).symm, hβC _ hx.1.2, hTC _ hx.2]
  obtain ⟨Φ, hΦi, hΦ, -⟩ := exists_areIsotopic_extension K
    (((hCS.union hC₀).union hC).union hCT) hKid
  have hev : ∀ᶠ q in 𝓝 (toSphereThree a), (H.trans Φ.symm) q = q := by
    rw [← isOpenEmbedding_toSphereThree.map_nhds_eq, eventually_map]
    filter_upwards [closedBall_mem_nhds a hδ0, hU.mem_nhds ha] with x hx hxU
    show Φ.symm (H (toSphereThree x)) = toSphereThree x
    rw [Φ.symm_apply_eq, hΦ]
    show H (toSphereThree x) = toSphereThree (T (β (β₀.symm (S x))))
    rw [hK x hx, hfdef, toSphereThree_ofSphereThree (hN x hxU)]
  have h := AreIsotopic.trans_congr (areIsotopic_refl_of_eventuallyEq_id _ hev) hΦi
  rwa [show (Homeomorph.refl SphereThree).trans (Homeomorph.refl SphereThree) =
      Homeomorph.refl SphereThree from rfl,
    show (H.trans Φ.symm).trans Φ = H from Homeomorph.ext fun x => by simp] at h

end Canon

end
