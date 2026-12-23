import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Model
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarFill
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Discs
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Images of the standard triangle

An injective image of the triangle is a closed disc, and two of them with the same rim and
disjoint insides form a sphere.

## Main results

* `Canon.nonempty_homeomorph_closedBall_of_injOn`: the disc.
* `Canon.nonempty_homeomorph_twoSphere_of_two_triangles`: the sphere.
-/

noncomputable section

open scoped Manifold
open Set Metric Function Topology

namespace Canon

/-- A map that is injective inside the triangle and along a rim loop, and separates the inside
from the rim, is injective on the triangle. -/
theorem injOn_stdTriangle_of_rim {X : Type*} {H : EuclideanPlane → X} {L : ℝ}
    {β : ℝ → EuclideanPlane} (hβ : IsRimLoop L β) (hi : InjOn H stdTriangleInterior)
    (hb : InjOn (H ∘ β) (Ico 0 L))
    (hd : Disjoint (H '' (stdTriangle \ stdTriangleInterior)) (H '' stdTriangleInterior)) :
    InjOn H stdTriangle := by
  intro z hz w hw h
  by_cases hzi : z ∈ stdTriangleInterior <;> by_cases hwi : w ∈ stdTriangleInterior
  · exact hi hzi hwi h
  · exact absurd ⟨z, hzi, h⟩ (disjoint_left.1 hd ⟨w, ⟨hw, hwi⟩, rfl⟩)
  · exact absurd ⟨w, hwi, h.symm⟩ (disjoint_left.1 hd ⟨z, ⟨hz, hzi⟩, rfl⟩)
  · obtain ⟨s, hs, rfl⟩ := hβ.exists_eq ⟨hz, hzi⟩
    obtain ⟨t, ht, rfl⟩ := hβ.exists_eq ⟨hw, hwi⟩
    rw [hb hs ht h]

/-- A map of the triangle read on the closed unit disc. -/
private theorem exists_discMap {X : Type*} [TopologicalSpace X] {f : EuclideanPlane → X}
    (hf : ContinuousOn f stdTriangle) :
    ∃ H : ℂ → EuclideanPlane, ContinuousOn (f ∘ H) (closedBall 0 1) ∧ Injective H ∧
      H '' closedBall 0 1 = stdTriangle ∧
      H '' sphere 0 1 = stdTriangle \ stdTriangleInterior := by
  obtain ⟨K, hi, hc, hs⟩ := exists_homeomorph_complexTriangle
  refine ⟨planeToComplex.symm ∘ K, hf.comp
    (planeToComplex.symm.continuous.comp K.continuous).continuousOn ?_,
    planeToComplex.symm.injective.comp K.injective, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, e⟩ := hc.subset (mem_image_of_mem K hz)
    rwa [comp_apply, ← e, planeToComplex.symm_apply_apply]
  · rw [image_comp, hc, complexTriangle, image_image]
    simp
  · rw [image_comp, hs, complexTriangle, complexTriangleInterior,
      ← image_sdiff planeToComplex.injective, image_image]
    simp

/-- An injective image of the triangle is a closed disc. -/
theorem nonempty_homeomorph_closedBall_of_injOn {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : EuclideanPlane → X} (hf : ContinuousOn f stdTriangle) (hi : InjOn f stdTriangle) :
    Nonempty (↥(f '' stdTriangle) ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨H, hc, hH, him, -⟩ := exists_discMap hf
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, H z ∈ stdTriangle := fun z hz =>
    him.subset (mem_image_of_mem H hz)
  let g : closedBall (0 : ℂ) 1 → ↥(f '' stdTriangle) := fun z =>
    ⟨f (H z), mem_image_of_mem f (hmem z z.2)⟩
  have hg : Bijective g := by
    refine ⟨fun z w h => Subtype.ext (hH (hi (hmem z z.2) (hmem w w.2) (congrArg Subtype.val h))),
      fun ⟨x, q, hq, e⟩ => ?_⟩
    obtain ⟨z, hz, rfl⟩ := him.superset hq
    exact ⟨⟨z, hz⟩, Subtype.ext e⟩
  exact ⟨((hc.domRestrict.subtype_mk _).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective g hg)).symm⟩

/-- Two injective images of the triangle with the same rim and disjoint insides form a sphere. -/
theorem nonempty_homeomorph_twoSphere_of_two_triangles {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : EuclideanPlane → X} (hf : ContinuousOn f stdTriangle) (hfi : InjOn f stdTriangle)
    (hg : ContinuousOn g stdTriangle) (hgi : InjOn g stdTriangle)
    (hrim : f '' (stdTriangle \ stdTriangleInterior) = g '' (stdTriangle \ stdTriangleInterior))
    (hdisj : Disjoint (f '' stdTriangleInterior) (g '' stdTriangle)) :
    Nonempty (↥(f '' stdTriangle ∪ g '' stdTriangle) ≃ₜ TwoSphere) := by
  -- turn the second triangle so that the rims agree point by point
  set R := stdTriangle \ stdTriangleInterior
  have hRs : R ⊆ stdTriangle := sdiff_subset
  have hRcl : IsCompact R :=
    (isCompact_stdTriangle.of_isClosed_subset (isCompact_stdTriangle.isClosed.sdiff
      (interior_stdTriangle ▸ isOpen_interior)) sdiff_subset)
  have hβ : IsRimLoop 3 (polygonRim 3) := isRimLoop_polygonRim (by norm_num)
  have hinv : ContinuousOn (invFunOn g R) (g '' R) :=
    continuousOn_invFunOn hRcl (hg.mono hRs) (hgi.mono hRs)
  have hex : ∀ t ∈ Icc (0 : ℝ) 3, ∃ q ∈ R, g q = f (polygonRim 3 t) := fun t ht => by
    obtain ⟨q, hq, e⟩ := hrim.subset (mem_image_of_mem f (hβ.mem ht))
    exact ⟨q, hq, e⟩
  let β' : ℝ → EuclideanPlane := fun t => invFunOn g R (f (polygonRim 3 t))
  have hβ'e : ∀ t ∈ Icc (0 : ℝ) 3, g (β' t) = f (polygonRim 3 t) := fun t ht =>
    invFunOn_eq (hex t ht)
  have hβ' : IsRimLoop 3 β' := by
    refine ⟨by norm_num, hinv.comp ((hf.mono hRs).comp hβ.continuousOn fun t ht => hβ.mem ht)
      (fun t ht => hrim.subset (mem_image_of_mem f (hβ.mem ht))), fun s hs t ht h => ?_, ?_, ?_⟩
    · have h' := (hβ'e s (Ico_subset_Icc_self hs)).symm.trans
        ((congrArg g h).trans (hβ'e t (Ico_subset_Icc_self ht)))
      exact hβ.injOn hs ht (hfi (hRs (hβ.mem (Ico_subset_Icc_self hs)))
        (hRs (hβ.mem (Ico_subset_Icc_self ht))) h')
    · simp only [β', hβ.closed]
    · refine subset_antisymm (image_subset_iff.2 fun t ht => invFunOn_mem (hex t ht)) fun q hq => ?_
      obtain ⟨p, hp, e⟩ := hrim.superset (mem_image_of_mem g hq)
      obtain ⟨t, ht, rfl⟩ := hβ.exists_eq hp
      have ht' : t ∈ Icc (0 : ℝ) 3 := Ico_subset_Icc_self ht
      exact ⟨t, ht', (hgi.mono hRs) (invFunOn_mem (hex t ht'))
        hq ((hβ'e t ht').trans e)⟩
  obtain ⟨k, hkc, hke, hki, hkim⟩ := exists_rim_relabel hg hβ hβ'
  have heq : EqOn k f R := fun q hq => by
    obtain ⟨t, ht, rfl⟩ := hβ.exists_eq hq
    exact (hke t (Ico_subset_Icc_self ht)).trans (hβ'e t (Ico_subset_Icc_self ht))
  have hsplit : ∀ h : EuclideanPlane → X,
      h '' stdTriangle = h '' stdTriangleInterior ∪ h '' R := fun h => by
    rw [← image_union, union_sdiff_cancel stdTriangleInterior_subset]
  have hkR : k '' R = g '' R := heq.image_eq.trans hrim
  have hkT : k '' stdTriangle = g '' stdTriangle := by rw [hsplit k, hsplit g, hkim, hkR]
  have hkI : InjOn k stdTriangle := by
    refine injOn_stdTriangle_of_rim hβ (hki (hgi.mono stdTriangleInterior_subset))
      (fun s hs t ht h => ?_) ?_
    · rw [comp_apply, comp_apply, heq (hβ.mem (Ico_subset_Icc_self hs)),
        heq (hβ.mem (Ico_subset_Icc_self ht))] at h
      exact hβ.injOn hs ht (hfi (hRs (hβ.mem (Ico_subset_Icc_self hs)))
        (hRs (hβ.mem (Ico_subset_Icc_self ht))) h)
    · rw [hkim, hkR, disjoint_left]
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
      exact ha.2 (hgi (stdTriangleInterior_subset hb) (hRs ha) h ▸ hb)
  rw [← hkT]
  replace hdisj : Disjoint (f '' stdTriangleInterior) (k '' stdTriangle) := hkT ▸ hdisj
  -- a point of the sphere goes through the hemisphere it is in
  obtain ⟨K, hi, hc, hs⟩ := exists_homeomorph_complexTriangle
  let H : ℂ → EuclideanPlane := planeToComplex.symm ∘ K
  have hHc : Continuous H := planeToComplex.symm.continuous.comp K.continuous
  have hH : Injective H := planeToComplex.symm.injective.comp K.injective
  have hHT : H '' closedBall 0 1 = stdTriangle := by
    simp only [H, image_comp, hc, complexTriangle, image_image]; simp
  have hHR : H '' sphere 0 1 = R := by
    simp only [H, image_comp, hs, complexTriangle, complexTriangleInterior,
      ← image_sdiff planeToComplex.injective, image_image, R]
    simp
  let z : TwoSphere → ℂ := fun y => ⟨y.1 0, y.1 1⟩
  have hz : Continuous z := by
    have : z = fun y : TwoSphere => ((y.1 0 : ℝ) : ℂ) + (y.1 1 : ℝ) * Complex.I :=
      funext fun y => (Complex.re_add_im (z y)).symm
    rw [this]
    fun_prop
  have hnorm : ∀ y : TwoSphere, ‖z y‖ ^ 2 + y.1 2 ^ 2 = 1 := fun y => by
    have h := mem_sphere_zero_iff_norm.1 y.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z]
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have hzball : ∀ y, z y ∈ closedBall (0 : ℂ) 1 := fun y => mem_closedBall_zero_iff.2 (by
    nlinarith [hnorm y, norm_nonneg (z y), sq_nonneg (y.1 2)])
  have hT : ∀ y, H (z y) ∈ stdTriangle := fun y => hHT.subset (mem_image_of_mem H (hzball y))
  let Φ : TwoSphere → X := fun y => if 0 ≤ y.1 2 then f (H (z y)) else k (H (z y))
  have hΦc : Continuous Φ := by
    refine continuous_if_le continuous_const (by fun_prop)
      (hf.comp (hHc.comp hz).continuousOn fun y _ => hT y)
      (hkc.comp (hHc.comp hz).continuousOn fun y _ => hT y) fun y hy => (heq ?_).symm
    refine hHR.subset (mem_image_of_mem H (mem_sphere_zero_iff_norm.2 ?_))
    nlinarith [hnorm y, norm_nonneg (z y)]
  have hΦi : Injective Φ := by
    have key : ∀ y y' : TwoSphere, 0 ≤ y.1 2 → y'.1 2 < 0 → f (H (z y)) ≠ k (H (z y')) := by
      intro y y' hy hy' h
      have hin : H (z y') ∈ stdTriangleInterior := by
        by_contra hn
        obtain ⟨u, hu, hue⟩ := hHR.superset ⟨hT y', hn⟩
        have := mem_sphere_zero_iff_norm.1 (hH hue ▸ hu)
        nlinarith [hnorm y']
      by_cases hyi : H (z y) ∈ stdTriangleInterior
      · exact disjoint_left.1 hdisj ⟨_, hyi, rfl⟩ ⟨_, hT y', h.symm⟩
      · exact hyi (hkI (hT y) (hT y') ((heq ⟨hT y, hyi⟩).trans h) ▸ hin)
    have hsame : ∀ y y' : TwoSphere, z y = z y' → (0 ≤ y.1 2 ↔ 0 ≤ y'.1 2) → y = y' := by
      intro y y' h hsign
      have h2 : y.1 2 = y'.1 2 := by
        have h' := hnorm y
        rw [h] at h'
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show y.1 2 ^ 2 = y'.1 2 ^ 2 by linarith [hnorm y'])
          with e | e
        · exact e
        · by_cases h0 : 0 ≤ y.1 2
          · linarith [hsign.1 h0]
          · linarith [not_le.1 h0, not_le.1 (hsign.not.1 h0)]
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      exacts [congrArg Complex.re h, congrArg Complex.im h, h2]
    intro y y' h
    by_cases hy : 0 ≤ y.1 2 <;> by_cases hy' : 0 ≤ y'.1 2 <;> simp only [Φ, hy, hy', if_true,
      if_false] at h
    · exact hsame y y' (hH (hfi (hT y) (hT y') h)) (iff_of_true hy hy')
    · exact absurd h (key y y' hy (not_le.1 hy'))
    · exact absurd h.symm (key y' y hy' (not_le.1 hy))
    · exact hsame y y' (hH (hkI (hT y) (hT y') h)) (iff_of_false hy hy')
  have hΦm : ∀ y, Φ y ∈ f '' stdTriangle ∪ k '' stdTriangle := fun y => by
    simp only [Φ]
    split
    exacts [.inl (mem_image_of_mem f (hT y)), .inr (mem_image_of_mem k (hT y))]
  have hΦs : ∀ x ∈ f '' stdTriangle ∪ k '' stdTriangle, ∃ y, Φ y = x := by
    have hcoord : ∀ (σ : ℝ) hσ (u : closedBall (0 : ℂ) 1), z (hemispherePoint σ hσ u) = u ∧
        (hemispherePoint σ hσ u).1 2 = σ * √(1 - ‖(u : ℂ)‖ ^ 2) := fun σ hσ u =>
      ⟨Complex.ext (by simp [z, hemispherePoint]) (by simp [z, hemispherePoint]),
        by simp [hemispherePoint]⟩
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> obtain ⟨u, hu, rfl⟩ := hHT.superset hq
    · obtain ⟨e, e2⟩ := hcoord 1 (one_pow 2) ⟨u, hu⟩
      exact ⟨hemispherePoint 1 (one_pow 2) ⟨u, hu⟩,
        by simp only [Φ, e]; rw [if_pos (by rw [e2]; positivity)]⟩
    · rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hu) with hlt | heq1
      · obtain ⟨e, e2⟩ := hcoord (-1) (by norm_num) ⟨u, hu⟩
        refine ⟨hemispherePoint (-1) (by norm_num) ⟨u, hu⟩, ?_⟩
        simp only [Φ, e]
        rw [if_neg (not_le.2 (by
          rw [e2]
          simp only [neg_mul, one_mul, neg_lt_zero]
          exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])))]
      · obtain ⟨e, e2⟩ := hcoord 1 (one_pow 2) ⟨u, hu⟩
        refine ⟨hemispherePoint 1 (one_pow 2) ⟨u, hu⟩, ?_⟩
        simp only [Φ, e]
        rw [if_pos (by rw [e2]; positivity)]
        exact (heq (hHR.subset (mem_image_of_mem H (mem_sphere_zero_iff_norm.2 heq1)))).symm
  exact ⟨((hΦc.subtype_mk hΦm).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun y => ⟨Φ y, hΦm y⟩)
      ⟨fun a b h => hΦi (congrArg Subtype.val h),
        fun x => (hΦs x x.2).imp fun y h => Subtype.ext h⟩)).symm⟩

end Canon
