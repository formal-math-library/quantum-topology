import Canon.Other.Proofs.Lemmas.Analysis.SegmentSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.SliceNormalForm.PlaneIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Skein.Torus.Squash
import Mathlib.Analysis.Complex.Isometry

/-!
# A square of the slice in standard position

An embedded, positively oriented square in a connected open part of the slice is carried by a
slice motion to a small square with sides along the axes at any given corner, and a closed set
apart from the square is kept away from that corner.

## Main definitions

* `Canon.sliceSquare`: the square with sides along the axes of side `ε` at a corner.

## Main results

* `Canon.exists_sliceMotion_square`.
-/

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane with its standard coordinates. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The square of side `ε` with lower left corner `z₀` and sides along the axes. -/
def sliceSquare (z₀ : ℂ) (ε : ℝ) (p : ℝ × ℝ) : ℂ := z₀ + (ε : ℂ) * ⟨p.1, p.2⟩

theorem contDiff_sliceSquare (z₀ : ℂ) (ε : ℝ) : ContDiff ℝ ∞ (sliceSquare z₀ ε) :=
  contDiff_const.add (contDiff_const.mul Complex.equivRealProdCLM.symm.contDiff)

theorem norm_sliceSquare_sub_le {z₀ : ℂ} {ε : ℝ} (hε : 0 ≤ ε) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : ‖sliceSquare z₀ ε p - z₀‖ ≤ 2 * ε := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have := Complex.norm_le_abs_re_add_abs_im (⟨p.1, p.2⟩ : ℂ)
  rw [abs_of_nonneg (show 0 ≤ (⟨p.1, p.2⟩ : ℂ).re from h1),
    abs_of_nonneg (show 0 ≤ (⟨p.1, p.2⟩ : ℂ).im from h2)] at this
  rw [sliceSquare, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  simp only [Prod.fst_one, Prod.snd_one] at h3 h4
  simp only at this
  nlinarith

/-- An embedded square in an open set of the plane is the standard square of coordinates of an
open part of the set on the whole plane. -/
private lemma exists_planeSquareChart {f : ℝ × ℝ → E2} (hf : ContDiff ℝ ∞ f)
    (hinj : InjOn f (Icc 0 1)) (himm : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ f p))
    {W : Set E2} (hW : IsOpen W) (hfW : MapsTo f (Icc 0 1) W) :
    ∃ e : E2 → E2, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e ∧ Injective e ∧ range e ⊆ W ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, e !₂[p.1, p.2] = f p) ∧
      fderiv ℝ e 0 = (fderiv ℝ f 0).comp
        ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).prod (EuclideanSpace.proj 1)) := by
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E2 := by simp
  have hbij : ∀ {p}, Injective (fderiv ℝ f p) → Bijective (fderiv ℝ f p) := fun h ↦
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 h⟩
  obtain ⟨O, hO, hsO, hOi⟩ := hinj.exists_isOpen_superset isCompact_Icc
    (fun p _ ↦ hf.continuous.continuousAt) fun p hp ↦
      exists_injOn_nhds_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, E2))
        (hf.of_le (by simp)).contMDiff.contMDiffAt
        (by rw [mfderiv_eq_fderiv]; exact hbij (himm p hp))
  set V := O ∩ f ⁻¹' W ∩ fderiv ℝ f ⁻¹' {L | Injective L}
  have hV : IsOpen V := (hO.inter (hW.preimage hf.continuous)).inter
    (ContinuousLinearMap.isOpen_injective.preimage (hf.continuous_fderiv (by simp)))
  obtain ⟨μ, hμ, hμV⟩ := isCompact_Icc.exists_thickening_subset_open hV
    fun p hp ↦ ⟨⟨hsO hp, hfW hp⟩, himm p hp⟩
  -- a line squeezed into a neighbourhood of the unit interval
  obtain ⟨s, hs, hs', hsid, hsran⟩ := exists_segment_squeeze one_pos hμ
  let t : ℝ → ℝ := fun y ↦ s (1 / 2 + 1 / 2 * Skein.Torus.squash (2 * y - 1))
  have ht : ContDiff ℝ ∞ t := hs.comp (contDiff_const.add
    (contDiff_const.mul (Skein.Torus.contDiff_squash.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))))
  have hti : Injective t := (strictMono_of_deriv_pos hs').injective.comp fun a b h ↦ by
    have := Skein.Torus.squash_injective
      (mul_left_cancel₀ (by norm_num) (add_left_cancel h))
    linarith
  have htd : ∀ y, deriv t y ≠ 0 := fun y ↦ by
    have hi : HasDerivAt (fun y ↦ 1 / 2 + 1 / 2 * Skein.Torus.squash (2 * y - 1))
        (deriv Skein.Torus.squash (2 * y - 1)) y :=
      (((((Skein.Torus.contDiff_squash.differentiable (by simp) _).hasDerivAt.comp y
        (((hasDerivAt_id' y).const_mul 2).sub_const 1))).const_mul (1 / 2)).const_add
          (1 / 2)).congr_deriv (by ring)
    rw [show deriv t y = _ from ((hs.differentiable (by simp) _).hasDerivAt.comp y hi).deriv]
    exact (mul_pos (hs' _) (Skein.Torus.deriv_squash_pos _)).ne'
  have htid : ∀ y ∈ Icc (0 : ℝ) 1, t y = y := fun y hy ↦ by
    have e : Skein.Torus.squash (2 * y - 1) = 2 * y - 1 :=
      Skein.Torus.squash_eq_self (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    show s (1 / 2 + 1 / 2 * Skein.Torus.squash (2 * y - 1)) = y
    rw [e, show 1 / 2 + 1 / 2 * (2 * y - 1) = y by ring]
    exact hsid y hy
  have htran : ∀ y, t y ∈ Ioo (-μ) (1 + μ) := fun y ↦ by
    obtain ⟨h1, h2⟩ := abs_lt.1 (Skein.Torus.squash_abs_lt (2 * y - 1))
    exact hsran _ ⟨by linarith, by linarith⟩
  have ht0 : deriv t 0 = 1 := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    exact (uniqueDiffOn_Icc one_pos 0 h0).eq_deriv (Icc (0 : ℝ) 1)
      (ht.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_id 0 _).congr htid (htid 0 h0))
  -- the coordinates
  let T : E2 → ℝ × ℝ := fun w ↦ (t (w 0), t (w 1))
  have hT : ∀ w, HasFDerivAt T
      ((deriv t (w 0) • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)).prod
        (deriv t (w 1) • (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ))) w := fun w ↦
    HasFDerivAt.prodMk
      (f₁ := fun w : E2 ↦ t (w 0)) (f₂ := fun w : E2 ↦ t (w 1))
      (HasDerivAt.comp_hasFDerivAt (h₂ := t) (f := fun w : E2 ↦ w 0) w
        (ht.differentiable (by simp) (w 0)).hasDerivAt
        (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt)
      (HasDerivAt.comp_hasFDerivAt (h₂ := t) (f := fun w : E2 ↦ w 1) w
        (ht.differentiable (by simp) (w 1)).hasDerivAt
        (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt)
  have hTV : ∀ w, T w ∈ V := fun w ↦ by
    have hclamp : ∀ y ∈ Ioo (-μ) (1 + μ), ∃ y' ∈ Icc (0 : ℝ) 1, |y - y'| < μ := fun y hy ↦ by
      refine ⟨max 0 (min 1 y), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
      rw [abs_lt]
      rcases le_total y 0 with h | h <;> rcases le_total 1 y with h' | h' <;>
        constructor <;> simp [h, h'] <;> linarith [hy.1, hy.2]
    obtain ⟨a, ha, haw⟩ := hclamp _ (htran (w 0))
    obtain ⟨b, hb, hbw⟩ := hclamp _ (htran (w 1))
    refine hμV (mem_thickening_iff.2 ⟨(a, b), ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩, ?_⟩)
    simpa [T, Prod.dist_eq, Real.dist_eq] using And.intro haw hbw
  have hTs : ContDiff ℝ ∞ T :=
    (ht.comp (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff).prodMk
      (ht.comp (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff)
  have hd : ∀ w, fderiv ℝ (f ∘ T) w = (fderiv ℝ f (T w)).comp (fderiv ℝ T w) := fun w ↦
    fderiv_comp w (hf.differentiable (by simp) _) (hTs.differentiable (by simp) _)
  refine ⟨f ∘ T, fun w ↦ ?_, fun a b h ↦ ?_, ?_, fun p hp ↦ ?_, ?_⟩
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (hf.comp hTs).contMDiff.contMDiffOn (mem_univ w) ?_
    have hi : Injective (fderiv ℝ (f ∘ T) w) := by
      rw [hd, ContinuousLinearMap.coe_comp]
      refine Injective.comp (hTV w).2 ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_)
      rw [(hT w).fderiv, Prod.ext_iff] at hv
      simp [htd] at hv
      ext i
      fin_cases i <;> simp [hv]
    rw [mfderiv_eq_fderiv]
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ (f ∘ T) w).toLinearMap) hi⟩
  · have h' := hOi (hTV a).1.1 (hTV b).1.1 h
    ext i
    fin_cases i
    exacts [hti (congrArg Prod.fst h'), hti (congrArg Prod.snd h')]
  · rintro _ ⟨w, rfl⟩
    exact (hTV w).1.2
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    simp only [Prod.fst_one, Prod.snd_one, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3 h4
    simp [T, htid _ ⟨h1, h3⟩, htid _ ⟨h2, h4⟩]
  · rw [hd, (hT 0).fderiv]
    simp [T, htid 0 (by simp), ht0]
    rfl

/-- An embedded, positively oriented square in a connected open part of the slice goes to the
square with sides along the axes at a given corner, of any small enough side, by a slice motion
that rests near the points outside the part and keeps a closed set apart from the square at a
distance from that corner. -/
theorem exists_sliceMotion_square {D : Set E3} {U : Set ℂ} (hD : IsClosed D) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im)
    {c : ℝ × ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hinj : InjOn c (Icc 0 1))
    (himm : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ c p)) (hcU : MapsTo c (Icc 0 1) U)
    (hor : 0 < (conj (fderiv ℝ c 0 (1, 0)) * fderiv ℝ c 0 (0, 1)).im) {z₀ : ℂ} (hz : z₀ ∈ U)
    {S : Set ℂ} (hS : IsClosed S) (hSc : Disjoint S (c '' Icc 0 1)) :
    ∃ δ > 0, ∀ ε ∈ Ioc 0 δ, ∃ h : E3 → E3, IsSliceMotion D h ∧
      (∀ q ∉ U, ∀ᶠ q' in 𝓝 q, sliceMap h q' = q') ∧ MapsTo (sliceMap h) U U ∧
      sliceSquare z₀ ε '' Icc 0 1 ⊆ U ∩ closedBall z₀ (2 * ε) ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, sliceMap h (c p) = sliceSquare z₀ ε p) ∧
      ∀ x ∈ S, 3 * ε < dist (sliceMap h x) z₀ := by
  let J : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  have hJ0 : ∀ q, J q 0 = q.re := fun q ↦ by simp [J]
  have hJ1 : ∀ q, J q 1 = q.im := fun q ↦ by simp [J]
  set U' : Set E2 := J.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage J.symm.continuous
  have hUc' : IsPreconnected U' := by
    rw [show U' = J '' U from (J.toEquiv.image_eq_preimage_symm U).symm]
    exact hUc.image _ J.continuous.continuousOn
  have hf : ContDiff ℝ ∞ (J ∘ c) := J.toContinuousLinearEquiv.contDiff.comp hc
  have hdf : ∀ p v, fderiv ℝ (J ∘ c) p v = J (fderiv ℝ c p v) := fun p v ↦ by
    rw [show (J : ℂ → E2) = J.toContinuousLinearEquiv from rfl,
      J.toContinuousLinearEquiv.comp_fderiv]
    rfl
  obtain ⟨e, he, hei, heW, hec, hed⟩ := exists_planeSquareChart hf
    (J.injective.comp_injOn hinj)
    (fun p hp a b h ↦ himm p hp (J.injective (by rwa [hdf, hdf] at h)))
    (W := U' ∩ (J.symm ⁻¹' S)ᶜ) (hU'.inter (hS.preimage J.symm.continuous).isOpen_compl)
    fun p hp ↦ ⟨by simpa [U'] using hcU hp,
      fun h ↦ disjoint_left.1 hSc (by simpa using h) ⟨p, hp, rfl⟩⟩
  have he0 : e 0 = J (c 0) := by
    have h := hec 0 (left_mem_Icc.2 zero_le_one)
    rwa [show (!₂[(0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2] : E2) = 0 by ext i; fin_cases i <;> simp] at h
  -- move the corner, then turn the coordinates into the standard ones near it
  obtain ⟨g₁, hg₁, hg₁0⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hU' hUc'
    (show J (c 0) ∈ U' by simpa [U'] using hcU (left_mem_Icc.2 zero_le_one))
    (show J z₀ ∈ U' by simpa [U'] using hz)
  obtain ⟨φ₁, hφ₁⟩ := hg₁.exists_diffeomorph
  set o := ManifoldOrientation.ofVectorSpace (euclideanOrientation 2)
  set j : E2 → E2 := fun w ↦ J z₀ + w
  have hjd : ∀ x, fderiv ℝ j x = ContinuousLinearMap.id ℝ E2 := fun x ↦
    ((hasFDerivAt_id x).const_add (J z₀)).fderiv
  have hdet : 0 < LinearMap.det (fderiv ℝ e 0).toLinearMap := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, hed,
      ContinuousLinearMap.comp_apply, hdf, hJ0, hJ1]
    simpa [Complex.mul_im, sub_eq_add_neg, mul_comm, add_comm] using hor
  have hge : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (g₁ ∘ e) 0 := by
    have := (he 0).comp (g := φ₁) (hg := φ₁.isLocalDiffeomorph _)
    rwa [hφ₁] at this
  obtain ⟨g₂, hg₂, hg₂e⟩ := exists_isIsotopicToIdIn_germ (o := o) (p := euclideanOrientation 2)
    (j := g₁ ∘ e) (j' := j) hge
    (isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (contDiff_const.add contDiff_id).contMDiff.contMDiffOn (mem_univ 0)
      (by rw [mfderiv_eq_fderiv, hjd]; exact bijective_id))
    (PreservesOrientationAt.comp (g := g₁)
      (hg₁.isCompactlyIsotopicToId.isOrientationPreserving _)
      ((preservesOrientation_self_iff_det_pos _ _).2 (by
        rwa [differential, mfderiv_eq_fderiv]))
      (hg₁.contMDiff.mdifferentiableAt (by simp)) ((he 0).contMDiffAt.mdifferentiableAt (by simp)))
    ((preservesOrientation_self_iff_det_pos _ _).2 (by
      rw [differential, mfderiv_eq_fderiv, hjd]; simp))
    (by simp [j, he0, hg₁0]) hU' (by simpa [he0, hg₁0, U'] using hz)
  have hg := hg₂.comp hg₁
  obtain ⟨ε₀, hε₀, hεg⟩ := Metric.eventually_nhds_iff.1 hg₂e
  obtain ⟨ε₁, hε₁, hεU⟩ := Metric.isOpen_iff.1 hU z₀ hz
  refine ⟨min ε₀ ε₁ / 4, by positivity, fun ε ⟨hε, hεle⟩ ↦ ?_⟩
  have hε0' : 4 * ε ≤ ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hε1' : 4 * ε ≤ ε₁ := by linarith [min_le_right ε₀ ε₁]
  obtain ⟨Dε, hDε, hDe⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := ε • ContinuousLinearMap.id ℝ E2) (by
      rw [show (ε • ContinuousLinearMap.id ℝ E2).toLinearMap = ε • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hε _) 2
  obtain ⟨Φ, hΦ, hΦ', h0, h1, K, hK, hKU, hfix⟩ :=
    hg.comp (isIsotopicToIdIn_extendById_of_supported he hei
      (heW.trans inter_subset_left) hDε)
  let Jd := J.toContinuousLinearEquiv.toDiffeomorph
  have hplane : IsIsotopicToIdIn 𝓘(ℝ, ℂ) U
      (fun q ↦ J.symm ((g₂ ∘ g₁) (extendById e Dε (J q)))) := by
    refine ⟨fun s ↦ Jd.trans ((Φ s).trans Jd.symm),
      Jd.symm.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (Jd.contMDiff.comp contMDiff_snd))),
      Jd.symm.contMDiff.comp (hΦ'.comp (contMDiff_fst.prodMk (Jd.contMDiff.comp contMDiff_snd))),
      fun q ↦ ?_, funext fun q ↦ ?_, J.symm '' K, hK.image J.symm.continuous, ?_,
      fun s q hq ↦ ?_⟩
    · show J.symm (Φ 0 (J q)) = q
      rw [h0, J.symm_apply_apply]
    · show J.symm (Φ 1 (J q)) = _
      rw [h1]
      rfl
    · rintro _ ⟨w, hw, rfl⟩
      exact hKU hw
    · show J.symm (Φ s (J q)) = q
      rw [hfix s _ fun h ↦ hq ⟨_, h, J.symm_apply_apply q⟩, J.symm_apply_apply]
  obtain ⟨h, hh, hmap⟩ := exists_sliceMotion_of_isotopy hD hUD hplane
  refine ⟨h, hh, fun q hq ↦ hmap ▸ hplane.eventually_eq_self hq, hmap ▸ hplane.mapsTo,
    ?_, fun p hp ↦ ?_, fun x hx ↦ lt_of_not_ge fun hle ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hn := norm_sliceSquare_sub_le (z₀ := z₀) hε.le hp
    refine ⟨hεU ?_, ?_⟩ <;> simp only [mem_ball, mem_closedBall, dist_eq_norm] <;> linarith
  · have hn : ‖(!₂[p.1, p.2] : E2)‖ ≤ 2 := by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
      simp only [Prod.fst_one, Prod.snd_one, Prod.fst_zero, Prod.snd_zero] at a1 a2 a3 a4
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
      simp [Fin.sum_univ_two]
      nlinarith
    rw [hmap]
    show J.symm (g₂ (g₁ (extendById e Dε (J (c p))))) = _
    rw [show J (c p) = e !₂[p.1, p.2] from (hec p hp).symm, extendById_apply hei,
      hDe _ (mem_closedBall_zero_iff.2 hn), smul_apply, ContinuousLinearMap.id_apply,
      show g₂ (g₁ (e (ε • !₂[p.1, p.2]))) = j (ε • !₂[p.1, p.2]) from hεg (by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
        nlinarith)]
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext i
    fin_cases i <;> simp [j, hJ0, hJ1, sliceSquare]
  · rw [hmap] at hle
    set y := (g₂ ∘ g₁) (extendById e Dε (J x))
    have hnot : J x ∉ range e := fun hr ↦ (heW hr).2 (by simpa using hx)
    have hy : ‖y - J z₀‖ ≤ 3 * ε := by
      rw [← J.symm.norm_map, map_sub, J.symm_apply_apply, ← dist_eq_norm]
      exact hle
    have hj : (g₂ ∘ g₁) (e (y - J z₀)) = y := by
      rw [show (g₂ ∘ g₁) (e (y - J z₀)) = j (y - J z₀) from hεg (by
        rw [dist_zero_right]; linarith)]
      show J z₀ + (y - J z₀) = y
      rw [add_sub_cancel]
    have hid : extendById e Dε (J x) = J x := extend_apply' _ _ _ hnot
    exact hnot ⟨_, hg.bijective.1 (hj.trans (by rw [← hid]))⟩

end Canon

end
