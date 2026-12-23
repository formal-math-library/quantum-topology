import Canon.Lemmas.Port.Knot.Alexander.DefiningFunction
import Canon.Lemmas.Port.Knot.Alexander.Roundable
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant

/-!
# A smoothly embedded sphere in space is cut out by a function

The map is extended radially from the round sphere and corrected in the radial direction by a
normal field, so that its differential is invertible along the sphere. The extension is then a
diffeomorphism on a neighbourhood of the sphere, and the square norm minus one in its coordinates
is a defining function of the image.

## Main results

* `Port.Alexander.exists_definingFunction_image`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Port.Alexander

/-- The linear endomorphisms of space. -/
private abbrev End₃ := (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)

/-- The coordinates of space. -/
private def spaceBasis : Module.Basis (Fin 3) ℝ (ℂ × ℝ) :=
  (Complex.basisOneI.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The determinant is smooth. -/
private lemma contDiff_det : ContDiff ℝ ∞ fun L : End₃ => LinearMap.det L.toLinearMap := by
  have key : ∀ i j, ContDiff ℝ ∞ fun L : End₃ =>
      LinearMap.toMatrix spaceBasis spaceBasis L.toLinearMap i j := fun i j => by
    simp only [LinearMap.toMatrix_apply]
    exact (spaceBasis.coord i).toContinuousLinearMap.contDiff.comp
      (ContinuousLinearMap.apply ℝ (ℂ × ℝ) (spaceBasis j)).contDiff
  simp only [← LinearMap.det_toMatrix spaceBasis, Matrix.det_fin_three]
  fun_prop

/-- The determinant is affine under corrections of rank one along a fixed functional. -/
private lemma det_add_smulRight (A : End₃) (l : ℂ × ℝ →L[ℝ] ℝ) (u : ℂ × ℝ) :
    LinearMap.det (A + l.smulRight u).toLinearMap = LinearMap.det A.toLinearMap +
      ∑ i, spaceBasis.repr u i *
        (LinearMap.det (A + l.smulRight (spaceBasis i)).toLinearMap -
          LinearMap.det A.toLinearMap) := by
  simp only [← LinearMap.det_toMatrix spaceBasis, Matrix.det_fin_three, LinearMap.toMatrix_apply,
    Fin.sum_univ_three, ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp
  ring

/-- The normal field: the coefficient of a basis vector is the determinant obtained by sending the
missing direction to it. -/
private def normalVector (A : End₃) (l : ℂ × ℝ →L[ℝ] ℝ) : ℂ × ℝ :=
  ∑ i, LinearMap.det (A + l.smulRight (spaceBasis i)).toLinearMap • spaceBasis i

/-- A degenerate map of rank two becomes invertible when the missing direction is sent to the
normal vector. -/
private lemma det_add_normalVector_ne_zero {A : End₃} {l : ℂ × ℝ →L[ℝ] ℝ} {q : ℂ × ℝ}
    (hq : A q = 0) (hq0 : q ≠ 0) (hker : ∀ v, A v = 0 → l v = 0 → v = 0) :
    LinearMap.det (A + l.smulRight (normalVector A l)).toLinearMap ≠ 0 := by
  set d : Fin 3 → ℝ := fun i => LinearMap.det (A + l.smulRight (spaceBasis i)).toLinearMap
  have hni : ¬ Injective A.toLinearMap := fun h => hq0 (h (hq.trans (map_zero _).symm))
  have hA : LinearMap.det A.toLinearMap = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.2
    fun h => hni (LinearMap.ker_eq_bot.1 h)
  obtain ⟨u, hu⟩ : ∃ u, ∀ v, A v ≠ u := by
    have : ¬ Surjective A.toLinearMap := fun h => hni (LinearMap.injective_iff_surjective.2 h)
    simpa [Surjective] using this
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    have h0 : LinearMap.det (A + l.smulRight u).toLinearMap = 0 := by
      rw [det_add_smulRight, hA, zero_add]
      simp only [sub_zero]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h i)
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
    have hv' : A v + l v • u = 0 := hv
    by_cases hl : l v = 0
    · exact hker v (by simpa [hl] using hv') hl
    · refine absurd ?_ (hu (-(l v)⁻¹ • v))
      rw [map_smul, eq_neg_of_add_eq_zero_left hv', smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ hl, one_smul]
  have hd : LinearMap.det (A + l.smulRight (normalVector A l)).toLinearMap = ∑ i, d i * d i := by
    have hrepr : ∀ i, spaceBasis.repr (normalVector A l) i = d i := fun i => by
      simp [normalVector, d, Finsupp.single_apply]
    rw [det_add_smulRight]
    simp [hA, hrepr, d]
  rw [hd]
  exact (Finset.sum_pos' (fun j _ => mul_self_nonneg (d j))
    ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩).ne'

/-- The radial projection to the sphere. -/
private def toSphere (p : ℂ × ℝ) : ℂ × ℝ := (√(sqNorm p))⁻¹ • p

/-- The square norm of a nonzero point is positive. -/
private lemma sqNorm_pos {p : ℂ × ℝ} (hp : p ≠ 0) : 0 < sqNorm p := by
  rcases eq_or_ne p.1 0 with h | h
  · have : p.2 ≠ 0 := fun h' => hp (Prod.ext h h')
    simp only [sqNorm, h, norm_zero]
    positivity
  · unfold sqNorm
    positivity

/-- The radial projection lands on the round sphere. -/
private lemma toSphere_mem {p : ℂ × ℝ} (hp : p ≠ 0) : toSphere p ∈ roundSphere := by
  show sqNorm ((√(sqNorm p))⁻¹ • p) = 1
  have hs := sqNorm_pos hp
  have : sqNorm ((√(sqNorm p))⁻¹ • p) = ((√(sqNorm p))⁻¹) ^ 2 * sqNorm p := by
    simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul,
      mul_pow, sq_abs]
    ring
  rw [this, inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

/-- The radial projection fixes the round sphere. -/
private lemma toSphere_of_mem {p : ℂ × ℝ} (hp : p ∈ roundSphere) : toSphere p = p := by
  simp [toSphere, show sqNorm p = 1 from hp]

/-- A point of the round sphere is nonzero. -/
private lemma ne_zero_of_mem {p : ℂ × ℝ} (hp : p ∈ roundSphere) : p ≠ 0 := fun h => by
  simp [roundSphere, sqNorm, h] at hp

/-- The radial projection is smooth off the origin. -/
private lemma contDiffAt_toSphere {p : ℂ × ℝ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ toSphere p :=
  (((contDiff_sqNorm.contDiffAt).sqrt (sqNorm_pos hp).ne').inv
    (Real.sqrt_pos.2 (sqNorm_pos hp)).ne').smul contDiffAt_id

/-- Euler's relation for the square norm. -/
private lemma fderiv_sqNorm_self (p : ℂ × ℝ) : fderiv ℝ sqNorm p p = 2 * sqNorm p := by
  have h : HasFDerivAt sqNorm _ p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).norm_sq.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
  rw [h.fderiv]
  simp [sqNorm]
  ring

/-- The differential of the radial projection at a point of the sphere. -/
private lemma fderiv_toSphere_apply {q : ℂ × ℝ} (hq : q ∈ roundSphere) (v : ℂ × ℝ) :
    fderiv ℝ toSphere q v = v - (fderiv ℝ sqNorm q v / 2) • q := by
  have hs : sqNorm q = 1 := hq
  have hd := (contDiff_sqNorm.differentiable (by simp) q).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (√t)⁻¹) (-(1 / 2) : ℝ) (sqNorm q) := by
    rw [hs]
    exact ((Real.hasDerivAt_sqrt one_ne_zero).inv (by simp)).congr_deriv (by simp)
  have h2 : HasFDerivAt toSphere _ q := (h1.comp_hasFDerivAt q hd).smul (hasFDerivAt_id q)
  rw [h2.fderiv]
  simp [hs, sub_eq_add_neg]
  ring_nf

/-- The image of the round sphere under a smooth injective immersion has a defining function. -/
theorem exists_definingFunction_image {f : ℂ × ℝ → ℂ × ℝ}
    (hf : ∀ x ∈ roundSphere, ContDiffAt ℝ ∞ f x) (hinj : InjOn f roundSphere)
    (himm : ∀ x ∈ roundSphere, ∀ v, fderiv ℝ sqNorm x v = 0 → fderiv ℝ f x v = 0 → v = 0) :
    Nonempty (DefiningFunction (f '' roundSphere)) := by
  -- the radial extension and its correction
  set g : ℂ × ℝ → ℂ × ℝ := f ∘ toSphere
  have hg : ∀ p ≠ 0, ContDiffAt ℝ ∞ g p := fun p hp =>
    (hf _ (toSphere_mem hp)).comp p (contDiffAt_toSphere hp)
  set N : ℂ × ℝ → ℂ × ℝ := fun p => normalVector (fderiv ℝ g p) (fderiv ℝ sqNorm p)
  have hN : ∀ p ≠ 0, ContDiffAt ℝ ∞ N p := fun p hp => by
    have hA : ContDiffAt ℝ ∞ (fderiv ℝ g) p := (hg p hp).fderiv_right (by simp)
    have hl : ContDiffAt ℝ ∞ (fderiv ℝ sqNorm) p :=
      contDiff_sqNorm.contDiffAt.fderiv_right (by simp)
    simp only [N, normalVector]
    refine ContDiffAt.sum fun i _ => ?_
    have h := contDiff_det.contDiffAt.comp p (hA.add (hl.smulRight (contDiffAt_const
      (c := spaceBasis i))))
    exact h.smul (contDiffAt_const (c := spaceBasis i))
  set G : ℂ × ℝ → ℂ × ℝ := fun p => g p + (sqNorm p - 1) • N p
  have hG : ∀ p ≠ 0, ContDiffAt ℝ ∞ G p := fun p hp =>
    (hg p hp).add ((contDiff_sqNorm.contDiffAt.sub contDiffAt_const).smul (hN p hp))
  have hGf : EqOn G f roundSphere := fun p hp => by
    simp [G, g, show sqNorm p = 1 from hp, toSphere_of_mem hp]
  have hGd : ∀ q ∈ roundSphere, LinearMap.det (fderiv ℝ G q).toLinearMap ≠ 0 := fun q hq => by
    have hq0 := ne_zero_of_mem hq
    have hs : sqNorm q = 1 := hq
    have hd := (contDiff_sqNorm.differentiable (by simp) q).hasFDerivAt
    have h : HasFDerivAt G (fderiv ℝ g q + (fderiv ℝ sqNorm q).smulRight (N q)) q :=
      (((hg q hq0).differentiableAt (by simp)).hasFDerivAt.add ((hd.sub_const 1).smul
        ((hN q hq0).differentiableAt (by simp)).hasFDerivAt)).congr_fderiv (by simp [hs])
    rw [h.fderiv]
    have hA : ∀ v, fderiv ℝ g q v =
        fderiv ℝ f q (v - (fderiv ℝ sqNorm q v / 2) • q) := fun v => by
      rw [fderiv_comp q (by rw [toSphere_of_mem hq]; exact (hf q hq).differentiableAt (by simp))
        ((contDiffAt_toSphere hq0).differentiableAt (by simp)), toSphere_of_mem hq,
        ContinuousLinearMap.comp_apply, fderiv_toSphere_apply hq]
    refine det_add_normalVector_ne_zero ?_ hq0 fun v hv hl => himm q hq v hl ?_
    · rw [hA, fderiv_sqNorm_self, hs]; simp
    · rw [hA, hl] at hv
      simpa using hv
  -- the extension is invertible on a neighbourhood of the sphere
  set R : Set (ℂ × ℝ) := {p | p ≠ 0 ∧ LinearMap.det (fderiv ℝ G p).toLinearMap ≠ 0}
  have hR : IsOpen R := ContinuousOn.isOpen_inter_preimage
    (continuousOn_of_forall_continuousAt fun p hp => (contDiff_det.continuous.continuousAt).comp
      ((hG p hp).fderiv_right (m := ∞) (by simp)).continuousAt)
    isOpen_compl_singleton (isOpen_compl_singleton (x := (0 : ℝ)))
  have hequiv : ∀ p ∈ R, ∃ L : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ), HasFDerivAt G (L : End₃) p := fun p hp =>
    ⟨(LinearMap.equivOfDetNeZero _ hp.2).toContinuousLinearEquiv,
      (((hG p hp.1).differentiableAt (by simp)).hasFDerivAt)⟩
  obtain ⟨T, hT, hTinj⟩ := Set.InjOn.exists_mem_nhdsSet (f := G) (hinj.congr hGf.symm)
    isCompact_roundSphere (fun q hq => (hG q (ne_zero_of_mem hq)).continuousAt) fun q hq => by
      obtain ⟨L, hL⟩ := hequiv q ⟨ne_zero_of_mem hq, hGd q hq⟩
      have hq' := hG q (ne_zero_of_mem hq)
      exact ⟨_, (hq'.toOpenPartialHomeomorph G hL (by simp)).open_source.mem_nhds
        (hq'.mem_toOpenPartialHomeomorph_source hL (by simp)),
        (hq'.toOpenPartialHomeomorph G hL (by simp)).injOn⟩
  obtain ⟨V, hVo, hSV, hVT⟩ := mem_nhdsSet_iff_exists.1 hT
  set U : Set (ℂ × ℝ) := V ∩ R
  have hU : IsOpen U := hVo.inter hR
  have hSU : roundSphere ⊆ U := fun q hq => ⟨hSV hq, ne_zero_of_mem hq, hGd q hq⟩
  have hUinj : InjOn G U := hTinj.mono fun p hp => hVT hp.1
  set u : ℂ × ℝ → ℝ := fun y => sqNorm (invFunOn G U y) - 1
  have hleft : ∀ p ∈ U, invFunOn G U (G p) = p := hUinj.leftInvOn_invFunOn
  have hu : ∀ p ∈ U, ContDiffAt ℝ ∞ u (G p) ∧ G '' U ∈ 𝓝 (G p) := fun p hp => by
    obtain ⟨L, hL⟩ := hequiv p hp.2
    have hp' := hG p hp.2.1
    have hs := hp'.hasStrictFDerivAt' hL (by simp)
    refine ⟨(contDiff_sqNorm.contDiffAt.comp _ ?_).sub contDiffAt_const, ?_⟩
    · exact (hp'.to_localInverse hL (by simp)).congr_of_eventuallyEq (hs.localInverse_unique
        (eventually_of_mem (hU.mem_nhds hp) hleft))
    · rw [← hs.map_nhds_eq_of_equiv]
      exact image_mem_map (hU.mem_nhds hp)
  refine ⟨⟨u, G '' U, isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun p hp => (hu p hp).2), ?_,
    ?_, ?_, ?_⟩⟩
  · rw [← hGf.image_eq]
    exact image_mono hSU
  · rintro _ ⟨p, hp, rfl⟩
    exact (hu p hp).1.contDiffWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    show G p ∈ f '' roundSphere ↔ sqNorm (invFunOn G U (G p)) - 1 = 0
    rw [hleft p hp, ← hGf.image_eq, hUinj.mem_image_iff hSU hp, sub_eq_zero]
    rfl
  · rintro _ ⟨q, hq, rfl⟩ h0
    rw [← hGf hq] at h0
    have hq0 := ne_zero_of_mem hq
    have h1 : fderiv ℝ (u ∘ G) q = 0 := by
      rw [fderiv_comp q ((hu q (hSU hq)).1.differentiableAt (by simp))
        ((hG q hq0).differentiableAt (by simp)), h0, ContinuousLinearMap.zero_comp]
    have h2 : u ∘ G =ᶠ[𝓝 q] fun p => sqNorm p - 1 :=
      eventually_of_mem (hU.mem_nhds (hSU hq)) fun p hp => by simp [u, hleft p hp]
    rw [h2.fderiv_eq, fderiv_sub_const] at h1
    have := fderiv_sqNorm_self q
    rw [h1, show sqNorm q = 1 from hq] at this
    simp at this

end Port.Alexander

end
