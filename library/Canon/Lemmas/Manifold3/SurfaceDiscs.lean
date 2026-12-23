/-
Smooth discs on a smooth surface of three-space bounded by its null-homotopic circles.
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Manifold.HalfPlaneAtlas
import Canon.Lemmas.Surface.TypeOrientable
import Canon.Manifold3.WeakReducibility
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Smooth discs on a surface of three-space

A smooth surface of three-space carries the atlas of a smooth surface for which the inclusion is
a smooth immersion.  When the surface has finite type, hence is orientable, a smooth circle on it
that bounds a topological disc is null-homotopic, so it bounds a smooth disc: the image of the
closed unit disc under a map that embeds a neighbourhood of the disc onto an open part of the
surface.

## Main results

* `Manifold3.IsSmoothSurface.exists_chartedSpace`: the atlas.
* `Manifold3.IsSmoothSurface.exists_smoothDisc`: the disc.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- A point of a smooth surface of three-space has a chart of the space that flattens the surface
onto the half-plane and puts the point off the edge. -/
theorem IsSmoothSurface.exists_halfPlaneChart (hS : IsSmoothSurface S)
    {π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hπι : ∀ u, π (ι u) = u)
    (hπ : ∀ y i, π y i = y (Fin.castSucc i))
    (hplane : ∀ y, y ∈ TopManifold.coordPlane 3 2 ↔ ι (π y) = y) :
    ∀ x : S, ∃ d : Manifold.HalfPlaneChart ι π S x,
      (π (d.toFlat x) 0 = 0 ↔ (x : EuclideanSpace ℝ (Fin 3)) ∈ (∅ : Set _)) := by
  rintro ⟨x, hx⟩
  obtain ⟨e, hxe, himg, hΦ, hΦi⟩ : ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), x ∈ e.source ∧
      e '' (e.source ∩ S) = e.target ∩ TopManifold.coordPlane 3 2 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
    obtain ⟨Φ, hxΦ, himg⟩ := hS x hx
    exact ⟨Φ.toOpenPartialHomeomorph, hxΦ, himg, Φ.contMDiffOn_toFun.contDiffOn,
      Φ.contMDiffOn_invFun.contDiffOn⟩
  set c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 - e x 0) with hc
  obtain ⟨d, hds, hdc, hdi, hdt⟩ : ∃ d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), d.source = e.source ∩ e ⁻¹' ball (e x) (1 / 2) ∧
      (∀ z, d z = e z + c) ∧ (∀ y, d.symm y = e.symm (y + -c)) ∧
      ∀ y ∈ d.target, y + -c ∈ e.target :=
    ⟨(e.restrOpen _ (e.isOpen_inter_preimage (isOpen_ball (x := e x)
      (ε := 1 / 2)))).transHomeomorph
      (Homeomorph.addRight c), by simp [← inter_assoc], fun z => rfl, fun y => rfl,
      fun y hy => by simp at hy; exact hy.1⟩
  have hpos : ∀ z, z ∈ d.source → 0 < d z 0 := fun z hz => by
    rw [hds, mem_inter_iff, mem_preimage, mem_ball_iff_norm] at hz
    have h0 : ‖(e z - e x) 0‖ ≤ ‖e z - e x‖ := PiLp.norm_apply_le (e z - e x) 0
    rw [Real.norm_eq_abs, PiLp.sub_apply, abs_le] at h0
    rw [hdc, PiLp.add_apply, PiLp.single_eq_same]
    linarith [h0.1, hz.2]
  have hxd : x ∈ d.source := by
    rw [hds]
    exact ⟨hxe, mem_preimage.2 (mem_ball_self (one_half_pos : (0 : ℝ) < 1 / 2))⟩
  refine ⟨⟨d, hxd, ?_, ?_, hπι, ?_⟩, ?_⟩
  · exact ((hΦ.add contDiffOn_const).mono (hds ▸ inter_subset_left)).congr fun z _ => hdc z
  · exact (hΦi.comp (contDiff_id.add contDiff_const).contDiffOn hdt).congr fun y _ => hdi y
  · ext y
    constructor
    · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
      refine ⟨d.map_source hz, (hplane _).1 fun i hi => ?_, ?_⟩
      · have hi2 : i = 2 := by
          fin_cases i <;> simp at hi ⊢
        subst hi2
        have hz' := hz
        rw [hds] at hz'
        have := (himg.subset ⟨z, ⟨hz'.1, hzS⟩, rfl⟩).2 2 (by norm_num)
        rw [hdc]
        simpa [c] using this
      · rw [hπ]
        exact (hpos _ hz).le
    · rintro ⟨hy, hyι, -⟩
      refine ⟨d.symm y, ⟨d.map_target hy, ?_⟩, d.right_inv hy⟩
      have hyp : y + -c ∈ e.target ∩ TopManifold.coordPlane 3 2 := ⟨hdt y hy, fun i hi => by
        have := (hplane y).2 hyι i hi
        have hi0 : i ≠ 0 := fun h => by simp [h] at hi
        simp [c, hi0, this]⟩
      obtain ⟨z, ⟨hz, hzS⟩, hzy⟩ := himg.superset hyp
      rw [hdi, ← hzy, e.left_inv hz]
      exact hzS
  · refine iff_of_false ?_ (notMem_empty x)
    rw [hπ]
    exact (hpos _ hxd).ne'

/-- A smooth surface of three-space is, by its inclusion, an immersed smooth surface without
boundary. -/
theorem IsSmoothSurface.exists_chartedSpace (hS : IsSmoothSurface S) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) S,
      letI := cs
      IsManifold (𝓡∂ 2) ∞ S ∧
      Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : S → EuclideanSpace ℝ (Fin 3)) ∧
      (∀ x : S, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : S → EuclideanSpace ℝ (Fin 3)) x)) ∧
      (𝓡∂ 2).boundary S = ∅ := by
  obtain ⟨π, hπ⟩ : ∃ π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ y i, π y i = y (Fin.castSucc i) :=
    ⟨((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Fin.castSucc i)), fun y i => rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ u, ι u = !₂[u 0, u 1, 0] :=
    ⟨((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, 0]),
      fun u => by ext i; fin_cases i <;> simp⟩
  have hplane : ∀ y : EuclideanSpace ℝ (Fin 3),
      y ∈ TopManifold.coordPlane 3 2 ↔ ι (π y) = y := fun y => by
    constructor
    · intro h
      ext i
      fin_cases i <;> simp [hι, hπ]
      exact (h 2 (by norm_num)).symm
    · intro h i hi
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h
      fin_cases i <;> simp [hι, hπ] at hi this ⊢
      exact this.symm
  obtain ⟨cs, h1, h2, h3, h4⟩ := Manifold.exists_chartedSpace_of_halfPlaneChart
    fun x : S => exists_halfPlaneChart hS (fun u => by ext i; fin_cases i <;> simp [hπ, hι])
      hπ hplane x
  exact ⟨cs, h1, h2, h3, h4.trans preimage_empty⟩

/-- **A smooth circle of a surface that bounds a disc bounds a smooth disc.**  On a smooth surface
of three-space of finite type, a smoothly embedded circle which bounds a topological disc is the
image of the unit circle under a map that embeds a neighbourhood of the closed disc onto an open
part of the surface. -/
theorem IsSmoothSurface.exists_smoothDisc (hS : IsSmoothSurface S) {g n p : ℕ}
    (hT : Surface.IsOfType ↥S g n p) {φ : ℂ → EuclideanSpace ℝ (Fin 3)} {U : Set ℂ}
    (hU : IsOpen U) (hUS : sphere 0 1 ⊆ U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hinj : InjOn φ (sphere 0 1))
    (himm : ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ φ z (Complex.I * z) ≠ 0)
    (hmaps : MapsTo φ (sphere 0 1) S)
    (hb : Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' (φ '' sphere 0 1))) :
    ∃ (α : ℂ → EuclideanSpace ℝ (Fin 3)) (O : Set ℂ), IsOpen O ∧ closedBall 0 1 ⊆ O ∧
      ContDiffOn ℝ ∞ α O ∧ InjOn α O ∧ (∀ z ∈ O, Injective (fderiv ℝ α z)) ∧ MapsTo α O S ∧
      (∀ W ⊆ O, IsOpen W → ∃ V, IsOpen V ∧ α '' W = V ∩ S) ∧
      α '' sphere 0 1 = φ '' sphere 0 1 := by
  obtain ⟨cs, hman, hdom, hder, hbd⟩ := hS.exists_chartedSpace
  let _ := cs
  have := hman
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := hT.isOrientable
  -- the periodic parametrisation
  set w : ℝ → ℂ := fun t => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
  have hw : ∀ t, w t ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
  have hwd : ∀ t, HasDerivAt w ((2 * Real.pi : ℝ) • (Complex.I * w t)) t := fun t => by
    have h := (((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
    refine h.congr_deriv ?_
    simp [w, Complex.real_smul]
    ring
  have hwper : ∀ t, w (t + 1) = w t := fun t => by
    simp only [w]
    rw [show ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_periodic]
  have hwc : ContDiff ℝ ∞ w :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hws : range w = sphere 0 1 := by
    refine Subset.antisymm (range_subset_iff.2 hw) fun z hz =>
      ⟨z.arg / (2 * Real.pi), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
    simp only [w]
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), h]
  set γ : ℝ → S := fun t => ⟨φ (w t), hmaps (hw t)⟩
  have hγd : ∀ t, HasDerivAt (fun s => (γ s : EuclideanSpace ℝ (Fin 3)))
      (fderiv ℝ φ (w t) ((2 * Real.pi : ℝ) • (Complex.I * w t))) t := fun t =>
    (((hφ.contDiffAt (hU.mem_nhds (hUS (hw t)))).differentiableAt (by simp)).hasFDerivAt
      ).comp_hasDerivAt t (hwd t)
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := fun t =>
    hdom.lift 𝓘(ℝ, ℝ) γ t (contMDiffAt_iff_contDiffAt.2
      ((hφ.contDiffAt (hU.mem_nhds (hUS (hw t)))).comp t hwc.contDiffAt))
  have hsys : Surface.IsCurveSystem fun _ : Fin 1 => γ := by
    refine ⟨fun _ => hγs, fun _ t => Subtype.ext (congrArg φ (hwper t)), fun _ t h0 => ?_,
      fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
    · have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (g := (Subtype.val : S → EuclideanSpace ℝ (Fin 3))) (f := γ) t
        (hdom.contMDiff.mdifferentiableAt (by simp)) (hγs.mdifferentiableAt (by simp))
      rw [h0, mfderiv_eq_fderiv, ContinuousLinearMap.comp_zero] at h1
      have h2 := (hγd t).hasFDerivAt.fderiv.symm.trans h1
      have h2 := congrArg (fun q : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => q 1) h2
      have h3 : (2 * Real.pi) • fderiv ℝ φ (w t) (Complex.I * w t) = 0 := by
        rw [← map_smul]; simpa using h2.trans (show (0 : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = 0 from rfl)
      rcases smul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (by positivity)
      · exact himm _ (hw t) h4
    · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (hinj (hw t) (hw s) (congrArg Subtype.val h).symm)
      refine ⟨k, ?_⟩
      have h5 := congrArg Complex.im hk
      simp at h5
      nlinarith [Real.pi_pos]
    · by_contra hni
      exact (hbd.subset ((ModelWithCorners.compl_interior (I := 𝓡∂ 2) (M := S)).subset hni)).elim
  have hrange : range γ = Subtype.val ⁻¹' (φ '' sphere 0 1) := by
    rw [← hws]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨w t, mem_range_self t, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      exact ⟨t, Subtype.ext ht⟩
  -- the null homotopy
  obtain ⟨f, hf, hfC⟩ := hb
  have hmem : ∀ t, γ t ∈ range f := fun t => by
    have h : γ t ∈ f '' {z | ‖(z : ℂ)‖ = 1} := hfC.symm ▸ hrange ▸ mem_range_self t
    exact image_subset_range _ _ h
  set σ : ℝ → ℂ := fun t => (hf.toHomeomorph.symm ⟨γ t, hmem t⟩ : closedBall (0 : ℂ) 1).1
  have hσc : Continuous σ := continuous_subtype_val.comp
    (hf.toHomeomorph.symm.continuous.comp (hγs.continuous.subtype_mk hmem))
  let r : ℝ → ℝ := fun u => 1 - max 0 (min u 1)
  have hr : ∀ u t, r u • σ t ∈ closedBall (0 : ℂ) 1 := fun u t => by
    have h0 : 0 ≤ r u := by
      have : max 0 (min u 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      simp only [r]; linarith
    have h1 : r u ≤ 1 := by
      have : 0 ≤ max 0 (min u 1) := le_max_left _ _
      simp only [r]; linarith
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_one₀ h1 (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (hf.toHomeomorph.symm ⟨γ t, hmem t⟩).2)
  have hnull : ∃ x, Surface.LoopHomotopic γ fun _ => x := by
    refine ⟨f ⟨0, mem_closedBall_self zero_le_one⟩,
      fun q => f ⟨r q.1 • σ q.2, hr _ _⟩, hf.continuous.comp
        ((((by fun_prop : Continuous fun q : ℝ × ℝ => r q.1)).smul
          (hσc.comp continuous_snd)).subtype_mk _), fun t => ?_, fun t => ?_, fun u t => ?_⟩
    · have h : (⟨r 0 • σ t, hr 0 t⟩ : closedBall (0 : ℂ) 1) =
          hf.toHomeomorph.symm ⟨γ t, hmem t⟩ := Subtype.ext (by simp [r, σ])
      show f ⟨r 0 • σ t, hr 0 t⟩ = γ t
      rw [h]
      exact congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨γ t, hmem t⟩)
    · exact congrArg f (Subtype.ext (by simp [r]))
    · refine congrArg f (Subtype.ext ?_)
      have : γ (t + 1) = γ t := Subtype.ext (congrArg φ (hwper t))
      simp only [σ, this]
  obtain ⟨e, he, hes, hball, heC⟩ := (hsys.boundsSmoothDisk_range_iff o 0).2 hnull
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  set α : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => (e.symm (L z)).1
  set O := L ⁻¹' e.target
  have hO : IsOpen O := e.open_target.preimage L.continuous
  have hα : ContDiffOn ℝ ∞ α O := contMDiffOn_iff_contDiffOn.1
    ((hdom.contMDiff.comp_contMDiffOn hes).comp
      L.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun z hz => hz)
  refine ⟨α, O, hO, fun z hz => hball ?_, hα, ?_, ?_, fun z _ => (e.symm (L z)).2, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, L.norm_map]; exact mem_closedBall_zero_iff.1 hz
  · exact fun a ha b hb hab => L.injective (e.symm.injOn ha hb (Subtype.ext hab))
  · intro z hz
    have hes' := (hes.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt
      (n := ∞) (by simp)
    have he' := (he.contMDiffAt (e.open_source.mem_nhds (e.map_target hz))).mdifferentiableAt
      (n := ∞) (by simp)
    have hinj' : Injective (mfderiv (𝓡 2) (𝓡∂ 2) e.symm (L z)) := by
      have h1 := mfderiv_comp (L z) he' hes'
      have h2 : mfderiv (𝓡 2) (𝓡 2) (e ∘ e.symm) (L z) = mfderiv (𝓡 2) (𝓡 2) id (L z) :=
        Filter.EventuallyEq.mfderiv_eq (Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz)
          fun y hy => e.right_inv hy)
      rw [h1, mfderiv_id] at h2
      exact fun u v huv =>
        ((DFunLike.congr_fun h2 u).symm.trans
          (congrArg (fun q => mfderiv (𝓡∂ 2) (𝓡 2) e (e.symm (L z)) q) huv)).trans
          (DFunLike.congr_fun h2 v)
    have h3 := (hasMFDerivAt_iff_hasFDerivAt.1 ((hdom.contMDiff.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (L z) hes'.hasMFDerivAt)).comp z
        L.toContinuousLinearEquiv.hasFDerivAt
    rw [show α = (Subtype.val ∘ e.symm) ∘ L from rfl, HasFDerivAt.fderiv h3]
    exact ((hder _).comp hinj').comp L.injective
  · intro W hW hWo
    obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.1 (e.symm.isOpen_image_of_subset_source
      (L.toHomeomorph.isOpenMap W hWo) (image_subset_iff.2 hW))
    refine ⟨V, hV, ?_⟩
    rw [← inter_comm, ← Subtype.image_preimage_coe, hVW, image_image, image_image]
    rfl
  · have h : (fun z : ℂ => L z) '' sphere 0 1 = sphere 0 1 := by
      simp [L.image_sphere]
    rw [show α = (Subtype.val ∘ e.symm) ∘ fun z => L z from rfl, image_comp, h, image_comp,
      ← heC, hrange, Subtype.image_preimage_coe, inter_eq_right.2 (image_subset_iff.2 hmaps)]

end Manifold3
