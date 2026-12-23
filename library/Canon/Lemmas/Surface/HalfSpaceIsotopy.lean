/-
Orientation-preserving diffeomorphisms of the closed half-space fixing the boundary pointwise are
smoothly isotopic to the identity.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Surface.PlaneMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The smooth Alexander trick on the closed half-space

Let `f` be an orientation-preserving diffeomorphism of the closed half-space
`EuclideanHalfSpace n` (the closed half-plane for `n = 2`) which fixes every boundary point.
Then `f` is joined to the identity by a family `F t`, `t ∈ ℝ`, of such diffeomorphisms, smooth
in time and point together (`Surface.HalfSpace.exists_smooth_isotopy_refl`): the mapping class
group of the closed half-space is trivial.

* The half-space is a cone, so `f` is conjugated by the dilations `y ↦ τ • y`, `τ > 0`; the
  stages `y ↦ τ⁻¹ • f (τ • y)` fix the boundary pointwise.  By Hadamard's lemma up to the
  boundary (`Hadamard.contDiffOn_radialWithin`) they extend smoothly to `τ = 0`, by the
  differential of `f` at the origin.
* That differential fixes the boundary hyperplane pointwise, so it is a shear
  `y ↦ y + y 0 • d` (`Surface.HalfSpace.fderivWithin_zero_eq_shear`), of determinant
  `1 + d 0 > 0`; the shears `y ↦ y + y 0 • (s • d)`, `0 ≤ s ≤ 1`, join it to the identity.
* Time is reparametrised by `Real.smoothTransition`, so that the dilation factor stays
  nonnegative for all real times.
-/

open scoped Manifold Topology ContDiff
open Module Set

namespace Surface.HalfSpace

section Diffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- The composite of two orientation-preserving diffeomorphisms is one. -/
theorem contMDiff_preserves_trans {g k : M ≃ₜ M}
    (hg : ContMDiff I I ∞ g ∧ ContMDiff I I ∞ g.symm ∧ o.Preserves o g)
    (hk : ContMDiff I I ∞ k ∧ ContMDiff I I ∞ k.symm ∧ o.Preserves o k) :
    ContMDiff I I ∞ (g.trans k) ∧ ContMDiff I I ∞ (g.trans k).symm ∧
      o.Preserves o (g.trans k) :=
  ⟨hk.1.comp hg.1, hg.2.1.comp hk.2.1,
    hk.2.2.comp hg.2.2 (hk.1.mdifferentiable (by simp)) (hg.1.mdifferentiable (by simp))⟩

/-- The inverse of an orientation-preserving diffeomorphism is one. -/
theorem contMDiff_preserves_symm {g : M ≃ₜ M}
    (hg : ContMDiff I I ∞ g ∧ ContMDiff I I ∞ g.symm ∧ o.Preserves o g) :
    ContMDiff I I ∞ g.symm ∧ ContMDiff I I ∞ g.symm.symm ∧ o.Preserves o g.symm :=
  ⟨hg.2.1, hg.1, hg.2.2.of_inverse g.apply_symm_apply (hg.1.mdifferentiable (by simp))
    (hg.2.1.mdifferentiable (by simp))⟩

end Diffeo

variable {n : ℕ} [NeZero n]

/-- The range of the model of the closed half-space is the set of points with nonnegative first
coordinate. -/
theorem mem_range_model_iff (y : EuclideanSpace ℝ (Fin n)) : y ∈ range (𝓡∂ n) ↔ 0 ≤ y 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The closed half-space is convex. -/
theorem convex_range_model : Convex ℝ (range (𝓡∂ n)) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact EuclideanHalfSpace.convex

/-- The closed half-space is a cone. -/
theorem smul_mem_range_model {c : ℝ} (hc : 0 ≤ c) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ range (𝓡∂ n)) : c • y ∈ range (𝓡∂ n) := by
  rw [mem_range_model_iff] at hy ⊢
  simpa using mul_nonneg hc hy

/-- Read through the model, a self-map `g` of the closed half-space takes the point `x` to
`g x`. -/
theorem model_comp_symm_apply (g : EuclideanHalfSpace n → EuclideanHalfSpace n)
    (x : EuclideanHalfSpace n) : ((𝓡∂ n) ∘ g ∘ (𝓡∂ n).symm) x.1 = (g x).1 := by
  change (𝓡∂ n) (g ((𝓡∂ n).symm ((𝓡∂ n) x))) = (g x).1
  rw [(𝓡∂ n).left_inv]
  rfl

section Restrict

variable (w : Orientation ℝ (EuclideanSpace ℝ (Fin n))
  (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))

/-- The inverse of the restriction to the half-space of a homeomorphism of Euclidean space is
the restriction of the inverse. -/
theorem restrict_symm (e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (h : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y 0 ↔ 0 ≤ (e y) 0) :
    (restrict e h).symm =
      restrict e.symm fun y => by rw [h (e.symm y), e.apply_symm_apply] := by
  ext x : 1
  exact Subtype.ext rfl

/-- The restriction to the half-space of a diffeomorphism of Euclidean space with positive
Jacobian determinant is an orientation-preserving diffeomorphism of the half-space. -/
theorem contMDiff_preserves_restrict
    (e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (h : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ y 0 ↔ 0 ≤ (e y) 0) (he : ContDiff ℝ ∞ e)
    (he' : ContDiff ℝ ∞ e.symm)
    (hdet : ∀ y, 0 < LinearMap.det (fderiv ℝ e y :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (restrict e h) ∧ ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (restrict e h).symm ∧
      (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves
        (Manifold.Orientation.ofModel (𝓡∂ n) w) (restrict e h) := by
  refine ⟨contMDiff_restrict e h he, ?_, ?_⟩
  · rw [restrict_symm]
    exact contMDiff_restrict _ _ he'
  · exact (preserves_restrict_iff e h w (he.differentiable (by simp))).2 fun x => hdet x.1

end Restrict

section Shear

/-- The shear `y ↦ y + y 0 • d` of Euclidean space: a linear map which fixes the hyperplane
where the first coordinate vanishes. -/
noncomputable def shear (d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ + (EuclideanSpace.proj (0 : Fin n)).smulRight d

theorem shear_apply (d y : EuclideanSpace ℝ (Fin n)) : shear d y = y + y 0 • d := rfl

/-- The determinant of the shear `y ↦ y + y 0 • d` is `1 + d 0`. -/
theorem det_shear (d : EuclideanSpace ℝ (Fin n)) :
    LinearMap.det (shear d : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      1 + d 0 := by
  have h : (shear d : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      LinearMap.transvection (EuclideanSpace.projₗ (0 : Fin n)) d := by
    ext y : 1
    rfl
  rw [h, LinearMap.transvection.det]
  rfl

/-- The shear `y ↦ y + y 0 • d` with `0 < 1 + d 0`, as a linear automorphism. -/
noncomputable def shearEquiv (d : EuclideanSpace ℝ (Fin n)) (hd : 0 < 1 + d 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (shear d).toContinuousLinearEquivOfDetNeZero (by
    change LinearMap.det (shear d : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0
    rw [det_shear]
    exact hd.ne')

/-- The shear `y ↦ y + y 0 • d` with `0 < 1 + d 0`, as a homeomorphism of the closed
half-space. -/
noncomputable def shearHomeomorph (d : EuclideanSpace ℝ (Fin n)) (hd : 0 < 1 + d 0) :
    EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n :=
  restrict (shearEquiv d hd).toHomeomorph fun y => by
    change 0 ≤ y 0 ↔ 0 ≤ (y + y 0 • d) 0
    have h : (y + y 0 • d) 0 = y 0 * (1 + d 0) := by
      simp
      ring
    rw [h, mul_nonneg_iff_of_pos_right hd]

theorem shearHomeomorph_apply_val (d : EuclideanSpace ℝ (Fin n)) (hd : 0 < 1 + d 0)
    (x : EuclideanHalfSpace n) : (shearHomeomorph d hd x).1 = x.1 + x.1 0 • d := rfl

/-- A shear of the closed half-space is an orientation-preserving diffeomorphism. -/
theorem contMDiff_preserves_shearHomeomorph (w : Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) (d : EuclideanSpace ℝ (Fin n))
    (hd : 0 < 1 + d 0) :
    ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (shearHomeomorph d hd) ∧
      ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (shearHomeomorph d hd).symm ∧
      (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves
        (Manifold.Orientation.ofModel (𝓡∂ n) w) (shearHomeomorph d hd) := by
  refine contMDiff_preserves_restrict w _ _ (shearEquiv d hd).contDiff
    (shearEquiv d hd).symm.contDiff fun y => ?_
  have h : fderiv ℝ ((shearEquiv d hd).toHomeomorph :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y = shear d :=
    (shearEquiv d hd).fderiv
  rw [h, det_shear]
  exact hd

/-- A shear of the closed half-space fixes every boundary point. -/
theorem shearHomeomorph_apply_of_mem_boundary (d : EuclideanSpace ℝ (Fin n)) (hd : 0 < 1 + d 0)
    {x : EuclideanHalfSpace n} (hx : x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n)) :
    shearHomeomorph d hd x = x := by
  rw [mem_boundary_iff] at hx
  apply Subtype.ext
  rw [shearHomeomorph_apply_val, hx, zero_smul, add_zero]

end Shear

section Dilation

/-- The dilation `y ↦ τ • y`, `τ > 0`, as a homeomorphism of the closed half-space. -/
noncomputable def dilation (τ : ℝ) (hτ : 0 < τ) : EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n :=
  restrict (Homeomorph.smulOfNeZero τ hτ.ne') fun y => by
    change 0 ≤ y 0 ↔ 0 ≤ (τ • y) (0 : Fin n)
    simp [hτ]

theorem dilation_apply_val (τ : ℝ) (hτ : 0 < τ) (x : EuclideanHalfSpace n) :
    (dilation τ hτ x).1 = τ • x.1 := rfl

/-- A dilation of the closed half-space is an orientation-preserving diffeomorphism. -/
theorem contMDiff_preserves_dilation (w : Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) (τ : ℝ) (hτ : 0 < τ) :
    ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (dilation (n := n) τ hτ) ∧
      ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (dilation (n := n) τ hτ).symm ∧
      (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves
        (Manifold.Orientation.ofModel (𝓡∂ n) w) (dilation (n := n) τ hτ) := by
  refine contMDiff_preserves_restrict w _ _ (contDiff_const_smul τ) (contDiff_const_smul τ⁻¹)
    fun y => ?_
  have h : fderiv ℝ ((Homeomorph.smulOfNeZero τ hτ.ne' :
      EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) y =
      τ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => τ • y) y = _
    rw [fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
  rw [h, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  simpa using pow_pos hτ _

end Dilation

section Isotopy

/-- A family of self-maps of the closed half-space which, read through the model, is smooth on
the product of the line of times and the closed half-space is a smooth map on the product
manifold. -/
theorem contMDiff_prod_of_contDiffOn {F : ℝ → EuclideanHalfSpace n → EuclideanHalfSpace n}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΨ : ContDiffOn ℝ ∞ Ψ (univ ×ˢ range (𝓡∂ n)))
    (hF : ∀ t x, (F t x).1 = Ψ (t, x.1)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞
      (fun p : ℝ × EuclideanHalfSpace n => F p.1 p.2) := by
  have hΨ' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Ψ (univ ×ˢ range (𝓡∂ n)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΨ.contMDiffOn
  have hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × EuclideanHalfSpace n => (p.1, (𝓡∂ n) p.2)) :=
    contMDiff_fst.prodMk ((𝓡∂ n).contMDiff.comp contMDiff_snd)
  have hcomp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (Ψ ∘ fun p : ℝ × EuclideanHalfSpace n => (p.1, (𝓡∂ n) p.2)) :=
    hΨ'.comp_contMDiff hj fun p => ⟨mem_univ _, mem_range_self _⟩
  have heq : (fun p : ℝ × EuclideanHalfSpace n => (F p.1 p.2).1) =
      Ψ ∘ fun p : ℝ × EuclideanHalfSpace n => (p.1, (𝓡∂ n) p.2) := funext fun p => hF p.1 p.2
  rw [contMDiff_iff_target]
  refine ⟨?_, fun y => ?_⟩
  · refine continuous_induced_rng.2 ?_
    change Continuous fun p : ℝ × EuclideanHalfSpace n => (F p.1 p.2).1
    rw [heq]
    exact hcomp.continuous
  · have h5 : (extChartAt (𝓡∂ n) y ∘ fun p : ℝ × EuclideanHalfSpace n => F p.1 p.2) =
        Ψ ∘ fun p : ℝ × EuclideanHalfSpace n => (p.1, (𝓡∂ n) p.2) := heq
    rw [h5]
    exact hcomp.contMDiffOn


/-- The family of the smooth Alexander trick read through the model is smooth on the product of
the line of times and the closed half-space: the radial family of `φ`, with the time
reparametrised to stay nonnegative, followed by a linear map `A` and a family of shears. -/
theorem contDiffOn_radial_shear {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffOn ℝ ∞ φ (range (𝓡∂ n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      A (Hadamard.radialWithin φ (range (𝓡∂ n)) (Real.smoothTransition (1 - q.1)) q.2) +
        (A (Hadamard.radialWithin φ (range (𝓡∂ n)) (Real.smoothTransition (1 - q.1)) q.2)) 0 •
          ((1 - Real.smoothTransition q.1) • d)) (univ ×ˢ range (𝓡∂ n)) := by
  have hrad : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      Hadamard.radialWithin φ (range (𝓡∂ n)) (Real.smoothTransition (1 - q.1)) q.2)
      (univ ×ˢ range (𝓡∂ n)) := by
    have h5 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        Hadamard.radialWithin φ (range (𝓡∂ n)) p.1 p.2) (Ici (0 : ℝ) ×ˢ range (𝓡∂ n)) :=
      Hadamard.contDiffOn_radialWithin convex_range_model (𝓡∂ n).uniqueDiffOn
        (fun c hc y hy => smul_mem_range_model hc hy) hφ
    have h6 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        (Real.smoothTransition (1 - q.1), q.2) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).prodMk
        contDiff_snd
    have h7 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        (Real.smoothTransition (1 - q.1), q.2)) (univ ×ˢ range (𝓡∂ n))
        (Ici (0 : ℝ) ×ˢ range (𝓡∂ n)) :=
      fun q hq => ⟨Real.smoothTransition.nonneg _, hq.2⟩
    have h8 := h5.comp h6.contDiffOn h7
    exact h8
  have hinv : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      A (Hadamard.radialWithin φ (range (𝓡∂ n)) (Real.smoothTransition (1 - q.1)) q.2))
      (univ ×ˢ range (𝓡∂ n)) := by
    have h9 := A.contDiff.comp_contDiffOn hrad
    exact h9
  have hcoord : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      (A (Hadamard.radialWithin φ (range (𝓡∂ n)) (Real.smoothTransition (1 - q.1)) q.2)) 0)
      (univ ×ˢ range (𝓡∂ n)) := by
    have h9 := (EuclideanSpace.proj (0 : Fin n) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp_contDiffOn hinv
    exact h9
  have hρ : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      (1 - Real.smoothTransition q.1) • d) (univ ×ˢ range (𝓡∂ n)) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      contDiff_const).contDiffOn
  exact hinv.add (hcoord.smul hρ)

/-- A map `φ` of Euclidean space which is differentiable within the closed half-space at the
origin and fixes every point of the boundary hyperplane has a shear for differential there. -/
theorem fderivWithin_zero_eq_shear {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableWithinAt ℝ φ (range (𝓡∂ n)) 0)
    (hfix : ∀ y : EuclideanSpace ℝ (Fin n), y 0 = 0 → φ y = y) :
    fderivWithin ℝ φ (range (𝓡∂ n)) 0 =
      shear (fderivWithin ℝ φ (range (𝓡∂ n)) 0 (EuclideanSpace.single 0 1) -
        EuclideanSpace.single 0 1) := by
  set L := fderivWithin ℝ φ (range (𝓡∂ n)) 0 with hLdef
  have hLfix : ∀ v : EuclideanSpace ℝ (Fin n), v 0 = 0 → L v = v := by
    intro v hv
    have hL : HasFDerivWithinAt φ L (range (𝓡∂ n)) 0 := hφ.hasFDerivWithinAt
    have hγ : HasDerivWithinAt (fun s : ℝ => s • v) v univ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).hasDerivWithinAt (s := univ)
    have hmaps : MapsTo (fun s : ℝ => s • v) univ (range (𝓡∂ n)) := fun s _ =>
      (mem_range_model_iff _).2 (by simp [hv])
    have h1 : HasDerivWithinAt (φ ∘ fun s : ℝ => s • v) (L v) univ 0 :=
      hL.comp_hasDerivWithinAt_of_eq (0 : ℝ) hγ hmaps (by simp)
    have h2 : (φ ∘ fun s : ℝ => s • v) = fun s : ℝ => s • v :=
      funext fun s => hfix _ (by simp [hv])
    rw [h2] at h1
    exact (hasDerivWithinAt_univ.1 h1).unique (hasDerivWithinAt_univ.1 hγ)
  ext y : 1
  have hy : y = (y - y 0 • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) +
      y 0 • EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by abel
  have h0 : (y - y 0 • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 = 0 := by simp
  rw [shear_apply]
  conv_lhs => rw [hy, map_add, map_smul, hLfix _ h0]
  rw [smul_sub]
  abel

variable (w : Orientation ℝ (EuclideanSpace ℝ (Fin n))
  (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))

/-- The smooth Alexander trick: an orientation-preserving diffeomorphism of the closed
half-space which fixes every boundary point is smoothly isotopic to the identity through such
diffeomorphisms. -/
theorem exists_smooth_isotopy_refl (f : EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n)
    (h1 : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f) (h2 : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f.symm)
    (h3 : (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves
      (Manifold.Orientation.ofModel (𝓡∂ n) w) f)
    (h4 : ∀ x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n), f x = x) :
    ∃ F : ℝ → EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n,
      (∀ t, ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (F t) ∧ ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (F t).symm ∧
        (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves
          (Manifold.Orientation.ofModel (𝓡∂ n) w) (F t) ∧
        ∀ x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n), F t x = x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ n)) (𝓡∂ n) ∞
        (fun p : ℝ × EuclideanHalfSpace n => F p.1 p.2) ∧
      F 0 = f ∧ F 1 = Homeomorph.refl (EuclideanHalfSpace n) := by
  classical
  -- the map read through the model
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := (𝓡∂ n) ∘ f ∘ (𝓡∂ n).symm
  have hφs : ContDiffOn ℝ ∞ φ (range (𝓡∂ n)) := Manifold.contMDiff_modelSpace_iff.1 h1
  have hφval : ∀ x : EuclideanHalfSpace n, φ x.1 = (f x).1 := model_comp_symm_apply f
  have hφfix : ∀ y : EuclideanSpace ℝ (Fin n), y 0 = 0 → φ y = y := by
    intro y hy
    have h5 := hφval ⟨y, hy.ge⟩
    rw [h4 ⟨y, hy.ge⟩ ((mem_boundary_iff _).2 hy)] at h5
    exact h5
  have hφ0 : φ 0 = 0 := hφfix 0 (by simp)
  have hKu : UniqueDiffOn ℝ (range (𝓡∂ n)) := (𝓡∂ n).uniqueDiffOn
  have hcone : ∀ c : ℝ, 0 ≤ c → ∀ y ∈ range (𝓡∂ n), c • y ∈ range (𝓡∂ n) :=
    fun c hc y hy => smul_mem_range_model hc hy
  have hdet := (Manifold.Orientation.preserves_ofModel_iff_det_fderivWithin w
    (h1.mdifferentiable (by simp))).1 h3
  -- the differential at the origin is a shear
  set d : EuclideanSpace ℝ (Fin n) := fderivWithin ℝ φ (range (𝓡∂ n)) 0
    (EuclideanSpace.single 0 1) - EuclideanSpace.single 0 1 with hddef
  have hL : fderivWithin ℝ φ (range (𝓡∂ n)) 0 = shear d :=
    fderivWithin_zero_eq_shear ((hφs.differentiableOn (by simp)) 0
      ((mem_range_model_iff _).2 (by simp))) hφfix
  have hd : 0 < 1 + d 0 := by
    have h5 := hdet 0
    rw [modelWithCornersEuclideanHalfSpace_zero] at h5
    change 0 < LinearMap.det (fderivWithin ℝ φ (range (𝓡∂ n)) 0 :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) at h5
    rwa [hL, det_shear] at h5
  -- the radial stages
  let R : ℝ → EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n := fun τ =>
    if h : 0 < τ then ((dilation τ h).trans f).trans (dilation τ h).symm
    else shearHomeomorph d hd
  have hRpos : ∀ τ (h : 0 < τ), R τ = ((dilation τ h).trans f).trans (dilation τ h).symm :=
    fun τ h => by simp [R, h]
  have hRnonpos : ∀ τ, ¬ 0 < τ → R τ = shearHomeomorph d hd := fun τ h => by simp [R, h]
  have hR0 : R 0 = shearHomeomorph d hd := hRnonpos 0 (lt_irrefl 0)
  have hRval : ∀ τ, 0 ≤ τ → ∀ x : EuclideanHalfSpace n,
      (R τ x).1 = Hadamard.radialWithin φ (range (𝓡∂ n)) τ x.1 := by
    intro τ hτ x
    rcases hτ.eq_or_lt with h | h
    · rw [← h, hR0, Hadamard.radialWithin_zero, hL]
      rfl
    · rw [hRpos τ h, Hadamard.radialWithin_eq_smul hKu hcone hφs hφ0 h (x := x.1) ⟨x, rfl⟩]
      change τ⁻¹ • (f (dilation τ h x)).1 = τ⁻¹ • φ (τ • x.1)
      rw [← hφval (dilation τ h x)]
      rfl
  have hRop : ∀ τ, ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (R τ) ∧ ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (R τ).symm ∧
      (Manifold.Orientation.ofModel (𝓡∂ n) w).Preserves
        (Manifold.Orientation.ofModel (𝓡∂ n) w) (R τ) := by
    intro τ
    by_cases h : 0 < τ
    · rw [hRpos τ h]
      exact contMDiff_preserves_trans
        (contMDiff_preserves_trans (contMDiff_preserves_dilation w τ h) ⟨h1, h2, h3⟩)
        (contMDiff_preserves_symm (contMDiff_preserves_dilation w τ h))
    · rw [hRnonpos τ h]
      exact contMDiff_preserves_shearHomeomorph w d hd
  have hRbd : ∀ τ, ∀ x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n), R τ x = x := by
    intro τ x hx
    by_cases h : 0 < τ
    · rw [hRpos τ h]
      have hx' : dilation τ h x ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) := by
        rw [mem_boundary_iff] at hx ⊢
        rw [dilation_apply_val]
        simp [hx]
      change (dilation τ h).symm (f (dilation τ h x)) = x
      rw [h4 _ hx', Homeomorph.symm_apply_apply]
    · rw [hRnonpos τ h]
      exact shearHomeomorph_apply_of_mem_boundary d hd hx
  -- the linear stages
  have hdt : ∀ t : ℝ, 0 < 1 + ((1 - Real.smoothTransition t) • d) 0 := by
    intro t
    have h5 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have h6 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have h7 : 1 + ((1 - Real.smoothTransition t) • d) 0 =
        Real.smoothTransition t + (1 - Real.smoothTransition t) * (1 + d 0) := by
      simp
      ring
    rw [h7]
    rcases h6.eq_or_lt with h | h
    · rw [h]
      simp
    · have := mul_pos (sub_pos.2 h) hd
      linarith
  let F : ℝ → EuclideanHalfSpace n ≃ₜ EuclideanHalfSpace n := fun t =>
    ((R (Real.smoothTransition (1 - t))).trans (R 0).symm).trans
      (shearHomeomorph ((1 - Real.smoothTransition t) • d) (hdt t))
  have hFapp : ∀ t x, F t x = shearHomeomorph ((1 - Real.smoothTransition t) • d) (hdt t)
      ((R 0).symm (R (Real.smoothTransition (1 - t)) x)) := fun t x => rfl
  have hFval : ∀ t (x : EuclideanHalfSpace n), (F t x).1 =
      (shearEquiv d hd).symm (Hadamard.radialWithin φ (range (𝓡∂ n))
        (Real.smoothTransition (1 - t)) x.1) +
      ((shearEquiv d hd).symm (Hadamard.radialWithin φ (range (𝓡∂ n))
        (Real.smoothTransition (1 - t)) x.1)) 0 • ((1 - Real.smoothTransition t) • d) := by
    intro t x
    rw [hFapp, shearHomeomorph_apply_val]
    have h7 : ((R 0).symm (R (Real.smoothTransition (1 - t)) x)).1 = (shearEquiv d hd).symm
        (Hadamard.radialWithin φ (range (𝓡∂ n)) (Real.smoothTransition (1 - t)) x.1) := by
      rw [← hRval _ (Real.smoothTransition.nonneg _) x, hR0]
      rfl
    rw [h7]
  refine ⟨F, fun t => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k1, k2, k3⟩ := contMDiff_preserves_trans
      (contMDiff_preserves_trans (hRop (Real.smoothTransition (1 - t)))
        (contMDiff_preserves_symm (hRop 0)))
      (contMDiff_preserves_shearHomeomorph w _ (hdt t))
    refine ⟨k1, k2, k3, fun x hx => ?_⟩
    rw [hFapp, hRbd _ x hx, (R 0).symm_apply_eq.2 (hRbd 0 x hx).symm,
      shearHomeomorph_apply_of_mem_boundary _ _ hx]
  · exact contMDiff_prod_of_contDiffOn
      (contDiffOn_radial_shear hφs ((shearEquiv d hd).symm : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) d) hFval
  · ext x : 1
    apply Subtype.ext
    rw [hFapp, shearHomeomorph_apply_val]
    have h5 : R (Real.smoothTransition (1 - 0)) x = f x := by
      rw [sub_zero, Real.smoothTransition.one, hRpos 1 one_pos]
      apply Subtype.ext
      change (1 : ℝ)⁻¹ • (f (dilation 1 one_pos x)).1 = (f x).1
      have h6 : dilation 1 one_pos x = x := Subtype.ext (one_smul ℝ x.1)
      rw [h6, inv_one, one_smul]
    rw [h5, Real.smoothTransition.zero, sub_zero, one_smul, ← shearHomeomorph_apply_val d hd,
      ← hR0, Homeomorph.apply_symm_apply]
  · ext x : 1
    apply Subtype.ext
    rw [hFapp, shearHomeomorph_apply_val, sub_self, Real.smoothTransition.zero,
      Homeomorph.symm_apply_apply, Real.smoothTransition.one, sub_self, zero_smul, smul_zero,
      add_zero]
    rfl

end Isotopy

end Surface.HalfSpace
