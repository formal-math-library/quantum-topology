/-
Parametrisations of a smooth surface of three-space and the height on it.
-/
import Canon.Lemmas.Manifold3.Sweep.CriticalPiece
import Canon.Lemmas.Jordan.PlaneCurve
import Canon.Lemmas.Knot.SpanningLevelCurve
import Canon.Manifold3.WeakReducibility
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Parametrisations of a smooth surface of three-space

A parametrisation of a subset of three-space is a smooth map of an open set of the plane onto an
open part of the subset, with a smooth left inverse on space.  A smooth surface has one at each of
its points, whose left inverse forgets a coordinate.  The height, the first coordinate, is regular
at a point of the surface when no smooth immersion into the surface through the point has a
critical height there, and this is read in any one parametrisation.  At a regular point there is
one piece above and one below and the level is a smooth curve of its plane; at a non-degenerate
critical point there are two pieces above and the other points nearby are regular.

## Main definitions and results

* `Manifold3.IsSurfaceParam`: parametrisations.
* `Manifold3.IsHeightRegular`: the height is regular at a point of the subset.
* `Manifold3.IsSmoothSurface.exists_graphParam`: parametrisations by two coordinates.
* `Manifold3.IsHeightRegular.isCurveAt`: regular levels are smooth curves.
* `Manifold3.IsSurfaceParam.hasTwoPieces`: non-degenerate critical points.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- `P` carries the open set `U` of the plane onto an open part of `S`, smoothly and with a smooth
left inverse on space. -/
structure IsSurfaceParam (S : Set (EuclideanSpace ℝ (Fin 3)))
    (P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ P U
  /-- The map has a smooth left inverse. -/
  exists_leftInverse : ∃ ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2),
    ContDiff ℝ ∞ ρ ∧ ∀ y ∈ U, ρ (P y) = y
  /-- The image is open in the subset. -/
  exists_image_eq : ∃ V, IsOpen V ∧ P '' U = V ∩ S

/-- The height, the first coordinate, is regular on `S` at `x`: every smooth immersion of the
plane into `S` near a parameter going to `x` has non-zero height differential there. -/
def IsHeightRegular (S : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ (α : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ), ContDiffAt ℝ ∞ α z →
    Injective (fderiv ℝ α z) → (∀ᶠ w in 𝓝 z, α w ∈ S) → α z = x →
    fderiv ℝ (fun w => α w 0) z ≠ 0

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
  {U : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)}

/-- Parametrised points belong to the subset. -/
theorem IsSurfaceParam.mem (h : IsSurfaceParam S P U) (hy : y ∈ U) : P y ∈ S := by
  obtain ⟨V, -, hV⟩ := h.exists_image_eq
  exact (hV.subset (mem_image_of_mem P hy)).2

/-- The image of a smaller open set is open in the subset. -/
theorem IsSurfaceParam.exists_image_eq_of_subset (h : IsSurfaceParam S P U)
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hWU : W ⊆ U) :
    ∃ V, IsOpen V ∧ P '' W = V ∩ S := by
  obtain ⟨V, hV, hVU⟩ := h.exists_image_eq
  obtain ⟨ρ, hρ, hρP⟩ := h.exists_leftInverse
  refine ⟨V ∩ ρ ⁻¹' W, hV.inter (hW.preimage hρ.continuous), ?_⟩
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have := hVU.subset (mem_image_of_mem P (hWU hw))
    exact ⟨⟨this.1, show ρ (P w) ∈ W from (hρP w (hWU hw)).symm ▸ hw⟩, this.2⟩
  · rintro ⟨⟨hxV, hxW⟩, hxS⟩
    obtain ⟨w, hw, rfl⟩ := hVU.superset ⟨hxV, hxS⟩
    exact ⟨w, show w ∈ W from hρP w hw ▸ hxW, rfl⟩

/-- A parametrisation has injective differential. -/
theorem IsSurfaceParam.injective_fderiv (h : IsSurfaceParam S P U) (hy : y ∈ U) :
    Injective (fderiv ℝ P y) := by
  obtain ⟨ρ, hρ, hρP⟩ := h.exists_leftInverse
  have hP := (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hd := fderiv_comp y (g := ρ) (hρ.differentiable (by simp) (P y)) hP
  have hid : fderiv ℝ (ρ ∘ P) y = ContinuousLinearMap.id ℝ _ := by
    rw [Filter.EventuallyEq.fderiv_eq
      (eventually_of_mem (h.isOpen.mem_nhds hy) fun w hw => show (ρ ∘ P) w = id w from hρP w hw)]
    exact fderiv_id
  intro u v huv
  have := congrArg (fderiv ℝ ρ (P y)) huv
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hd, hid] at this

/-- A parametrisation is carried by a diffeomorphism of space. -/
theorem IsSurfaceParam.image (h : IsSurfaceParam S P U)
    (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :
    IsSurfaceParam (Ψ '' S) (Ψ ∘ P) U := by
  obtain ⟨V, hV, hVU⟩ := h.exists_image_eq
  obtain ⟨ρ, hρ, hρP⟩ := h.exists_leftInverse
  refine ⟨h.isOpen, (contMDiff_iff_contDiff.1 Ψ.contMDiff).comp_contDiffOn h.contDiffOn,
    ⟨ρ ∘ Ψ.symm, hρ.comp (contMDiff_iff_contDiff.1 Ψ.symm.contMDiff), fun w hw => by
      simp [hρP w hw]⟩, Ψ '' V, Ψ.toHomeomorph.isOpenMap V hV, ?_⟩
  rw [image_comp, hVU]
  exact image_inter Ψ.injective

/-- Near a parameter going to a parametrised point, a map into the subset passes through the
parametrisation; so do the differentials. -/
theorem IsSurfaceParam.exists_factor (h : IsSurfaceParam S P U) (hy : y ∈ U)
    {α : ℂ → EuclideanSpace ℝ (Fin 3)} {z : ℂ} (hα : ContDiffAt ℝ ∞ α z)
    (hS : ∀ᶠ w in 𝓝 z, α w ∈ S) (hz : α z = P y) :
    ∃ β : ℂ → EuclideanSpace ℝ (Fin 2), HasFDerivAt β (fderiv ℝ β z) z ∧ β z = y ∧
      α =ᶠ[𝓝 z] P ∘ β ∧ fderiv ℝ α z = (fderiv ℝ P y).comp (fderiv ℝ β z) := by
  obtain ⟨V, hV, hVU⟩ := h.exists_image_eq
  obtain ⟨ρ, hρ, hρP⟩ := h.exists_leftInverse
  have hev : α =ᶠ[𝓝 z] P ∘ (ρ ∘ α) := by
    filter_upwards [hS, hα.continuousAt.preimage_mem_nhds
      (hV.mem_nhds (hz ▸ (hVU.subset (mem_image_of_mem P hy)).1))] with w hw hwV
    obtain ⟨u, hu, he⟩ := hVU.superset ⟨hwV, hw⟩
    show α w = P (ρ (α w))
    rw [← he, hρP u hu]
  have hβ := ((hρ.contDiffAt.comp z hα).differentiableAt (by simp)).hasFDerivAt
  have hβz : (ρ ∘ α) z = y := by rw [comp_apply, hz, hρP y hy]
  refine ⟨ρ ∘ α, hβ, hβz, hev, ?_⟩
  have hP : HasFDerivAt P (fderiv ℝ P y) ((ρ ∘ α) z) := by
    rw [hβz]
    exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  rw [hev.fderiv_eq, (hP.comp z hβ).fderiv]

/-- The differential of the height along a map. -/
theorem fderiv_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin 3)} {z : E} (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w => f w 0) z = (EuclideanSpace.proj (0 : Fin 3)).comp (fderiv ℝ f z) :=
  ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp z
    hf.hasFDerivAt).fderiv

/-- Regularity of the height is read in one parametrisation. -/
theorem IsSurfaceParam.isHeightRegular (h : IsSurfaceParam S P U) (hy : y ∈ U)
    (hne : fderiv ℝ (fun w => P w 0) y ≠ 0) : IsHeightRegular S (P y) := by
  intro α z hα hinj hS hz
  obtain ⟨β, -, -, -, hd⟩ := h.exists_factor hy hα hS hz
  rw [fderiv_apply_zero (hα.differentiableAt (by simp)), hd, ← ContinuousLinearMap.comp_assoc,
    ← fderiv_apply_zero ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt
      (by simp))]
  have hinj' : Injective (fderiv ℝ β z) := fun u v huv => hinj (by simp [hd, huv])
  have hsurj : Surjective (fderiv ℝ β z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ β z).toLinearMap)
      (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).1 hinj'
  intro h0
  refine hne (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := hsurj v
  exact DFunLike.congr_fun h0 u

/-- At a regular point every parametrisation has non-zero height differential. -/
theorem IsHeightRegular.fderiv_ne_zero (hx : IsHeightRegular S (P y)) (h : IsSurfaceParam S P U)
    (hy : y ∈ U) : fderiv ℝ (fun w => P w 0) y ≠ 0 := by
  set L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hP := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)
  have hLz : L (L.symm y) = y := L.apply_symm_apply y
  have hα : HasFDerivAt (P ∘ L) ((fderiv ℝ P y).comp (L : ℂ →L[ℝ] _)) (L.symm y) :=
    HasFDerivAt.comp (L.symm y) (by rw [hLz]; exact (hP.differentiableAt (by simp)).hasFDerivAt)
      L.hasFDerivAt
  intro h0
  refine hx (P ∘ L) (L.symm y) ((hLz.symm ▸ hP).comp _ L.contDiff.contDiffAt)
    (hα.fderiv ▸ (h.injective_fderiv hy).comp L.injective) ?_ (congrArg P hLz) ?_
  · filter_upwards [(L.continuous.tendsto' _ y hLz).eventually (h.isOpen.mem_nhds hy)] with w hw
    exact h.mem hw
  · rw [fderiv_apply_zero hα.differentiableAt, hα.fderiv, ← ContinuousLinearMap.comp_assoc,
      ← fderiv_apply_zero (hP.differentiableAt (by simp)), h0, ContinuousLinearMap.zero_comp]

/-- The chart of the subset inverse to a parametrisation, read in pairs of numbers. -/
theorem IsSurfaceParam.exists_chart (h : IsSurfaceParam S P U) (hy : y ∈ U) :
    ∃ (M : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (φ : OpenPartialHomeomorph S (ℝ × ℝ)),
      (⟨P y, h.mem hy⟩ : S) ∈ φ.source ∧ φ ⟨P y, h.mem hy⟩ = M.symm y ∧ φ.target = M ⁻¹' U ∧
      ∀ q ∈ φ.target, (φ.symm q : EuclideanSpace ℝ (Fin 3)) = P (M q) := by
  classical
  obtain ⟨V, hV, hVU⟩ := h.exists_image_eq
  obtain ⟨ρ, hρ, hρP⟩ := h.exists_leftInverse
  set M : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.equivRealProdCLM.symm.trans
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hsrc : ∀ x : S, (x : EuclideanSpace ℝ (Fin 3)) ∈ V →
      ρ x ∈ U ∧ P (ρ x) = x := fun x hx => by
    obtain ⟨w, hw, he⟩ := hVU.superset ⟨hx, x.2⟩
    rw [← he, hρP w hw]
    exact ⟨hw, rfl⟩
  have hmem : ∀ {q}, M q ∈ U → P (M q) ∈ S := fun hq => h.mem hq
  refine ⟨M, {
    toFun := fun x => M.symm (ρ x)
    invFun := fun q => if hq : M q ∈ U then ⟨P (M q), hmem hq⟩ else ⟨P y, h.mem hy⟩
    source := Subtype.val ⁻¹' V
    target := M ⁻¹' U
    map_source' := fun x hx => by simpa using (hsrc x hx).1
    map_target' := fun q hq => by
      simp only [mem_preimage] at hq ⊢
      rw [dif_pos hq]
      exact (hVU.subset (mem_image_of_mem P hq)).1
    left_inv' := fun x hx => by
      simp [(hsrc x hx).1, (hsrc x hx).2]
    right_inv' := fun q hq => by
      simp only [mem_preimage] at hq
      simp [hq, hρP _ hq]
    open_source := hV.preimage continuous_subtype_val
    open_target := h.isOpen.preimage M.continuous
    continuousOn_toFun :=
      (M.symm.continuous.comp (hρ.continuous.comp continuous_subtype_val)).continuousOn
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ?_ fun q => (dif_pos q.2).symm
      exact (h.contDiffOn.continuousOn.comp_continuous (M.continuous.comp continuous_subtype_val)
        fun q => q.2).subtype_mk _ },
    (hVU.subset (mem_image_of_mem P hy)).1, congrArg M.symm (hρP y hy), rfl, fun q hq => ?_⟩
  show (dite _ _ _ : S).1 = P (M q)
  rw [dif_pos (show M q ∈ U from hq)]

/-- At a regular point there is one piece above and one below, and points above are near. -/
theorem IsHeightRegular.hasOnePiece {x : S} (hx : IsHeightRegular S x) (h : IsSurfaceParam S P U)
    (hy : y ∈ U) (hxy : P y = x) :
    Sweep.HasOnePiece (fun w : S => (w : EuclideanSpace ℝ (Fin 3)) 0) x ∧
      Sweep.HasOnePiece (fun w : S => -(w : EuclideanSpace ℝ (Fin 3)) 0) x ∧
      x ∈ closure {w : S | (x : EuclideanSpace ℝ (Fin 3)) 0 < (w : EuclideanSpace ℝ (Fin 3)) 0} := by
  obtain ⟨M, φ, hxs, hφx, htgt, hφ⟩ := h.exists_chart hy
  obtain rfl : x = ⟨P y, h.mem hy⟩ := Subtype.ext hxy.symm
  set F : ℝ × ℝ → ℝ := fun q => P (M q) 0
  have hq : M.symm y ∈ φ.target := hφx ▸ φ.map_source hxs
  have hF : ContDiffAt ℝ 2 F (M.symm y) :=
    (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      h.contDiffOn).contDiffAt (h.isOpen.mem_nhds (by simpa using hy))).comp _
        M.contDiff.contDiffAt |>.of_le (WithTop.coe_le_coe.2 le_top)
  have hdF : fderiv ℝ F (M.symm y) ≠ 0 := by
    rw [show F = (fun w => P w 0) ∘ M from rfl, M.comp_right_fderiv, M.apply_symm_apply]
    intro h0
    refine hx.fderiv_ne_zero h hy (ContinuousLinearMap.ext fun v => ?_)
    simpa using DFunLike.congr_fun h0 (M.symm v)
  have hev : (fun w : S => (w : EuclideanSpace ℝ (Fin 3)) 0) ∘ φ.symm =ᶠ[𝓝 (M.symm y)] F :=
    eventually_of_mem (φ.open_target.mem_nhds hq) fun q hq => congrArg (· 0) (hφ q hq)
  refine ⟨?_, ?_, ?_⟩
  · refine Sweep.HasOnePiece.of_chart φ hxs ?_
    rw [hφx]
    exact Sweep.hasOnePiece_of_fderiv_ne_zero (hF.congr_of_eventuallyEq hev)
      (by rwa [hev.fderiv_eq])
  · refine Sweep.HasOnePiece.of_chart φ hxs ?_
    rw [hφx]
    exact Sweep.hasOnePiece_of_fderiv_ne_zero (hF.congr_of_eventuallyEq hev).neg
      (by
        show fderiv ℝ (-((fun w : S => (w : EuclideanSpace ℝ (Fin 3)) 0) ∘ φ.symm)) _ ≠ 0
        rw [fderiv_neg, hev.fderiv_eq]
        exact neg_ne_zero.2 hdF)
  · rw [mem_closure_iff_nhds]
    intro N hN
    by_contra hemp
    refine hdF (IsLocalMax.fderiv_eq_zero ?_)
    have hN' : φ.symm ⁻¹' N ∈ 𝓝 (M.symm y) := by
      refine (φ.continuousAt_symm hq).preimage_mem_nhds ?_
      rwa [← hφx, φ.left_inv hxs]
    filter_upwards [hN', φ.open_target.mem_nhds hq] with q hqN hqt
    refine not_lt.1 fun hlt => hemp ⟨φ.symm q, hqN, ?_⟩
    show P y 0 < (φ.symm q : EuclideanSpace ℝ (Fin 3)) 0
    rw [hφ q hqt]
    simpa [F] using hlt

/-- At a non-degenerate critical point there are two pieces above. -/
theorem IsSurfaceParam.hasTwoPieces (h : IsSurfaceParam S P U) (hy : y ∈ U)
    (h0 : fderiv ℝ (fun w => P w 0) y = 0)
    (h2 : ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ fun w => P w 0) y u v ≠ 0) :
    Sweep.HasTwoPieces (fun w : S => (w : EuclideanSpace ℝ (Fin 3)) 0) ⟨P y, h.mem hy⟩ ∧
      ∀ᶠ w in 𝓝 y, w ≠ y → IsHeightRegular S (P w) := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => P w 0
  have hg : ContDiffOn ℝ ∞ g U :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      h.contDiffOn
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    (((hg.fderiv_of_isOpen h.isOpen (m := ∞) le_rfl).contDiffAt (h.isOpen.mem_nhds hy)
      ).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ (fderiv ℝ g) y) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    obtain ⟨v, hv⟩ := h2 u hu0
    exact hv (by simp [hu])
  have hiso : ∀ᶠ w in 𝓝 y, w ≠ y → fderiv ℝ g w ≠ 0 := by
    obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
      (fderiv ℝ (fderiv ℝ g) y).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    have := hd.eventually_ne (c := 0) ⟨K, hK⟩
    rw [eventually_nhdsWithin_iff] at this
    exact this.mono fun w hw hne => hw hne
  refine ⟨?_, (hiso.and (h.isOpen.mem_nhds hy)).mono fun w hw hne =>
    h.isHeightRegular hw.2 (hw.1 hne)⟩
  obtain ⟨M, φ, hxs, hφx, htgt, hφ⟩ := h.exists_chart hy
  set F : ℝ × ℝ → ℝ := g ∘ M
  have hq : M.symm y ∈ φ.target := hφx ▸ φ.map_source hxs
  have hev : (fun w : S => (w : EuclideanSpace ℝ (Fin 3)) 0) ∘ φ.symm =ᶠ[𝓝 (M.symm y)] F :=
    eventually_of_mem (φ.open_target.mem_nhds hq) fun q hq => congrArg (· 0) (hφ q hq)
  have hF : ContDiffAt ℝ 2 F (M.symm y) :=
    ((hg.contDiffAt (h.isOpen.mem_nhds (by simpa using hy))).comp _
      M.contDiff.contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)
  have hFd : ∀ q, fderiv ℝ F q = (fderiv ℝ g (M q)).comp (M : (ℝ × ℝ) →L[ℝ] _) := fun q =>
    M.comp_right_fderiv
  refine Sweep.HasTwoPieces.of_chart φ hxs ?_
  rw [hφx]
  refine Sweep.hasTwoPieces_of_isolated_critical (hF.congr_of_eventuallyEq hev) ?_ ?_ ?_
  · rw [hev.fderiv_eq, hFd, M.apply_symm_apply, h0, ContinuousLinearMap.zero_comp]
  · rw [hev.fderiv.fderiv_eq]
    have hcomp : HasFDerivAt (fderiv ℝ F)
        ((((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) ℝ).flip
          (M : (ℝ × ℝ) →L[ℝ] _)).comp (fderiv ℝ (fderiv ℝ g) y)).comp (M : (ℝ × ℝ) →L[ℝ] _))
        (M.symm y) := by
      have hd' : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) (M (M.symm y)) := by
        rw [M.apply_symm_apply]
        exact hd
      have h1 := ((((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)) ℝ).flip
          (M : (ℝ × ℝ) →L[ℝ] _)).hasFDerivAt (x := fderiv ℝ g (M (M.symm y)))).comp _ hd').comp
        (M.symm y) M.hasFDerivAt
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun q => hFd q)
    rw [hcomp.fderiv]
    intro hz
    obtain ⟨v, hv⟩ := h2 (EuclideanSpace.single 0 1) (by simp)
    refine hv ?_
    have := DFunLike.congr_fun (DFunLike.congr_fun hz (M.symm (EuclideanSpace.single 0 1)))
      (M.symm v)
    simpa using this
  · filter_upwards [(M.continuous.tendsto' (M.symm y) y (M.apply_symm_apply y)).eventually hiso,
      hev.eventuallyEq_nhds] with q hq' hev' hne h0'
    rw [hev'.fderiv_eq, hFd] at h0'
    refine hq' (fun h => hne (by rw [← h, M.symm_apply_apply]))
      (ContinuousLinearMap.ext fun v => ?_)
    simpa using DFunLike.congr_fun h0' (M.symm v)

/-- A smooth surface of three-space has at each point a parametrisation whose left inverse
forgets one coordinate. -/
theorem IsSmoothSurface.exists_graphParam (hS : IsSmoothSurface S) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ S) :
    ∃ (k : Fin 3) (P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (U : Set (EuclideanSpace ℝ (Fin 2))), IsSurfaceParam S P U ∧ x ∈ P '' U ∧
        ∀ y ∈ U, ∀ i, P y (k.succAbove i) = y i := by
  obtain ⟨e, hxe, himg, he, hei⟩ : ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), x ∈ e.source ∧
      e '' (e.source ∩ S) = e.target ∩ TopManifold.coordPlane 3 2 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
    obtain ⟨Φ, hxΦ, himg⟩ := hS x hx
    exact ⟨Φ.toOpenPartialHomeomorph, hxΦ, himg, Φ.contMDiffOn_toFun.contDiffOn,
      Φ.contMDiffOn_invFun.contDiffOn⟩
  obtain ⟨π, hπ⟩ : ∃ π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ v i, π v i = v (Fin.castSucc i) :=
    ⟨((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Fin.castSucc i)), fun v i => rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ u, ι u = !₂[u 0, u 1, 0] :=
    ⟨((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, 0]),
      fun u => by ext i; fin_cases i <;> simp⟩
  have hπι : ∀ u, π (ι u) = u := fun u => by
    ext i; fin_cases i <;> simp [hπ, hι]
  have hιπ : ∀ v ∈ TopManifold.coordPlane 3 2, ι (π v) = v := fun v hv => by
    ext i
    fin_cases i <;> simp [hι, hπ]
    exact (hv 2 (by norm_num)).symm
  have hιp : ∀ u, ι u ∈ TopManifold.coordPlane 3 2 := fun u i hi => by
    fin_cases i <;> simp [hι] at hi ⊢
  have hex : e x ∈ e.target ∩ TopManifold.coordPlane 3 2 := himg.subset ⟨x, ⟨hxe, hx⟩, rfl⟩
  set u₀ := π (e x)
  have hu₀ : ι u₀ = e x := hιπ _ hex.2
  set U₀ := ι ⁻¹' e.target
  have hU₀ : IsOpen U₀ := e.open_target.preimage ι.continuous
  set Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u => e.symm (ι u)
  have hQ : ContDiffOn ℝ ∞ Q U₀ := hei.comp ι.contDiff.contDiffOn fun u hu => hu
  have hu₀U : u₀ ∈ U₀ := by
    show ι u₀ ∈ e.target
    rw [hu₀]
    exact hex.1
  have hQx : Q u₀ = x := by simp only [Q, hu₀]; exact e.left_inv hxe
  -- the differential at the point is injective
  have hdQ : Injective (fderiv ℝ Q u₀) := by
    have h1 : HasFDerivAt e (fderiv ℝ e x) (Q u₀) := by
      rw [hQx]
      exact ((he.contDiffAt (e.open_source.mem_nhds hxe)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (e ∘ Q) (ι : _ →L[ℝ] _) u₀ :=
      ι.hasFDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (hU₀.mem_nhds hu₀U) fun u hu => e.right_inv hu)
    have h4 := (h1.comp u₀
      ((hQ.contDiffAt (hU₀.mem_nhds hu₀U)).differentiableAt (by simp)).hasFDerivAt).unique h3
    intro a b hab
    have h5 : ι a = ι b := by rw [← h4]; simp [hab]
    rw [← hπι a, h5, hπι]
  -- a coordinate plane onto which the tangent plane projects isomorphically
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, EuclideanSpace.single k (1 : ℝ) ∉
      LinearMap.range (fderiv ℝ Q u₀).toLinearMap := by
    by_contra! hall
    have htop : LinearMap.range (fderiv ℝ Q u₀).toLinearMap = ⊤ := eq_top_iff.2 fun v _ => by
      have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; fin_cases j <;> simp [Fin.sum_univ_three]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hall i)
    have := LinearMap.finrank_range_le (fderiv ℝ Q u₀).toLinearMap
    rw [htop, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ v i, ρ v i = v (k.succAbove i) :=
    ⟨((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (k.succAbove i)), fun v i => rfl⟩
  have hinjA : Injective (ρ.comp (fderiv ℝ Q u₀)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hv : fderiv ℝ Q u₀ a = (fderiv ℝ Q u₀ a k) • EuclideanSpace.single k (1 : ℝ) := by
      ext j
      rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
      · simp
      · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) ha
        simp [hρ] at this
        simp [this, Fin.succAbove_ne]
    by_contra ha0
    have hc : fderiv ℝ Q u₀ a k ≠ 0 := fun h0 => ha0 (hdQ (by rw [hv, h0, zero_smul, map_zero]))
    exact hk ⟨(fderiv ℝ Q u₀ a k)⁻¹ • a, by
      rw [ContinuousLinearMap.coe_coe, map_smul, hv, smul_smul]; simp [hc]⟩
  set A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.ofInjectiveEndo (ρ.comp (fderiv ℝ Q u₀)).toLinearMap
      hinjA).toContinuousLinearEquiv
  have hψ : ∀ u ∈ U₀, ContDiffAt ℝ ∞ (ρ ∘ Q) u := fun u hu =>
    ρ.contDiff.contDiffAt.comp u (hQ.contDiffAt (hU₀.mem_nhds hu))
  have hψd : HasFDerivAt (ρ ∘ Q) (A : _ →L[ℝ] _) u₀ := by
    rw [show (A : _ →L[ℝ] _) = ρ.comp (fderiv ℝ Q u₀) from ContinuousLinearMap.ext fun v => rfl]
    exact ρ.hasFDerivAt.comp u₀
      ((hQ.contDiffAt (hU₀.mem_nhds hu₀U)).differentiableAt (by simp)).hasFDerivAt
  have hopen : IsOpen (U₀ ∩ fderiv ℝ (ρ ∘ Q) ⁻¹' range ((↑) :
      (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) → _)) :=
    (ContDiffOn.continuousOn_fderiv_of_isOpen (fun u hu => (hψ u hu).contDiffWithinAt) hU₀
      (by simp)).isOpen_inter_preimage hU₀ ContinuousLinearEquiv.isOpen
  set d := ((hψ u₀ hu₀U).toOpenPartialHomeomorph _ hψd (by simp)).restrOpen _ hopen with hd
  have hdsub : d.source ⊆ U₀ := fun u hu => hu.2.1
  have hdc : ∀ u, d u = ρ (Q u) := fun u => rfl
  have hdsymm : ContDiffOn ℝ ∞ d.symm d.target := fun w hw => by
    obtain ⟨hwU, A', hA'⟩ := (d.map_target hw).2
    refine (d.contDiffAt_symm (f₀' := A') hw ?_ (hψ _ hwU)).contDiffWithinAt
    rw [hA']
    exact ((hψ _ hwU).differentiableAt (by simp)).hasFDerivAt
  refine ⟨k, Q ∘ d.symm, d.target, ⟨d.open_target,
    hQ.comp hdsymm fun w hw => hdsub (d.map_target hw), ⟨ρ, ρ.contDiff, fun w hw => ?_⟩, ?_⟩,
    ⟨d u₀, d.map_source ⟨(hψ u₀ hu₀U).mem_toOpenPartialHomeomorph_source hψd (by simp), hu₀U, A,
      hψd.fderiv.symm⟩, ?_⟩, fun w hw i => ?_⟩
  · show ρ (Q (d.symm w)) = w
    rw [← hdc, d.right_inv hw]
  · refine ⟨e.source ∩ (π ∘ e) ⁻¹' d.source,
      ((π.continuous.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source
        d.open_source), ?_⟩
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := d.map_target hw
      have hs : e.symm (ι (d.symm w)) ∈ e.source := e.map_target (hdsub hu)
      refine ⟨⟨hs, ?_⟩, ?_⟩
      · show π (e (e.symm (ι (d.symm w)))) ∈ d.source
        rw [e.right_inv (hdsub hu), hπι]
        exact hu
      · obtain ⟨z, ⟨hz, hzS⟩, hze⟩ := himg.superset ⟨hdsub hu, hιp (d.symm w)⟩
        show e.symm (ι (d.symm w)) ∈ S
        rw [← hze, e.left_inv hz]
        exact hzS
    · rintro ⟨⟨hp, hpd⟩, hpS⟩
      refine ⟨d (π (e p)), d.map_source hpd, ?_⟩
      show e.symm (ι (d.symm (d (π (e p))))) = p
      rw [d.left_inv (show π (e p) ∈ d.source from hpd), hιπ _ (himg.subset ⟨p, ⟨hp, hpS⟩, rfl⟩).2, e.left_inv hp]
  · rw [comp_apply, d.left_inv ⟨(hψ u₀ hu₀U).mem_toOpenPartialHomeomorph_source hψd (by simp),
      hu₀U, A, hψd.fderiv.symm⟩, hQx]
  · have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) (show ρ (Q (d.symm w)) = w by
      rw [← hdc, d.right_inv hw])
    simpa [hρ] using this

/-- The trace of a surface on a plane of constant height is a smooth curve at a regular point. -/
theorem IsHeightRegular.isCurveAt {c : ℝ} {z : ℂ} (hx : IsHeightRegular S (Knot.levelPoint c z))
    (hS : IsSmoothSurface S) (hz : Knot.levelPoint c z ∈ S) :
    PlaneCurve.IsCurveAt (Knot.levelPoint c ⁻¹' S) z := by
  obtain ⟨e, hze, himg, he, hei⟩ : ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), Knot.levelPoint c z ∈ e.source ∧
      e '' (e.source ∩ S) = e.target ∩ TopManifold.coordPlane 3 2 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
    obtain ⟨Φ, hxΦ, himg⟩ := hS _ hz
    exact ⟨Φ.toOpenPartialHomeomorph, hxΦ, himg, Φ.contMDiffOn_toFun.contDiffOn,
      Φ.contMDiffOn_invFun.contDiffOn⟩
  have hlp := Knot.contDiff_levelPoint c
  set N := Knot.levelPoint c ⁻¹' e.source
  set h : ℂ → ℝ := fun w => e (Knot.levelPoint c w) 2
  have hN : IsOpen N := e.open_source.preimage hlp.continuous
  have hh : ContDiffOn ℝ ∞ h N :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (he.comp hlp.contDiffOn fun w hw => hw)
  have hXN : Knot.levelPoint c ⁻¹' S ∩ N = {w | h w = 0} ∩ N := by
    ext w
    refine ⟨fun hw => ⟨(himg.subset ⟨_, ⟨hw.2, hw.1⟩, rfl⟩).2 2 (by norm_num), hw.2⟩,
      fun hw => ⟨?_, hw.2⟩⟩
    have h0 : h w = 0 := hw.1
    obtain ⟨p, ⟨hp, hpS⟩, hpe⟩ := himg.superset
      ⟨e.map_source hw.2, show e (Knot.levelPoint c w) ∈ TopManifold.coordPlane 3 2 from
        fun i hi => by
          fin_cases i <;> simp at hi ⊢
          exact h0⟩
    have := e.injOn hp hw.2 hpe
    show Knot.levelPoint c w ∈ S
    exact this ▸ hpS
  refine ⟨N, h, hN, hze, hh, fun hd => ?_, hXN⟩
  -- a parametrisation through the point and the third coordinate of the chart
  obtain ⟨k, P, U, hP, ⟨y, hy, hPy⟩, -⟩ := hS.exists_graphParam hz
  have hne := hx
  rw [← hPy] at hne
  replace hne := hne.fderiv_ne_zero hP hy
  set q : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => e p 2
  have heq : HasFDerivAt e (fderiv ℝ e (P y)) (P y) :=
    ((he.contDiffAt (e.open_source.mem_nhds (hPy ▸ hze))).differentiableAt (by simp)).hasFDerivAt
  have hq : HasFDerivAt q ((EuclideanSpace.proj (2 : Fin 3)).comp (fderiv ℝ e (P y))) (P y) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp _ heq
  set D := (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
    (fderiv ℝ e (P y))
  have hPd := ((hP.contDiffOn.contDiffAt (hP.isOpen.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  have hPS : D.comp (fderiv ℝ P y) = 0 := by
    refine (hq.comp y hPd).unique ?_
    refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [hP.isOpen.mem_nhds hy, ((hP.contDiffOn.contDiffAt
      (hP.isOpen.mem_nhds hy)).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (hPy ▸ hze)))] with w hw hwe
    exact (himg.subset ⟨_, ⟨hwe, hP.mem hw⟩, rfl⟩).2 2 (by norm_num)
  have hplane : ∀ w, D (Knot.complexPlaneInclL w) = 0 := fun w => by
    have hq' : HasFDerivAt q D (Knot.levelPoint c z) := hPy ▸ hq
    have h1 := (hq'.comp z (Knot.hasFDerivAt_levelPoint c z)).fderiv
    rw [show q ∘ Knot.levelPoint c = h from rfl, hd] at h1
    exact (DFunLike.congr_fun h1.symm w)
  have hD : D ≠ 0 := by
    obtain ⟨p, hp⟩ : ∃ p, fderiv ℝ e (P y) p = EuclideanSpace.single 2 (1 : ℝ) := by
      have hPe : P y ∈ e.source := hPy ▸ hze
      have h1 : HasFDerivAt e.symm (fderiv ℝ e.symm (e (P y))) (e (P y)) :=
        ((hei.contDiffAt (e.open_target.mem_nhds (e.map_source hPe))).differentiableAt
          (by simp)).hasFDerivAt
      have heq' : HasFDerivAt e (fderiv ℝ e (P y)) (e.symm (e (P y))) := by
        rw [e.left_inv hPe]
        exact heq
      have h2 := heq'.comp (e (P y)) h1
      have h3 := h2.unique ((hasFDerivAt_id (e (P y))).congr_of_eventuallyEq
        (eventually_of_mem (e.open_target.mem_nhds (e.map_source hPe)) fun w hw => e.right_inv hw))
      exact ⟨fderiv ℝ e.symm (e (P y)) _, DFunLike.congr_fun h3 _⟩
    intro h0
    have := DFunLike.congr_fun h0 p
    simp [D, hp] at this
  -- so the tangent plane is horizontal
  refine hne (ContinuousLinearMap.ext fun v => ?_)
  rw [fderiv_apply_zero hPd.differentiableAt]
  have h1 : D (fderiv ℝ P y v) = 0 := DFunLike.congr_fun hPS v
  rw [Knot.eq_smul_single_add_complexPlaneInclL (fderiv ℝ P y v), map_add, map_smul, hplane,
    add_zero, smul_eq_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_right fun h2 => hD (ContinuousLinearMap.ext fun p => ?_)
  rw [Knot.eq_smul_single_add_complexPlaneInclL p, map_add, map_smul, hplane, h2]
  simp

end Manifold3
