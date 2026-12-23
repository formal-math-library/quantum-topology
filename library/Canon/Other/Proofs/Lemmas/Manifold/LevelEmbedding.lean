import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.CurveWinding
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Circle
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Levels of parametrisations by products are smooth immersions

A map which near a point is the zero level of a local diffeomorphism from a product with the line
is an immersion there. So a simple closed curve of a surface is a smoothly embedded circle, and
the zero level of a collar is a smoothly embedded surface.

## Main results

* `isImmersionAt_of_eventually_eq_level`: the criterion;
* `SimpleClosedCurve.exists_isSmoothEmbedding_circle`: curves are embedded circles;
* `isSmoothEmbedding_zeroLevel`: the zero level of a collar.
-/

noncomputable section

open Set Function Filter Module Topology
open scoped Manifold ContDiff

namespace Canon

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N]

/-- A map which in a chart is the zero level of a local diffeomorphism from the product with the
line is an immersion. -/
theorem isImmersionAt_of_eventually_eq_level {f : M → N} {x : M} (hf : ContinuousAt f x)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M) (hx : x ∈ c.source)
    {P : EuclideanSpace ℝ (Fin m) × ℝ → N}
    (hP : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) (𝓡 (m + 1)) ∞ P (c x, 0))
    (heq : ∀ᶠ y in 𝓝 x, f y = P (c y, 0)) :
    Manifold.IsImmersionAtOfComplement ℝ (𝓡 m) (𝓡 (m + 1)) ∞ f x := by
  obtain ⟨Φ, hΦ, hPΦ⟩ := hP
  let L : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let Ψ := Φ.symm.trans L.toDiffeomorph.toPartialDiffeomorph
  let d : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin (m + 1))) := Ψ.toOpenPartialHomeomorph
  have hd : d ∈ IsManifold.maximalAtlas (𝓡 (m + 1)) ∞ N :=
    d.mem_maximalAtlas_of_contMDiffOn Ψ.contMDiffOn_toFun Ψ.contMDiffOn_invFun
  obtain ⟨W, hWsub, hW, hxW⟩ := eventually_nhds_iff.1
    (heq.and (((c.continuousAt hx).prodMk continuousAt_const).preimage_mem_nhds
      (Φ.open_source.mem_nhds hΦ)))
  let c' := c.restrOpen W hW
  have hc' : c' ∈ IsManifold.maximalAtlas (𝓡 m) ∞ M :=
    c'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left)
  have hfx : f x ∈ Φ.target := by
    rw [(hWsub x hxW).1, hPΦ hΦ]
    exact Φ.map_source hΦ
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hf L c' d ⟨hx, hxW⟩ ⟨hfx,
    mem_univ _⟩ hc' hd
    fun u hu => ?_
  have hu' : u ∈ c.target ∧ c.symm u ∈ W := by simpa [c', OpenPartialHomeomorph.extend] using hu
  obtain ⟨h1, h2⟩ := hWsub _ hu'.2
  have h2' : (u, (0 : ℝ)) ∈ Φ.source := by simpa [c.right_inv hu'.1] using h2
  show L (Φ.symm (f (c.symm u))) = L (u, 0)
  rw [h1, c.right_inv hu'.1, hPΦ h2']
  exact congrArg L (Φ.left_inv h2')

/-- The zero level of an injective local diffeomorphism from the product of a compact manifold
with the line is smoothly embedded. -/
theorem isSmoothEmbedding_zeroLevel [CompactSpace M] [T2Space N] {C : M × ℝ → N}
    (hC : IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) (𝓡 (m + 1)) ∞ C) (hinj : Injective C) :
    Manifold.IsSmoothEmbedding (𝓡 m) (𝓡 (m + 1)) ∞ fun p => C (p, 0) := by
  have hcont : Continuous fun p : M => C (p, 0) :=
    hC.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hemb : IsEmbedding fun p : M => C (p, 0) :=
    (hcont.isClosedEmbedding fun p q h => congrArg Prod.fst (hinj h)).isEmbedding
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_, hemb⟩
  obtain ⟨Φ, hΦ, hCΦ⟩ := hC (x, 0)
  let c := chartAt (EuclideanSpace ℝ (Fin m)) x
  let T : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × ℝ) ((𝓡 m).prod 𝓘(ℝ))
      (EuclideanSpace ℝ (Fin m) × ℝ) (M × ℝ) ∞ :=
    { toPartialEquiv := c.symm.toPartialEquiv.prod (PartialEquiv.refl ℝ)
      open_source := c.open_target.prod isOpen_univ
      open_target := c.open_source.prod isOpen_univ
      contMDiffOn_toFun := (contMDiffOn_chart_symm.comp contDiff_fst.contMDiff.contMDiffOn
        fun _ hq => hq.1).prodMk contDiff_snd.contMDiff.contMDiffOn
      contMDiffOn_invFun := (contMDiffOn_chart.comp contMDiffOn_fst fun _ hq => hq.1).prodMk_space
        contMDiffOn_snd }
  have hsrc : ((c x, (0 : ℝ)) : EuclideanSpace ℝ (Fin m) × ℝ) ∈ (T.trans Φ).source :=
    ⟨⟨c.map_source (mem_chart_source _ x), trivial⟩, by
      show ((c.symm (c x), (0 : ℝ)) : M × ℝ) ∈ Φ.source
      rwa [c.left_inv (mem_chart_source _ x)]⟩
  refine isImmersionAt_of_eventually_eq_level hcont.continuousAt
    (IsManifold.chart_mem_maximalAtlas x)
    (mem_chart_source _ x) (P := fun q => C (c.symm q.1, q.2))
    ⟨T.trans Φ, hsrc, fun q hq => hCΦ hq.2⟩ ?_
  filter_upwards [c.open_source.mem_nhds (mem_chart_source _ x)] with y hy
  rw [c.left_inv hy]

namespace SimpleClosedCurve

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A simple closed curve is the image of a smoothly embedded circle, parametrised as the
curve. -/
theorem exists_isSmoothEmbedding_circle (o : ManifoldOrientation (𝓡 2) F)
    (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ f : Circle → F, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧
      ∀ t, f (Circle.exp (2 * Real.pi * t)) = γ t := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand o γ
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hval : ∀ t, b (Circle.exp (2 * Real.pi * t), 0) = γ t := fun t => by rw [hbe, hcore]
  refine ⟨fun z => b (z, 0),
    ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun z => ?_,
      hb.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))⟩, hval⟩
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp (2 * Real.pi * t) = z := by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), congrArg Circle.exp (by field_simp)⟩
  have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  obtain ⟨Ψ, hΨ, hexpΨ⟩ := isLocalDiffeomorph_of_bijective_mfderiv hexp
    (fun s => (TQFT.isOrientationPreserving_circleExp s).bijective) (2 * Real.pi * t)
  let A : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))
  let B : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    A.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) (by positivity)))
  let E := B.toDiffeomorph.toPartialDiffeomorph.trans Ψ
  let c : OpenPartialHomeomorph Circle (EuclideanSpace ℝ (Fin 1)) := E.toOpenPartialHomeomorph.symm
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle :=
    c.mem_maximalAtlas_of_contMDiffOn E.contMDiffOn_invFun E.contMDiffOn_toFun
  have hB : ∀ u, B u = 2 * Real.pi * A u := fun u => rfl
  have hsrc : Circle.exp (2 * Real.pi * t) ∈ c.source :=
    ⟨hexpΨ hΨ ▸ Ψ.map_source hΨ, trivial⟩
  have hPloc : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ) (𝓡 2) ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => e (A q.1, q.2))
      (c (Circle.exp (2 * Real.pi * t)), 0) := by
    set L := A.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    obtain ⟨Φ, hΦ, heΦ⟩ := he.isLocalDiffeomorph (L (c (Circle.exp (2 * Real.pi * t)), 0))
    exact ⟨L.toDiffeomorph.toPartialDiffeomorph.trans Φ, ⟨trivial, hΦ⟩, fun q hq => heΦ hq.2⟩
  refine isImmersionAt_of_eventually_eq_level
    ((hb.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt) hc hsrc hPloc ?_
  filter_upwards [c.open_source.mem_nhds hsrc] with y hy
  have hy' : Circle.exp (2 * Real.pi * A (c y)) = y := by
    have h1 := c.left_inv hy
    have h2 : B (c y) ∈ Ψ.source := (c.map_source hy).2
    rw [← hB, hexpΨ h2]
    exact h1
  rw [← hbe, hy']

end SimpleClosedCurve

end Canon

end
