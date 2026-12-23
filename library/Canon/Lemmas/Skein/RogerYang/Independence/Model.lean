/-
The punctured surface over the half-plane: crossingless loop systems and smooth multicurves.
-/
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.RogerYang.Independence.CoreLoop
import Canon.Lemmas.Skein.RogerYang.Span.IdealArc
import Canon.Lemmas.Surface.IdealRealization.SmoothExists
import Canon.Lemmas.Surface.PeripheralAroundLoop
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.SmoothMulticurveEssential
import Canon.Lemmas.SurfaceDiagram.SmoothDisc

/-!
# Loop systems on a half-plane model of the punctured surface

The algebra of arcs and links lives on the closed surface over the plane, and the quantum trace on
a surface without boundary over the half-plane with a smooth ideal triangulation.  The punctured
surface is diffeomorphic to such a surface `S₀`, which is then presented in the closed surface by
`Skein.RogerYang.modelMap`.  This file translates between crossingless systems of loops and the
smooth multicurves of `S₀`.

## Main definitions

* `Skein.RogerYang.modelMap Φ`: the model read in the closed surface.

## Main results

* `Skein.RogerYang.exists_model`: the model, with a smooth ideal triangulation.
* `Skein.RogerYang.Link.IsCrossingless.exists_modelCurve`: the curves of the loops in the model.
* `Skein.RogerYang.Link.IsCrossingless.isEssentialParam_iff_model`: essential systems of loops.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace Surface

noncomputable section

universe u v

namespace Skein.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {U : Opens Sbar}
  {S₀ : Type v} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]

/-- The model of the punctured surface, read in the closed surface. -/
def modelMap (Φ : U ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ S₀) (y : S₀) : Sbar :=
  (Φ.symm y).1

variable (Φ : U ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ S₀)

/-- The model is openly embedded in the closed surface. -/
theorem isOpenEmbedding_modelMap : IsOpenEmbedding (modelMap Φ) :=
  U.2.isOpenEmbedding_subtypeVal.comp Φ.symm.toHomeomorph.isOpenEmbedding

/-- The model misses exactly the punctures. -/
theorem range_modelMap : range (modelMap Φ) = range (Subtype.val : U → Sbar) :=
  Φ.symm.surjective.range_comp Subtype.val

/-- The inclusion of the model is smooth. -/
theorem contMDiff_modelMap : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (modelMap Φ) :=
  contMDiff_subtype_val.comp Φ.symm.contMDiff

/-- The inclusion of the model is an immersion. -/
theorem injective_mfderiv_modelMap (y : S₀) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 2) (modelMap Φ) y) := by
  have e : mfderiv (𝓡∂ 2) (𝓡 2) (modelMap Φ) y =
      (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → Sbar) (Φ.symm y)).comp
        (mfderiv (𝓡∂ 2) (𝓡 2) Φ.symm y) :=
    mfderiv_comp y ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiable (by simp) y)
  rw [e, Manifold.mfderiv_opens_subtype_val]
  exact Function.injective_id.comp
    (Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).injective

/-- A curve of the model is immersed exactly when its image in the closed surface is. -/
theorem mfderiv_modelMap_comp_ne_zero_iff {δ : ℝ → S₀} {t : ℝ}
    (hδ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) δ t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (modelMap Φ ∘ δ) t ≠ 0 ↔ mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) δ t ≠ 0 := by
  rw [mfderiv_comp t ((contMDiff_modelMap Φ).mdifferentiableAt (by simp)) hδ]
  refine not_congr ⟨fun h => ContinuousLinearMap.ext fun x =>
    injective_mfderiv_modelMap Φ _ ((DFunLike.congr_fun h x).trans (map_zero _).symm), fun h => ?_⟩
  rw [h]
  exact ContinuousLinearMap.comp_zero _

variable [IsManifold (𝓡 2) ∞ Sbar] {g n : ℕ}

/-- **The model.**  The punctured surface is diffeomorphic, preserving orientations, to a surface
over the half-plane without boundary which has a smooth ideal triangulation and is presented in
the closed surface by `modelMap`. -/
theorem exists_model (o : Manifold.Orientation (𝓡 2) Sbar) (U : Opens Sbar)
    (hU : IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n) (hgn : 2 < 2 * g + n) :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : T2Space S₀) (_ : SecondCountableTopology S₀)
      (_ : ChartedSpace (EuclideanHalfSpace 2) S₀) (_ : IsManifold (𝓡∂ 2) ∞ S₀)
      (_ : BoundarylessManifold (𝓡∂ 2) S₀) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (Φ : U ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ S₀) (F E : Type) (_ : Fintype F) (_ : Fintype E)
      (lam : IdealTriangulation S₀ F E),
      (o.restrictOpens U).Preserves o₀ Φ ∧ lam.IsSmooth (𝓡∂ 2) o₀ ∧
        IsPuncturedSurface (modelMap Φ) g n := by
  obtain ⟨S₀, _, _, _, o₀, Φ, hS₀, hΦ⟩ := exists_halfSpace_model (o.restrictOpens U) hU.isOfType
  obtain ⟨F, E, _, _, lam, hlam⟩ := hS₀.exists_idealTriangulation_isSmooth o₀ hn hgn
  exact ⟨S₀, inferInstance, hS₀.t2Space, hS₀.secondCountableTopology, inferInstance,
    inferInstance, hS₀.boundarylessManifold (𝓡∂ 2), o₀, Φ, F, E, inferInstance, inferInstance,
    lam, hΦ, hlam, hU.comp_homeomorph Φ.symm.toHomeomorph⟩

variable [T2Space Sbar] [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀]
  {L : Link (range (Subtype.val : U → Sbar))ᶜ} {p q : ℕ}
  {k : Fin p → ℝ × ℝ → Sbar × ℝ} {w : Fin q → ℝ × ℝ → Sbar × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] in
/-- **The curve of a loop in the model.**  The core of a loop of a crossingless link is the image
of an immersed simple closed curve of the model. -/
theorem Link.IsCrossingless.exists_modelCurve (hL : L.IsCrossingless k w) (i : Fin p) :
    ∃ γ : ℝ → S₀, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ ∧ Function.Periodic γ 1 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ≠ 0) ∧ (∀ t t', γ t = γ t' → ∃ z : ℤ, t' = t + z) ∧
      (∀ s, modelMap Φ (γ s) = (k i (s, 0)).1) ∧ range γ = modelMap Φ ⁻¹' coreSet (k i) := by
  have hmem : ∀ s, (k i (s, 0)).1 ∈ U := fun s => by
    have h : (k i (s, 0)).1 ∈ range (Subtype.val : U → Sbar) :=
      not_not.1 (hL.core_notMem i s)
    obtain ⟨x, hx⟩ := h
    exact hx ▸ x.2
  set γ : ℝ → S₀ := fun s => Φ ⟨_, hmem s⟩ with hγ
  have he : ∀ s, modelMap Φ (γ s) = (k i (s, 0)).1 := fun s => by
    simp [hγ, modelMap]
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := by
    refine Φ.contMDiff.comp fun s => ?_
    exact (ContMDiffAt.subtypeVal_comp_iff U (fun s => (⟨_, hmem s⟩ : U)) s).1
      ((hL.contMDiff_core i) s)
  refine ⟨γ, hγs, fun s => ?_, fun t => ?_, fun t t' e => ?_, he, ?_⟩
  · exact (isOpenEmbedding_modelMap Φ).injective ((he _).trans
      ((hL.periodic_core i s).trans (he s).symm))
  · refine (mfderiv_modelMap_comp_ne_zero_iff Φ (hγs.mdifferentiableAt (by simp))).1 ?_
    rw [show modelMap Φ ∘ γ = fun s => (k i (s, 0)).1 from funext he]
    exact hL.mfderiv_core_ne_zero i t
  · exact (hL.core_eq_imp ((he t).symm.trans ((congrArg _ e).trans (he t')))).2
  · ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, (he s).symm⟩
    · rintro ⟨s, hs⟩
      exact ⟨s, (isOpenEmbedding_modelMap Φ).injective ((he s).trans hs)⟩

omit [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] in
/-- The curves of the model give back the cores. -/
theorem Link.IsCrossingless.image_modelMap (hL : L.IsCrossingless k w) (i : Fin p) :
    modelMap Φ '' (modelMap Φ ⁻¹' coreSet (k i)) = coreSet (k i) := by
  rw [image_preimage_eq_iff, range_modelMap]
  rintro _ ⟨s, rfl⟩
  exact not_not.1 (hL.core_notMem i s)

omit [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] in
/-- Different loops have disjoint curves in the model. -/
theorem Link.IsCrossingless.pairwise_disjoint_model (hL : L.IsCrossingless k w) :
    Pairwise (Function.onFun Disjoint fun i => modelMap Φ ⁻¹' coreSet (k i)) := fun _ _ hij =>
  (hL.pairwise_disjoint_coreSet hij).preimage _

/-- A smooth simple closed curve of an oriented surface which bounds no smooth disc bounds no
disc. -/
theorem not_boundsDisk_of_isSmoothSimpleClosedCurve (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
    {C : Set S₀} (hC : IsSmoothSimpleClosedCurve C) (hd : ¬ BoundsSmoothDisk C) :
    ¬ BoundsDisk C := by
  intro hb
  obtain ⟨n, γ, hγ, hCγ⟩ := (hC.isSmoothMulticurve hd).exists_isCurveSystem
  have hne : C.Nonempty := hC.isConnected.nonempty
  obtain ⟨y, hy⟩ := hne
  rw [hCγ] at hy
  obtain ⟨i, -⟩ := mem_iUnion.1 hy
  obtain ⟨x, hx⟩ := hb.exists_loopHomotopic_const (hγ.contMDiff i).continuous (hγ.periodic i)
    fun t => hCγ ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩
  exact hγ.not_nullHomotopic o₀ (hCγ ▸ hC.isSmoothMulticurve hd) i x hx

omit [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] [IsManifold (𝓡 2) ∞ Sbar] in
/-- The peripheral loops of the model are the loops around the punctures. -/
theorem isPeripheralLoop_iff_modelMap (hU : IsPuncturedSurface (Subtype.val : U → Sbar) g n)
    {C : Set S₀} : IsPeripheralLoop C ↔
      ∃ v, IsPeripheralLoopAround (range (Subtype.val : U → Sbar))ᶜ v (modelMap Φ '' C) := by
  have := hU.1.compactSpace
  rw [← range_modelMap Φ]
  constructor
  · intro h
    obtain ⟨v, -, hv⟩ := h.exists_isPeripheralLoopAround (isOpenEmbedding_modelMap Φ)
      (range_modelMap Φ ▸ hU.2.2.1)
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact hv.isPeripheralLoop (isOpenEmbedding_modelMap Φ).isEmbedding

/-- No essential loop becomes a trivial or peripheral curve of the model. -/
theorem Link.IsCrossingless.not_boundsSmoothDisk_and_not_isPeripheralLoop
    (hU : IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hL : L.IsCrossingless k w)
    (he : IsEssentialParam L k w) (i : Fin p) :
    ¬ BoundsSmoothDisk (modelMap Φ ⁻¹' coreSet (k i)) ∧
      ¬ IsPeripheralLoop (modelMap Φ ⁻¹' coreSet (k i)) := by
  refine ⟨fun hd => ?_, fun hp => ?_⟩
  · obtain ⟨f, hf, hfC⟩ := hd.boundsDisk
    refine he.2.2 i ⟨⟨modelMap Φ ∘ f, (contMDiff_modelMap Φ).continuous.comp hf.continuous⟩,
      (isOpenEmbedding_modelMap Φ).isEmbedding.comp hf, ?_, ?_⟩
    · show (modelMap Φ ∘ f) '' _ = coreSet (k i)
      rw [image_comp, hfC, hL.image_modelMap Φ i]
    · rintro _ ⟨⟨z, -, rfl⟩, hz⟩
      exact absurd (range_modelMap Φ ▸ mem_range_self (f z)) hz
  · obtain ⟨v, -, f, hf, hfC, -, hsub⟩ := (isPeripheralLoop_iff_modelMap Φ hU).1 hp
    rw [hL.image_modelMap Φ i] at hfC
    refine he.2.2 i ⟨⟨f, hf.continuous⟩, hf, hfC, ?_⟩
    refine (subsingleton_singleton (a := v)).anti ?_
    rintro _ ⟨⟨z, -, rfl⟩, hz⟩
    exact hsub ⟨mem_range_self z, hz⟩

variable [BoundarylessManifold (𝓡∂ 2) S₀]

/-- The curves of the loops are smooth simple closed curves. -/
theorem Link.IsCrossingless.isSmoothSimpleClosedCurve_model (hL : L.IsCrossingless k w)
    (i : Fin p) : IsSmoothSimpleClosedCurve (modelMap Φ ⁻¹' coreSet (k i)) := by
  obtain ⟨γ, hγs, hγp, hγd, hγi, -, hγr⟩ := hL.exists_modelCurve Φ i
  refine ⟨γ, hγs, hγp, fun t => ?_, hγi, fun t => BoundarylessManifold.isInteriorPoint, hγr⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hne
  refine hγd t (ContinuousLinearMap.ext fun y => ?_)
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, r • x = y :=
    ⟨@HDiv.hDiv ℝ ℝ ℝ _ y x, @div_mul_cancel₀ ℝ _ x y hne⟩
  rw [map_smul, hx, smul_zero]
  rfl

/-- **Essential systems of loops.**  A crossingless system of loops is essential exactly when
none of its curves in the model bounds a smooth disc or is a peripheral loop. -/
theorem Link.IsCrossingless.isEssentialParam_iff_model (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
    (hU : IsPuncturedSurface (Subtype.val : U → Sbar) g n) {w : Fin 0 → ℝ × ℝ → Sbar × ℝ}
    (hL : L.IsCrossingless k w) :
    IsEssentialParam L k w ↔
      ∀ i, ¬ BoundsSmoothDisk (modelMap Φ ⁻¹' coreSet (k i)) ∧
        ¬ IsPeripheralLoop (modelMap Φ ⁻¹' coreSet (k i)) := by
  refine ⟨hL.not_boundsSmoothDisk_and_not_isPeripheralLoop Φ hU,
    fun h => Span.isEssentialParam_of_hasSimpleEnds hL (fun p => p.1.elim0) fun i => ?_⟩
  rintro ⟨d, hd, hdC, hsub⟩
  change d '' _ = coreSet (k i) at hdC
  have hcore : ∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      d z ∈ range (Subtype.val : U → Sbar) := fun z hz => by
    obtain ⟨s, hs⟩ : d z ∈ coreSet (k i) := hdC ▸ mem_image_of_mem d hz
    rw [← hs]
    exact not_not.1 (hL.core_notMem i s)
  rcases (d '' {z | ‖(z : ℂ)‖ < 1} \ range (Subtype.val : U → Sbar)).eq_empty_or_nonempty with
    h0 | ⟨v, hv⟩
  · have hmem : ∀ z, ∃ y, modelMap Φ y = d z := fun z => by
      have h1 : d z ∈ range (Subtype.val : U → Sbar) := by
        rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
        · by_contra hn
          exact (h0 ▸ ⟨mem_image_of_mem d hz, hn⟩ : d z ∈ (∅ : Set Sbar))
        · exact hcore z hz
      rwa [← range_modelMap Φ] at h1
    choose f hf using hmem
    have hι := (isOpenEmbedding_modelMap Φ).isEmbedding
    have hfe : IsEmbedding f := by
      have h1 : IsEmbedding (modelMap Φ ∘ f) := by
        rw [show modelMap Φ ∘ f = d from funext hf]
        exact hd
      exact IsEmbedding.of_comp (hι.continuous_iff.2 h1.continuous) hι.continuous h1
    refine not_boundsDisk_of_isSmoothSimpleClosedCurve o₀ (hL.isSmoothSimpleClosedCurve_model Φ i)
      (h i).1 ⟨f, hfe, ?_⟩
    rw [← hdC, ← show modelMap Φ ∘ f = d from funext hf, image_comp,
      hι.injective.preimage_image]
  · refine (h i).2 ((isPeripheralLoop_iff_modelMap Φ hU).2
      ⟨v, hv.2, d, hd, by rw [hL.image_modelMap Φ i, hdC], hv.1, ?_⟩)
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz' | hz'
    · exact hsub ⟨mem_image_of_mem d hz', hz⟩ hv
    · exact absurd (hcore z hz') hz

end Skein.RogerYang
