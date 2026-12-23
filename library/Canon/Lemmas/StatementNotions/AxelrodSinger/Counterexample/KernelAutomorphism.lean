/-
The propagator kernel under automorphisms of the adjoint bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Existence
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Twisted
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Laplacian
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Uniqueness
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DevelopedForms

/-!
# Automorphisms of the adjoint bundle

A parallel isometry of the adjoint bundle of an acyclic flat bundle preserves the propagator kernel,
whatever the metric: the kernel with both indices moved by it is a propagator kernel too.  It need
not come from an automorphism of the principal bundle.

* `StatementNotions.AxelrodSinger.IsAdjointAutomorphism`: the isometries.
* `StatementNotions.AxelrodSinger.IsAdjointAutomorphism.kernel_apply`: the invariance.
* `StatementNotions.Berger.IsDevelopment.kernel_apply`: the same for a developed flat bundle and a
  rotation that commutes with the holonomy.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'}

/-- The linear maps `S p` of the Lie algebra, one at each point `p` of the bundle, form a **parallel
isometry of the adjoint bundle** with the inner product `B`. -/
structure IsAdjointAutomorphism (Θ : P.flatConnections I I' hP) (B : LinearMap.BilinForm ℝ E)
    (S : P.E → E →L[ℝ] E) : Prop where
  /-- They act on the adjoint bundle. -/
  map_adjoint : ∀ (a : G) (p : P.E) (ξ : E),
    S (op a • p) (LieGroup.adjoint I G a⁻¹ ξ) = LieGroup.adjoint I G a⁻¹ (S p ξ)
  /-- The action is parallel. -/
  eventually_eq : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ x ∈ U,
    ∀ᶠ y in 𝓝 x, S (s y) = S (s x)
  /-- It is isometric. -/
  apply_apply : ∀ p ξ ζ, B (S p ξ) (S p ζ) = B ξ ζ

/-- The image of a form with values in the adjoint bundle. -/
def mapForm {k : ℕ} (S : P.E → E →L[ℝ] E)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (p : P.E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  (S p).compContinuousAlternatingMap (η p)

/-- The kernel with both indices moved. -/
def mapKernel (S : P.E → E →L[ℝ] E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) (p q : P.E) :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (bilinearComp (S p) (S q)).compContinuousAlternatingMap (L p q)

namespace IsAdjointAutomorphism

variable {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E} {S : P.E → E →L[ℝ] E}
  {k : ℕ} {η ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
  {ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
  (hS : IsAdjointAutomorphism Θ B S)

include hS

/-- Near a point the reading of the image is the image of the reading by one map. -/
theorem eventually_sectionForm (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) {U : Set M}
    {s : M → P.E} (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, sectionForm (mapForm S η) s y =
      (S (s x)).compContinuousAlternatingMap (sectionForm η s y) :=
  (hS.eventually_eq U s hs x hx).mono fun y hy => by
    show (S (s y)).compContinuousAlternatingMap _ = _
    rw [hy]
    rfl

/-- The image of a smooth form is a smooth form. -/
theorem isAdjointForm_mapForm (hη : IsAdjointForm Θ η) : IsAdjointForm Θ (mapForm S η) := by
  refine isAdjointForm_of_cover (fun a p v => ?_) fun U s hs x hx => ⟨U, s, hs, hx, ?_⟩
  · show S (op a • p) (η (op a • p) v) = _
    rw [hη.1]
    exact hS.map_adjoint a p (η p v)
  · have h1 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3)) E E
      (Fin k) (S (s x))).contDiff.comp_contDiffWithinAt (isSmoothFormOn_sectionForm hη hs x hx)
    have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 3) x
      (mem_extChartAt_target x) (by
        rw [extChartAt_to_inv]
        exact hS.eventually_sectionForm η hs hx)
    rw [Manifold.formInChartB_comp_continuousLinearMap] at hev
    exact h1.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))

/-- The derivative of the image of a smooth form is the image of the derivative. -/
theorem isTwistedDeriv_mapForm (hη : IsAdjointForm Θ η) (h : IsTwistedDeriv Θ η ζ) :
    IsTwistedDeriv Θ (mapForm S η) (mapForm S ζ) := by
  intro U s hs x hx
  rw [Manifold.extDeriv_congr_of_eventuallyEq (hS.eventually_sectionForm η hs hx),
    Manifold.extDeriv_comp_apply _
      ((isSmoothFormOn_sectionForm hη hs x hx).differentiableWithinAt (by simp)), ← h U s hs x hx]
  rfl

variable (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)

omit hS in
/-- The Hodge star commutes with the linear maps. -/
theorem starAdjoint_mapForm (S : P.E → E →L[ℝ] E)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (l : ℕ) :
    starAdjoint g o l (mapForm S η) = mapForm S (starAdjoint g o l η) :=
  funext fun p => Manifold.hodgeStar_comp_apply (g := g) (o := o) (S p) (fun _ => η p) l (P.proj p)

variable [FiniteDimensional ℝ E]

/-- The codifferential of the image of a smooth form is the image of the codifferential. -/
theorem isTwistedCodiff_mapForm {ξ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hξ : IsAdjointForm Θ ξ) (h : IsTwistedCodiff Θ g o ξ η) :
    IsTwistedCodiff Θ g o (mapForm S ξ) (mapForm S η) := by
  obtain ⟨ζ, hζ, hη⟩ := h
  refine ⟨mapForm S ζ, ?_, fun p => ?_⟩
  · rw [starAdjoint_mapForm]
    exact hS.isTwistedDeriv_mapForm (isAdjointForm_starAdjoint g o hξ _) hζ
  · rw [starAdjoint_mapForm]
    show (S p).compContinuousAlternatingMap (η p) = _
    rw [hη p]
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact map_smul (S p) _ _

variable [T2Space G] [CompactSpace G]

/-- The Laplacian of the image of a smooth form is the image of the Laplacian. -/
theorem isTwistedLaplacian_mapForm (hη : IsAdjointForm Θ η) (h : IsTwistedLaplacian Θ g o η ψ) :
    IsTwistedLaplacian Θ g o (mapForm S η) (mapForm S ψ) := by
  cases k with
  | zero =>
    obtain ⟨b, hb, hψ⟩ := h
    exact ⟨_, hS.isTwistedDeriv_mapForm hη hb,
      hS.isTwistedCodiff_mapForm g o (isAdjointForm_of_isTwistedDeriv hη hb) hψ⟩
  | succ k =>
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := h
    refine ⟨_, _, _, _, hS.isTwistedCodiff_mapForm g o hη ha, hS.isTwistedDeriv_mapForm hη hb,
      hS.isTwistedDeriv_mapForm (isAdjointForm_of_isTwistedCodiff g o hη ha) hc,
      hS.isTwistedCodiff_mapForm g o (isAdjointForm_of_isTwistedDeriv hη hb) hd, ?_⟩
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact map_add (S p) _ _

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The linear maps commute with the adjoint action. -/
theorem adjoint_apply (a : G) (p : P.E) (ξ : E) :
    LieGroup.adjoint I G a (S (op a • p) ξ) = S p (LieGroup.adjoint I G a ξ) := by
  have h : ∀ (b c : G) (x : E), c * b = 1 →
      LieGroup.adjoint I G c (LieGroup.adjoint I G b x) = x := fun b c x hbc =>
    (LieGroup.adjoint_mul_apply I c b x).symm.trans (by
      rw [hbc]
      exact adjointMap_one_apply I x)
  have h1 := hS.map_adjoint a p (LieGroup.adjoint I G a ξ)
  have h2 : S (op a • p) ξ = LieGroup.adjoint I G a⁻¹ (S p (LieGroup.adjoint I G a ξ)) :=
    (congrArg (S (op a • p)) (h a a⁻¹ ξ (inv_mul_cancel a))).symm.trans h1
  exact (congrArg (LieGroup.adjoint I G a) h2).trans (h a⁻¹ a _ (mul_inv_cancel a))

variable [T2Space M] [CompactSpace M] {g o}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The image of a propagator kernel is a propagator kernel. -/
theorem isPropagatorKernel_mapKernel (hL : IsPropagatorKernel Θ g o B L) :
    IsPropagatorKernel Θ g o B (mapKernel S L) := by
  refine ⟨hL.1, fun a b p q v ξ ζ => ?_, fun U W s t hs ht p₀ z hz => ?_,
    fun k φ ψ η hφ hψ hlap hη p ξ v q hq => ?_⟩
  · show L (op a • p) (op b • q) v (S (op a • p) ξ) (S (op b • q) ζ) = L p q v (S p _) (S q _)
    rw [hL.2.1, ← hS.adjoint_apply, ← hS.adjoint_apply]
  · have hxy := hz.2
    set y := (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm z with hy
    have hev : ∀ᶠ w in 𝓝 y, kernelSectionForm (mapKernel S L) s t w =
        (bilinearComp (S (s y.1)) (S (t y.2))).compContinuousAlternatingMap
          (kernelSectionForm L s t w) := by
      filter_upwards [continuousAt_fst.eventually (hS.eventually_eq U s hs y.1 hxy.1),
        continuousAt_snd.eventually (hS.eventually_eq W t ht y.2 hxy.2.1)] with w h1 h2
      show (bilinearComp (S (s w.1)) (S (t w.2))).compContinuousAlternatingMap _ = _
      rw [h1, h2]
      rfl
    have h1 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (E →L[ℝ] E →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) (Fin 2)
      (bilinearComp (S (s y.1)) (S (t y.2)))).contDiff.comp_contDiffWithinAt
        (hL.2.2.1 U W s t hs ht p₀ z hz)
    have h2 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := (𝓡 3).prod (𝓡 3)) p₀ hz.1 hev
    rw [Manifold.formInChartB_comp_continuousLinearMap] at h2
    exact h1.congr_of_eventuallyEq (h2.filter_mono (nhdsWithin_mono _ fun w hw =>
      extChartAt_target_subset_range p₀ hw.1)) (h2.self_of_nhdsWithin
        (extChartAt_target_subset_range p₀ hz.1))
  · have h := hL.2.2.2 k _ _ _ (hS.isAdjointForm_mapForm hφ) (hS.isAdjointForm_mapForm hψ)
      (hS.isTwistedLaplacian_mapForm g o hφ hlap) (hS.isTwistedCodiff_mapForm g o hφ hη) p (S p ξ) v
      q hq
    rw [← hS.apply_apply p (η p v) ξ]
    exact h

/-- **A parallel isometry of the adjoint bundle preserves the propagator kernel.** -/
theorem kernel_apply (hΘ : IsAcyclic Θ) (hL : IsPropagatorKernel Θ g o B L) {p q : P.E}
    (hpq : P.proj p ≠ P.proj q)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E) :
    L p q v (S p ξ) (S q ζ) = L p q v ξ ζ :=
  congrArg (fun T => T v ξ ζ) (eq_of_isPropagatorKernel (fun _ _ hψ =>
    (existsUnique_isTwistedLaplacian ⟨LinearMap.BilinForm.isSymm_iff.2 hL.1.1, hL.1.2⟩ hΘ
      hψ).exists) hL (hS.isPropagatorKernel_mapKernel hL) hpq)

end IsAdjointAutomorphism

end StatementNotions.AxelrodSinger

namespace StatementNotions.Berger

open StatementNotions.AxelrodSinger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP} {Γ : Subgroup S3}
  {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E}

/-- The linear map `S` of the Lie algebra, moved by the right action of `a`. -/
def conjMap (S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (a : S3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (adjointMap (𝓡 3) a⁻¹).comp (S.comp (adjointMap (𝓡 3) a))

/-- The family of linear maps with the value `S` along the lift. -/
def IsDevelopment.extendMap (hd : IsDevelopment Θ Γ ρ π σ)
    (S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (p : P.E) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  conjMap S (hd.exists_smul_eq p).choose_spec.choose

variable {S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The adjoint action of the inverse undoes the adjoint action. -/
theorem adjoint_adjoint_of_mul_eq_one {a b : S3} (h : a * b = 1) (ξ : EuclideanSpace ℝ (Fin 3)) :
    LieGroup.adjoint (𝓡 3) S3 a (LieGroup.adjoint (𝓡 3) S3 b ξ) = ξ :=
  (LieGroup.adjoint_mul_apply (𝓡 3) a b ξ).symm.trans (by
    rw [h]
    exact adjointMap_one_apply (𝓡 3) ξ)

theorem conjMap_mul (b a : S3) : conjMap S (b * a) = conjMap (conjMap S b) a := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  show LieGroup.adjoint (𝓡 3) S3 (b * a)⁻¹ (S (LieGroup.adjoint (𝓡 3) S3 (b * a) ξ)) =
    LieGroup.adjoint (𝓡 3) S3 a⁻¹ (LieGroup.adjoint (𝓡 3) S3 b⁻¹
      (S (LieGroup.adjoint (𝓡 3) S3 b (LieGroup.adjoint (𝓡 3) S3 a ξ))))
  rw [mul_inv_rev]
  exact (LieGroup.adjoint_mul_apply (𝓡 3) a⁻¹ b⁻¹ _).trans
    (congrArg (fun η => LieGroup.adjoint (𝓡 3) S3 a⁻¹ (LieGroup.adjoint (𝓡 3) S3 b⁻¹ (S η)))
      (LieGroup.adjoint_mul_apply (𝓡 3) b a ξ))

theorem conjMap_one : conjMap S 1 = S := ContinuousLinearMap.ext fun ξ => by
  show adjointMap (𝓡 3) (1 : S3)⁻¹ (S (adjointMap (𝓡 3) (1 : S3) ξ)) = S ξ
  rw [inv_one, adjointMap_one_apply, adjointMap_one_apply]

/-- A map that commutes with the holonomy extends. -/
theorem IsDevelopment.extendMap_smul (hd : IsDevelopment Θ Γ ρ π σ)
    (hρ : ∀ γ ∈ Γ, ∀ ξ, S (LieGroup.adjoint (𝓡 3) S3 (ρ γ) ξ) =
      LieGroup.adjoint (𝓡 3) S3 (ρ γ) (S ξ)) (x a : S3) :
    hd.extendMap S (op a • σ x) = conjMap S a := by
  set p := op a • σ x with hp
  set x' := (hd.exists_smul_eq p).choose with hx'
  set a' := (hd.exists_smul_eq p).choose_spec.choose with ha'
  have h' : op a' • σ x' = p := (hd.exists_smul_eq p).choose_spec.choose_spec
  have h1 : π x = π x' := by
    rw [← hd.proj x, ← hd.proj x', ← P.proj_smul (op a) (σ x), ← hp, ← h', P.proj_smul]
  obtain ⟨γ, hγ, hγx⟩ := (hd.eq_iff x x').1 h1
  have hρa : a' = ρ γ * a := eq_mul_of_smul_eq P (by rw [← hd.smul γ hγ, ← hγx, h'])
  show conjMap S a' = _
  have h2 : conjMap S (ρ γ) = S := ContinuousLinearMap.ext fun ξ =>
    (congrArg (LieGroup.adjoint (𝓡 3) S3 (ρ γ)⁻¹) (hρ γ hγ ξ)).trans
      (adjoint_adjoint_of_mul_eq_one (inv_mul_cancel _) (S ξ))
  rw [hρa, conjMap_mul, h2]

/-- A map that commutes with the holonomy gives an automorphism of the adjoint bundle. -/
theorem IsDevelopment.isAdjointAutomorphism_extendMap (hd : IsDevelopment Θ Γ ρ π σ)
    {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))}
    (hB : IsInvariantUnderAdjointAction (𝓡 3) S3 B) (hS : ∀ ξ ζ, B (S ξ) (S ζ) = B ξ ζ)
    (hρ : ∀ γ ∈ Γ, ∀ ξ, S (LieGroup.adjoint (𝓡 3) S3 (ρ γ) ξ) =
      LieGroup.adjoint (𝓡 3) S3 (ρ γ) (S ξ)) :
    IsAdjointAutomorphism Θ B (hd.extendMap S) where
  map_adjoint a p ξ := by
    obtain ⟨x, b, rfl⟩ := hd.exists_smul_eq p
    rw [op_smul_op_smul, hd.extendMap_smul hρ, hd.extendMap_smul hρ, conjMap_mul]
    exact congrArg (fun η => LieGroup.adjoint (𝓡 3) S3 a⁻¹ (conjMap S b η))
      (adjoint_adjoint_of_mul_eq_one (mul_inv_cancel a) ξ)
  eventually_eq U s hs y hy := by
    obtain ⟨x, rfl⟩ := hd.surjective y
    obtain ⟨U', ψ, hs', hx, -⟩ := hd.exists_section x
    obtain ⟨a, ha⟩ := hs'.eventually_eq_smul hs hx hy
    have h : ∀ z, s z = op a • (σ ∘ ψ) z → hd.extendMap S (s z) = conjMap S a := fun z hz => by
      rw [hz]
      exact hd.extendMap_smul hρ _ a
    exact ha.mono fun z hz => (h z hz.2.2).trans (h _ ha.self_of_nhds.2.2).symm
  apply_apply p ξ ζ := by
    obtain ⟨x, b, rfl⟩ := hd.exists_smul_eq p
    rw [hd.extendMap_smul hρ]
    exact (hB b⁻¹ _ _).trans ((hS _ _).trans (hB b ξ ζ))

variable [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}

/-- **An isometry of the Lie algebra that commutes with the holonomy preserves the propagator
kernel along the lift.** -/
theorem IsDevelopment.kernel_apply (hd : IsDevelopment Θ Γ ρ π σ) (hΘ : IsAcyclic Θ)
    (hL : IsPropagatorKernel Θ g o B L) (hS : ∀ ξ ζ, B (S ξ) (S ζ) = B ξ ζ)
    (hρ : ∀ γ ∈ Γ, ∀ ξ, S (LieGroup.adjoint (𝓡 3) S3 (ρ γ) ξ) =
      LieGroup.adjoint (𝓡 3) S3 (ρ γ) (S ξ)) {x y : S3} (hxy : π x ≠ π y)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    L (σ x) (σ y) v (S ξ) (S ζ) = L (σ x) (σ y) v ξ ζ := by
  have h : ∀ x, hd.extendMap S (σ x) = S := fun x => by
    have h1 := hd.extendMap_smul hρ x 1
    rwa [op_one_smul, conjMap_one] at h1
  have h2 := (hd.isAdjointAutomorphism_extendMap hL.1.2.2 hS hρ).kernel_apply hΘ hL
    (p := σ x) (q := σ y) (by rwa [hd.proj, hd.proj]) v ξ ζ
  rwa [h, h] at h2

/-- The same for a rotation `turn b`. -/
theorem IsDevelopment.kernel_turn (hd : IsDevelopment Θ Γ ρ π σ) (hΘ : IsAcyclic Θ)
    (hL : IsPropagatorKernel Θ g o B L) {b : S3}
    (hb : ∀ γ ∈ Γ, ∀ a, turn b (turn (ρ γ) a) = turn (ρ γ) (turn b a)) {x y : S3} (hxy : π x ≠ π y)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (a c : EuclideanSpace ℝ (Fin 3)) :
    L (σ x) (σ y) v (rightFrame (1 : S3) (turn b a)) (rightFrame (1 : S3) (turn b c)) =
      L (σ x) (σ y) v (rightFrame (1 : S3) a) (rightFrame (1 : S3) c) := by
  have h := hd.kernel_apply hΘ hL (S := adjointMap (𝓡 3) b) (hL.1.2.2 b) (fun γ hγ ξ => by
    obtain ⟨a, rfl⟩ := (rightFrame (1 : S3)).surjective ξ
    have h1 : ∀ g h : S3, LieGroup.adjoint (𝓡 3) S3 g (LieGroup.adjoint (𝓡 3) S3 h
        (rightFrame (1 : S3) a)) = rightFrame (1 : S3) (turn g (turn h a)) := fun g h =>
      (congrArg (LieGroup.adjoint (𝓡 3) S3 g) (adjoint_rightFrame h a)).trans
        (adjoint_rightFrame g _)
    exact (h1 b (ρ γ)).trans ((congrArg _ (hb γ hγ a)).trans (h1 (ρ γ) b).symm)) hxy v
    (rightFrame (1 : S3) a) (rightFrame (1 : S3) c)
  exact (congrArg₂ (fun ξ ζ : EuclideanSpace ℝ (Fin 3) => L (σ x) (σ y) v ξ ζ)
    (adjoint_rightFrame b a) (adjoint_rightFrame b c)).symm.trans h

end StatementNotions.Berger

end
