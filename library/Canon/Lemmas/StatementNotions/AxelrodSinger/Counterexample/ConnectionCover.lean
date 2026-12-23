/-
Forms with values in adjoint bundles under maps of flat bundles over local diffeomorphisms.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Transport.ConnectionMap
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.LocalDiffeoForms

/-!
# Twisted forms under covers of flat bundles

An equivariant map `Φ` of bundles over a local diffeomorphism `φ` of the bases that pulls one flat
connection back to another carries parallel sections to parallel sections.  So forms with values
in the adjoint bundle, their twisted derivatives and, for a local isometry, their twisted
Laplacians pull back.

## Main definitions

* `StatementNotions.AxelrodSinger.IsConnectionCover`: such a pair of maps.
* `StatementNotions.AxelrodSinger.coverForm`: the pull-back of a form with values in the adjoint
  bundle.

## Main results

* `StatementNotions.AxelrodSinger.IsConnectionCover.isAdjointForm_coverForm`;
* `StatementNotions.AxelrodSinger.IsConnectionCover.isTwistedLaplacian_coverForm`.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Module Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) I I'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Q : PrincipalBundle G N} [ChartedSpace H'' Q.E]
  [IsManifold I'' ∞ Q.E] {hQ : Q.IsSmooth (𝓡 3) I I''}
  {Θ : P.flatConnections I I' hP} {Θ' : Q.flatConnections I I'' hQ}

/-- An equivariant smooth map `Φ` of bundles over the local diffeomorphism `φ` of the bases under
which the connection `Θ'` pulls back to `Θ`. -/
structure IsConnectionCover (Θ : P.flatConnections I I' hP) (Θ' : Q.flatConnections I I'' hQ)
    (φ : M → N) (Φ : P.E → Q.E) : Prop where
  /-- The map of the bases is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ
  /-- The map of the bundles is smooth. -/
  contMDiff : ContMDiff I' I'' ∞ Φ
  /-- It covers the map of the bases. -/
  proj : ∀ p, Q.proj (Φ p) = φ (P.proj p)
  /-- It is equivariant. -/
  smul : ∀ (a : G) (p : P.E), Φ (op a • p) = op a • Φ p
  /-- The connection pulls back. -/
  form : ∀ (p : P.E) v,
    (Θ' : ∀ q : Q.E, TangentSpace I'' q →L[ℝ] GroupLieAlgebra I G) (Φ p) (mfderiv I' I'' Φ p v) =
      (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) p v

/-- The pull-back of a form with values in the adjoint bundle. -/
def coverForm (φ : M → N) (Φ : P.E → Q.E) {k : ℕ}
    (η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (p : P.E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  (η (Φ p)).compContinuousLinearMap (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) φ (P.proj p))

variable {φ : M → N} {Φ : P.E → Q.E} {k : ℕ}

namespace IsConnectionCover

variable (h : IsConnectionCover Θ Θ' φ Φ)
include h

/-- Near the image of a point the image of a parallel section is a parallel section. -/
theorem exists_isParallelSection_map {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s)
    {x : M} (hx : x ∈ U) :
    ∃ (V : Set M) (W : Set N) (t : N → Q.E), V ⊆ U ∧ x ∈ V ∧ IsOpen V ∧ MapsTo φ V W ∧
      IsParallelSection Θ' W t ∧ ∀ y ∈ V, t (φ y) = Φ (s y) := by
  obtain ⟨e, hxe, heq⟩ := h.isLocalDiffeomorph x
  obtain ⟨hU, hsc, hs⟩ := hs
  have hVo : IsOpen (U ∩ e.source) := hU.inter e.open_source
  have hWo : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.symm.contMDiffOn.continuousOn.isOpen_inter_preimage e.open_target hU
  refine ⟨U ∩ e.source, e.target ∩ e.symm ⁻¹' U, fun y => Φ (s (e.symm y)), inter_subset_left,
    ⟨hx, hxe⟩, hVo, fun y hy => ?_, ⟨hWo, ?_, fun y hy => ⟨?_, fun v => ?_⟩⟩, fun y hy => ?_⟩
  · rw [heq hy.2]
    refine ⟨e.map_source hy.2, ?_⟩
    show e.toPartialEquiv.symm (e.toPartialEquiv y) ∈ U
    rw [e.left_inv hy.2]
    exact hy.1
  · exact h.contMDiff.comp_contMDiffOn
      (hsc.comp (e.symm.contMDiffOn.mono inter_subset_left) fun y hy => hy.2)
  · have hm : e.symm y ∈ e.source := e.map_target hy.1
    rw [h.proj, (hs _ hy.2).1, heq hm]
    exact e.right_inv hy.1
  · have hd : MDifferentiableAt (𝓡 3) I' s (e.symm y) :=
      (hsc.contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have he : MDifferentiableAt (𝓡 3) (𝓡 3) e.symm y := e.symm.mdifferentiableAt (by simp) hy.1
    have h1 := mfderiv_comp (I' := I') y (h.contMDiff.mdifferentiable (by simp) _) (hd.comp y he)
    have h2 := mfderiv_comp (I' := 𝓡 3) y hd he
    show (Θ' : ∀ q : Q.E, TangentSpace I'' q →L[ℝ] GroupLieAlgebra I G) (Φ (s (e.symm y)))
      (mfderiv (𝓡 3) I'' (Φ ∘ s ∘ e.symm) y v) = 0
    rw [h1]
    show (Θ' : ∀ q : Q.E, TangentSpace I'' q →L[ℝ] GroupLieAlgebra I G) (Φ (s (e.symm y)))
      (mfderiv I' I'' Φ (s (e.symm y)) (mfderiv (𝓡 3) I' (s ∘ e.symm) y v)) = 0
    rw [h.form, h2]
    exact (hs _ hy.2).2 _
  · show Φ (s (e.toPartialEquiv.symm (φ y))) = Φ (s y)
    rw [heq hy.2]
    exact congrArg (fun z => Φ (s z)) (e.left_inv hy.2)

omit h [IsManifold (𝓡 3) ∞ N] [IsManifold I'' ∞ Q.E] in
/-- The form of a pull-back along a section is the pull-back of the form along its image. -/
theorem sectionForm_coverForm {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s)
    (η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) {t : N → Q.E} {x : M} (hx : x ∈ U)
    (ht : t (φ x) = Φ (s x)) :
    sectionForm (coverForm φ Φ η) s x = Manifold.pullback (𝓡 3) (𝓡 3) φ (sectionForm η t) x := by
  show (η (Φ (s x))).compContinuousLinearMap _ = (η (t (φ x))).compContinuousLinearMap _
  rw [ht, (hs.2.2 x hx).1]

/-- The pull-back of a smooth form with values in the adjoint bundle is one. -/
theorem isAdjointForm_coverForm {η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hη : IsAdjointForm Θ' η) : IsAdjointForm Θ (coverForm φ Φ η) := by
  refine ⟨fun a p v => ?_, fun U s hs x₀ => ?_⟩
  · show η (Φ (op a • p)) (fun i => mfderiv (𝓡 3) (𝓡 3) φ (P.proj (op a • p)) (v i)) = _
    rw [h.smul, P.proj_smul]
    exact hη.1 a (Φ p) _
  · refine Manifold.contDiffOn_formInChart_of_forall (fun x hx => ?_) x₀
    obtain ⟨V, W, t, hVU, hxV, hV, hVW, ht, hts⟩ := h.exists_isParallelSection_map hs hx
    have h1 := Manifold.contDiffWithinAt_formInChart_pullback (f := φ) (x := x)
      (eventually_contMDiffAt_of_isLocalDiffeomorphAt (h.isLocalDiffeomorph x))
      (Manifold.contDiffWithinAt_formInChart_of_contDiffOn ht.1 (hη.2 _ _ ht) (hVW hxV))
    have heq := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 3) x
      (mem_extChartAt_target x) (η := sectionForm (coverForm φ Φ η) s)
      (η' := Manifold.pullback (𝓡 3) (𝓡 3) φ (sectionForm η t)) (by
        rw [extChartAt_to_inv]
        exact eventually_of_mem (hV.mem_nhds hxV) fun y hy =>
          sectionForm_coverForm hs η (hVU hy) (hts y hy))
    exact h1.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _))

/-- The twisted derivatives pull back. -/
theorem isTwistedDeriv_coverForm {η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    {ζ : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hd : IsTwistedDeriv Θ' η ζ) : IsTwistedDeriv Θ (coverForm φ Φ η) (coverForm φ Φ ζ) := by
  intro U s hs x hx
  obtain ⟨V, W, t, hVU, hxV, hV, hVW, ht, hts⟩ := h.exists_isParallelSection_map hs hx
  rw [Manifold.extDeriv_congr_of_eventuallyEq
      (eventually_of_mem (hV.mem_nhds hxV) fun y hy =>
        sectionForm_coverForm hs η (hVU hy) (hts y hy)),
    extDeriv_pullback_of_isLocalDiffeomorphAt (h.isLocalDiffeomorph x)]
  refine (sectionForm_coverForm hs ζ hx (hts x hxV)).trans ?_
  show (ζ (t (φ x))).compContinuousLinearMap _ =
    (Manifold.extDeriv (𝓡 3) (sectionForm η t) (φ x)).compContinuousLinearMap _
  rw [← hd _ _ ht (φ x) (hVW hxV)]
  rfl

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun y : N => TangentSpace (𝓡 3) y)}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  (hg : ∀ x v w, g'.inner (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x v) (mfderiv (𝓡 3) (𝓡 3) φ x w) =
    g.inner x v w)
  (ho : o.Preserves o' φ)
include hg ho

/-- The Hodge stars correspond. -/
theorem starAdjoint_coverForm (l : ℕ) (η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) :
    starAdjoint g o l (coverForm φ Φ η) = coverForm φ Φ (starAdjoint g' o' l η) := by
  funext p
  have key := hodgeStar_pullback_of_inner_eq (f := φ) (x := P.proj p) (hg _) (ho _) l
    (fun _ => η (Φ p))
  refine (show starAdjoint g o l (coverForm φ Φ η) p = _ from key).trans ?_
  show (Manifold.hodgeStar g' o' l (fun _ => η (Φ p)) (φ (P.proj p))).compContinuousLinearMap _ =
    (Manifold.hodgeStar g' o' l (fun _ => η (Φ p)) (Q.proj (Φ p))).compContinuousLinearMap _
  rw [h.proj]

/-- The twisted codifferentials pull back. -/
theorem isTwistedCodiff_coverForm {η : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {ξ : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hd : IsTwistedCodiff Θ' g' o' η ξ) :
    IsTwistedCodiff Θ g o (coverForm φ Φ η) (coverForm φ Φ ξ) := by
  obtain ⟨ζ, hζ, hξ⟩ := hd
  refine ⟨coverForm φ Φ ζ, ?_, fun p => ?_⟩
  · rw [h.starAdjoint_coverForm hg ho]
    exact h.isTwistedDeriv_coverForm hζ
  · rw [h.starAdjoint_coverForm hg ho]
    show (ξ (Φ p)).compContinuousLinearMap _ = _
    rw [hξ]
    rfl

/-- The twisted Laplacians pull back. -/
theorem isTwistedLaplacian_coverForm
    {η ψ : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (hd : IsTwistedLaplacian Θ' g' o' η ψ) :
    IsTwistedLaplacian Θ g o (coverForm φ Φ η) (coverForm φ Φ ψ) := by
  cases k with
  | zero =>
    obtain ⟨b, hb, hψ⟩ := hd
    exact ⟨_, h.isTwistedDeriv_coverForm hb, h.isTwistedCodiff_coverForm hg ho hψ⟩
  | succ k =>
    obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := hd
    exact ⟨_, _, _, _, h.isTwistedCodiff_coverForm hg ho ha, h.isTwistedDeriv_coverForm hb,
      h.isTwistedDeriv_coverForm hc, h.isTwistedCodiff_coverForm hg ho hd, rfl⟩

end IsConnectionCover

end StatementNotions.AxelrodSinger

end
