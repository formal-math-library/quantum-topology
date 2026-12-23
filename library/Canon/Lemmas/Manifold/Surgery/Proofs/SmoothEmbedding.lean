/-
Framed spheres are the orientation-reversing smooth embeddings of the product with the disc.
-/
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.LocalDiffeomorphImmersion
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold.Surgery.Proofs.ClosedBallExtension
import Canon.Manifold.FramedSphere

/-!
# Framed spheres as smooth embeddings

The framed spheres `Manifold.FramedSphere.Embedding o k m` in a manifold `M` without boundary are
the orientation-reversing smooth embeddings, in Mathlib's sense, of `Sᵏ × Dᵐ` in `M`, where `Dᵐ` is
the closed unit ball as a manifold with boundary and has the orientation of `ℝᵐ`.

## Main results

* `Manifold.FramedSphere.exists_embedding_iff`: the comparison for `m ≥ 1`.
* `Manifold.FramedSphere.exists_embedding_zero_iff`: the comparison for `m = 0`, where `Dᵐ` is a
  point and the framed spheres are embeddings of `Sᵏ`.
-/

open Set Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- An immersion between manifolds followed by a local diffeomorphism between manifolds without
boundary, possibly over different models, is an immersion. -/
theorem IsImmersionAtOfComplement.comp_isLocalDiffeomorphAt {E₀ E E' C H₀ H H' : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [TopologicalSpace H₀] [TopologicalSpace H] [TopologicalSpace H']
    {I₀ : ModelWithCorners ℝ E₀ H₀} {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [I.Boundaryless] [J.Boundaryless] {Z X M : Type*} [TopologicalSpace Z] [ChartedSpace H₀ Z]
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M] [ChartedSpace H' M]
    {n : WithTop ℕ∞} [IsManifold I₀ n Z] [IsManifold I n X] [IsManifold J n M] {j : Z → X}
    {F : X → M} {z : Z} (hj : IsImmersionAtOfComplement C I₀ I n j z)
    (hF : IsLocalDiffeomorphAt I J n F (j z)) (L : E ≃L[ℝ] E') :
    IsImmersionAtOfComplement C I₀ J n (F ∘ j) z := by
  have hc := hF.contMDiffAt.continuousAt.comp hj.continuousAt
  obtain ⟨Φ, hΦ, hFΦ⟩ := hF
  let σ := AdditionalLemmas.modelMap I J L 0
  have hσ : σ.source = univ := by
    ext p
    simp [σ, I.range_eq_univ, J.range_eq_univ]
  let d := Φ.toOpenPartialHomeomorph.symm ≫ₕ hj.codChart ≫ₕ σ
  have hd : ContMDiffOn J J n d d.source :=
    (AdditionalLemmas.contMDiffOn_modelMap L 0 n).comp
      ((contMDiffOn_of_mem_maximalAtlas hj.codChart_mem_maximalAtlas).comp
        (Φ.symm.contMDiffOn.mono inter_subset_left) fun y hy => hy.2.1) fun y hy => hy.2.2
  have hd' : ContMDiffOn J J n d.symm d.target :=
    Φ.contMDiffOn.comp ((contMDiffOn_symm_of_mem_maximalAtlas hj.codChart_mem_maximalAtlas).comp
      ((AdditionalLemmas.contMDiffOn_modelMap_symm L 0 n).mono fun y hy => hy.1.1) fun y hy => hy.1.2)
      fun y hy => hy.2
  set s := hj.domChart.source ∩ j ⁻¹' Φ.source with hs
  have hso : IsOpen s := hj.continuousOn.isOpen_inter_preimage hj.domChart.open_source Φ.open_source
  have hd0 : ∀ w ∈ s, F (j w) ∈ d.source ∧ d (F (j w)) = σ (hj.codChart (j w)) := fun w hw => by
    have h1 : Φ.toOpenPartialHomeomorph.symm (F (j w)) = j w := by
      rw [hFΦ hw.2]
      exact Φ.left_inv hw.2
    refine ⟨⟨?_, ?_⟩, congrArg (fun x => σ (hj.codChart x)) h1⟩
    · rw [hFΦ hw.2]
      exact Φ.map_source hw.2
    · change Φ.toOpenPartialHomeomorph.symm (F (j w)) ∈ (hj.codChart ≫ₕ σ).source
      rw [h1]
      exact ⟨hj.source_subset_preimage_source hw.1, by rw [hσ]; trivial⟩
  have hzs : z ∈ s := ⟨hj.mem_domChart_source, hΦ⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt hc (hj.equiv.trans L) (hj.domChart.restr s) d
    ⟨hj.mem_domChart_source, by rwa [hso.interior_eq]⟩ (hd0 z hzs).1
    (restr_mem_maximalAtlas _ hj.domChart_mem_maximalAtlas hso)
    (d.mem_maximalAtlas_of_contMDiffOn hd hd') ?_
  intro u hu
  rw [OpenPartialHomeomorph.extend_target, hj.domChart.restr_target, hso.interior_eq] at hu
  have hu' : u ∈ (hj.domChart.extend I₀).target := by
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hu.1.1, hu.2⟩
  change J (d (F (j (hj.domChart.symm (I₀.symm u))))) = L (hj.equiv (u, 0))
  rw [(hd0 _ hu.1.2).2, AdditionalLemmas.model_modelMap L 0 (by rw [hσ]; trivial), add_zero]
  exact congrArg L (hj.writtenInCharts hu')

namespace FramedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Orientation I M} {k m : ℕ}

/-- **Framed spheres are the orientation-reversing smooth embeddings of `Sᵏ × Dᵐ`.**  Here `m ≥ 1`,
the disc is the closed unit ball as a manifold with boundary, and smooth embeddings are those of
Mathlib. -/
theorem exists_embedding_iff [NeZero m]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ClosedBall m → M} :
    (∃ S : FramedSphere.Embedding o k m, ∀ x y (hy : ‖y‖ ≤ 1),
        S.toFun (x, ⟨y, _root_.mem_closedBall_zero_iff.2 hy⟩) = f (x, ClosedBall.mk y hy)) ↔
      IsSmoothEmbedding ((𝓡 k).prod (𝓡∂ m)) I ∞ f ∧
        ((sphereOrientation k).prod (ClosedBall.orientation m)).Reverses o f := by
  set j : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ClosedBall m →
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × EuclideanSpace ℝ (Fin m) :=
      Prod.map id ClosedBall.val with hj
  have hjd : ContMDiff ((𝓡 k).prod (𝓡∂ m)) ((𝓡 k).prod (𝓡 m)) ∞ j :=
    contMDiff_id.prodMap ClosedBall.contMDiff_val
  have hjo : ∀ p, ((sphereOrientation k).prod (ClosedBall.orientation m)).PreservesAt
      ((sphereOrientation k).prod (Orientation.euclidean m)) j p := fun p =>
    Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ p.1)
      (ClosedBall.preserves_val p.2) mdifferentiableAt_id
      (ClosedBall.contMDiff_val.mdifferentiableAt (by simp))
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
    have hb : ∀ y : ClosedBall m, y.val ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      fun y => _root_.mem_closedBall_zero_iff.2 y.norm_val_le
    have hSf : ∀ p, f p = S.toFun (p.1, ⟨p.2.val, hb p.2⟩) := fun p => (hS _ _ p.2.norm_val_le).symm
    have hfF : f = F ∘ j := funext fun p => (hSf p).trans (hFS (p.1, ⟨p.2.val, hb p.2⟩)).symm
    have hFo' : ∀ p, ((sphereOrientation k).prod (Orientation.euclidean m)).PreservesAt (-o) F
        (j p) := fun p => hFo (p.1, ⟨p.2.val, hb p.2⟩)
    refine ⟨⟨IsImmersionOfComplement.isImmersion (F := PUnit.{1} × (Fin 0 → ℝ)) fun p => ?_, ?_⟩,
      fun p => ?_⟩
    · obtain ⟨A, -, -⟩ := hFo' p
      have h1 : IsImmersionAtOfComplement PUnit.{1} (𝓡 k) (𝓡 k) ∞ id p.1 :=
        IsImmersionOfComplement.id p.1
      have h2 : IsImmersionAtOfComplement (Fin 0 → ℝ) (𝓡∂ m) (𝓡 m) ∞ ClosedBall.val p.2 :=
        HalfSpace.isImmersionAtOfComplement_of_injective_mfderiv (Fin 0 → ℝ) (by simp)
          ClosedBall.contMDiff_val (ClosedBall.injective_mfderiv_val p.2)
      rw [hfF]
      exact (h1.prodMap h2).comp_isLocalDiffeomorphAt
        ((hFo' p).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint (.of_forall hF))
        (.ofFinrankEq A.finrank_eq)
    · refine (Continuous.isClosedEmbedding ?_ fun p p' h => ?_).isEmbedding
      · rw [hfF]
        exact hF.continuous.comp hjd.continuous
      · rw [hSf, hSf] at h
        have h' := S.injective' h
        exact Prod.ext (congrArg Prod.fst h')
          (ClosedBall.ext (congrArg (fun q => (q.2 : EuclideanSpace ℝ (Fin m))) h'))
    · rw [hfF]
      exact (hFo' p).comp (hjo p) (hF.mdifferentiableAt (by simp)) (hjd.mdifferentiableAt (by simp))
  · rintro ⟨hf, hfo⟩
    obtain ⟨F, hF, hFf⟩ := ClosedBall.exists_contMDiff_prod_extension_manifold hf.contMDiff
    refine ⟨⟨fun p => f (p.1, ClosedBall.mk p.2 (_root_.mem_closedBall_zero_iff.1 p.2.2)),
      fun p p' h => ?_, F, hF, fun p => hFf _ _, fun p => ?_⟩, fun x y hy => rfl⟩
    · have h' := hf.isEmbedding.injective h
      exact Prod.ext (congrArg Prod.fst h') (Subtype.ext (congrArg (fun q => q.2.val) h'))
    · set q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ClosedBall m :=
        (p.1, ClosedBall.mk p.2 (_root_.mem_closedBall_zero_iff.1 p.2.2))
      have hfj : F ∘ j = f := funext fun p => hFf p.1 p.2
      have hFq : ((sphereOrientation k).prod (Orientation.euclidean m)).PreservesAt (-o) F (j q) :=
        Orientation.PreservesAt.of_comp_right (hjo q) (hfj ▸ hfo q)
          (hF.mdifferentiableAt (by simp)) (hjd.mdifferentiableAt (by simp))
      exact hFq

/-- A framed sphere with a disc of dimension zero is an embedding of `Sᵏ`: the comparison with the
orientation-reversing smooth embeddings for `m = 0`. -/
theorem exists_embedding_zero_iff
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → M} :
    (∃ S : FramedSphere.Embedding o k 0, ∀ p, S.toFun p = f p.1) ↔
      IsSmoothEmbedding (𝓡 k) I ∞ f ∧ (sphereOrientation k).Reverses o f := by
  have hfst : ∀ p, ((sphereOrientation k).prod (Orientation.euclidean 0)).PreservesAt
      (sphereOrientation k) Prod.fst p :=
    Orientation.preservesAt_fst_sphere_prod_zero k (sphereOrientation k)
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
    have h0 : ∀ y : EuclideanSpace ℝ (Fin 0), y ∈ Metric.closedBall 0 1 := fun y => by
      simp [Subsingleton.elim y 0]
    have hfF : F = f ∘ Prod.fst := funext fun p => (hFS (p.1, ⟨p.2, h0 p.2⟩)).trans (hS _)
    have hf : ContMDiff (𝓡 k) I ∞ f := by
      have h : f = fun x => F (x, 0) := by
        rw [hfF]
        rfl
      rw [h]
      exact hF.comp (contMDiff_id.prodMk contMDiff_const)
    have hfo : ∀ x, (sphereOrientation k).PreservesAt (-o) f x := fun x =>
      Orientation.PreservesAt.of_comp_right (ψ := f) (hfst (x, 0)) (hfF ▸ hFo (x, ⟨0, h0 0⟩))
        (hf.mdifferentiableAt (by simp)) mdifferentiableAt_fst
    obtain ⟨A, -, -⟩ := hfo ⟨EuclideanSpace.single 0 1, by simp⟩
    refine ⟨AdditionalLemmas.isSmoothEmbedding_of_isLocalDiffeomorph A.finrank_eq
      (Orientation.Preserves.isLocalDiffeomorph hfo hf) (fun x x' h => ?_)
      (fun _ => BoundarylessManifold.isInteriorPoint)
      fun _ => BoundarylessManifold.isInteriorPoint, hfo⟩
    have h' : S.toFun (x, ⟨0, h0 0⟩) = S.toFun (x', ⟨0, h0 0⟩) := by rw [hS, hS, h]
    exact congrArg Prod.fst (S.injective' h')
  · rintro ⟨hf, hfo⟩
    refine ⟨⟨fun p => f p.1, fun p p' h => ?_, fun p => f p.1, hf.contMDiff.comp contMDiff_fst,
      fun p => rfl, fun p => ?_⟩, fun p => rfl⟩
    · exact Prod.ext (hf.isEmbedding.injective h) (Subtype.ext (Subsingleton.elim _ _))
    · have hp : ((sphereOrientation k).prod (Orientation.euclidean 0)).PreservesAt (-o)
          (f ∘ Prod.fst) (p.1, p.2.val) :=
        Orientation.PreservesAt.comp (hfo p.1) (hfst (p.1, p.2.val))
          (hf.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_fst
      exact hp

end FramedSphere

end Manifold
