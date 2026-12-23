import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Sum
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Oriented discs exist

Every interior point of an oriented manifold of positive dimension is the centre of an oriented
disc for either orientation.
-/

noncomputable section

open Set Metric Topology Module Function
open scoped Manifold ContDiff

namespace Canon

open PuncturedSum

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An open embedding that is a local diffeomorphism and preserves the standard orientation is an
oriented disc. -/
theorem IsOrientedDisc.of_isOrientationPreserving {o : ManifoldOrientation I M}
    {i : EuclideanSpace ℝ (Fin n) → M} (he : IsOpenEmbedding i)
    (hl : IsLocalDiffeomorph (𝓡 n) I ∞ i)
    (ho : IsOrientationPreserving (standardOrientation n) o i) : IsOrientedDisc o i where
  isOpenEmbedding := he
  isLocalDiffeomorph := hl
  orientation v := by
    obtain ⟨_, hv⟩ := ho v
    exact (hv _).1 (isPositiveFrame_single n v)

/-- A disc carries the standard orientation to that of the manifold. -/
theorem IsOrientedDisc.preservesOrientationAt {o : ManifoldOrientation I M}
    {i : EuclideanSpace ℝ (Fin n) → M} (h : IsOrientedDisc o i) (v : EuclideanSpace ℝ (Fin n)) :
    PreservesOrientationAt (standardOrientation n) o i v :=
  (preservesOrientationAt_or_neg (bijective_differential (h.isLocalDiffeomorph v)
    (by simp))).resolve_right fun ⟨_, hn⟩ =>
      (h.orientation v).not_neg ((hn _).1 (isPositiveFrame_single n v))

/-- A disc moved by an orientation preserving diffeomorphism of `ℝⁿ` is a disc. -/
theorem IsOrientedDisc.comp_diffeomorph {o : ManifoldOrientation I M}
    {i : EuclideanSpace ℝ (Fin n) → M} (h : IsOrientedDisc o i)
    (f : EuclideanSpace ℝ (Fin n) ≃ₘ⟮(𝓡 n), (𝓡 n)⟯ EuclideanSpace ℝ (Fin n))
    (hf : IsOrientationPreserving (standardOrientation n) (standardOrientation n) f) :
    IsOrientedDisc o (i ∘ f) where
  isOpenEmbedding := h.isOpenEmbedding.comp f.toHomeomorph.isOpenEmbedding
  isLocalDiffeomorph v :=
    (f.isLocalDiffeomorph v).comp (K := I) (P := M) (h.isLocalDiffeomorph (f v))
  orientation v := by
    obtain ⟨_, hv⟩ := PreservesOrientationAt.comp (h.preservesOrientationAt (f v)) (hf v)
      ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((f.isLocalDiffeomorph v).mdifferentiableAt (by simp))
    exact (hv _).1 (isPositiveFrame_single n v)

/-- An interior point is the centre of an embedded copy of `ℝⁿ` inside a chart. -/
theorem exists_isLocalDiffeomorph_univBall {x : M} (hx : I.IsInteriorPoint x) :
    ∃ i : EuclideanSpace ℝ (Fin n) → M,
      IsOpenEmbedding i ∧ IsLocalDiffeomorph (𝓡 n) I ∞ i ∧ i 0 = x := by
  set e := extChartAt I x with he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx))
  let b := OpenPartialHomeomorph.univBall (e x) r
  have hsrc : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have htgt : b.target = ball (e x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hbs : ∀ v, b v ∈ ball (e x) r := fun v => htgt ▸ b.map_source (by simp [hsrc])
  have hto : ContMDiff (𝓡 n) I ∞ fun v => e.symm (b v) :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff
      (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff fun v => hball (hbs v)
  have hopen : IsOpen (e.source ∩ e ⁻¹' ball (e x) r) :=
    isOpen_extChartAt_preimage' x isOpen_ball
  let Φ : PartialDiffeomorph (𝓡 n) I (EuclideanSpace ℝ (Fin n)) M ∞ :=
    { toFun := fun v => e.symm (b v)
      invFun := fun y => b.symm (e y)
      source := univ
      target := e.source ∩ e ⁻¹' ball (e x) r
      map_source' := fun v _ => ⟨e.map_target (hball (hbs v)), by
        rw [mem_preimage, e.right_inv (hball (hbs v))]; exact hbs v⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => by
        show b.symm (e (e.symm (b v))) = v
        rw [e.right_inv (hball (hbs v))]
        exact b.left_inv (by simp [hsrc])
      right_inv' := fun y hy => by
        show e.symm (b (b.symm (e y))) = y
        rw [b.right_inv (htgt.symm ▸ hy.2), e.left_inv hy.1]
      open_source := isOpen_univ
      open_target := hopen
      contMDiffOn_toFun := hto.contMDiffOn
      contMDiffOn_invFun :=
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn).comp
          ((contMDiffOn_extChartAt (x := x)).mono fun y hy => by
            rw [← extChartAt_source I]; exact hy.1) fun y hy => hy.2 }
  have hl : IsLocalDiffeomorph (𝓡 n) I ∞ fun v => e.symm (b v) := fun v =>
    ⟨Φ, mem_univ v, fun _ _ => rfl⟩
  refine ⟨_, .of_continuous_injective_isOpenMap hto.continuous (fun v w hvw => ?_) hl.isOpenMap,
    hl, ?_⟩
  · exact Φ.injOn (mem_univ v) (mem_univ w) hvw
  · show e.symm (b 0) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact e.left_inv (mem_extChartAt_source x)

/-- The reflection carries the standard orientation to the opposite one. -/
theorem isOrientationPreserving_reflect (m : ℕ) :
    IsOrientationPreserving (standardOrientation (m + 1)) (-standardOrientation (m + 1))
      (reflect m) := fun v => by
  have hd : differential (𝓡 (m + 1)) (𝓡 (m + 1)) (reflect m) v =
      ((reflect m).toContinuousLinearEquiv : V m →L[ℝ] V m) :=
    differential_linear ((reflect m).toContinuousLinearEquiv : V m →L[ℝ] V m) v
  rw [hd]
  refine (preservesOrientation_or_neg (reflect m).bijective (euclideanOrientation (m + 1))
    (euclideanOrientation (m + 1))).resolve_left fun h => ?_
  have h' := (preservesOrientation_self_iff_det_pos
    (reflect m).toLinearEquiv.toLinearMap (euclideanOrientation (m + 1))).1 h
  rw [det_reflect] at h'
  linarith

/-- Every interior point is the centre of an oriented disc. -/
theorem exists_isOrientedDisc {m : ℕ} {I : ModelWithCorners ℝ (V m) H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (o : ManifoldOrientation I M)
    {x : M} (hx : I.IsInteriorPoint x) : ∃ i : V m → M, IsOrientedDisc o i ∧ i 0 = x := by
  obtain ⟨i, he, hl, h0⟩ := exists_isLocalDiffeomorph_univBall hx
  have hall : ∀ o' : ManifoldOrientation I M,
      PreservesOrientationAt (standardOrientation (m + 1)) o' i 0 →
      IsOrientationPreserving (standardOrientation (m + 1)) o' i := fun o' h v =>
    h.of_isPreconnected isPreconnected_univ (fun y _ => (hl y).contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (hl y) (by simp)) (mem_univ 0) (mem_univ v)
  rcases preservesOrientationAt_or_neg (o := standardOrientation (m + 1)) (o' := o)
    (bijective_differential (hl 0) (by simp)) with h | h
  · exact ⟨i, .of_isOrientationPreserving he hl (hall o h), h0⟩
  · have hr := (reflect m).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
    refine ⟨i ∘ reflect m, .of_isOrientationPreserving
      (he.comp (reflect m).toHomeomorph.isOpenEmbedding)
      (fun v => (hr v).comp (K := I) (P := M) (hl (reflect m v))) fun v => ?_,
      by simpa using h0⟩
    exact PreservesOrientationAt.comp (o' := -standardOrientation (m + 1))
      (preservesOrientationAt_neg_left_iff.2 (hall (-o) h (reflect m v)))
      (isOrientationPreserving_reflect m v) ((hl _).mdifferentiableAt (by simp))
      ((hr v).mdifferentiableAt (by simp))

end Canon
