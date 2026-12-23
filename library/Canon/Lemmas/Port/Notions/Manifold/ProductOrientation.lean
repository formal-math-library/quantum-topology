import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Orientations of products

The product of two oriented vector spaces, and of two oriented manifolds, is oriented by putting
a positive frame of the first factor before a positive frame of the second.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Port

section Linear

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

variable (E F) in
/-- The indices of frames of `E × F`, split into those of `E` and those of `F`. -/
def prodFrameEquiv : Fin (finrank ℝ E) ⊕ Fin (finrank ℝ F) ≃ Fin (finrank ℝ (E × F)) :=
  finSumFinEquiv.trans (finCongr finrank_prod.symm)

/-- The frame of `E × F` made of a frame of `E` followed by a frame of `F`. -/
def prodFrame (v : Fin (finrank ℝ E) → E) (w : Fin (finrank ℝ F) → F) :
    Fin (finrank ℝ (E × F)) → E × F :=
  Sum.elim (fun i => (v i, 0)) (fun j => (0, w j)) ∘ (prodFrameEquiv E F).symm

/-- The top form on `E × F` whose value on a frame `prodFrame v w` is `f v * g w`. -/
def prodForm (f : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ) (g : F [⋀^Fin (finrank ℝ F)]→ₗ[ℝ] ℝ) :
    (E × F) [⋀^Fin (finrank ℝ (E × F))]→ₗ[ℝ] ℝ :=
  (f (finBasis ℝ E) * g (finBasis ℝ F)) •
    (((finBasis ℝ E).prod (finBasis ℝ F)).reindex (prodFrameEquiv E F)).det

theorem prodForm_apply (f : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ)
    (g : F [⋀^Fin (finrank ℝ F)]→ₗ[ℝ] ℝ) (v : Fin (finrank ℝ E) → E)
    (w : Fin (finrank ℝ F) → F) : prodForm f g (prodFrame v w) = f v * g w := by
  have hdet : ((finBasis ℝ E).prod (finBasis ℝ F)).det
      (Sum.elim (fun i => (v i, 0)) fun j => (0, w j)) =
      (finBasis ℝ E).det v * (finBasis ℝ F).det w := by
    have hm : ((finBasis ℝ E).prod (finBasis ℝ F)).toMatrix
        (Sum.elim (fun i => (v i, 0)) fun j => (0, w j)) =
        Matrix.fromBlocks ((finBasis ℝ E).toMatrix v) 0 0 ((finBasis ℝ F).toMatrix w) := by
      ext (i | i) (j | j) <;> simp [Basis.toMatrix_apply]
    rw [Basis.det_apply, hm, Matrix.det_fromBlocks_zero₁₂]
    rfl
  have hf : f v = f (finBasis ℝ E) * (finBasis ℝ E).det v := by
    conv_lhs => rw [f.eq_smul_basis_det (finBasis ℝ E)]
    simp
  have hg : g w = g (finBasis ℝ F) * (finBasis ℝ F).det w := by
    conv_lhs => rw [g.eq_smul_basis_det (finBasis ℝ F)]
    simp
  rw [prodForm, AlternatingMap.smul_apply, Basis.det_reindex, prodFrame, Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id, hdet, hf, hg, smul_eq_mul]
  ring

theorem prodForm_ne_zero {f : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ}
    {g : F [⋀^Fin (finrank ℝ F)]→ₗ[ℝ] ℝ} (hf : f ≠ 0) (hg : g ≠ 0) : prodForm f g ≠ 0 := by
  intro h
  have := prodForm_apply f g (finBasis ℝ E) (finBasis ℝ F)
  rw [h, AlternatingMap.zero_apply] at this
  exact mul_ne_zero ((f.map_basis_ne_zero_iff _).2 hf) ((g.map_basis_ne_zero_iff _).2 hg) this.symm

/-- The product of two orientations: a positive frame of the first space followed by a positive
frame of the second is positive.

-/
def prodOrientation (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (o' : Orientation ℝ F (Fin (finrank ℝ F))) :
    Orientation ℝ (E × F) (Fin (finrank ℝ (E × F))) :=
  rayOfNeZero ℝ (prodForm o.someVector o'.someVector)
    (prodForm_ne_zero o.someVector_ne_zero o'.someVector_ne_zero)

/-- A frame made of two frames is positive for the product exactly when both are positive or both
are negative. -/
theorem isPositiveFrame_prodOrientation_iff (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (o' : Orientation ℝ F (Fin (finrank ℝ F))) (v : Fin (finrank ℝ E) → E)
    (w : Fin (finrank ℝ F) → F) :
    IsPositiveFrame (prodOrientation o o') (prodFrame v w) ↔
      IsPositiveFrame o v ∧ IsPositiveFrame o' w ∨
        IsPositiveFrame (-o) v ∧ IsPositiveFrame (-o') w := by
  have ho : o = rayOfNeZero ℝ o.someVector o.someVector_ne_zero := o.someVector_ray.symm
  have ho' : o' = rayOfNeZero ℝ o'.someVector o'.someVector_ne_zero := o'.someVector_ray.symm
  conv_rhs => rw [ho, ho']
  rw [prodOrientation, isPositiveFrame_rayOfNeZero, prodForm_apply, isPositiveFrame_rayOfNeZero,
    isPositiveFrame_rayOfNeZero, isPositiveFrame_neg_rayOfNeZero,
    isPositiveFrame_neg_rayOfNeZero, mul_pos_iff]

theorem prodOrientation_rayOfNeZero {f : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ}
    {g : F [⋀^Fin (finrank ℝ F)]→ₗ[ℝ] ℝ} (hf : f ≠ 0) (hg : g ≠ 0) :
    prodOrientation (rayOfNeZero ℝ f hf) (rayOfNeZero ℝ g hg) =
      rayOfNeZero ℝ (prodForm f g) (prodForm_ne_zero hf hg) := by
  obtain ⟨r, hr, hrf⟩ := ((ray_eq_iff (Module.Ray.someVector_ne_zero _) hf).1
    (Module.Ray.someVector_ray (rayOfNeZero ℝ f hf))).exists_pos_left
      (Module.Ray.someVector_ne_zero _) hf
  obtain ⟨t, ht, htg⟩ := ((ray_eq_iff (Module.Ray.someVector_ne_zero _) hg).1
    (Module.Ray.someVector_ray (rayOfNeZero ℝ g hg))).exists_pos_left
      (Module.Ray.someVector_ne_zero _) hg
  rw [prodOrientation, ray_eq_iff]
  refine Or.inr (Or.inr ⟨r * t, 1, mul_pos hr ht, one_pos, ?_⟩)
  conv_rhs => rw [one_smul, prodForm, ← hrf, ← htg]
  rw [prodForm, smul_smul]
  congr 1
  simp only [AlternatingMap.smul_apply, smul_eq_mul]
  ring

theorem prodOrientation_neg_right (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (o' : Orientation ℝ F (Fin (finrank ℝ F))) :
    prodOrientation o (-o') = -prodOrientation o o' := by
  induction o using Module.Ray.ind with | h f hf =>
  induction o' using Module.Ray.ind with | h g hg =>
  simp only [neg_rayOfNeZero, prodOrientation_rayOfNeZero]
  congr 1
  ext v
  simp [prodForm]

theorem prodOrientation_neg_left (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (o' : Orientation ℝ F (Fin (finrank ℝ F))) :
    prodOrientation (-o) o' = -prodOrientation o o' := by
  induction o using Module.Ray.ind with | h f hf =>
  induction o' using Module.Ray.ind with | h g hg =>
  simp only [neg_rayOfNeZero, prodOrientation_rayOfNeZero]
  congr 1
  ext v
  simp [prodForm]

/-- A product of maps preserving orientations preserves the product orientations. -/
theorem PreservesOrientation.prodMap {E' F' : Type*} [AddCommGroup E'] [Module ℝ E']
    [FiniteDimensional ℝ E'] [AddCommGroup F'] [Module ℝ F'] [FiniteDimensional ℝ F']
    {A : E →ₗ[ℝ] E'} {B : F →ₗ[ℝ] F'} {o : Orientation ℝ E (Fin (finrank ℝ E))}
    {p : Orientation ℝ E' (Fin (finrank ℝ E'))} {o' : Orientation ℝ F (Fin (finrank ℝ F))}
    {p' : Orientation ℝ F' (Fin (finrank ℝ F'))}
    (hA : PreservesOrientation A o p) (hB : PreservesOrientation B o' p') :
    PreservesOrientation (A.prodMap B) (prodOrientation o o') (prodOrientation p p') := by
  have hE := hA.1
  have hF := hB.1
  have h : finrank ℝ (E' × F') = finrank ℝ (E × F) := by
    rw [finrank_prod, finrank_prod, hE, hF]
  rw [← o.someVector_ray, ← p.someVector_ray,
    preservesOrientation_rayOfNeZero_iff _ _ hE (finBasis ℝ E)] at hA
  rw [← o'.someVector_ray, ← p'.someVector_ray,
    preservesOrientation_rayOfNeZero_iff _ _ hF (finBasis ℝ F)] at hB
  let b := ((finBasis ℝ E).prod (finBasis ℝ F)).reindex (prodFrameEquiv E F)
  have hb : (b : Fin (finrank ℝ (E × F)) → E × F) = prodFrame (finBasis ℝ E) (finBasis ℝ F) := by
    funext i
    rw [prodFrame, Function.comp_apply, Basis.reindex_apply]
    rcases (prodFrameEquiv E F).symm i with j | j <;> simp
  have hAB : frameMap (A.prodMap B) h b =
      prodFrame (frameMap A hE (finBasis ℝ E)) (frameMap B hF (finBasis ℝ F)) := by
    funext i
    obtain ⟨s, rfl⟩ := (prodFrameEquiv E' F').surjective i
    have hi : Fin.cast h (prodFrameEquiv E' F' s) =
        prodFrameEquiv E F (s.map (Fin.cast hE) (Fin.cast hF)) := by
      rcases s with j | j <;> apply Fin.ext <;> simp [prodFrameEquiv, hE]
    rw [frameMap, hi, hb, prodFrame, prodFrame, Function.comp_apply, Function.comp_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases s with j | j <;> simp [frameMap]
  rw [prodOrientation, prodOrientation, preservesOrientation_rayOfNeZero_iff _ _ h b, hAB, hb,
    prodForm_apply, prodForm_apply]
  calc (0 : ℝ) < _ := mul_pos hA hB
    _ = _ := by ring

end Linear

namespace ManifoldOrientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The change of coordinates of a product is the product of the changes of coordinates. -/
theorem tangentCoordChange_prod {p q r : M × N}
    (hp : r.1 ∈ (chartAt H p.1).source ∧ r.2 ∈ (chartAt H' p.2).source)
    (hq : r.1 ∈ (chartAt H q.1).source ∧ r.2 ∈ (chartAt H' q.2).source) :
    tangentCoordChange (I.prod J) p q r =
      (tangentCoordChange I p.1 q.1 r.1).prodMap (tangentCoordChange J p.2 q.2 r.2) := by
  have h₁ : r.1 ∈ (extChartAt I p.1).source ∩ (extChartAt I q.1).source := by
    rw [extChartAt_source, extChartAt_source]; exact ⟨hp.1, hq.1⟩
  have h₂ : r.2 ∈ (extChartAt J p.2).source ∩ (extChartAt J q.2).source := by
    rw [extChartAt_source, extChartAt_source]; exact ⟨hp.2, hq.2⟩
  have h : r ∈ (extChartAt (I.prod J) p).source ∩ (extChartAt (I.prod J) q).source := by
    rw [extChartAt_prod, extChartAt_prod]
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  have hd := hasFDerivWithinAt_tangentCoordChange (I := I.prod J) h
  have he : extChartAt (I.prod J) p r = (extChartAt I p.1 r.1, extChartAt J p.2 r.2) := by
    rw [extChartAt_prod]; rfl
  have hc : (extChartAt (I.prod J) q ∘ (extChartAt (I.prod J) p).symm : E × F → E × F) =
      Prod.map (extChartAt I q.1 ∘ (extChartAt I p.1).symm)
        (extChartAt J q.2 ∘ (extChartAt J p.2).symm) := by
    rw [extChartAt_prod, extChartAt_prod]; rfl
  rw [hc, he, ModelWithCorners.range_prod] at hd
  have hd' : HasFDerivWithinAt (Prod.map (extChartAt I q.1 ∘ (extChartAt I p.1).symm)
      (extChartAt J q.2 ∘ (extChartAt J p.2).symm))
      ((tangentCoordChange I p.1 q.1 r.1).prodMap (tangentCoordChange J p.2 q.2 r.2))
      (range I ×ˢ range J) (extChartAt I p.1 r.1, extChartAt J p.2 r.2) :=
    ((hasFDerivWithinAt_tangentCoordChange h₁).comp
        (extChartAt I p.1 r.1, extChartAt J p.2 r.2) hasFDerivWithinAt_fst
        mapsTo_fst_prod).prodMk
      ((hasFDerivWithinAt_tangentCoordChange h₂).comp
        (extChartAt I p.1 r.1, extChartAt J p.2 r.2) hasFDerivWithinAt_snd mapsTo_snd_prod)
  exact ((I.uniqueDiffOn _
    (extChartAt_target_subset_range p.1 (PartialEquiv.map_source _ h₁.1))).prod
    (J.uniqueDiffOn _ (extChartAt_target_subset_range p.2 (PartialEquiv.map_source _ h₂.1)))).eq
    hd hd'

/-- The product of two oriented manifolds, oriented factor by factor, the first factor first.

-/
def prod (o : ManifoldOrientation I M) (o' : ManifoldOrientation J N) :
    ManifoldOrientation (I.prod J) (M × N) where
  orient p := prodOrientation (o.orient p.1) (o'.orient p.2)
  eventually_preserves p := by
    filter_upwards [continuous_fst.continuousAt.eventually
        ((o.eventually_preserves p.1).and ((chartAt H p.1).open_source.mem_nhds
          (mem_chart_source H p.1))),
      continuous_snd.continuousAt.eventually
        ((o'.eventually_preserves p.2).and ((chartAt H' p.2).open_source.mem_nhds
          (mem_chart_source H' p.2)))] with q h₁ h₂
    rw [tangentCoordChange_prod ⟨mem_chart_source H q.1, mem_chart_source H' q.2⟩ ⟨h₁.2, h₂.2⟩]
    exact h₁.1.prodMap h₂.1

@[simp]
theorem prod_orient (o : ManifoldOrientation I M) (o' : ManifoldOrientation J N) (p : M × N) :
    (o.prod o').orient p = prodOrientation (o.orient p.1) (o'.orient p.2) := rfl

/-- A product of orientation preserving maps preserves the product orientations. -/
theorem _root_.Port.IsOrientationPreserving.prodMap
    {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {G G' : Type*} [TopologicalSpace G] [TopologicalSpace G']
    {I' : ModelWithCorners ℝ E' G} {J' : ModelWithCorners ℝ F' G'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace G M'] [IsManifold I' 1 M']
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']
    {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N}
    {p : ManifoldOrientation I' M'} {p' : ManifoldOrientation J' N'}
    {f : M → M'} {g : N → N'} (hf : IsOrientationPreserving o p f)
    (hg : IsOrientationPreserving o' p' g) (hfd : MDifferentiable I I' f)
    (hgd : MDifferentiable J J' g) :
    IsOrientationPreserving (o.prod o') (p.prod p') (Prod.map f g) := fun x => by
  have hd : differential (I.prod J) (I'.prod J') (Prod.map f g) x =
      (differential I I' f x.1).prodMap (differential J J' g x.2) :=
    ((hfd x.1).hasMFDerivAt.prodMap (hgd x.2).hasMFDerivAt).mfderiv
  rw [hd]
  exact (hf x.1).prodMap (hg x.2)

end ManifoldOrientation

end Port
