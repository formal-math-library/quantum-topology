import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Simplex.Derivative
import Canon.Other.Proofs.Manifold.Torsion.StiefelField
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Continuity of the singular field of a smooth triangulation

On a closed simplex the derivative of a triangulation is continuous on the vectors parallel to the
simplex, and on the faces it is the derivative along the face. So the singular field of a smooth
triangulation is continuous.

## Main results

* `Canon.continuousOn_mfderivWithin_closedSimplex_apply`;
* `Canon.SmoothTriangulation.stiefelField_homeo`;
* `Canon.SmoothTriangulation.continuous_stiefelField`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]

omit [IsManifold (𝓡 n) 1 M] in
/-- On vectors parallel to a face the derivative within a simplex is that within the face. -/
theorem mfderivWithin_closedSimplex_apply_of_subset {f : (V → ℝ) → M} {s t : Finset V}
    (hst : s ⊆ t) {x : V → ℝ} (hx : x ∈ closedSimplex s)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, V → ℝ) (𝓡 n) f (closedSimplex t) x) {w : V → ℝ}
    (hw0 : ∑ v, w v = 0) (hws : ∀ v ∉ s, w v = 0) :
    mfderivWithin 𝓘(ℝ, V → ℝ) (𝓡 n) f (closedSimplex s) x w =
      mfderivWithin 𝓘(ℝ, V → ℝ) (𝓡 n) f (closedSimplex t) x w := by
  have h1 := (hf.mono (closedSimplex_mono hst)).hasMFDerivWithinAt.2
  have h2 := (hf.hasMFDerivWithinAt.mono (closedSimplex_mono hst)).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2
  exact hasFDerivWithinAt_closedSimplex_unique hx h1 h2 hw0 hws

/-- A `C¹` map on a closed simplex carries continuous families of vectors parallel to the simplex
to continuous families of tangent vectors. -/
theorem continuousOn_mfderivWithin_closedSimplex_apply {f : (V → ℝ) → M} {t : Finset V}
    (hf : ContMDiffOn 𝓘(ℝ, V → ℝ) (𝓡 n) 1 f (closedSimplex t)) {α : Type*} [TopologicalSpace α]
    {A : Set α} {g W : α → V → ℝ} (hg : ContinuousOn g A) (hgt : MapsTo g A (closedSimplex t))
    (hW : ContinuousOn W A) (hW0 : ∀ a ∈ A, ∑ v, W a v = 0) (hWt : ∀ a ∈ A, ∀ v ∉ t, W a v = 0) :
    ContinuousOn (fun a => (⟨f (g a),
      mfderivWithin 𝓘(ℝ, V → ℝ) (𝓡 n) f (closedSimplex t) (g a) (W a)⟩ :
        TangentBundle (𝓡 n) M)) A := by
  intro a₀ ha₀
  have hx₀ := hgt ha₀
  refine (FiberBundle.continuousWithinAt_totalSpace _ _).2
    ⟨(hf.continuousOn.comp hg hgt) a₀ ha₀, ?_⟩
  obtain ⟨-, h1⟩ := contMDiffWithinAt_iff.1 (hf (g a₀) hx₀)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ, Function.comp_id] at h1
  obtain ⟨u, hu, -, f', hf', hc'⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := (0 : WithTop ℕ∞)) (by simp)).1
      (by rwa [zero_add])
  rw [insert_eq_of_mem hx₀] at hu
  have hcont : ContinuousWithinAt (fun a => f' (g a) (W a)) A a₀ :=
    ((hc'.continuousWithinAt.mono_of_mem_nhdsWithin hu).comp (hg a₀ ha₀) hgt).clm_apply
      (hW a₀ ha₀)
  refine hcont.congr_of_eventuallyEq_of_mem ?_ ha₀
  filter_upwards [self_mem_nhdsWithin, ((hg a₀ ha₀).tendsto_nhdsWithin hgt).eventually
      (eventually_eventually_nhdsWithin.2 hu),
    ((hf.continuousOn.comp hg hgt) a₀ ha₀).preimage_mem_nhdsWithin
      ((chartAt (EuclideanSpace ℝ (Fin n)) (f (g a₀))).open_source.mem_nhds
        (mem_chart_source _ (f (g a₀))))] with a ha hux hfx'
  have hfx : f (g a) ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (f (g a₀))).source := hfx'
  have hx := hgt ha
  have hD := ((hf (g a) hx).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have h2 := ((hasMFDerivAt_extChartAt (I := 𝓡 n) hfx).comp_hasMFDerivWithinAt (g a) hD
    ).hasFDerivWithinAt
  have h3 := (hf' (g a) (mem_of_mem_nhdsWithin hx hux)).mono_of_mem_nhdsWithin hux
  have key := hasFDerivWithinAt_closedSimplex_unique hx h2 h3 (hW0 a ha) (hWt a ha)
  refine Eq.trans ?_ key
  show (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) (f (g a₀))
    ⟨f (g a), _⟩).2 =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) (f (g a₀))) (f (g a)) _
  rw [← (hasMFDerivAt_extChartAt (I := 𝓡 n) hfx).mfderiv,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hfx]
  exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by exact hfx) _).symm

omit [DecidableEq V] in
/-- The field of a simplex is parallel to the hyperplane of the simplices. -/
theorem sum_simplexField_eq_zero {t : Finset V} {x : V → ℝ} (hx : x ∈ closedSimplex t) :
    ∑ v, simplexField x v = 0 := by
  simp only [simplexField, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hx.1.2, one_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun v _ => pow_two _

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T : SmoothTriangulation n M)

/-- The singular field at a point of a closed simplex is the image of the field of the simplex. -/
theorem stiefelField_homeo {t : Finset (Fin T.numVertices)} (ht : t ∈ T.complex.faces)
    (x : geometricRealization T.complex) (hx : (x : Fin T.numVertices → ℝ) ∈ closedSimplex t) :
    T.stiefelField (T.homeo x) = mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
      (closedSimplex t) x (simplexField x) := by
  classical
  rw [stiefelField, Homeomorph.symm_apply_apply]
  set s := Finset.univ.filter fun v => (x : Fin T.numVertices → ℝ) v ≠ 0
  have hst : s ⊆ t := fun v hv => by
    by_contra h
    exact (by simpa [s] using hv : (x : Fin T.numVertices → ℝ) v ≠ 0) (hx.2 v h)
  have hxs : (x : Fin T.numVertices → ℝ) ∈ closedSimplex s :=
    ⟨hx.1, fun v hv => by simpa [s] using hv⟩
  refine mfderivWithin_closedSimplex_apply_of_subset hst hxs
    ((T.contMDiffOn t ht x hx).mdifferentiableWithinAt one_ne_zero) (sum_simplexField_eq_zero hxs)
    fun v hv => ?_
  simp [simplexField, hxs.2 v hv]

/-- The singular field of a smooth triangulation is continuous. -/
theorem continuous_stiefelField :
    Continuous fun p => (⟨p, T.stiefelField p⟩ : TangentBundle (𝓡 n) M) := by
  refine (locallyFinite_of_finite fun t : {t // t ∈ T.complex.faces} => T.simplex t).continuous
    ?_ (fun t => ?_) fun t => ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 (T.homeo.symm p).2
    exact mem_iUnion.2 ⟨⟨t, ht⟩, _, hx, T.homeo.apply_symm_apply p⟩
  · exact T.homeo.isClosedMap _ ((isClosed_closedSimplex _).preimage continuous_subtype_val)
  · obtain ⟨t, ht⟩ := t
    have hm : MapsTo (fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)) (T.simplex t)
        (closedSimplex t) := by
      rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    refine (continuousOn_mfderivWithin_closedSimplex_apply (T.contMDiffOn t ht)
      (g := fun p => (T.homeo.symm p : Fin T.numVertices → ℝ))
      (W := fun p => simplexField (T.homeo.symm p : Fin T.numVertices → ℝ))
      (continuous_subtype_val.comp T.homeo.symm.continuous).continuousOn hm ?_
      (fun p hp => sum_simplexField_eq_zero (hm hp)) fun p hp v hv => ?_).congr ?_
    · refine ((continuous_pi fun i => ?_ : Continuous simplexField).comp
        (continuous_subtype_val.comp T.homeo.symm.continuous)).continuousOn
      simp only [simplexField]; fun_prop
    · simp [simplexField, (hm hp).2 v hv]
    · rintro _ ⟨x, hx, rfl⟩
      have e : ((T.homeo.symm (T.homeo x) : geometricRealization T.complex) :
          Fin T.numVertices → ℝ) = x := congrArg Subtype.val (T.homeo.symm_apply_apply x)
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · show T.homeo x = T.extend (T.homeo.symm (T.homeo x) : geometricRealization T.complex).1
        rw [e, T.extend_apply]
      · show T.stiefelField (T.homeo x) = mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend
          (closedSimplex t) (T.homeo.symm (T.homeo x) : geometricRealization T.complex).1
          (simplexField (T.homeo.symm (T.homeo x) : geometricRealization T.complex).1)
        rw [e]
        exact T.stiefelField_homeo ht x hx

end SmoothTriangulation

end Canon
