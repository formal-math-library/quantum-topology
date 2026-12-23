import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linearise
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelIndex
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The index of the singular field of a triangulation of a three-manifold

Read in space through a local diffeomorphism, the singular field of a smooth triangulation has at
the barycentre of a simplex the parity of the dimension of the simplex as index, whatever the
orientation of the diffeomorphism. Its negative has the opposite index, the dimension being odd.

## Main results

* `Canon.SmoothTriangulation.fieldIndex_pullVector_stiefelField`
* `Canon.SmoothTriangulation.fieldIndex_pullVector_neg_stiefelField`
-/

noncomputable section

open Set Filter Topology Asymptotics
open scoped Manifold ContDiff

namespace Canon.SmoothTriangulation

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [Nonempty M] (T : SmoothTriangulation 3 M)
  {f : EuclideanSpace ℝ (Fin 3) → M} {x : EuclideanSpace ℝ (Fin 3)}
  {s : Finset (Fin T.numVertices)}

omit [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
/-- Being a local diffeomorphism is an open condition. -/
theorem eventually_isLocalDiffeomorphAt (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) :
    ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y ∧ (f y = f x → y = x) := by
  obtain ⟨Φ, hx, he⟩ := hf
  filter_upwards [Φ.open_source.mem_nhds hx] with y hy
  exact ⟨⟨Φ, hy, he⟩, fun h => Φ.toPartialEquiv.injOn hy hx ((he hy).symm.trans (h.trans (he hx)))⟩

/-- The linear map negating a plane and fixing its orthogonal complement has the parity of the
dimension as determinant. -/
theorem det_id_sub_two_starProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Submodule ℝ E) :
    (ContinuousLinearMap.id ℝ E - (2 : ℝ) • P.starProjection).det =
      (-1) ^ Module.finrank ℝ P := by
  have h : ((ContinuousLinearMap.id ℝ E - (2 : ℝ) • P.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      Pᗮ.reflection.toLinearMap := by
    ext y
    simp [Submodule.reflection_apply, two_smul]
    abel
  rw [ContinuousLinearMap.det, h, Submodule.det_reflection, Submodule.orthogonal_orthogonal]

/-- Read in space next to a barycentre, the singular field is joined to a field with linear part
conjugate to the reflection in the plane of the simplex. -/
theorem exists_linearisation_pullVector (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hs : s ∈ T.complex.faces) (hx : f x = T.extend (simplexBarycentre s)) :
    ∃ (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
        (L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))),
          L.det = (-1) ^ (s.card - 1) ∧
      (∀ᶠ y in 𝓝 x, ContinuousAt g y) ∧
      (fun y => g y - L (y - x)) =o[𝓝 x] (fun y => y - x) ∧
      ∀ᶠ y in 𝓝[≠] x, ∀ a ∈ Icc (0 : ℝ) 1,
        (1 - a) • pullVector f T.stiefelField y + a • g y ≠ 0 := by
  set p := T.extend (simplexBarycentre s)
  set φ := extChartAt (𝓡 3) p
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _) p
  set P := T.chartPlane s
  set R := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - (2 : ℝ) • P.starProjection
  set F : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := φ ∘ f
  have hloc := eventually_isLocalDiffeomorphAt hf
  have htend : Tendsto f (𝓝 x) (𝓝 p) := hx ▸ hf.contMDiffAt.continuousAt
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source :=
    htend.eventually ((chartAt (EuclideanSpace ℝ (Fin 3)) p).open_source.mem_nhds
        (mem_chart_source _ p))
  have hFy : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y → f y ∈
      (chartAt (EuclideanSpace ℝ (Fin 3)) p).source →
      ContDiffAt ℝ 1 F y ∧ (fderiv ℝ F y).IsInvertible ∧
      ∀ v : (EuclideanSpace ℝ (Fin 3)), fderiv ℝ F y v =
        e.continuousLinearMapAt ℝ (f y) (differential (𝓡 3) (𝓡 3) f y v) := by
    intro y hy hys
    have hd : HasFDerivAt F
        ((e.continuousLinearMapAt ℝ (f y)).comp (differential (𝓡 3) (𝓡 3) f y)) y := by
      have h := ((hasMFDerivAt_extChartAt (I := 𝓡 3) hys).comp y
        (hy.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
      refine h.congr_fderiv (congrArg
        (fun A : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) => A.comp
            (differential (𝓡 3) (𝓡 3) f y)) ?_)
      exact ((TangentBundle.continuousLinearMapAt_trivializationAt hys).trans
        (hasMFDerivAt_extChartAt (I := 𝓡 3) hys).mfderiv).symm
    refine ⟨(contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' hys).comp y hy.contMDiffAt)).of_le (by simp), ?_,
      fun v => by rw [hd.fderiv]; rfl⟩
    have hinj : Function.Injective (fderiv ℝ F y) := fun v w h => by
      rw [hd.fderiv] at h
      have h' := congrArg (e.symmL ℝ (f y)) h
      have hb : f y ∈ e.baseSet := hys
      exact (bijective_differential hy (by simp)).1
        ((e.symmL_continuousLinearMapAt (R := ℝ) hb _).symm.trans
          (h'.trans (e.symmL_continuousLinearMapAt (R := ℝ) hb _)))
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ F y).toLinearMap
      hinj).toContinuousLinearEquiv, by ext v; simp⟩
  obtain ⟨hF, ⟨D, hD⟩, -⟩ := hFy x hloc.self_of_nhds.1 hsrc.self_of_nhds
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 F y ∧ (fderiv ℝ F y).IsInvertible :=
    (hloc.and hsrc).mono fun y hy => ⟨(hFy y hy.1.1 hy.2).1, (hFy y hy.1.1 hy.2).2.1⟩
  set c : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))
      := fun y => (fderiv ℝ F y).inverse
  have hcc : ∀ y, ContDiffAt ℝ 1 F y → (fderiv ℝ F y).IsInvertible → ContinuousAt c y :=
    fun y hy hy' => (hy'.contDiffAt_map_inverse (n := 1)).continuousAt.comp
      (hy.continuousAt_fderiv one_ne_zero)
  refine ⟨fun y => c y (R (F y - F x)), (c x).comp (R.comp
      (D : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)))), ?_, ?_, ?_, ?_⟩
  · have : c x = D.symm := by simp [c, ← hD]
    rw [this, ← T.finrank_chartPlane hs, ← det_id_sub_two_starProjection]
    exact LinearMap.det_conj (R : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)))
        D.symm.toLinearEquiv
  · filter_upwards [hev] with y hy
    exact (hcc y hy.1 hy.2).clm_apply
      (R.continuous.continuousAt.comp (hy.1.continuousAt.sub continuousAt_const))
  · set h : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun y => y - x
    have hu : (fun y => R (F y - F x) - R (D (h y))) =o[𝓝 x] h := by
      have := (R.isBigO_comp _ _).trans_isLittleO
        (hF.differentiableAt (by simp)).hasFDerivAt.isLittleO
      simpa [← hD, h] using this
    have hcx := (hcc x hF ⟨D, hD⟩).tendsto
    have h1 : (fun y => c y (R (F y - F x) - R (D (h y)))) =o[𝓝 x] h := by
      refine (isBoundedBilinearMap_apply.isBigO_comp
        (g := c) (h := fun y => R (F y - F x) - R (D (h y)))).trans_isLittleO ?_
      refine isLittleO_norm_right.1 ?_
      simpa using (hcx.norm.isBigO_one ℝ).mul_isLittleO hu.norm_norm
    have h2 : (fun y => (c y - c x) (R (D (h y)))) =o[𝓝 x] h := by
      refine (isBoundedBilinearMap_apply.isBigO_comp
        (g := fun y => c y - c x) (h := fun y => R (D (h y)))).trans_isLittleO ?_
      refine isLittleO_norm_right.1 ?_
      have h0 : (fun y => ‖c y - c x‖) =o[𝓝 x] fun _ => (1 : ℝ) :=
        (isLittleO_one_iff ℝ).2 (by simpa using (hcx.sub_const (c x)).norm)
      simpa using h0.mul_isBigO ((R.comp (D : (EuclideanSpace ℝ (Fin 3)) →L[ℝ]
          (EuclideanSpace ℝ (Fin 3)))).isBigO_comp h (𝓝 x)).norm_norm
    refine (h1.add h2).congr_left fun y => ?_
    simp [h, map_sub]
    abel
  · have hne := htend.eventually (T.eventually_straightHomotopy_ne_zero hs P.starProjection
      (fun y => Submodule.starProjection_apply_mem _ y)
      fun _ hy => Submodule.starProjection_eq_self_iff.2 hy)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hne, hloc, hsrc] with y hy hyl hys hyx a ha h0
    obtain ⟨-, hinv, hap⟩ := hFy y hyl.1 hys
    refine hy (fun h => hyx (hyl.2 (h.trans hx.symm))) a ha ?_
    have h1 : fderiv ℝ F y (pullVector f T.stiefelField y) =
        e.continuousLinearMapAt ℝ (f y) (T.stiefelField (f y)) :=
      (hap _).trans (congrArg _ (differential_pullVector hyl.1))
    have h2 := congrArg (fderiv ℝ F y) h0
    rw [map_add, map_smul, map_smul, h1, hinv.self_apply_inverse, map_zero] at h2
    simpa [R, F, φ, hx] using h2

/-- Read in space, the singular field has no other zero next to a barycentre. -/
theorem eventually_pullVector_stiefelField_ne_zero
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hs : s ∈ T.complex.faces)
    (hx : f x = T.extend (simplexBarycentre s)) :
    ∀ᶠ y in 𝓝[≠] x, pullVector f T.stiefelField y ≠ 0 := by
  obtain ⟨g, L, -, -, -, h⟩ := T.exists_linearisation_pullVector hf hs hx
  exact h.mono fun y hy => by simpa using hy 0 (left_mem_Icc.2 zero_le_one)

/-- Read in space, the singular field is continuous next to a point of local diffeomorphism. -/
theorem eventually_continuousAt_pullVector_stiefelField
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (pullVector f T.stiefelField) y :=
  (eventually_isLocalDiffeomorphAt hf).mono fun _ hy =>
    continuousAt_pullVector hy.1 T.continuous_stiefelField

/-- At the barycentre of a simplex the index of the singular field read in space is the parity of
the dimension of the simplex. -/
theorem fieldIndex_pullVector_stiefelField (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hs : s ∈ T.complex.faces) (hx : f x = T.extend (simplexBarycentre s)) :
    fieldIndex (pullVector f T.stiefelField) x = (-1) ^ (s.card - 1) := by
  obtain ⟨g, L, hdet, hg, ho, hne⟩ := T.exists_linearisation_pullVector hf hs hx
  rw [fieldIndex_eq_of_eventually_ne_zero (T.eventually_continuousAt_pullVector_stiefelField hf)
      hg hne, fieldIndex_eq_sign_det (by rw [hdet]; exact pow_ne_zero _ (by norm_num)) hg ho, hdet]
  rcases Nat.even_or_odd (s.card - 1) with h | h <;> simp [h.neg_one_pow]

/-- At the barycentre of a simplex the index of the negative of the singular field read in space
is minus the parity of the dimension of the simplex. -/
theorem fieldIndex_pullVector_neg_stiefelField (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hs : s ∈ T.complex.faces) (hx : f x = T.extend (simplexBarycentre s)) :
    fieldIndex (pullVector f fun q => -T.stiefelField q) x = -(-1) ^ (s.card - 1) := by
  have h : (pullVector f fun q => -T.stiefelField q) = -pullVector f T.stiefelField :=
    funext fun y => map_neg (differential (𝓡 3) (𝓡 3) f y).inverse _
  rw [h, fieldIndex_neg (T.eventually_continuousAt_pullVector_stiefelField hf)
    (T.eventually_pullVector_stiefelField_ne_zero hf hs hx),
    T.fieldIndex_pullVector_stiefelField hf hs hx]

end Canon.SmoothTriangulation

end
