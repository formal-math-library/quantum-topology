/-
Properly embedded submanifolds cross the boundary transversally.
-/
import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.Manifold.HalfLineDerivative
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.InwardSpeed
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Transversality to the boundary

Mathlib's immersions are linear in charts, so a properly embedded submanifold meets the boundary of
the ambient manifold transversally.  A map which is pushed inwards also does.

## Main results

* `Manifold.IsProperlyEmbedded.exists_mfderiv_apply_ne_zero`: properly embedded submanifolds.
* `Manifold.mfderiv_push_apply_zero`: the differential of a map which is pushed inwards.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

/-- At a point where a real function is least, its differential is not negative on the vectors which
point inwards. -/
theorem mfderiv_apply_nonneg_of_forall_le {g : M → ℝ} {p : M}
    (hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) g p) (hmin : ∀ q, g p ≤ g q)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 ≤ w 0) :
    0 ≤ @id ℝ (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g p w) := by
  have hm : IsLocalMinOn (writtenInExtChartAt (𝓡∂ n) 𝓘(ℝ, ℝ) p g) (range (𝓡∂ n))
      (extChartAt (𝓡∂ n) p p) := Eventually.of_forall fun z => by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, comp_apply, extChartAt_to_inv]
    exact hmin _
  refine hm.hasFDerivWithinAt_nonneg hg.hasMFDerivAt.2 (mem_posTangentConeAt_of_segment_subset
    ((𝓡∂ n).convex_range.segment_subset (extChartAt_target_subset_range p
      (mem_extChartAt_target p)) ?_))
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact add_nonneg (zero_le_extChartAt_apply_zero _ _) hw

/-- At a point where a real function is least, its differential vanishes on the vectors tangent to
the boundary. -/
theorem mfderiv_apply_eq_zero_of_forall_le {g : M → ℝ} {p : M}
    (hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) g p) (hmin : ∀ q, g p ≤ g q)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w 0 = 0) : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g p w = 0 := by
  have key : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, 0 ≤ L w → 0 ≤ L (-w) → L w = 0 :=
    fun L h1 h2 => le_antisymm (neg_nonneg.1 (map_neg L w ▸ h2)) h1
  exact key _ (mfderiv_apply_nonneg_of_forall_le hg hmin hw.ge)
    (mfderiv_apply_nonneg_of_forall_le hg hmin (by rw [PiLp.neg_apply, hw, neg_zero]))

/-- At a point where a real function is least and has a differential different from zero, it grows
in the direction of the inward normal vector. -/
theorem mfderiv_single_pos_of_forall_le {g : M → ℝ} {p : M}
    (hg : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) g p) (hmin : ∀ q, g p ≤ g q)
    (hne : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g p ≠ 0) :
    0 < @id ℝ (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) g p (EuclideanSpace.single 0 1)) := by
  refine lt_of_le_of_ne (mfderiv_apply_nonneg_of_forall_le hg hmin (by simp)) fun h => hne ?_
  have key : ∀ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, L (EuclideanSpace.single 0 1) = 0 →
      (∀ w : EuclideanSpace ℝ (Fin n), w 0 = 0 → L w = 0) → L = 0 := fun L h1 h2 => by
    ext1 w
    have h3 := h2 (w - w 0 • EuclideanSpace.single 0 1) (by simp)
    rwa [map_sub, map_smul, h1, smul_zero, sub_zero] at h3
  exact key _ h.symm fun w hw => mfderiv_apply_eq_zero_of_forall_le hg hmin hw

/-- **A properly embedded submanifold is transverse to the boundary.**  At a boundary point of the
submanifold the differential of the inclusion has a value which is not tangent to the boundary, if
the boundary points are not a neighbourhood of it. -/
theorem IsProperlyEmbedded.exists_mfderiv_apply_ne_zero [IsManifold (𝓡∂ n) ∞ M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [IsManifold I ∞ A] {f : A → M} (hf : IsProperlyEmbedded I (𝓡∂ n) f) {x : A}
    (hx : I.IsBoundaryPoint x) (hd : I.boundary A ∉ 𝓝 x) :
    ∃ v, @id (EuclideanSpace ℝ (Fin n)) (mfderiv I (𝓡∂ n) f x v) 0 ≠ 0 := by
  by_contra! hv
  obtain ⟨F, _, _, h⟩ := hf.isSmoothEmbedding.isImmersion.isImmersionAt x
  set φ := h.domChart with hφ
  set ψ := h.codChart with hψ
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  have hψb : ∀ q ∈ ψ.source, (𝓡∂ n).IsBoundaryPoint q ↔ (ψ q).1 0 = 0 := fun q hq => by
    have h1 : IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ ψ q :=
      ⟨{ toPartialEquiv := ψ.toPartialEquiv
         open_source := ψ.open_source
         open_target := ψ.open_target
         contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
         contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas },
        hq, fun _ _ => rfl⟩
    rw [h1.isBoundaryPoint_iff (by simp)]
    exact mem_boundary_euclideanHalfSpace_iff (ψ q)
  have hb : ∀ y, (𝓡∂ n).IsBoundaryPoint (f y) ↔ I.IsBoundaryPoint y := fun y =>
    Set.ext_iff.1 hf.preimage_boundary y
  let ι : E →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin n)).comp
    ((h.equiv : (E × F) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp (ContinuousLinearMap.inl ℝ E F))
  have hι : ∀ y ∈ φ.source, (ψ (f y)).1 0 = ι (φ.extend I y) := fun y hy => by
    have h1 := h.writtenInCharts ((φ.extend I).map_source (by rwa [φ.extend_source]))
    have h2 : h.domChart.symm (φ y) = y := φ.left_inv hy
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_coe,
      ModelWithCorners.left_inv, h2] at h1
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) => z 0) h1
  have hφd : φ.MDifferentiable I I :=
    ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by simp) h.domChart_mem_maximalAtlas) hy).mdifferentiableWithinAt,
      fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
      (by simp) h.domChart_mem_maximalAtlas) hy).mdifferentiableWithinAt⟩
  have hψs : ContMDiffAt (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ (fun q => (ψ q).1 0) (f x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contMDiff.contMDiffAt.comp (f x)
      ((ψ.contMDiffOn_extend h.codChart_mem_maximalAtlas).contMDiffAt
        (ψ.open_source.mem_nhds h.mem_codChart_source))
  have hfd : MDifferentiableAt I (𝓡∂ n) f x := h.contMDiffAt.mdifferentiableAt (by simp)
  have hz : ∀ z, ι z = 0 := fun z => by
    obtain ⟨v, rfl⟩ := hφd.mfderiv_surjective hxφ z
    have h1 : mfderiv I 𝓘(ℝ, ℝ) ((fun q => (ψ q).1 0) ∘ f) x v = 0 := by
      rw [mfderiv_comp x (hψs.mdifferentiableAt (by simp)) hfd]
      refine mfderiv_apply_eq_zero_of_forall_le (hψs.mdifferentiableAt (by simp)) (fun q => ?_)
        (hv v)
      rw [(hψb _ h.mem_codChart_source).1 ((hb x).2 hx)]
      exact (ψ q).2
    have h2 : ((fun q => (ψ q).1 0) ∘ f) =ᶠ[𝓝 x] ι ∘ (I ∘ φ) := by
      filter_upwards [φ.open_source.mem_nhds hxφ] with y hy using hι y hy
    have h3 := ι.hasFDerivAt.hasMFDerivAt.comp x
      (I.hasMFDerivAt.comp x (hφd.mdifferentiableAt hxφ).hasMFDerivAt)
    exact (DFunLike.congr_fun (h2.mfderiv_eq.trans h3.mfderiv) v).symm.trans h1
  refine hd (mem_of_superset (φ.open_source.mem_nhds hxφ) fun y hy => (hb y).1 ?_)
  rw [hψb _ (h.source_subset_preimage_source hy), hι y hy, hz]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- If the points `f y` are pushed inwards for the times `a y ≥ 0`, then where the time is zero the
first coordinate of the differential is that of `f` plus the speed of the push times the
differential of `a`. -/
theorem mfderiv_push_apply_zero {Ψ : EuclideanHalfSpace 1 × M → M} {f : F → M} {a : F → ℝ} {x : F}
    (hΨ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (halfLineMk 0, f x))
    (hΨ0 : ∀ y, Ψ (halfLineMk 0, y) = y) (hf : MDifferentiableAt I (𝓡∂ n) f x)
    (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a x) (ha0 : ∀ y, 0 ≤ a y) (hax : a x = 0) (v : E) :
    @id (EuclideanSpace ℝ (Fin n)) (mfderiv I (𝓡∂ n) (fun y => Ψ (halfLineMk (a y), f y)) x v) 0 =
      @id ℝ (mfderiv I 𝓘(ℝ, ℝ) a x v) * normalSpeed n Ψ (f x) +
        @id (EuclideanSpace ℝ (Fin n)) (mfderiv I (𝓡∂ n) f x v) 0 := by
  have h1 := hasMFDerivWithinAt_univ.1 ((hasMFDerivWithinAt_halfLineMk (ha0 x)).comp x
    (hasMFDerivWithinAt_univ.2 ha.hasMFDerivAt) fun y _ => ha0 y)
  have h2 := hΨ.hasMFDerivAt
  have e : (halfLineMk (a x), f x) = (halfLineMk 0, f x) := by rw [hax]
  have h3 := (e ▸ h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (halfLineMk (a x), f x)
    (mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (halfLineMk 0, f x))).comp x (h1.prodMk hf.hasMFDerivAt)
  have h4 := DFunLike.congr_fun h3.mfderiv v
  have h5 := mfderiv_prod_eq_add_apply (v := ((@id ℝ (mfderiv I 𝓘(ℝ, ℝ) a x v) •
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)),
    @id (EuclideanSpace ℝ (Fin n)) (mfderiv I (𝓡∂ n) f x v))) hΨ
  have h6 : (fun z => Ψ (halfLineMk 0, z)) = id := funext hΨ0
  have h7 : mfderiv (𝓡∂ n) (𝓡∂ n) (fun z => Ψ (halfLineMk 0, z)) (f x) = .id ℝ _ := by
    rw [h6]; exact mfderiv_id
  have h8 := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z 0) (h4.trans h5)
  refine h8.trans ?_
  refine congrArg₂ (· + ·) ?_ (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z 0)
    (DFunLike.congr_fun h7 _))
  exact (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z 0) (map_smul _ _ _)).trans rfl

end Manifold

end
