import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Preserving orientation at a point

For a continuous map that is injective near a point, preserving orientation in the topological
sense at a point may be read in any charts near it with any correcting isomorphism, so it is an
open and closed condition.

## Main definitions

* `IsTopologicallyOrientationPreservingAt`: the condition of
  `IsTopologicallyOrientationPreserving` at one point.

## Main results

* `IsTopologicallyOrientationPreservingAt.eventually_iff`: it is locally constant;
* `isTopologicallyOrientationPreserving_of_dense`: a dense set of points suffices;
* `isTopologicallyOrientationPreserving_of_at`: on a connected manifold one point suffices.
-/

noncomputable section

open Filter Set Function Module
open scoped Manifold Topology

namespace Canon

variable {n : ℕ}


/-- A map of local degree one between two maps with derivatives whose product has positive
determinant gives a composite of local degree one. -/
theorem IsOrientationPreservingAt.comp_hasFDerivAt
    {h R Q : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))}
      {b : (EuclideanSpace ℝ (Fin n))} {A B : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin n))}
    (hh : IsOrientationPreservingAt h (R b)) (hR : HasFDerivAt R
      (A : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) b)
    (hRc : ∀ᶠ v in 𝓝 b, ContinuousAt R v) (hhc : ∀ᶠ v in 𝓝 (R b), ContinuousAt h v)
    (hhne : ∀ᶠ v in 𝓝[≠] (R b), h v ≠ h (R b))
    (hQ : HasFDerivAt Q (B : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (h (R b)))
    (hQc : ∀ᶠ v in 𝓝 (h (R b)), ContinuousAt Q v)
    (hdet : 0 < ((B.trans A : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))) : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))).det) :
    IsOrientationPreservingAt (Q ∘ h ∘ R) b := by
  set p := A b
  have hp : A.symm p = b := A.symm_apply_apply b
  set R₀ := R ∘ A.symm
  have hR₀p : R₀ p = R b := congrArg R hp
  have hR₀ : HasFDerivAt R₀ ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))) : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) p := by
    exact ((hp.symm ▸ hR).comp p A.symm.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => A.apply_symm_apply v)
  have hR₀c : ∀ᶠ v in 𝓝 p, ContinuousAt R₀ v := by
    filter_upwards [(A.symm.continuous.tendsto' p b hp).eventually hRc] with v hv
    exact ContinuousAt.comp (g := R) hv A.symm.continuous.continuousAt
  have h₀ : IsOrientationPreservingAt R₀ p :=
    (isOrientationPreservingAt_iff_det_pos hR₀ hR₀c).2 (by simp [ContinuousLinearMap.det])
  have hAQ : HasFDerivAt (A ∘ Q)
    ((B.trans A : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))) : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n))) (h (R b)) :=
    A.hasFDerivAt.comp _ hQ
  have hAQc : ∀ᶠ v in 𝓝 (h (R b)), ContinuousAt (A ∘ Q) v :=
    hQc.mono fun v hv => A.continuous.continuousAt.comp hv
  have h₂ : IsOrientationPreservingAt (A ∘ Q) (h (R b)) :=
    (isOrientationPreservingAt_iff_det_pos hAQ hAQc).2 hdet
  have hAQne : ∀ᶠ v in 𝓝[≠] (h (R b)), (A ∘ Q) v ≠ (A ∘ Q) (h (R b)) :=
    hAQ.eventually_ne ⟨_, (B.trans A).antilipschitz⟩
  have hR₀ne : ∀ᶠ v in 𝓝[≠] p, R₀ v ≠ R₀ p :=
    hR₀.eventually_ne ⟨_, (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).antilipschitz⟩
  have hto : Tendsto R₀ (𝓝[≠] p) (𝓝[≠] (R b)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hR₀p ▸ hR₀c.self_of_nhds.tendsto).mono_left nhdsWithin_le_nhds,
      hR₀p ▸ hR₀ne⟩
  have hho : Tendsto h (𝓝[≠] (R b)) (𝓝[≠] (h (R b))) :=
    tendsto_nhdsWithin_iff.2 ⟨hhc.self_of_nhds.tendsto.mono_left nhdsWithin_le_nhds, hhne⟩
  have hF : IsOrientationPreservingAt ((A ∘ Q) ∘ (h ∘ R₀)) p := by
    refine IsOrientationPreservingAt.comp (f := h ∘ R₀) ?_ ?_ ?_ ?_ ?_
    · simpa [hR₀p] using h₂
    · exact IsOrientationPreservingAt.comp (hR₀p ▸ hh) h₀ hR₀c.self_of_nhds (hR₀p ▸ hhc)
        (hR₀p ▸ hhne)
    · exact (hR₀p ▸ hhc.self_of_nhds).comp hR₀c.self_of_nhds
    · simpa [hR₀p] using hAQc
    · simpa [hR₀p] using hAQne
  have hFc : ∀ᶠ v in 𝓝 p, ContinuousAt ((A ∘ Q) ∘ (h ∘ R₀)) v := by
    have h1 : Tendsto R₀ (𝓝 p) (𝓝 (R b)) := hR₀p ▸ hR₀c.self_of_nhds.tendsto
    filter_upwards [hR₀c, h1.eventually hhc,
      (hhc.self_of_nhds.tendsto.comp h1).eventually hAQc] with v hv hv' hv''
    exact hv''.comp (hv'.comp hv)
  have hFne : ∀ᶠ v in 𝓝[≠] p, ((A ∘ Q) ∘ (h ∘ R₀)) v ≠ ((A ∘ Q) ∘ (h ∘ R₀)) p := by
    filter_upwards [(hho.comp hto).eventually hAQne] with v hv
    simpa [hR₀p] using hv
  have hconj := hF.conj A hFc hFne
  convert hconj using 1
  funext v
  simp [R₀]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) 1 N]

/-- The map preserves orientation in the topological sense at the point. -/
def IsTopologicallyOrientationPreservingAt (o : ManifoldOrientation (𝓡 n) M)
    (o' : ManifoldOrientation (𝓡 n) N) (f : M → N) (x : M) : Prop :=
  ∃ L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n)),
    PreservesOrientation L.toLinearEquiv.toLinearMap (o.orient x) (o'.orient (f x)) ∧
    IsOrientationPreservingAt
      (fun v ↦ L.symm (extChartAt (𝓡 n) (f x) (f ((extChartAt (𝓡 n) x).symm v))))
      (extChartAt (𝓡 n) x x)

variable {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) N} {f : M → N}

theorem IsTopologicallyOrientationPreserving.at (h : IsTopologicallyOrientationPreserving o o' f)
    (x : M) : IsTopologicallyOrientationPreservingAt o o' f x :=
  h.2 x BoundarylessManifold.isInteriorPoint

theorem isTopologicallyOrientationPreserving_iff_forall_at :
    IsTopologicallyOrientationPreserving o o' f ↔
      Continuous f ∧ ∀ x, IsTopologicallyOrientationPreservingAt o o' f x :=
  and_congr_right fun _ =>
    ⟨fun h x => h x BoundarylessManifold.isInteriorPoint, fun h x _ => h x⟩

/-- The derivative of a change of preferred charts, as an equivalence. -/
theorem exists_chartChange_equiv {o : ManifoldOrientation (𝓡 n) M} {x y : M}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (hp : PreservesOrientation (tangentCoordChange (𝓡 n) y x y).toLinearMap (o.orient y)
      (o.orient x)) :
    ∃ A : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (chartAt
        (EuclideanSpace ℝ (Fin n)) x ∘ (chartAt (EuclideanSpace ℝ (Fin n)) y).symm)
          (A : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))
        (chartAt (EuclideanSpace ℝ (Fin n)) y y) ∧
      HasFDerivAt (chartAt
        (EuclideanSpace ℝ (Fin n)) y ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
          (A.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))
            (chartAt (EuclideanSpace ℝ (Fin n)) x y) ∧
      PreservesOrientation A.toLinearEquiv.toLinearMap (o.orient y) (o.orient x) := by
  have hys : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source :=
    mem_chart_source (EuclideanSpace ℝ (Fin n)) y
  have hsy : y ∈ (extChartAt (𝓡 n) y).source ∩ (extChartAt (𝓡 n) x).source := by simp [hy]
  have hsx : y ∈ (extChartAt (𝓡 n) x).source ∩ (extChartAt (𝓡 n) y).source := by simp [hy]
  refine ⟨ContinuousLinearEquiv.equivOfInverse (tangentCoordChange (𝓡 n) y x y)
    (tangentCoordChange (𝓡 n) x y y) (fun v => ?_) (fun v => ?_), ?_, ?_, hp⟩
  · rw [tangentCoordChange_comp (by simp [hy]), tangentCoordChange_self (by simp)]
  · rw [tangentCoordChange_comp (by simp [hy]), tangentCoordChange_self (by simp [hy])]
  · have := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) hsy
    rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at this
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, CompTriple.comp_eq] at this
    exact this
  · have := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) hsx
    rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at this
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, CompTriple.comp_eq] at this
    exact this

/-- Preserving orientation at a point near `x` is read in the charts at `x` and `f x`. -/
theorem isTopologicallyOrientationPreservingAt_iff_chart {U : Set M} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hi : InjOn f U) {x y : M} (hyU : y ∈ U)
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
      (hy' : f y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (f x)).source)
    (hp : PreservesOrientation (tangentCoordChange (𝓡 n) y x y).toLinearMap (o.orient y)
      (o.orient x))
    (hp' : PreservesOrientation (tangentCoordChange (𝓡 n) (f y) (f x) (f y)).toLinearMap
      (o'.orient (f y)) (o'.orient (f x)))
    {L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))}
    (hL : PreservesOrientation L.toLinearEquiv.toLinearMap (o.orient x) (o'.orient (f x))) :
    IsTopologicallyOrientationPreservingAt o o' f y ↔ IsOrientationPreservingAt
      (fun v => L.symm (chartAt (EuclideanSpace ℝ (Fin n)) (f x) (f ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm v)))) (chartAt (EuclideanSpace ℝ (Fin n)) x y) := by
  obtain ⟨A, hA, hA', hAo⟩ := exists_chartChange_equiv hy hp
  obtain ⟨A', hB, hB', hBo⟩ := exists_chartChange_equiv (o := o') hy' hp'
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  set d := chartAt (EuclideanSpace ℝ (Fin n)) y
  set d' := chartAt (EuclideanSpace ℝ (Fin n)) (f y)
  -- what is known near `y`
  have hyd : y ∈ d.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) y
  have hyd' : f y ∈ d'.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) (f y)
  set S := U ∩ c.source ∩ d.source ∩ f ⁻¹' (c'.source ∩ d'.source)
  have hcy : ContinuousAt f y := hf.continuousAt (hU.mem_nhds hyU)
  have hS : S ∈ 𝓝 y := inter_mem (inter_mem (inter_mem (hU.mem_nhds hyU)
    (c.open_source.mem_nhds hy)) (d.open_source.mem_nhds hyd))
    (hcy.preimage_mem_nhds ((c'.open_source.inter d'.open_source).mem_nhds ⟨hy', hyd'⟩))
  have hnear : ∀ {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}, y ∈ e.source →
      ∀ᶠ v in 𝓝 (e y), v ∈ e.target ∧ e.symm v ∈ interior S := fun {e} he =>
    (e.open_target.eventually_mem (e.map_source he)).and <|
      (e.continuousAt_symm (e.map_source he)).preimage_mem_nhds
        ((e.left_inv he).symm ▸ interior_mem_nhds.2 hS)
  have hint : ∀ {z}, z ∈ interior S → z ∈ U ∧ z ∈ c.source ∧ z ∈ d.source ∧
      f z ∈ c'.source ∧ f z ∈ d'.source ∧ ContinuousAt f z := fun {z} hz =>
    have h := interior_subset hz
    ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1, h.2.2, hf.continuousAt (hU.mem_nhds h.1.1.1)⟩
  have hcont : ∀ {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {e' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
      (T : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))),
        y ∈ e.source → (∀ z ∈ interior S, f z ∈ e'.source) →
      (∀ᶠ v in 𝓝 (e y), ContinuousAt (fun v => T (e' (f (e.symm v)))) v) ∧
      ∀ᶠ v in 𝓝[≠] (e y), T (e' (f (e.symm v))) ≠ T (e' (f (e.symm (e y)))) := by
    intro e e' T he he'
    refine ⟨(hnear he).mono fun v hv => T.continuous.continuousAt.comp
      (ContinuousAt.comp (g := e') (f := f ∘ e.symm) (e'.continuousAt (he' _ hv.2))
        ((hint hv.2).2.2.2.2.2.comp (e.continuousAt_symm hv.1))), ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hnear he), self_mem_nhdsWithin] with v hv hne h
    have h1 := e'.injOn (he' _ hv.2) (he' _ (by
      rw [e.left_inv he]; exact mem_interior_iff_mem_nhds.2 hS)) (T.injective h)
    refine hne (e.symm.injOn hv.1 (e.map_source he) (hi (hint hv.2).1 ?_ h1))
    rwa [e.left_inv he]
  have hcR : ∀ {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))},
    y ∈ e.source → y ∈ e'.source →
      ∀ᶠ v in 𝓝 (e y), ContinuousAt (e' ∘ e.symm) v := fun {e e'} he he' => by
    filter_upwards [e.open_target.eventually_mem (e.map_source he),
      (e.continuousAt_symm (e.map_source he)).preimage_mem_nhds
        ((e.left_inv he).symm ▸ e'.open_source.mem_nhds he')] with v hv hv'
    exact (e'.continuousAt hv').comp (e.continuousAt_symm hv)
  have hcQ : ∀ {e e' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
    (T T' : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))), f y ∈ e.source →
      f y ∈ e'.source → ∀ᶠ v in 𝓝 (T.symm (e (f y))),
        ContinuousAt (fun v => T' (e' (e.symm (T v)))) v := fun {e e'} T T' he he' => by
    have hT : Tendsto T (𝓝 (T.symm (e (f y)))) (𝓝 (e (f y))) :=
      T.continuous.tendsto' _ _ (T.apply_symm_apply _)
    filter_upwards [hT.eventually (e.open_target.eventually_mem (e.map_source he)),
      hT.eventually ((e.continuousAt_symm (e.map_source he)).preimage_mem_nhds
        ((e.left_inv he).symm ▸ e'.open_source.mem_nhds he'))] with v hv hv'
    exact T'.continuous.continuousAt.comp (ContinuousAt.comp (g := e') (f := e.symm ∘ T)
      (e'.continuousAt hv') ((e.continuousAt_symm hv).comp T.continuous.continuousAt))
  have hdd : ∀ (L₁ : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))),
      PreservesOrientation L₁.toLinearEquiv.toLinearMap (o.orient y) (o'.orient (f y)) →
      0 < (((L₁.trans A').trans L.symm).trans A.symm : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.det ∧
      0 < (((L.trans A'.symm).trans L₁.symm).trans A : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.det :=
    fun L₁ h₁ => ⟨(preservesOrientation_self_iff_det_pos _ _).1 (((h₁.comp hBo).comp
      (hL.symm fun z => L.apply_symm_apply z)).comp (hAo.symm fun z => A.apply_symm_apply z)),
      (preservesOrientation_self_iff_det_pos _ _).1 (((hL.comp
        (hBo.symm fun z => A'.apply_symm_apply z)).comp
        (h₁.symm fun z => L₁.apply_symm_apply z)).comp hAo)⟩
  have hext : ∀ z, extChartAt (𝓡 n) y z = d z := fun z => by simp [d]
  constructor
  · rintro ⟨L₁, hL₁, hdeg⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, CompTriple.comp_eq] at hdeg
    obtain ⟨hhc, hhne⟩ := hcont L₁.symm hyd fun z hz => (hint hz).2.2.2.2.1
    have hR : (d ∘ c.symm) (c y) = d y := by simp [c.left_inv hy]
    have hv : L₁.symm (d' (f (d.symm ((d ∘ c.symm) (c y))))) = L₁.symm (d' (f y)) := by
      rw [hR]; simp [d.left_inv hyd]
    have key := IsOrientationPreservingAt.comp_hasFDerivAt
      (h := fun v => L₁.symm (d' (f (d.symm v))))
      (R := d ∘ c.symm) (Q := fun v => L.symm (c' (d'.symm (L₁ v))))
      (A := A.symm) (B := (L₁.trans A').trans L.symm) (b := c y)
      (hR ▸ hdeg) hA' (hcR hy hyd) (hR ▸ hhc) (hR ▸ hhne)
      (by
        rw [hv]
        exact L.symm.hasFDerivAt.comp _
          ((by simpa using hB : HasFDerivAt (c' ∘ d'.symm) (A' : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))
            (L₁ (L₁.symm (d' (f y))))).comp _ L₁.hasFDerivAt))
      (by rw [hv]; exact hcQ L₁ L.symm hyd' hy') (hdd L₁ hL₁).1
    rw [isOrientationPreservingAt_iff] at key ⊢
    refine key.congr ((hnear hy).mono fun v hv => ?_)
    obtain ⟨-, -, h3, h4, h5, -⟩ := hint hv.2
    simp [d.left_inv h3, d'.left_inv h5]
  · intro hdeg
    obtain ⟨L₁, hL₁⟩ : ∃ L₁ : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n)),
      PreservesOrientation L₁.toLinearEquiv.toLinearMap
        (o.orient y) (o'.orient (f y)) :=
      ⟨(A.trans L).trans A'.symm, (hAo.comp hL).comp (hBo.symm fun z => A'.apply_symm_apply z)⟩
    refine ⟨L₁, hL₁, ?_⟩
    simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, CompTriple.comp_eq]
    obtain ⟨hhc, hhne⟩ := hcont L.symm hy fun z hz => (hint hz).2.2.2.1
    have hR : (c ∘ d.symm) (d y) = c y := by simp [d.left_inv hyd]
    have hv : L.symm (c' (f (c.symm ((c ∘ d.symm) (d y))))) = L.symm (c' (f y)) := by
      rw [hR]; simp [c.left_inv hy]
    have key := IsOrientationPreservingAt.comp_hasFDerivAt
      (h := fun v => L.symm (c' (f (c.symm v))))
      (R := c ∘ d.symm) (Q := fun v => L₁.symm (d' (c'.symm (L v))))
      (A := A) (B := (L.trans A'.symm).trans L₁.symm) (b := d y)
      (hR ▸ hdeg) hA (hcR hyd hy) (hR ▸ hhc) (hR ▸ hhne)
      (by
        rw [hv]
        exact L₁.symm.hasFDerivAt.comp _
          ((by simpa using hB' : HasFDerivAt (d' ∘ c'.symm) (A'.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] (EuclideanSpace ℝ (Fin n)))
            (L (L.symm (c' (f y))))).comp _ L.hasFDerivAt))
      (by rw [hv]; exact hcQ L L₁.symm hy' hyd') (hdd L₁ hL₁).2
    rw [isOrientationPreservingAt_iff] at key ⊢
    refine key.congr ((hnear hyd).mono fun v hv => ?_)
    obtain ⟨-, h2, -, h4, -, -⟩ := hint hv.2
    simp [c.left_inv h2, c'.left_inv h4]
    rfl

/-- Preserving orientation at a point depends on the map only near it. -/
theorem IsTopologicallyOrientationPreservingAt.congr {g : M → N} {x : M} (hfg : f =ᶠ[𝓝 x] g)
    (h : IsTopologicallyOrientationPreservingAt o o' f x) :
    IsTopologicallyOrientationPreservingAt o o' g x := by
  obtain ⟨L, hL, hd⟩ := h
  refine ⟨L, hfg.self_of_nhds ▸ hL, ?_⟩
  rw [isOrientationPreservingAt_iff] at hd ⊢
  refine hd.congr ?_
  filter_upwards [((continuousAt_extChartAt_symm (I := 𝓡 n) x).tendsto.eventually
    (by rw [extChartAt_to_inv]; exact hfg))] with v hv
  show L.symm (extChartAt (𝓡 n) (f x) (f _)) = L.symm (extChartAt (𝓡 n) (g x) (g _))
  rw [hv, hfg.self_of_nhds]

/-- A map preserving orientation at a point preserves the opposite orientations there. -/
theorem IsTopologicallyOrientationPreservingAt.neg {x : M}
    (h : IsTopologicallyOrientationPreservingAt o o' f x) :
    IsTopologicallyOrientationPreservingAt (-o) (-o') f x :=
  let ⟨L, hL, hd⟩ := h
  ⟨L, preservesOrientation_neg_iff.2 hL, hd⟩

omit [IsManifold (𝓡 n) 1 M] in
/-- The inclusion of an open subset has the identity as differential in the preferred charts. -/
theorem mfderiv_subtype_val_eq_id (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv (𝓡 n) (𝓡 n)
      (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  refine HasMFDerivAt.mfderiv ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h : (fun v => chartAt (EuclideanSpace ℝ (Fin n)) (x : M)
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm v : M))
      =ᶠ[𝓝 (chartAt (EuclideanSpace ℝ (Fin n)) x x)] id := by
    filter_upwards [TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq U (x := x),
      (chartAt (EuclideanSpace ℝ (Fin n)) (x : M)).open_target.mem_nhds
        ((chartAt (EuclideanSpace ℝ (Fin n)) (x : M)).map_source
        (mem_chart_source _ _))] with v hv hv'
    simp only [comp_apply] at hv
    simp [← hv, (chartAt (EuclideanSpace ℝ (Fin n)) (x : M)).right_inv hv']
  refine ((hasFDerivAt_id _).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, CompTriple.comp_eq]
  exact h

/-- On an open subset preserving orientation at a point is that of the whole map. -/
theorem isTopologicallyOrientationPreservingAt_restrict_iff {U : TopologicalSpace.Opens M}
    (x : U) : IsTopologicallyOrientationPreservingAt (o.restrict U) o' (fun y => f y) x ↔
      IsTopologicallyOrientationPreservingAt o o' f (x : M) := by
  have ho : (o.restrict U).orient x = o.orient (x : M) := by
    have h := ManifoldOrientation.isOrientationPreserving_restrict o U x
    rw [show differential (𝓡 n) (𝓡 n) (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin n))
      from mfderiv_subtype_val_eq_id U x] at h
    exact (preservesOrientation_id _).unique h
  have hc : extChartAt (𝓡 n) x x = extChartAt (𝓡 n) (x : M) x := by simp; rfl
  have he : ∀ᶠ v in 𝓝 (extChartAt (𝓡 n) (x : M) x),
      ((extChartAt (𝓡 n) x).symm v : M) = (extChartAt (𝓡 n) (x : M)).symm v := by
    filter_upwards [show ∀ᶠ v in 𝓝 (chartAt (EuclideanSpace ℝ (Fin n)) (x : M) x), _ from
      (TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq U (x := x))] with v hv
    simpa using hv.symm
  unfold IsTopologicallyOrientationPreservingAt
  refine exists_congr fun L => ?_
  rw [ho, hc]
  refine and_congr_right fun _ => ?_
  simp only [isOrientationPreservingAt_iff]
  constructor <;> refine fun h => h.congr ?_ <;> filter_upwards [he] with v hv <;>
    simp only [hv]

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) 1 P] {o'' : ManifoldOrientation (𝓡 n) P} {g : N → P}

omit [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) 1 N] [IsManifold (𝓡 n) 1 P] in
/-- In charts a map continuous and injective near a point is so too. -/
theorem eventually_chartExpression {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContinuousOn f U) (hi : InjOn f U)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    let F := fun v => L.symm (chartAt (EuclideanSpace ℝ (Fin n)) (f x)
      (f ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm v)))
    ∃ V ∈ 𝓝 (chartAt (EuclideanSpace ℝ (Fin n)) x x), IsOpen V ∧ ContinuousOn F V ∧ InjOn F V ∧
      ∀ v ∈ V, f ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm v) ∈
        (chartAt (EuclideanSpace ℝ (Fin n)) (f x)).source := by
  intro F
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  set V := c.target ∩ c.symm ⁻¹' (U ∩ f ⁻¹' c'.source)
  have hV : IsOpen V := c.continuousOn_symm.isOpen_inter_preimage c.open_target
    (hf.isOpen_inter_preimage hU c'.open_source)
  have hxV : c x ∈ V := ⟨c.map_source (mem_chart_source _ x), by
    simp [c, c', c.left_inv (mem_chart_source _ x), hx]⟩
  refine ⟨V, hV.mem_nhds hxV, hV, L.symm.continuous.comp_continuousOn (c'.continuousOn.comp
    ((hf.mono inter_subset_left).comp (c.continuousOn_symm.mono inter_subset_left)
      fun v hv => hv.2) fun v hv => hv.2.2), fun v hv w hw e => ?_, fun v hv => hv.2.2⟩
  exact c.symm.injOn hv.1 hw.1
    (hi hv.2.1 hw.2.1 (c'.injOn hv.2.2 hw.2.2 (L.symm.injective e)))

/-- A composite of maps preserving orientation at corresponding points preserves it, and if it
does and the first does, so does the second. -/
theorem isTopologicallyOrientationPreservingAt_comp_iff {x : M} {U : Set M} (hU : IsOpen U)
    (hx : x ∈ U) (hf : ContinuousOn f U) (hi : InjOn f U) {W : Set N} (hW : IsOpen W)
    (hfx : f x ∈ W) (hg : ContinuousOn g W) (hgi : InjOn g W)
    (h : IsTopologicallyOrientationPreservingAt o o' f x) :
    IsTopologicallyOrientationPreservingAt o o'' (g ∘ f) x ↔
      IsTopologicallyOrientationPreservingAt o' o'' g (f x) := by
  obtain ⟨A, hA, hAd⟩ := h
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, CompTriple.comp_eq] at hAd
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set d := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  set e := chartAt (EuclideanSpace ℝ (Fin n)) (g (f x))
  set F := fun v => A.symm (d (f (c.symm v)))
  obtain ⟨V, hV, hVo, hFc, -, hVd⟩ := eventually_chartExpression hU hx hf hi A
  have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
  have hFp : A (F (c x)) = d (f x) := by simp [F, hcx]
  have key : ∀ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      IsOrientationPreservingAt (fun v => (A.trans B).symm (e (g (f (c.symm v))))) (c x) ↔
        IsOrientationPreservingAt (fun v => B.symm (e (g (d.symm v)))) (d (f x)) := by
    intro B
    obtain ⟨W', hW', hW'o, hGc, hGi, -⟩ := eventually_chartExpression hW hfx hg hgi B
    set G := fun v => B.symm (e (g (d.symm v)))
    have hGc' : ∀ᶠ v in 𝓝 (d (f x)), ContinuousAt G v :=
      (eventually_mem_set.2 hW').mono fun v hv => hGc.continuousAt (hW'o.mem_nhds hv)
    have hGne : ∀ᶠ v in 𝓝[≠] (d (f x)), G v ≠ G (d (f x)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hW', self_mem_nhdsWithin] with v hv hne h
      exact hne (hGi hv (mem_of_mem_nhds hW') h)
    have hev : (fun v => (A.trans B).symm (e (g (f (c.symm v))))) =ᶠ[𝓝 (c x)]
        (A.symm ∘ G ∘ A) ∘ F := by
      filter_upwards [hV] with v hv
      have h' : f (c.symm v) ∈ d.source := hVd v hv
      simp [F, G, d.left_inv h']
    refine ⟨fun h => ?_, fun h => (isOrientationPreservingAt_iff.2 (HasLocalClass.congr
      (IsOrientationPreservingAt.comp_corrected A hFp hAd
        (hFc.continuousAt hV) h hGc' hGne) hev.symm))⟩
    set S := A ⁻¹' W'
    have hS : IsOpen S := hW'o.preimage A.continuous
    have hFS : F (c x) ∈ S := show A (F (c x)) ∈ W' from hFp.symm ▸ mem_of_mem_nhds hW'
    have hcS : ContinuousOn (A.symm ∘ G ∘ A) S :=
      A.symm.continuous.comp_continuousOn (hGc.comp A.continuous.continuousOn fun v hv => hv)
    have hiS : InjOn (A.symm ∘ G ∘ A) S := fun v hv w hw e =>
      A.injective (hGi hv hw (A.symm.injective e))
    obtain ⟨β, hβ⟩ := exists_hasLocalClass hcS hiS (hS.mem_nhds hFS)
    have hne' : ∀ᶠ v in 𝓝[≠] (F (c x)), (A.symm ∘ G ∘ A) v ≠ (A.symm ∘ G ∘ A) (F (c x)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hFS), self_mem_nhdsWithin]
        with v hv hne h
      exact hne (hiS hv hFS h)
    have hcev : ∀ᶠ v in 𝓝 (F (c x)), ContinuousAt (A.symm ∘ G ∘ A) v :=
      (eventually_mem_set.2 (hS.mem_nhds hFS)).mono fun v hv => hcS.continuousAt (hS.mem_nhds hv)
    have h1 := hβ.comp (f := F) hAd (hFc.continuousAt hV) hcev hne'
    rw [sphereClassComp_sphereToPunctured] at h1
    have h2 : IsOrientationPreservingAt (A.symm ∘ G ∘ A) (A.symm (d (f x))) := by
      rw [← hFp, A.symm_apply_apply]
      exact hβ.of_homotopic (h1.homotopic
        (HasLocalClass.congr (isOrientationPreservingAt_iff.1 h) hev))
    have hcev' : ∀ᶠ v in 𝓝 (A.symm (d (f x))), ContinuousAt (A.symm ∘ G ∘ A) v := by
      rw [← hFp, A.symm_apply_apply]; exact hcev
    have hne'' : ∀ᶠ v in 𝓝[≠] (A.symm (d (f x))),
        (A.symm ∘ G ∘ A) v ≠ (A.symm ∘ G ∘ A) (A.symm (d (f x))) := by
      rw [← hFp, A.symm_apply_apply]; exact hne'
    have h3 := h2.conj A.symm hcev' hne''
    rw [isOrientationPreservingAt_iff] at h3 ⊢
    refine h3.congr (Eventually.of_forall fun v => ?_)
    simp [G]
  simp only [IsTopologicallyOrientationPreservingAt, extChartAt_coe, extChartAt_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq]
  constructor
  · rintro ⟨C, hC, hCd⟩
    refine ⟨A.symm.trans C, (hA.symm fun z => A.apply_symm_apply z).comp hC, (key _).1 ?_⟩
    convert hCd using 1
    ext v
    simp [c, e]
  · rintro ⟨B, hB, hBd⟩
    exact ⟨A.trans B, hA.comp hB, (key B).2 hBd⟩

variable [NeZero n]

/-- Near a point preserving orientation is constant, for a map continuous and injective there. -/
theorem IsTopologicallyOrientationPreservingAt.eventually_iff {U : Set M} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hi : InjOn f U) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, (IsTopologicallyOrientationPreservingAt o o' f y ↔
      IsTopologicallyOrientationPreservingAt o o' f x) := by
  obtain ⟨L, hL⟩ := exists_preservesOrientation (o.orient x) (o'.orient (f x))
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  set c' := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  have hcx : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hx)
  have hS : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ c.source ∧ f y ∈ c'.source ∧
      PreservesOrientation (tangentCoordChange (𝓡 n) y x y).toLinearMap (o.orient y)
        (o.orient x) ∧
      PreservesOrientation (tangentCoordChange (𝓡 n) (f y) (f x) (f y)).toLinearMap
        (o'.orient (f y)) (o'.orient (f x)) := by
    filter_upwards [hU.mem_nhds hx, c.open_source.mem_nhds
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) x),
      hcx.preimage_mem_nhds (c'.open_source.mem_nhds
        (mem_chart_source (EuclideanSpace ℝ (Fin n)) (f x))),
      o.eventually_preserves x, hcx.eventually (o'.eventually_preserves (f x))]
      with y h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (c.open_target.mem_nhds (c.map_source (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)))
      ((c.continuousAt_symm (c.map_source (mem_chart_source (EuclideanSpace ℝ (Fin n)) x))).preimage_mem_nhds
        ((c.left_inv (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)).symm ▸ hS)))
  set g := fun v => L.symm (c' (f (c.symm v)))
  have hgc : ContinuousOn g (Metric.ball (c x) ε) := fun v hv =>
    (L.symm.continuous.continuousAt.comp (ContinuousAt.comp (g := c') (f := f ∘ c.symm)
      (c'.continuousAt (hball hv).2.2.2.1) ((hf.continuousAt (hU.mem_nhds (hball hv).2.1)).comp
        (c.continuousAt_symm (hball hv).1)))).continuousWithinAt
  have hgi : InjOn g (Metric.ball (c x) ε) := fun v hv w hw e =>
    c.symm.injOn (hball hv).1 (hball hw).1 (hi (hball hv).2.1 (hball hw).2.1
      (c'.injOn (hball hv).2.2.2.1 (hball hw).2.2.2.1 (L.symm.injective e)))
  filter_upwards
    [hS, c.continuousAt (mem_chart_source (EuclideanSpace ℝ (Fin n)) x) |>.preimage_mem_nhds
    (Metric.ball_mem_nhds _ hε)] with y ⟨h1, h2, h3, h4, h5⟩ hy
  obtain ⟨-, -, g3, g4, g5⟩ := hS.self_of_nhds
  rw [isTopologicallyOrientationPreservingAt_iff_chart hU hf hi h1 h2 h3 h4 h5 hL,
    isTopologicallyOrientationPreservingAt_iff_chart hU hf hi hx
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) x) g3 g4 g5
      hL, isOrientationPreservingAt_iff, isOrientationPreservingAt_iff]
  exact hasLocalClass_iff_of_isPreconnected Metric.isOpen_ball
    (convex_ball _ _).isPreconnected hgc hgi hy (Metric.mem_ball_self hε)

/-- A continuous injective map preserving orientation at the points of a dense set preserves it. -/
theorem isTopologicallyOrientationPreserving_of_dense (hf : Continuous f) (hi : Injective f)
    {S : Set M} (hS : Dense S)
    (h : ∀ x ∈ S, IsTopologicallyOrientationPreservingAt o o' f x) :
    IsTopologicallyOrientationPreserving o o' f := by
  refine isTopologicallyOrientationPreserving_iff_forall_at.2 ⟨hf, fun x => ?_⟩
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.1 (hS x) _
    (IsTopologicallyOrientationPreservingAt.eventually_iff (o := o) (o' := o') isOpen_univ
      hf.continuousOn hi.injOn (mem_univ x))
  exact hy.1 (h y hyS)

/-- A continuous injective map of a connected manifold preserving orientation at one point
preserves it. -/
theorem isTopologicallyOrientationPreserving_of_at [PreconnectedSpace M] (hf : Continuous f)
    (hi : Injective f) {x : M} (hx : IsTopologicallyOrientationPreservingAt o o' f x) :
    IsTopologicallyOrientationPreserving o o' f := by
  have hlc : IsLocallyConstant fun y => IsTopologicallyOrientationPreservingAt o o' f y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y =>
      (IsTopologicallyOrientationPreservingAt.eventually_iff (o := o) (o' := o') isOpen_univ
        hf.continuousOn hi.injOn (mem_univ y)).mono fun z hz => propext hz
  exact isTopologicallyOrientationPreserving_iff_forall_at.2
    ⟨hf, fun y => (hlc.apply_eq_of_preconnectedSpace x y).mp hx⟩

end Canon
