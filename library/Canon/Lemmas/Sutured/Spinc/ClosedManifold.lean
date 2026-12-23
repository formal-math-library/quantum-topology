/-
`Spin^c` structures of a sutured manifold without boundary.
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Sutured.Spinc
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# `Spin^c` structures of a closed manifold

On a sutured manifold without boundary the boundary condition is empty, so that its `Spin^c`
structures are the classes of all non-vanishing vector fields, as for a closed manifold without
further structure.  The identity of a three-manifold that is charted over the half-space instead of
`ℝ³` is a diffeomorphism, and its differential carries the one kind of class to the other.

## Main results

* `Sutured.SuturedManifold.exists_equiv_vectorFieldClass`: the bijection.
-/

open scoped Manifold ContDiff
open Set SmoothEulerStructure

noncomputable section

namespace Sutured.SuturedManifold

/-- **Homotopies are carried by a diffeomorphism.**  If `u'`, `v'` are the images of `u`, `v` under
the differential of `e`, a homotopy of fields without zeros from `u` to `v`, off a point of a
component, is carried to one from `u'` to `v'`. -/
theorem exists_homotopy_map {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] (e : M ≃ₘ⟮I, I'⟯ M')
    {u v : ∀ x : M, TangentSpace I x} {u' v' : ∀ x : M', TangentSpace I' x}
    (hu : ∀ x, u' (e x) = mfderiv I I' e x (u x)) (hv : ∀ x, v' (e x) = mfderiv I I' e x (v x))
    {p : M} {F : ℝ → ∀ y : M, TangentSpace I y}
    (hc : ContinuousOn (fun q : ℝ × M => (⟨q.2, F q.1 q.2⟩ : TangentBundle I M))
      (Icc 0 1 ×ˢ (connectedComponent p \ {p})))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent p \ {p}, F t y ≠ 0)
    (hends : ∀ y ∈ connectedComponent p \ {p}, F 0 y = u y ∧ F 1 y = v y) :
    ∃ G : ℝ → ∀ y : M', TangentSpace I' y,
      ContinuousOn (fun q : ℝ × M' => (⟨q.2, G q.1 q.2⟩ : TangentBundle I' M'))
        (Icc 0 1 ×ˢ (connectedComponent (e p) \ {e p})) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent (e p) \ {e p}, G t y ≠ 0) ∧
      ∀ y ∈ connectedComponent (e p) \ {e p}, G 0 y = u' y ∧ G 1 y = v' y := by
  have hmem : ∀ y ∈ connectedComponent (e p) \ {e p},
      e.symm y ∈ connectedComponent p \ {p} := fun y hy => by
    refine ⟨?_, fun h => hy.2 ?_⟩
    · have := e.symm.continuous.image_connectedComponent_subset (e p) ⟨y, hy.1, rfl⟩
      rwa [e.symm_apply_apply] at this
    · rw [mem_singleton_iff] at h ⊢
      rw [← h, e.apply_symm_apply]
  refine ⟨fun t y => mfderiv I I' e (e.symm y) (F t (e.symm y)), ?_, ?_, ?_⟩
  · refine ((e.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
      (hc.comp (f := fun q : ℝ × M' => (q.1, e.symm q.2)) ?_ ?_)).congr fun q _ => ?_
    · exact (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)).continuousOn
    · exact fun q hq => ⟨hq.1, hmem q.2 hq.2⟩
    · show (⟨q.2, mfderiv I I' e (e.symm q.2) (F q.1 (e.symm q.2))⟩ : TangentBundle I' M') =
        ⟨e (e.symm q.2), mfderiv I I' e (e.symm q.2) (F q.1 (e.symm q.2))⟩
      rw [e.apply_symm_apply]
  · intro t ht y hy h0
    exact hne t ht _ (hmem y hy)
      ((e.mfderivToContinuousLinearEquiv (by simp) (e.symm y)).map_eq_zero_iff.1 h0)
  · intro y hy
    obtain ⟨q, rfl⟩ := e.surjective y
    have hq := e.symm_apply_apply q ▸ hmem (e q) hy
    have key : ∀ t, (mfderiv I I' e (e.symm (e q)) (F t (e.symm (e q))) : E') =
        mfderiv I I' e q (F t q) := fun t =>
      congrArg (fun r : M => (mfderiv I I' e r (F t r) : E')) (e.symm_apply_apply q)
    constructor
    · refine (key 0).trans ?_
      rw [(hends q hq).1]
      exact (hu q).symm
    · refine (key 1).trans ?_
      rw [(hends q hq).2]
      exact (hv q).symm

section Push

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  (e : M ≃ₘ⟮I, I'⟯ M')

/-- The image of a vector field under the differential of a diffeomorphism. -/
def pushField (u : ∀ x : M, TangentSpace I x) (x : M') : TangentSpace I' x :=
  (mfderiv I I' e (e.symm x) (u (e.symm x)) : E')

/-- Its value at the image of a point. -/
theorem pushField_apply (u : ∀ x : M, TangentSpace I x) (q : M) :
    pushField e u (e q) = mfderiv I I' e q (u q) :=
  congrArg (fun r : M => (mfderiv I I' e r (u r) : E')) (e.symm_apply_apply q)

/-- The inverse carries it back. -/
theorem pushField_symm_pushField (u : ∀ x : M, TangentSpace I x) :
    pushField e.symm (pushField e u) = u := funext fun q => by
  refine (congrArg (mfderiv I' I e.symm (e q)) (pushField_apply e u q)).trans ?_
  have h := mfderiv_comp q (e.symm.mdifferentiable (by simp) (e q)) (e.mdifferentiable (by simp) q)
  rw [show e.symm ∘ e = id from funext e.symm_apply_apply, mfderiv_id] at h
  exact (DFunLike.congr_fun h (u q)).symm

/-- It is continuous. -/
theorem continuous_pushField [IsManifold I ∞ M] [IsManifold I' ∞ M'] {u : ∀ x : M, TangentSpace I x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M)) :
    Continuous fun x => (⟨x, pushField e u x⟩ : TangentBundle I' M') := by
  refine ((e.contMDiff.continuous_tangentMap (by simp)).comp
    (hu.comp e.symm.continuous)).congr fun x => ?_
  show (⟨e (e.symm x), _⟩ : TangentBundle I' M') = ⟨x, _⟩
  rw [e.apply_symm_apply]
  rfl

end Push

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- Without boundary there are no tori and no boundary condition. -/
theorem tori_eq_empty_and_isBoundaryVector :
    γ.tori = ∅ ∧ ∀ (x : M) (v : TangentSpace (𝓡∂ 3) x), γ.IsBoundaryVector x v := by
  have h := γ.boundary_eq
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, eq_comm] at h
  simp only [union_empty_iff] at h
  obtain ⟨⟨⟨hp, hm⟩, ht⟩, -⟩ := h
  refine ⟨ht, fun x v => ⟨fun hx => ?_, fun hx => ?_, fun i z t _ _ => ?_⟩⟩
  · exact absurd hx.1 (hp ▸ notMem_empty x)
  · exact absurd hx.1 (hm ▸ notMem_empty x)
  · exact absurd (γ.collar_subset i (mem_range_self (z, t)))
      (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 3) (M := M) ▸ notMem_empty _)

/-- **`Spin^c` structures of a closed manifold.**  A diffeomorphism `e` from a closed manifold over
`ℝ³` to a sutured manifold without boundary carries the classes of non-vanishing vector fields of
the one bijectively to the `Spin^c` structures of the other. -/
theorem exists_equiv_vectorFieldClass (e : Y ≃ₘ⟮𝓡 3, 𝓡∂ 3⟯ M) :
    ∃ E : Manifold.VectorFieldClass (𝓡 3) Y ≃ γ.Spinc, ∀ u hu v hv,
      (∀ q, v (e q) = mfderiv (𝓡 3) (𝓡∂ 3) e q (u q)) →
        E (Manifold.VectorFieldClass.mk u hu) = Spinc.mk γ v hv := by
  obtain ⟨ht, hb⟩ := γ.tori_eq_empty_and_isBoundaryVector
  have hne : ∀ u : ∀ x : Y, TangentSpace (𝓡 3) x, (∀ x, u x ≠ 0) → ∀ x, pushField e u x ≠ 0 :=
    fun u hu x h0 => hu _
      ((e.mfderivToContinuousLinearEquiv (by simp) (e.symm x)).map_eq_zero_iff.1 h0)
  have hne' : ∀ v : ∀ x : M, TangentSpace (𝓡∂ 3) x, (∀ x, v x ≠ 0) →
      ∀ x, pushField e.symm v x ≠ 0 :=
    fun v hv x h0 => hv _
      ((e.symm.mfderivToContinuousLinearEquiv (by simp) (e x)).map_eq_zero_iff.1 h0)
  have hbd : ∀ x : Y, x ∉ (𝓡 3).boundary Y := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx
  let there : Manifold.VectorFieldClass (𝓡 3) Y → γ.Spinc :=
    Quotient.lift (fun u => Spinc.mk γ (pushField e u.1)
      ⟨continuous_pushField e u.2.1, hne _ u.2.2.1, fun x => hb x _, ht⟩) fun u v h => by
        refine Quot.sound fun x _ => ?_
        obtain ⟨p, rfl⟩ := e.surjective x
        obtain ⟨F, hc, h0, h1⟩ := h p
        obtain ⟨G, hc', h0', h1'⟩ := exists_homotopy_map e (pushField_apply e u.1)
          (pushField_apply e v.1) hc (fun t ht y hy => (h0 t ht y hy).1) h1
        exact ⟨G, hc', fun t ht y hy => ⟨h0' t ht y hy, hb y _⟩, h1'⟩
  let back : γ.Spinc → Manifold.VectorFieldClass (𝓡 3) Y :=
    Quot.lift (fun v => Manifold.VectorFieldClass.mk (pushField e.symm v.1)
      ⟨continuous_pushField e.symm v.2.1, hne' _ v.2.2.1, fun x hx => absurd hx (hbd x)⟩)
      fun u v h => by
        refine Quotient.sound fun x => ?_
        obtain ⟨p, rfl⟩ := e.symm.surjective x
        obtain ⟨F, hc, h0, h1⟩ := h p BoundarylessManifold.isInteriorPoint
        obtain ⟨G, hc', h0', h1'⟩ := exists_homotopy_map e.symm (pushField_apply e.symm u.1)
          (pushField_apply e.symm v.1) hc (fun t ht y hy => (h0 t ht y hy).1) h1
        exact ⟨G, hc', fun t ht y hy => ⟨h0' t ht y hy, fun hx => absurd hx (hbd y)⟩, h1'⟩
  refine ⟨⟨there, back, ?_, ?_⟩, fun u hu v hv h => ?_⟩
  · rintro ⟨u⟩
    exact congrArg (Quotient.mk _) (Subtype.ext (pushField_symm_pushField e u.1))
  · rintro ⟨v⟩
    exact congrArg (Quot.mk _) (Subtype.ext (pushField_symm_pushField e.symm v.1))
  · refine congrArg (Quot.mk _) (Subtype.ext (funext fun x => ?_))
    obtain ⟨p, rfl⟩ := e.surjective x
    exact (pushField_apply e u p).trans (h p).symm

end Sutured.SuturedManifold
