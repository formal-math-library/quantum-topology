/-
The one-forms of a manifold with a Heegaard plug are positive.
-/
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameMetric
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Zeros

/-!
# The one-forms are positive

The one-forms of an ellipsoid with a plug are positive, except at the points at which the lines of
the curves begin or end.  In the plug this holds by definition.  Outside it they are those of the
ellipsoid, which is connected, so the embedding preserves the orientation.

## Main results

* `SeibergWitten.HeegaardPlug.IsPlugPair.preservesAt_outer`: the embedding preserves the
  orientation.
* `SeibergWitten.HeegaardPlug.IsPlugPair.sum_pos`: the one-forms are positive.
-/

open Filter Manifold Metric Module Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt {M X : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {o : Manifold.Orientation (𝓡 3) X} {o' : Manifold.Orientation (𝓡 3) M} {f : X → M} {x : X}
    (hf : o.PreservesAt o' f x)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x))
    (hb : b.orientation = o.toFun x) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (f x)),
      c.orientation = o'.toFun (f x) ∧ ∀ i, mfderiv (𝓡 3) (𝓡 3) f x (b i) = c i := by
  obtain ⟨A, hA, h⟩ := hf
  have key (p : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (EuclideanSpace ℝ (Fin 3)))
      (y : _root_.Orientation ℝ (TangentSpace (𝓡 3) (f x))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) (f x)) (finCongr p) y = y := by
    rw [finCongr_refl, _root_.Orientation.reindex_refl, Equiv.refl_apply]
  refine ⟨b.map A, ?_, fun i => ?_⟩
  · rw [Basis.orientation_map, hb]
    exact (key _ _).symm.trans h
  · rw [Basis.map_apply]
    exact (hA _).symm

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T u : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}
  {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : IsPlugPair E P u α η)

include h

/-- The two-form of the ellipsoid. -/
theorem IsPlugPair.extDeriv_outer {x : X} (hx : x ∈ P.outer.source) :
    pullback (𝓡 3) (𝓡 3) P.outer (extDeriv (𝓡 3) α) x = extDeriv (𝓡 3) E.form x := by
  rw [← extDeriv_pullback_apply ?_ (h.isSmoothForm.differentiableWithinAt _)]
  · exact extDeriv_congr_of_eqOn P.outer.open_source h.form_outer hx
  · filter_upwards [P.outer.open_source.mem_nhds hx] with y hy using
      P.isSmoothChart_outer.contMDiffOn.contMDiffAt (P.outer.open_source.mem_nhds hy)

/-- The two-form in the plug. -/
theorem IsPlugPair.extDeriv_core {x : M} (hx : x ∈ interior (core β P.outer)) :
    extDeriv (𝓡 3) α x = u • extDeriv (𝓡 3) P.form x := by
  have h1 : extDeriv (𝓡 3) α x = extDeriv (𝓡 3) (differential (𝓡 3) P.time + u • P.form) x :=
    extDeriv_congr_of_eqOn isOpen_interior (fun y hy => h.form_core y (interior_subset hy)) hx
  rw [h1, extDeriv_add (isSmoothForm_differential P.contMDiff_time) (P.isSmoothForm.const_smul u),
    Manifold.extDeriv_smul, differential,
    extDeriv_extDeriv (isSmoothForm_functionForm P.contMDiff_time), zero_add]
  rfl

/-- The bases in which the product of the one-forms is positive, outside the plug. -/
theorem IsPlugPair.sum_pos_iff {x : X} (hx : x ∈ P.outer.source)
    {o₁ : Manifold.Orientation (𝓡 3) M} (ho : o'.PreservesAt o₁ P.outer x)
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (P.outer x))) :
    0 < ∑ k, η (P.outer x) (fun _ => v k) * extDeriv (𝓡 3) α (P.outer x) ![v (k + 1), v (k + 2)] ↔
      (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        o₁.toFun (P.outer x) := by
  obtain ⟨w, hw, hwe⟩ := exists_basis_of_preservesAt ho _ (E.isPositiveFrame.orientation x)
  let w' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (P.outer x)) :=
    w.reindex (finCongr finrank_euclideanSpace_fin)
  have hw' (k : Fin 3) : w' k = mfderiv (𝓡 3) (𝓡 3) P.outer x (E.frame k x) := by
    refine (w.reindex_apply _ k).trans
      ((hwe ((finCongr finrank_euclideanSpace_fin).symm k)).symm.trans ?_)
    rw [Basis.reindex_apply, IsLocalFrameOn.toBasisAt_coe]
    rfl
  have h1 : ∑ k, η (P.outer x) (fun _ => w' k) *
      extDeriv (𝓡 3) α (P.outer x) ![w' (k + 1), w' (k + 2)] = 1 := by
    rw [← E.dotProduct_self x]
    refine Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ ?_
    · have h1 : (fun _ : Fin 1 => w' k) = fun _ => mfderiv (𝓡 3) (𝓡 3) P.outer x (E.frame k x) :=
        funext fun _ => hw' k
      rw [h1]
      refine Eq.trans ?_ ((congrArg (fun A => A ![E.frame k x]) (h.coform_outer x hx)).trans
        (ofFrame_apply_frame E.isFrame _ k x))
      rw [pullback_apply]
      refine congrArg (η (P.outer x)) (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      rfl
    · rw [hw', hw']
      refine Eq.trans ?_ ((congrArg (fun A => A ![E.frame (k + 1) x, E.frame (k + 2) x])
        (h.extDeriv_outer hx)).trans ?_)
      · rw [pullback_apply]
        refine congrArg (extDeriv (𝓡 3) α (P.outer x)) (funext fun i => ?_)
        fin_cases i <;> rfl
      · have h1 := (twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) E.form x)
          (fun k => E.frame k x) (Pi.single (k + 1) 1) (Pi.single (k + 2) 1)).symm.trans
          (E.extDeriv_apply x _ _)
        have h2 : (Pi.single (k + 1) (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single (k + 2) 1 =
            Pi.single k 1 := by
          fin_cases k <;> ext i <;> fin_cases i <;> simp [cross_apply]
        rw [h2, dotProduct_single_one, dotProduct_single_one] at h1
        exact h1
  have h2 := sum_mul_eq_det_mul (E := EuclideanSpace ℝ (Fin 3)) w'
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
      (0 : Fin 1)).symm (η (P.outer x))) (extDeriv (𝓡 3) α (P.outer x)) v
  have h3 := h2.trans ((congrArg (w'.det v * ·) h1).trans (mul_one _))
  refine (iff_of_eq (congrArg (0 < ·) h3)).trans ?_
  rw [← hw, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  refine iff_of_eq (congrArg (0 < w.det ·) (funext fun i => ?_))
  exact (v.reindex_apply (finCongr finrank_euclideanSpace_fin.symm) i).symm

/-- In the plug the one-forms are positive by definition. -/
theorem IsPlugPair.sum_pos_core (hu : 0 < u) {x : M} (hx : x ∈ interior (core β P.outer))
    (hl : ∀ i, x ≠ P.lower i 0) (hup : ∀ i, x ≠ P.upper i 0)
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    0 < ∑ k, η x (fun _ => v k) * extDeriv (𝓡 3) α x ![v (k + 1), v (k + 2)] := by
  refine (mul_pos hu (P.pos x (interior_subset hx) hl hup v hv)).trans_eq ?_
  rw [Finset.mul_sum, h.extDeriv_core hx, h.coform_core x (interior_subset hx)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : differential (𝓡 3) P.time x (fun _ => v k) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (v k) := by
    refine Eq.trans (congrArg (differential (𝓡 3) P.time x) (funext fun i => ?_))
      (differential_apply (P.contMDiff_time.mdifferentiableAt (by simp)) (v k))
    rw [Subsingleton.elim i 0]
    rfl
  rw [h1]
  exact mul_left_comm _ _ _

variable [T2Space M] [CompactSpace X] [ConnectedSpace X] (hu : 0 < u)
  (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β) (hβs : cylinder 1 0 3 ⊆ β.source)

include hu hβ hβs

/-- The embedding of the ellipsoid without the middle of the box preserves the orientation. -/
theorem IsPlugPair.preservesAt_outer {x : X} (hx : x ∈ P.outer.source) :
    o'.PreservesAt o P.outer x := by
  have hor (y : X) (hy : y ∈ P.outer.source) :
      o'.PreservesAt o P.outer y ∨ o'.PreservesAt (-o) P.outer y :=
    o'.preservesAt_or_neg o ⟨P.isSmoothChart_outer.mdifferentiable.mfderiv_injective hy,
      P.isSmoothChart_outer.mdifferentiable.mfderiv_surjective hy⟩
  have hsm (y : X) (hy : y ∈ P.outer.source) : ContMDiffAt (𝓡 3) (𝓡 3) 1 P.outer y :=
    (P.isSmoothChart_outer.contMDiffOn.contMDiffAt
      (P.outer.open_source.mem_nhds hy)).of_le (by simp)
  have hcore (y : X) (hy : y ∈ P.outer.source) (hyc : P.outer y ∈ interior (core β P.outer)) :
      ¬ o'.PreservesAt (-o) P.outer y := by
    intro hneg
    have hne (z : M) (hz : z ∈ range (P.lower · 0) ∪ range (P.upper · 0)) : P.outer y ≠ z :=
      fun hyz => P.notMem_outer_target hz hβ hβs (hyz ▸ P.outer.map_source hy)
    obtain ⟨e, he⟩ := exists_basis_orientation_eq (o.toFun (P.outer y))
    have h1 := (h.sum_pos_iff hy hneg e).1 (h.sum_pos_core hu hyc
      (fun i => hne _ (.inl ⟨i, rfl⟩)) (fun i => hne _ (.inr ⟨i, rfl⟩)) e he)
    exact Module.Ray.ne_neg_self _ (he.symm.trans h1)
  let N : Set X := {y | y ∈ P.outer.source ∧ o'.PreservesAt (-o) P.outer y}
  have hN : IsClopen N := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_),
      isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · by_cases hys : y ∈ P.outer.source
      · filter_upwards [((hor y hys).resolve_right fun h => hy ⟨hys, h⟩).eventually (hsm y hys)]
          with z hz hz' using hz.not_neg hz'.2
      · have h1 : y ∈ β '' (ball 0 1 ×ˢ Ioo 0 3) := by
          rw [P.outer_source, notMem_compl_iff] at hys
          exact image_mono (prod_mono (closedBall_subset_ball (by norm_num))
            (Icc_subset_Ioo (by norm_num) (by norm_num))) hys
        filter_upwards [(β.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo)
          ((Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self).trans hβs)).mem_nhds h1]
          with z hz hz'
        refine hcore z hz'.1 ?_ hz'.2
        by_contra h2
        obtain ⟨z', h3, h4, h5⟩ := P.exists_of_notMem_interior_core hβs h2
        exact h4 (P.outer.injOn h3 hz'.1 h5 ▸ hz)
    · filter_upwards [P.outer.open_source.mem_nhds hy.1, hy.2.eventually (hsm y hy.1)] with z hz hz'
      exact ⟨hz, hz'⟩
  obtain hN | hN := isClopen_iff.1 hN
  · exact (hor x hx).resolve_right fun h => (hN ▸ ⟨hx, h⟩ : x ∈ (∅ : Set X))
  · have h1 : β (0, 1) ∈ P.outer.source := (hN ▸ mem_univ (β (0, 1)) : β (0, 1) ∈ N).1
    rw [P.outer_source] at h1
    exact absurd ⟨(0, 1), ⟨by simp, by norm_num, by norm_num⟩, rfl⟩ h1

/-- **The one-forms are positive**, except at the points at which the lines of the curves begin or
end. -/
theorem IsPlugPair.sum_pos {x : M} (hl : ∀ i, x ≠ P.lower i 0) (hup : ∀ i, x ≠ P.upper i 0)
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    0 < ∑ k, η x (fun _ => v k) * extDeriv (𝓡 3) α x ![v (k + 1), v (k + 2)] := by
  by_cases hx : x ∈ interior (core β P.outer)
  · exact h.sum_pos_core hu hx hl hup v hv
  · obtain ⟨x', hx', -, rfl⟩ := P.exists_of_notMem_interior_core hβs hx
    exact (h.sum_pos_iff hx' (h.preservesAt_outer hu hβ hβs hx') v).2 hv

end SeibergWitten.HeegaardPlug
