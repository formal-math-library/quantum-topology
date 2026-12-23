/-
The field of an ellipsoid with a Heegaard plug.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Realisation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Time

/-!
# The field of an ellipsoid with a plug

Outside the plug the field and the almost complex structure are those of the ellipsoid. In the plug
the time increases along the field, and the field runs along the lines of the diagram. The zeros are
those points at which the lines of the curves begin or end.

## Main results

* `SeibergWitten.HeegaardPlug.Realisation.mfderiv_time_pos`: the time increases along the field.
* `SeibergWitten.HeegaardPlug.Realisation.eq_of_field_eq_zero`: the zeros of the field.
* `SeibergWitten.HeegaardPlug.Realisation.vector_strip`: the field in the plug.
* `SeibergWitten.HeegaardPlug.Realisation.isProductAt_comp`: the structure outside the plug.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Smooth charts are differentiable. -/
theorem IsSmoothChart.mdifferentiable {E H E' H' A B : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H' B] {f : OpenPartialHomeomorph A B}
    (h : IsSmoothChart I I' f) : f.MDifferentiable I I' :=
  ⟨h.contMDiffOn.mdifferentiableOn (by simp), h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩

/-- The real derivative of a holomorphic function is complex linear. -/
theorem exists_hasMFDerivAt {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] {φ : S' → ℂ}
    {p : S'} (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ p) :
    ∃ A : ℂ →L[ℂ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p (A.restrictScalars ℝ) := by
  let A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ p
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) p φ) A (range 𝓘(ℂ))
      (extChartAt 𝓘(ℂ) p p) := hφ.hasMFDerivAt.2
  exact ⟨A, hφ.hasMFDerivAt.1, h2.restrictScalars ℝ⟩

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s u : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β} {thin : Set (S × ℝ)}

omit [IsManifold (𝓡 3) ∞ X] in
/-- The derivative of the time on the lines of the plug. -/
theorem Plug.mfderiv_time_strip (P : Plug o ι a b c μ β) {q : S × ℝ} (hq : q ∈ P.strip.source)
    (w : ℂ × ℝ) : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (P.strip q)
    (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q w)) = w.2 := by
  have h1 : P.time ∘ P.strip =ᶠ[𝓝 q] Prod.snd :=
    Filter.eventually_of_mem (P.strip.open_source.mem_nhds hq) P.time_strip
  have h2 := mfderiv_comp q (P.contMDiff_time.mdifferentiableAt (by simp))
    (P.isSmoothChart_strip.mdifferentiable.mdifferentiableAt hq)
  rw [h1.mfderiv_eq, mfderiv_snd] at h2
  exact (congrArg (fun A => A w) h2).symm

namespace Realisation

variable (R : Realisation E P u thin)

/-- The two-form in the plug. -/
theorem extDeriv_form {x : M} (hx : x ∈ interior (core β P.outer)) :
    extDeriv (𝓡 3) R.form x = u • extDeriv (𝓡 3) P.form x := by
  have h1 : extDeriv (𝓡 3) R.form x =
      extDeriv (𝓡 3) (differential (𝓡 3) P.time + u • P.form) x := by
    refine extDeriv_congr_of_eqOn isOpen_interior (fun y hy => ?_) hx
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    have h2 := R.form_core y (interior_subset hy) v
    have h3 := differential_apply (P.contMDiff_time.mdifferentiableAt (by simp) (x := y)) v
    have h4 : (fun _ : Fin 1 => v) = ![v] := by
      funext k
      fin_cases k
      rfl
    rw [h4] at h2
    refine h2.trans ?_
    rw [← h3]
    rfl
  rw [h1, extDeriv_add (isSmoothForm_differential P.contMDiff_time) (P.isSmoothForm.const_smul u),
    Manifold.extDeriv_smul, differential,
    extDeriv_extDeriv (isSmoothForm_functionForm P.contMDiff_time), zero_add]
  rfl

/-- The time increases along the field. -/
theorem mfderiv_time_pos (hu : 0 < u) {x : M} (hx : x ∈ interior (core β P.outer))
    (hl : ∀ i, x ≠ P.lower i 0) (hup : ∀ i, x ≠ P.upper i 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (R.vector (R.field x) x)) := by
  have h1 := P.pos x (interior_subset hx) hl hup _ (R.isPositiveFrame.orientation x)
  have h2 (k : Fin 3) : R.isFrame.toBasisAt (mem_univ x) k = R.frame k x :=
    R.isFrame.toBasisAt_coe (mem_univ x) k
  have h5 (j : Fin 3) : ∑ i, (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i • R.frame i x = R.frame j x := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, zero_smul]
    · simp
  have h3 (k : Fin 3) : u * extDeriv (𝓡 3) P.form x ![R.frame (k + 1) x, R.frame (k + 2) x] =
      R.field x k := by
    have h4 := R.extDeriv_apply x (Pi.single (k + 1) 1) (Pi.single (k + 2) 1)
    rw [R.extDeriv_form hx, h5, h5] at h4
    refine h4.trans ?_
    fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
  have h4 := mul_pos hu h1
  rw [Finset.mul_sum] at h4
  refine h4.trans_eq ?_
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (map_sum (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x) (fun k => R.field x k • R.frame k x) _).symm
  rw [map_smul, ← h3 k, h2 k, h2 (k + 1), h2 (k + 2)]
  exact (mul_left_comm _ _ _).trans (mul_comm _ _)

section Outer

variable {x : X} (hx : x ∈ P.outer.source) (hx' : x ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3))

include hx hx'

/-- Outside the plug the structure is the one of the ellipsoid. -/
theorem leftMul_coord (r : ℝ) (a : Fin 3 → ℝ) :
    let b := R.coord (P.outer x) (mfderiv (𝓡 3) (𝓡 3) P.outer x (E.vector a x))
    R.field (P.outer x) ⬝ᵥ b = E.field x ⬝ᵥ a ∧
      R.vector (r • R.field (P.outer x) + R.field (P.outer x) ⨯₃ b) (P.outer x) =
        mfderiv (𝓡 3) (𝓡 3) P.outer x (E.vector (r • E.field x + E.field x ⨯₃ a) x) := by
  have h1 : leftMul R.isFrame R.field (P.outer x)
      (r, mfderiv (𝓡 3) (𝓡 3) P.outer x (E.vector a x)) =
        ((leftMul E.isFrame E.field x (r, E.vector a x)).1,
          mfderiv (𝓡 3) (𝓡 3) P.outer x (leftMul E.isFrame E.field x (r, E.vector a x)).2) :=
    R.leftMul_outer x hx hx' (r, E.vector a x)
  have h2 : leftMul E.isFrame E.field x (r, E.vector a x) =
      (-(E.field x ⬝ᵥ a), E.vector (r • E.field x + E.field x ⨯₃ a) x) := by
    refine (E.leftMul_eq x _).trans ?_
    simp only
    rw [E.coord_vector]
  rw [h2, ExactField.leftMul_eq] at h1
  exact ⟨neg_injective (congrArg Prod.fst h1), congrArg Prod.snd h1⟩

/-- Outside the plug the field is the one of the ellipsoid. -/
theorem vector_outer : R.vector (R.field (P.outer x)) (P.outer x) =
    mfderiv (𝓡 3) (𝓡 3) P.outer x (E.vector (E.field x) x) := by
  have h1 := (R.leftMul_coord hx hx' 1 0).2
  have h2 : E.vector 0 x = 0 := by simp [ExactField.vector]
  rw [h2, map_zero, map_zero, map_zero, map_zero, one_smul, one_smul, add_zero, add_zero] at h1
  exact h1

/-- Outside the plug the field has length one. -/
theorem dotProduct_self_outer : R.field (P.outer x) ⬝ᵥ R.field (P.outer x) = 1 := by
  have h1 := (R.leftMul_coord hx hx' 0 (E.field x)).1
  rw [← R.vector_outer hx hx', E.dotProduct_self] at h1
  rwa [R.coord_vector] at h1

end Outer

/-- The zeros at which the lines of the lower curves begin. -/
theorem lower_zero (i : Fin g) : R.lower i 0 = P.lower i 0 := by
  have h1 : (0 : ℂ × ℝ) ∈ (R.lower i).source := by
    rw [(R.isFlatZero_lower i).source_eq]
    simp
  have h2 := (R.lower_apply i 0 h1).2
  rwa [smul_zero] at h2

/-- The zeros at which the lines of the upper curves end. -/
theorem upper_zero (i : Fin g) : R.upper i 0 = P.upper i 0 := by
  have h1 : (0 : ℂ × ℝ) ∈ (R.upper i).source := by
    rw [(R.isFlatZero_upper i).source_eq]
    simp
  have h2 := (R.upper_apply i 0 h1).2
  rwa [smul_zero] at h2

/-- The zeros of the field. -/
theorem eq_of_field_eq_zero [T2Space M] [CompactSpace X] (hu : 0 < u)
    (hβ : cylinder 1 0 3 ⊆ β.source) {x : M} (hx : R.field x = 0) :
    ∃ i, x = R.lower i 0 ∨ x = R.upper i 0 := by
  by_cases hxc : x ∈ interior (core β P.outer)
  · by_contra! h
    have h1 := R.mfderiv_time_pos hu hxc (fun i => by rw [← R.lower_zero]; exact (h i).1)
      fun i => by rw [← R.upper_zero]; exact (h i).2
    have h2 : R.vector (R.field x) x = 0 := by simp [ExactField.vector, hx]
    rw [h2, map_zero] at h1
    exact lt_irrefl _ h1
  · obtain ⟨x', hx', hxb, rfl⟩ := P.exists_of_notMem_interior_core hβ hxc
    have h1 := R.dotProduct_self_outer hx' fun h => hxb (image_mono (prod_mono
      (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by norm_num) (by norm_num))) h)
    rw [hx, dotProduct_zero] at h1
    exact absurd h1 zero_ne_one

section Strip

variable {q : S × ℝ} (hq : q ∈ P.strip.source)

include hq

/-- The field along the lines of the plug. -/
theorem exists_vector_strip (hu : 0 < u) (hc : IsAreaPrimitive a b c μ) : ∃ k : ℝ, 0 < k ∧
    R.vector (R.field (P.strip q)) (P.strip q) =
      k • mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q ((0 : ℂ), (1 : ℝ)) := by
  have hx : P.strip q ∈ interior (core β P.outer) := P.strip_target (P.strip.map_source hq)
  have h1 (v w : ℂ × ℝ) : extDeriv (𝓡 3) P.form (P.strip q)
      ![mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q v,
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q w] =
      extDeriv 𝓘(ℝ, ℂ) μ q.1 ![v.1, w.1] := by
    have h2 := congrArg (fun A => A ![v, w]) (P.extDeriv_strip q hq)
    simp only [pullback_apply, mfderiv_fst] at h2
    refine Eq.trans (congrArg _ ?_) (h2.trans (congrArg _ ?_)) <;>
    · funext j
      fin_cases j <;> rfl
  have h0 : R.field (P.strip q) ≠ 0 := by
    intro h0
    have h2 : extDeriv (𝓡 3) P.form (P.strip q) = 0 := by
      have h3 : extDeriv (𝓡 3) R.form (P.strip q) = 0 := by
        refine ContinuousAlternatingMap.ext_fin_two fun v w => ?_
        have h4 := R.extDeriv_apply (P.strip q) (R.coord _ v) (R.coord _ w)
        rw [h0, zero_dotProduct] at h4
        refine Eq.trans ?_ h4
        exact congrArg₂ (fun v w => extDeriv (𝓡 3) R.form (P.strip q) ![v, w])
          (R.vector_coord _ v).symm (R.vector_coord _ w).symm
      rw [R.extDeriv_form hx] at h3
      exact (smul_eq_zero.1 h3).resolve_left hu.ne'
    have h3 := h1 (1, 0) (I * 1, 0)
    rw [h2] at h3
    have h4 : q.1 ∉ c.symm '' closedBall 0 1 := by
      rw [P.strip_source] at hq
      exact hq.1
    exact (hc.extDeriv_pos q.1 h4 1 one_ne_zero).ne h3
  have h2 := R.mfderiv_time_pos hu hx (fun i h => h0 (by
    rw [h, ← R.lower_zero, (R.isFlatZero_lower i).field_zero])) fun i h => h0 (by
    rw [h, ← R.upper_zero, (R.isFlatZero_upper i).field_zero])
  obtain ⟨k, hk⟩ := R.exists_eq_smul h0
    (u := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q ((0 : ℂ), (1 : ℝ))) fun w => by
      obtain ⟨w, rfl⟩ := P.isSmoothChart_strip.mdifferentiable.mfderiv_surjective hq w
      rw [R.extDeriv_form hx]
      refine (congrArg (u * ·) (h1 (0, 1) w)).trans ?_
      have h3 : extDeriv 𝓘(ℝ, ℂ) μ q.1 ![(0 : ℂ), w.1] = 0 :=
        ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl
      exact (congrArg (u * ·) h3).trans (mul_zero u)
  have h3 := P.mfderiv_time_strip hq (0, 1)
  rw [hk, map_smul] at h3
  have h4 : 0 < k := pos_of_mul_pos_left (h3.trans_gt one_pos) h2.le
  exact ⟨k⁻¹, inv_pos.2 h4, by rw [hk, inv_smul_smul₀ h4.ne']⟩

/-- The product structure in the plug. -/
theorem vector_strip (hu : 0 < u) (hc : IsAreaPrimitive a b c μ) (hq' : q ∉ thin) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) P.strip q ((0 : ℂ), (1 : ℝ)) =
      R.vector (R.field (P.strip q)) (P.strip q) := by
  obtain ⟨k, hk, h⟩ := R.exists_vector_strip hq hu hc
  have hx : P.strip q ∈ core β P.outer := interior_subset (P.strip_target (P.strip.map_source hq))
  have hh : P.strip q ∉ R.handles := fun h => hq' (R.strip_preimage_handles ⟨hq, h⟩)
  have h1 := R.mfderiv_time (P.strip q) hx hh (R.field (P.strip q))
  have h2 := P.mfderiv_time_strip hq (0, 1)
  rw [R.dotProduct_self _ hx hh, h, map_smul] at h1
  have h3 : k = 1 := by
    rw [← h1]
    exact (mul_one k).symm.trans (congrArg (k * ·) h2.symm)
  rw [h, h3, one_smul]

end Strip

/-- Outside the plug the structure is a product along the lines of the ellipsoid. -/
theorem isProductAt_comp {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] {h : S' → ℝ}
    {f : S' × ℝ → M} {q : S' × ℝ} {φ : S' → ℂ} (hφ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ φ q.1)
    (hh : h =ᶠ[𝓝 q.1] fun p => E.height (φ p))
    (hf : f =ᶠ[𝓝 q] fun q => P.outer (E.line (φ q.1, q.2)))
    (hx : E.line (φ q.1, q.2) ∈ P.outer.source)
    (hx' : E.line (φ q.1, q.2) ∉ β '' cylinder (2 / 3) (2 / 3) (7 / 3)) :
    R.IsProductAt h f q := by
  obtain ⟨A, hA⟩ := exists_hasMFDerivAt (hφ.mdifferentiableAt (by simp))
  have hE := E.isProductAt (φ q.1, q.2)
  have hφ' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ q.1 := ⟨hφ.1, hφ.2.restrict_scalars ℝ⟩
  have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (Prod.map φ id) q
      ((A.restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)) := by
    have h1 := hA.prodMap (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) q.2)
    rw [hA.mfderiv, mfderiv_id] at h1
    exact h1
  have h2 := (E.contMDiff_line.mdifferentiableAt (by simp) (x := (φ q.1, q.2))).hasMFDerivAt
  have h3 := (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt hx).hasMFDerivAt
  have h4 := (h3.comp q (h2.comp q h1)).congr_of_eventuallyEq hf
  have h5 := ((hE.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp q.1
    hA).congr_of_eventuallyEq hh
  refine ⟨(hE.contMDiffAt.comp q.1 hφ').congr_of_eventuallyEq hh, ?_, fun w => ?_⟩
  · rw [h4.mfderiv, hf.self_of_nhds, R.vector_outer hx hx', ← hE.mfderiv_apply]
    refine congrArg (mfderiv (𝓡 3) (𝓡 3) P.outer (E.line (φ q.1, q.2))) ?_
    refine congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line (φ q.1, q.2)) ?_
    exact Prod.ext (map_zero A) rfl
  · have h6 := R.leftMul_outer _ hx hx'
      (-(show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) E.height (φ q.1) (A w)),
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line (φ q.1, q.2) (A w, (0 : ℝ)))
    have h7 := hE.leftMul_apply (A w)
    have h8 : A (I * w) = I * A w := A.map_smul I w
    rw [h4.mfderiv, h5.mfderiv, hf.self_of_nhds]
    refine h6.trans ((congrArg (Prod.map id (mfderiv (𝓡 3) (𝓡 3) P.outer
      (E.line (φ q.1, q.2)))) h7).trans ?_)
    rw [← h8]
    rfl

end Realisation

end SeibergWitten.HeegaardPlug
