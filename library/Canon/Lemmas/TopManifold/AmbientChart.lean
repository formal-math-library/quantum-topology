/-
Half-space charts of subspaces cut out by charts of the ambient space.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.HalfSpaceChart

/-!
# Half-space charts from ambient charts

If, in the domain of a chart of the ambient space with values in `ℝⁿ`, a subspace consists of the
points with nonnegative coordinate of index `0`, the chart restricts to a chart of the subspace
in the half-space.  To make such charts from product charts, `ℝⁿ⁺¹` is `ℝⁿ × ℝ` with the last
factor read as the coordinate of index `0`.

## Main definitions and results

* `TopManifold.consCoord`: the homeomorphism `ℝⁿ × ℝ ≃ₜ ℝⁿ⁺¹`.
* `TopManifold.exists_halfSpace_chart_of_ambient`: the restricted chart.
-/

open Set Topology

namespace TopManifold

/-- `ℝⁿ × ℝ ≃ₜ ℝⁿ⁺¹`, the last factor becoming the coordinate of index `0`. -/
noncomputable def consCoord (n : ℕ) :
    EuclideanSpace ℝ (Fin n) × ℝ ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.2 p.1.ofLp)
  invFun v := (WithLp.toLp 2 fun i => v i.succ, v 0)
  left_inv p := by simp
  right_inv v := by
    ext i
    induction i using Fin.cases <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    induction i using Fin.cases with
    | zero => simpa using continuous_snd
    | succ j =>
      simp only [Fin.cons_succ]
      exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
  continuous_invFun :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin n =>
      (EuclideanSpace.proj i.succ).continuous)).prodMk
      (EuclideanSpace.proj (0 : Fin (n + 1))).continuous

/-- The coordinate of index `0` of `consCoord n p` is the last factor. -/
theorem consCoord_apply_zero (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    consCoord n p 0 = p.2 :=
  Fin.cons_zero (α := fun _ : Fin (n + 1) => ℝ) p.2 p.1.ofLp

variable {n : ℕ} [NeZero n] {Z : Type*} [TopologicalSpace Z]

/-- **A chart of the ambient space restricts to a chart of a subspace in the half-space**, when
in its domain the subspace consists of the points of nonnegative coordinate of index `0`. -/
theorem exists_halfSpace_chart_of_ambient (Θ : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin n)))
    (A : Set Z) (hA : ∀ z ∈ Θ.source, z ∈ A ↔ 0 ≤ Θ z 0) (a : A) (ha : (a : Z) ∈ Θ.source) :
    ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace n),
      a ∈ Φ.source ∧ (Φ a).1 0 = Θ a 0 := by
  classical
  have hclamp : ∀ b : A, (b : Z) ∈ Θ.source → (clampZeroth (Θ b)).1 = Θ b := fun b hb => by
    show setZeroth (Θ b) (max (Θ b 0) 0) = Θ b
    rw [max_eq_left ((hA b hb).1 b.2), setZeroth_self]
  have hmem : ∀ v : EuclideanHalfSpace n, v.1 ∈ Θ.target → Θ.symm v.1 ∈ A := fun v hv =>
    (hA _ (Θ.map_target hv)).2 (by rw [Θ.right_inv hv]; exact v.2)
  let f : EuclideanHalfSpace n → A := fun v => if h : Θ.symm v.1 ∈ A then ⟨_, h⟩ else a
  have hf : ∀ v : EuclideanHalfSpace n, v.1 ∈ Θ.target → (f v : Z) = Θ.symm v.1 := fun v hv => by
    simp only [f, dif_pos (hmem v hv)]
  refine ⟨
    { toFun := fun b => clampZeroth (Θ b)
      invFun := f
      source := Subtype.val ⁻¹' Θ.source
      target := Subtype.val ⁻¹' Θ.target
      map_source' := fun b hb => by
        show (clampZeroth (Θ b)).1 ∈ Θ.target
        rw [hclamp b hb]; exact Θ.map_source hb
      map_target' := fun v hv => by
        show (f v : Z) ∈ Θ.source
        rw [hf v hv]; exact Θ.map_target hv
      left_inv' := fun b hb => by
        have h : (clampZeroth (Θ b)).1 ∈ Θ.target := by rw [hclamp b hb]; exact Θ.map_source hb
        refine Subtype.ext ((hf _ h).trans ?_)
        rw [hclamp b hb, Θ.left_inv hb]
      right_inv' := fun v hv => by
        refine Subtype.ext ?_
        rw [hclamp (f v) (by rw [hf v hv]; exact Θ.map_target hv), hf v hv, Θ.right_inv hv]
      open_source := Θ.open_source.preimage continuous_subtype_val
      open_target := Θ.open_target.preimage continuous_subtype_val
      continuousOn_toFun := continuous_clampZeroth.comp_continuousOn
        (Θ.continuousOn.comp continuous_subtype_val.continuousOn fun b hb => hb)
      continuousOn_invFun := by
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact (Θ.continuousOn_symm.comp continuous_subtype_val.continuousOn fun v hv => hv).congr
          fun v hv => hf v hv }, ha, ?_⟩
  show (clampZeroth (Θ a)).1 0 = _
  rw [hclamp a ha]

end TopManifold
