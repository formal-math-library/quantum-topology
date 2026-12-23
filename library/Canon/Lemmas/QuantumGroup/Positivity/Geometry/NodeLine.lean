/-
The lines of the minors of the nodes.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.Minors
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeAtlas
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Global

/-!
# The lines of the nodes

The minors of the frame of a node in a chart are holomorphic, do not all vanish and are multiplied
by a factor when the chart changes, so they span a line over the atlas of the flags; its curvature
is the class of the node.  Together the lines move with every tangent vector: a free parameter is,
up to sign, a minor.

* `HodgeRiemann.Configuration.IsValid.nodeMinors`: the vector of a node in a chart.
* `HodgeRiemann.Configuration.IsValid.nodeLine`: the family of lines.
* `HodgeRiemann.Configuration.IsValid.exists_node_moves`: the lines move with every vector.
-/

open Finset
open scoped ContDiff

noncomputable section

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

variable (c) in
/-- The dimension of a node. -/
abbrev kernelCard (r : Fin c.numNodes) : ℕ :=
  (c.blockSet (c.nodeBlock r)).card - c.codim r

/-- A numbering of a kernel set. -/
def IsValid.kernelNumbering (h : c.IsValid) (σ : c.PickIndex) (r : Fin c.numNodes) :
    Fin (c.kernelCard r) ≃ c.kernel σ.1 r :=
  (Finset.equivFinOfCardEq (by
    have := h.card_kernel σ.1 r σ.2
    rw [kernelCard]
    omega)).symm

/-- The minors of the frame of a node in a chart. -/
def IsValid.nodeMinors (h : c.IsValid) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (r : Fin c.numNodes) : (Fin (c.kernelCard r) → X) → ℂ :=
  tupleMinor fun i => h.chartFrame σ u r (h.kernelNumbering σ r i)

theorem IsValid.contDiff_nodeMinors (h : c.IsValid) (σ : c.PickIndex) (r : Fin c.numNodes) :
    ContDiff ℂ ∞ fun u => h.nodeMinors σ u r := by
  refine contDiff_pi.2 fun f => ?_
  simp only [nodeMinors, tupleMinor, Matrix.det_apply']
  exact ContDiff.sum fun π _ => contDiff_const.mul
    (contDiff_prod fun i _ => h.contDiff_chartFrame σ r _ _)

/-- The minor at the kernel set is one. -/
theorem IsValid.nodeMinors_self (h : c.IsValid) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (r : Fin c.numNodes) :
    h.nodeMinors σ u r (fun i => (h.kernelNumbering σ r i : X)) = 1 := by
  have h1 : (Matrix.of fun i j =>
      h.chartFrame σ u r (h.kernelNumbering σ r i) (h.kernelNumbering σ r j : X)) = 1 := by
    ext i j
    rw [Matrix.of_apply, chartFrame, isEchelon_frame σ.2 r _ (h.kernelNumbering σ r i).2 _
      (h.kernelNumbering σ r j).2, Pi.single_apply, Matrix.one_apply]
    exact if_congr (Subtype.coe_inj.trans
      ((h.kernelNumbering σ r).injective.eq_iff.trans eq_comm)) rfl rfl
  rw [nodeMinors, tupleMinor, h1, Matrix.det_one]

/-- A free parameter is a minor. -/
theorem IsValid.nodeMinors_update (h : c.IsValid) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    (r : Fin c.numNodes) (a : X) (ha : a ∈ c.kernel σ.1 r \ c.lowSet σ.1 (c.low r)) :
    h.nodeMinors σ u r (fun i => if (h.kernelNumbering σ r i : X) = a then σ.1 r
      else h.kernelNumbering σ r i) = u (h.slotEquiv σ ⟨r, a, ha⟩) := by
  obtain ⟨i₀, hi₀⟩ := (h.kernelNumbering σ r).surjective ⟨a, (Finset.mem_sdiff.1 ha).1⟩
  set y : Fin (c.kernelCard r) → ℂ := fun i =>
    h.chartFrame σ u r (h.kernelNumbering σ r i) (σ.1 r) with hy
  have h1 : (Matrix.of fun i j => h.chartFrame σ u r (h.kernelNumbering σ r i)
      (if (h.kernelNumbering σ r j : X) = a then σ.1 r else h.kernelNumbering σ r j)) =
      (1 : Matrix _ _ ℂ).updateCol i₀ y := by
    ext i j
    rw [Matrix.updateCol_apply, Matrix.of_apply]
    by_cases hj : j = i₀
    · subst hj
      rw [if_pos rfl, if_pos (congrArg Subtype.val hi₀)]
    · rw [if_neg hj, if_neg fun hja => hj ((h.kernelNumbering σ r).injective
        (Subtype.ext (hja.trans (congrArg Subtype.val hi₀).symm))),
        chartFrame, isEchelon_frame σ.2 r _ (h.kernelNumbering σ r i).2 _
          (h.kernelNumbering σ r j).2, Pi.single_apply, Matrix.one_apply]
      exact if_congr (Subtype.coe_inj.trans
        ((h.kernelNumbering σ r).injective.eq_iff.trans eq_comm)) rfl rfl
  rw [nodeMinors, tupleMinor, h1, ← Matrix.cramer_apply, Matrix.cramer_one]
  simp only [hy, Module.End.one_apply, hi₀, chartFrame]
  rw [frame_apply_pick σ.2 (Finset.mem_sdiff.1 ha).1,
    coefficient_of_notMem (Finset.mem_sdiff.1 ha).2]
  exact h.chartParam_apply σ u ⟨r, a, ha⟩

/-- The minors of the nodes as lines over the atlas of the flags. -/
def IsValid.nodeLine (h : c.IsValid) (hn : c.IsNested) (r : Fin c.numNodes) :
    (h.nodeAtlas hn).LineFamily (Fin (c.kernelCard r) → X) where
  vec σ u := h.nodeMinors σ u r
  contDiff_vec σ := h.contDiff_nodeMinors σ r
  ne_zero σ u h0 := one_ne_zero (h.nodeMinors_self σ u r ▸ congrFun h0 _)
  compatible σ τ u hu := by
    set w := (h.nodeAtlas hn).trans σ τ u
    refine ⟨(Matrix.of fun i l => h.chartFrame τ w r (h.kernelNumbering τ r i)
      (h.kernelNumbering σ r l : X)).det, ?_⟩
    rw [nodeMinors, nodeMinors, ← tupleMinor_changed]
    congr 1
    funext i
    have hmem : h.chartFrame τ w r (h.kernelNumbering τ r i) ∈
        echelonSpace (c.kernel σ.1 r) (h.chartFrame σ u r) := by
      change _ ∈ h.nodeParam σ u r
      rw [← h.nodeSpace_trans hn hu]
      exact (isEchelon_frame τ.2 r).mem (h.kernelNumbering τ r i).2
    conv_lhs => rw [mem_echelonSpace.1 hmem, ← Finset.sum_coe_sort,
      ← (h.kernelNumbering σ r).sum_comp]
    rfl

/-- Every tangent vector moves the line of one of the nodes. -/
theorem IsValid.exists_node_moves (h : c.IsValid) (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ)
    {a : Fin c.nodeDim → ℂ} (ha : a ≠ 0) :
    ∃ r, ∀ b : ℂ,
      fderiv ℝ (fun v => h.nodeMinors σ v r) u a ≠ b • h.nodeMinors σ u r := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨⟨r, x, hx⟩, rfl⟩ := (h.slotEquiv σ).surjective i
  refine ⟨r, fun b hb => hi ?_⟩
  have hd : DifferentiableAt ℝ (fun v => h.nodeMinors σ v r) u :=
    (((h.contDiff_nodeMinors σ r).restrict_scalars ℝ).differentiable (by simp)).differentiableAt
  have hcomp : ∀ f, fderiv ℝ (fun v => h.nodeMinors σ v r) u a f =
      fderiv ℝ (fun v => h.nodeMinors σ v r f) u a := fun f => by
    rw [fderiv_apply hd f]
    rfl
  have h0 := congrFun hb fun i => (h.kernelNumbering σ r i : X)
  rw [hcomp, Pi.smul_apply, h.nodeMinors_self, smul_eq_mul, mul_one] at h0
  simp only [h.nodeMinors_self, fderiv_const_apply] at h0
  have h1 := congrFun hb fun i => if (h.kernelNumbering σ r i : X) = x then σ.1 r
    else h.kernelNumbering σ r i
  rw [hcomp, Pi.smul_apply, ← h0] at h1
  simp only [h.nodeMinors_update σ _ r x hx] at h1
  have happ : fderiv ℝ (fun v : Fin c.nodeDim → ℂ => v (h.slotEquiv σ ⟨r, x, hx⟩)) u =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c.nodeDim => ℂ)
        (h.slotEquiv σ ⟨r, x, hx⟩) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c.nodeDim => ℂ)
      (h.slotEquiv σ ⟨r, x, hx⟩)).fderiv
  rw [happ] at h1
  simpa using h1

end HodgeRiemann.Configuration
