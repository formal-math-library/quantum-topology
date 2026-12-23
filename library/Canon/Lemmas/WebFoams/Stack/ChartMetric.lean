/-
Metrics of a bifold given in some of its charts.
-/
import Canon.Lemmas.WebFoams.Atlas.Metric
import Canon.Lemmas.WebFoams.Stack.Lifts

/-!
# Metrics given in some charts

Gram matrices in charts that cover an open set, matched by the changes of these charts, are those of
one metric over the open set.

## Main definitions

* `WebFoams.pullGram`: Gram matrices carried back along a map of charts.

## Main results

* `WebFoams.exists_isMetricOn`: the metric.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {W : Set M} {J : Set A.Index}
  {G : A.Index → Coord n → Matrix (Fin n) (Fin n) ℝ}

/-- The matrix `G` carried back along the map `ψ`. -/
def pullGram (G : Coord n → Matrix (Fin n) (Fin n) ℝ) (ψ : Coord n → Coord n) (x : Coord n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (jacobian ψ x)ᵀ * G (ψ x) * jacobian ψ x

/-- Matrices are carried back along a composite in two steps. -/
theorem pullGram_comp {G : Coord n → Matrix (Fin n) (Fin n) ℝ} {φ ψ : Coord n → Coord n}
    {x : Coord n} (hφ : DifferentiableAt ℝ φ (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    pullGram G (φ ∘ ψ) x = pullGram (pullGram G φ) ψ x := by
  simp only [pullGram, jacobian_comp hφ hψ, Matrix.transpose_mul, Matrix.mul_assoc,
    Function.comp_apply]

section

variable (hl : ∀ i ∈ J, ∀ j ∈ J, ∀ V ψ, A.IsLift i j V ψ → ∀ r ∈ V, A.chart i r ∈ W →
  pullGram (G j) ψ r = G i r)
include hl

/-- The matrix carried back does not depend on the change of charts. -/
theorem pullGram_eq {i j l : A.Index} (hj : j ∈ J) (hl' : l ∈ J) {U V : Set (Coord n)}
    {ψ φ : Coord n → Coord n} (h : A.IsLift i j U ψ) (h' : A.IsLift i l V φ) {r : Coord n}
    (hr : r ∈ U ∩ V) (hW : A.chart i r ∈ W) : pullGram (G l) φ r = pullGram (G j) ψ r := by
  obtain ⟨O, χ, hO, hrO, hOd, hχr, hm, hχ, hc⟩ := A.exists_lift j l (ψ r) (h.2.2.1 hr.1) (φ r)
    (h'.2.2.1 hr.2) ((h.2.2.2.2 r hr.1).trans (h'.2.2.2.2 r hr.2).symm)
  have hχl : A.IsLift j l O χ := ⟨hO, hOd, hm, hχ, hc⟩
  have hcl := isLift_comp hχl h
  obtain ⟨s, hs, e, hJ⟩ := exists_jacobian_eq hcl h' ⟨⟨hr.1, hrO⟩, hr.2⟩
  have hWψ : A.chart j (ψ r) ∈ W := (h.2.2.2.2 r hr.1).symm ▸ hW
  have hWχ : A.chart l (χ (ψ r)) ∈ W := (hc _ hrO).symm ▸ hWψ
  have e1 : pullGram (G l) (signAct s) ((χ ∘ ψ) r) = G l ((χ ∘ ψ) r) :=
    hl l hl' l hl' _ _ (isLift_signAct l hs) _ (hχl.2.2.1 hrO) hWχ
  have e2 : pullGram (G l) φ r = pullGram (G l) (χ ∘ ψ) r := by
    rw [pullGram, hJ, e, pullGram, ← e1, pullGram]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e2, pullGram_comp (isLift_differentiableAt hχl hrO) (isLift_differentiableAt h hr.1),
    pullGram, hl j hj l hl' O χ hχl _ hrO hWψ, pullGram]

end

/-- **A metric given in some charts**: Gram matrices in the charts in `J`, which cover the open set
`W`, extend to all charts. -/
theorem exists_isMetricOn (hW : IsOpen W) (hJ : ∀ p ∈ W, ∃ i ∈ J, ∃ x ∈ A.domain i, A.chart i x = p)
    (hG : ∀ i ∈ J, ∀ μ ν, ContDiffOn ℝ ∞ (fun x => G i x μ ν) (A.domain i ∩ A.chart i ⁻¹' W))
    (hp : ∀ i ∈ J, ∀ x ∈ A.domain i, A.chart i x ∈ W → (G i x).PosDef)
    (hl : ∀ i ∈ J, ∀ j ∈ J, ∀ V ψ, A.IsLift i j V ψ → ∀ r ∈ V, A.chart i r ∈ W →
      (jacobian ψ r)ᵀ * G j (ψ r) * jacobian ψ r = G i r) :
    ∃ G' : A.Index → Coord n → Matrix (Fin n) (Fin n) ℝ, IsMetricOn A W G' ∧
      ∀ i ∈ J, ∀ x ∈ A.domain i, A.chart i x ∈ W → G' i x = G i x := by
  classical
  have hex : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ W →
      ∃ j ∈ J, ∃ V ψ, A.IsLift i j V ψ ∧ x ∈ V := fun i x hx hxW => by
    obtain ⟨j, hj, y, hy, e⟩ := hJ _ hxW
    obtain ⟨V, ψ, hV, hxV, hVi, -, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy e.symm
    exact ⟨j, hj, V, ψ, ⟨hV, hVi, hm, hψ, hc⟩, hxV⟩
  choose! j hj V ψ hψ hxV using hex
  set G' : A.Index → Coord n → Matrix (Fin n) (Fin n) ℝ := fun i x =>
    pullGram (G (j i x)) (ψ i x) x
  have key : ∀ {i l : A.Index} {U : Set (Coord n)} {φ : Coord n → Coord n} {r : Coord n}, l ∈ J →
      A.IsLift i l U φ → r ∈ U → A.chart i r ∈ W → G' i r = pullGram (G l) φ r :=
    fun {i l U φ r} hlJ h hr hrW => pullGram_eq hl hlJ (hj i r (h.2.1 hr) hrW) h
      (hψ i r (h.2.1 hr) hrW) ⟨hr, hxV i r (h.2.1 hr) hrW⟩ hrW
  refine ⟨G', ⟨fun i μ ν x hx => ?_, fun i x hx hxW => ?_, fun i l U φ hφ r hr hrW => ?_⟩,
    fun i hi x hx hxW => ?_⟩
  · have hl' := hψ i x hx.1 hx.2
    have hφ := hl'.2.2.2.1
    have hO : IsOpen (A.domain i ∩ A.chart i ⁻¹' W) :=
      (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hW
    have hm : MapsTo (ψ i x) (V i x ∩ (A.domain i ∩ A.chart i ⁻¹' W))
        (A.domain (j i x) ∩ A.chart (j i x) ⁻¹' W) := fun r hr =>
      ⟨hl'.2.2.1 hr.1, mem_preimage.2 ((hl'.2.2.2.2 r hr.1).symm ▸ hr.2.2)⟩
    have h1 : ContDiffOn ℝ ∞ (fun r => pullGram (G (j i x)) (ψ i x) r μ ν)
        (V i x ∩ (A.domain i ∩ A.chart i ⁻¹' W)) := by
      simp only [pullGram, Matrix.mul_apply, Matrix.transpose_apply]
      have hJ' := fun a b => (contDiffOn_jacobian hl'.1 hφ a b).mono
        (inter_subset_left (t := A.domain i ∩ A.chart i ⁻¹' W))
      exact ContDiffOn.sum fun b _ => (ContDiffOn.sum fun a _ => (hJ' a μ).mul
        ((hG _ (hj i x hx.1 hx.2) a b).comp (hφ.mono inter_subset_left) hm)).mul (hJ' b ν)
    have hn := (hl'.1.inter hO).mem_nhds ⟨hxV i x hx.1 hx.2, hx⟩
    refine ((h1.contDiffAt hn).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hn] with r hr
    rw [key (hj i x hx.1 hx.2) hl' hr.1 hr.2.2]
  · have hl' := hψ i x hx hxW
    have hV := hxV i x hx hxW
    have hd : IsUnit (jacobian (ψ i x) x) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_jacobian_eq_det_fderiv, isUnit_iff_ne_zero]
      exact det_fderiv_lift_ne_zero hl' hV
    have h := (hp _ (hj i x hx hxW) _ (hl'.2.2.1 hV)
      ((hl'.2.2.2.2 x hV).symm ▸ hxW)).conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit hd)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have hW' : A.chart l (φ r) ∈ W := (hφ.2.2.2.2 r hr).symm ▸ hrW
    have hl' := hψ l (φ r) (hφ.2.2.1 hr) hW'
    have hV := hxV l (φ r) (hφ.2.2.1 hr) hW'
    rw [key (hj l _ (hφ.2.2.1 hr) hW') (isLift_comp hl' hφ) ⟨hr, hV⟩ hrW,
      pullGram_comp (isLift_differentiableAt hl' hV) (isLift_differentiableAt hφ hr)]
    rfl
  · rw [key hi (isLift_id i) hx hxW, pullGram, jacobian_id]
    simp

end WebFoams

end
