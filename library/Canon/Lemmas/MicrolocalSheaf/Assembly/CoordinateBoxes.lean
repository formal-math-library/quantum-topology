import Canon.Lemmas.MicrolocalSheaf.Geometry.CotangentChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Coordinate boxes

A box of a chart onto the model space `ℝⁿ` is the set where the coordinates lie in given open
intervals. Boxes of one chart are closed under intersection, form a basis of its domain, and a
non-empty box is diffeomorphic to the model space.

## Main statements

* `MicrolocalSheaf.IsBox.inf`, `MicrolocalSheaf.exists_isBox`, `MicrolocalSheaf.IsBox.diffeomorph`.
-/

open Set TopologicalSpace Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

/-- An increasing diffeomorphism of the line onto an open interval, as a partial homeomorphism. -/
def intervalChart (a b : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)

/-- The values of the chart of an interval lie in it. -/
theorem intervalChart_mem {a b : ℝ} (h : a < b) (t : ℝ) : intervalChart a b t ∈ Ioo a b := by
  have ht : intervalChart a b t ∈ (intervalChart a b).target :=
    (intervalChart a b).map_source (by simp [intervalChart])
  rw [intervalChart, OpenPartialHomeomorph.univBall_target _ (by linarith), Real.ball_eq_Ioo,
    show (a + b) / 2 - (b - a) / 2 = a by ring, show (a + b) / 2 + (b - a) / 2 = b by ring] at ht
  exact ht

/-- Every point of the interval is a value of its chart. -/
theorem intervalChart_right_inv {a b x : ℝ} (h : a < b) (hx : x ∈ Ioo a b) :
    intervalChart a b ((intervalChart a b).symm x) = x := by
  refine (intervalChart a b).right_inv ?_
  rw [intervalChart, OpenPartialHomeomorph.univBall_target _ (by linarith), Real.ball_eq_Ioo,
    show (a + b) / 2 - (b - a) / 2 = a by ring, show (a + b) / 2 + (b - a) / 2 = b by ring]
  exact hx

/-- The chart of an interval is injective. -/
theorem intervalChart_left_inv (a b t : ℝ) : (intervalChart a b).symm (intervalChart a b t) = t :=
  (intervalChart a b).left_inv (by simp [intervalChart])

/-- The chart of an interval is smooth. -/
theorem contDiff_intervalChart (a b : ℝ) : ContDiff ℝ ∞ (intervalChart a b) :=
  OpenPartialHomeomorph.contDiff_univBall

/-- The inverse of the chart of an interval is smooth on it. -/
theorem contDiffOn_intervalChart_symm {a b : ℝ} :
    ContDiffOn ℝ ∞ (intervalChart a b).symm (Ioo a b) := by
  have h := OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤) (c := (a + b) / 2)
    (r := (b - a) / 2)
  rw [Real.ball_eq_Ioo] at h
  refine h.mono (le_of_eq ?_)
  congr 1 <;> ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The set where the coordinates of a chart lie in given open intervals. -/
def IsBox (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (W : Opens M) : Prop :=
  ∃ a b : Fin n → ℝ, (W : Set M) = e.source ∩ e ⁻¹' {x | ∀ i, x i ∈ Ioo (a i) (b i)}

variable {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- Boxes of one chart are closed under intersection. -/
theorem IsBox.inf {W W' : Opens M} (h : IsBox e W) (h' : IsBox e W') : IsBox e (W ⊓ W') := by
  obtain ⟨a, b, hW⟩ := h
  obtain ⟨a', b', hW'⟩ := h'
  refine ⟨fun i ↦ max (a i) (a' i), fun i ↦ min (b i) (b' i), ?_⟩
  rw [Opens.coe_inf, hW, hW']
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioo, max_lt_iff, lt_min_iff]
  exact ⟨fun ⟨⟨h₁, h₂⟩, _, h₄⟩ ↦ ⟨h₁, fun i ↦ ⟨⟨(h₂ i).1, (h₄ i).1⟩, (h₂ i).2, (h₄ i).2⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁, fun i ↦ ⟨(h₂ i).1.1, (h₂ i).2.1⟩⟩, h₁,
      fun i ↦ ⟨(h₂ i).1.2, (h₂ i).2.2⟩⟩⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- Boxes with closure in a compact subset of the domain form a basis there. -/
theorem exists_isBox {x : M} (hx : x ∈ e.source) (hte : e.target = univ) {U : Opens M}
    (hU : x ∈ U) :
    ∃ W : Opens M, IsBox e W ∧ x ∈ W ∧ W ≤ U ∧
      ∃ K : Set M, IsCompact K ∧ (W : Set M) ⊆ K := by
  have hV : e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    refine (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds ?_
    rw [e.left_inv hx]
    exact U.2.mem_nhds hU
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin n),
      (∀ i, y i ∈ Icc (e x i - δ) (e x i + δ)) → y ∈ e.symm ⁻¹' (U : Set M) := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨ε / (n + 1), by positivity, fun y hy ↦ hball ?_⟩
    rw [mem_ball, EuclideanSpace.dist_eq]
    have hd : ∀ i, dist (y i) (e x i) ^ 2 ≤ (ε / (n + 1)) ^ 2 := fun i ↦ by
      refine pow_le_pow_left₀ dist_nonneg ?_ 2
      rw [Real.dist_eq, abs_le]
      constructor <;> [linarith [(hy i).1]; linarith [(hy i).2]]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hd i)).trans_lt ?_
    rw [Real.sqrt_lt' hε, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, div_pow,
      ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm]
    exact mul_lt_mul_of_pos_left (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (pow_pos hε 2)
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | ∀ i, y i ∈ Ioo (e x i - δ) (e x i + δ)}
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.equiv (Fin n) ℝ ⁻¹' univ.pi fun i ↦ Icc (e x i - δ) (e x i + δ)
  have hS : IsOpen S := by
    have h : S = ⋂ i, {y | y i ∈ Ioo (e x i - δ) (e x i + δ)} := by
      ext y
      simp [S]
    rw [h]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  refine ⟨⟨e.source ∩ e ⁻¹' S, e.isOpen_inter_preimage hS⟩, ⟨_, _, rfl⟩,
    ⟨hx, fun i ↦ ⟨by linarith, by linarith⟩⟩, fun y hy ↦ ?_, e.symm '' K, ?_, fun y hy ↦ ?_⟩
  · rw [← e.left_inv hy.1]
    exact hsub _ fun i ↦ ⟨(hy.2 i).1.le, (hy.2 i).2.le⟩
  · refine IsCompact.image_of_continuousOn ?_ (e.continuousOn_symm.mono (hte ▸ subset_univ K))
    exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun i ↦ isCompact_Icc)
  · exact ⟨e y, fun i _ ↦ ⟨(hy.2 i).1.le, (hy.2 i).2.le⟩, e.left_inv hy.1⟩

variable [IsManifold (𝓡 n) ∞ M]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A non-empty box is diffeomorphic to the model space. -/
theorem IsBox.diffeomorph {W : Opens M} (h : IsBox e W) (hW : (W : Set M).Nonempty)
    (he : IsChartOntoModel e) :
    Nonempty (W ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨x₀, hx₀⟩ := hW
  rw [hab] at hx₀
  have hlt : ∀ i, a i < b i := fun i ↦ (hx₀.2 i).1.trans (hx₀.2 i).2
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ WithLp.toLp 2 fun i ↦ intervalChart (a i) (b i) (v i)
  let ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ WithLp.toLp 2 fun i ↦ (intervalChart (a i) (b i)).symm (v i)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_euclidean.2 fun i ↦
    (contDiff_intervalChart _ _).comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  have hmem : ∀ v, e.symm (ψ v) ∈ W := fun v ↦ by
    show e.symm (ψ v) ∈ (W : Set M)
    rw [hab]
    refine ⟨he.symm_mem_source _, fun i ↦ ?_⟩
    rw [e.right_inv (he.mem_target _)]
    exact intervalChart_mem (hlt i) _
  have hbox : ∀ y : W, (y : M) ∈ e.source ∩ e ⁻¹' {x | ∀ i, x i ∈ Ioo (a i) (b i)} :=
    fun y ↦ hab ▸ (y.2 : (y : M) ∈ (W : Set M))
  refine ⟨{ toFun := fun y ↦ ψ' (e y), invFun := fun v ↦ ⟨e.symm (ψ v), hmem v⟩,
            left_inv := fun y ↦ Subtype.ext ?_, right_inv := fun v ↦ ?_,
            contMDiff_toFun := fun y ↦ ?_, contMDiff_invFun := fun v ↦ ?_ }⟩
  · dsimp only
    rw [show ψ (ψ' (e y)) = e y from
      PiLp.ext fun i ↦ intervalChart_right_inv (hlt i) ((hbox y).2 i), e.left_inv (hbox y).1]
  · dsimp only
    rw [e.right_inv (he.mem_target _)]
    exact PiLp.ext fun i ↦ intervalChart_left_inv _ _ _
  · have h₁ : ContDiffAt ℝ ∞ ψ' (e y) := contDiffAt_euclidean.2 fun i ↦
      ((contDiffOn_intervalChart_symm.contDiffAt (isOpen_Ioo.mem_nhds ((hbox y).2 i))).comp (e y)
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt)
    exact ContMDiffAt.comp (f := fun z : W ↦ e z) (g := ψ') y h₁.contMDiffAt ((he.smooth.contMDiffAt
      (e.open_source.mem_nhds (hbox y).1)).comp y contMDiff_subtype_val.contMDiffAt)
  · exact (ContMDiffAt.subtypeVal_comp_iff W _ v).1
      (he.contMDiff_symm.comp hψ.contMDiff v)

end MicrolocalSheaf
