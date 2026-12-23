/-
A smooth positively oriented orthonormal frame over each chart of a Riemannian three-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Orthonormal frames over the charts of a three-manifold

A Riemannian metric read in the preferred chart at a point is a smooth family of inner products
on the model space (`Manifold.metricInChart`).  Orthonormalising the coordinate vectors and
changing the last one by a locally constant sign gives, on the whole image of the chart, a smooth
family of triples which the chart carries to positively oriented orthonormal bases of the tangent
spaces (`Manifold.exists_orthonormal_frame_inChart`).
-/

open Module Set Filter
open scoped Manifold ContDiff Topology Bundle

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
  (fun x : M => TangentSpace (𝓡 3) x))

/-- The metric read in the preferred chart at `x₀`, at the coordinates `z`. -/
def metricInChart (x₀ : M) (z : EuclideanSpace ℝ (Fin 3)) (v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  g.inner ((extChartAt (𝓡 3) x₀).symm z)
    (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
      ((extChartAt (𝓡 3) x₀).symm z) v)
    (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
      ((extChartAt (𝓡 3) x₀).symm z) w)

variable {g} {x₀ : M}

/-- The metric read in a chart is symmetric. -/
theorem metricInChart_symm (z v w : EuclideanSpace ℝ (Fin 3)) :
    metricInChart g x₀ z v w = metricInChart g x₀ z w v :=
  g.symm _ _ _

/-- The metric read in a chart is additive in the first vector. -/
theorem metricInChart_add_left (z u v w : EuclideanSpace ℝ (Fin 3)) :
    metricInChart g x₀ z (u + v) w = metricInChart g x₀ z u w + metricInChart g x₀ z v w := by
  simp only [metricInChart, map_add]
  exact DFunLike.congr_fun ((g.inner _).map_add _ _) _

/-- The metric read in a chart is homogeneous in the first vector. -/
theorem metricInChart_smul_left (z v w : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    metricInChart g x₀ z (c • v) w = c * metricInChart g x₀ z v w := by
  simp only [metricInChart, map_smul]
  exact DFunLike.congr_fun ((g.inner _).map_smul _ _) _

/-- The metric read in a chart is homogeneous in the second vector. -/
theorem metricInChart_smul_right (z v w : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    metricInChart g x₀ z v (c • w) = c * metricInChart g x₀ z v w := by
  rw [metricInChart_symm, metricInChart_smul_left, metricInChart_symm]

/-- The metric read in a chart commutes with finite sums in the first vector. -/
theorem metricInChart_sum_left {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin 3)) (z w : EuclideanSpace ℝ (Fin 3)) :
    metricInChart g x₀ z (∑ i ∈ s, u i) w = ∑ i ∈ s, metricInChart g x₀ z (u i) w := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using metricInChart_smul_left (g := g) (x₀ := x₀) z 0 w 0
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, metricInChart_add_left, ih]

/-- Changing coordinates from the chart at `x₀` and back gives the vector. -/
theorem tangentCoordChange_inv_apply {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (v : EuclideanSpace ℝ (Fin 3)) :
    tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z) x₀ ((extChartAt (𝓡 3) x₀).symm z)
      (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
        ((extChartAt (𝓡 3) x₀).symm z) v) = v := by
  have hs := (extChartAt (𝓡 3) x₀).map_target hz
  exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans
    (tangentCoordChange_self hs)

/-- The metric read in a chart is positive on the image of the chart. -/
theorem metricInChart_self_pos {z v : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (hv : v ≠ 0) : 0 < metricInChart g x₀ z v v :=
  g.pos _ _ fun h => hv ((tangentCoordChange_inv_apply hz v).symm.trans
    ((congrArg _ h).trans (map_zero _)))

/-- The metric of two fixed vectors read in a chart is smooth. -/
theorem contDiffOn_metricInChart_const (v w : EuclideanSpace ℝ (Fin 3)) :
    ContDiffOn ℝ ∞ (fun z => metricInChart g x₀ z v w) (extChartAt (𝓡 3) x₀).target := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hsec : ∀ v : EuclideanSpace ℝ (Fin 3), ContMDiffOn (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞
      (fun z => (⟨(extChartAt (𝓡 3) x₀).symm z, tangentCoordChange (𝓡 3) x₀
        ((extChartAt (𝓡 3) x₀).symm z) ((extChartAt (𝓡 3) x₀).symm z) v⟩ :
          TangentBundle (𝓡 3) M)) (extChartAt (𝓡 3) x₀).target := fun v => by
    have h1 : ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)))) ∞
        (fun x => (⟨x, tangentCoordChange (𝓡 3) x₀ x x v⟩ : TangentBundle (𝓡 3) M))
        (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀).baseSet := by
      refine ((trivializationAt (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3)) x₀).contMDiffOn_section_baseSet_iff).2 ?_
      refine (contMDiffOn_const (c := v)).congr fun x hx => ?_
      have hs : x ∈ (extChartAt (𝓡 3) x₀).source := by rw [extChartAt_source]; exact hx
      exact (tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source x⟩, hs⟩).trans
        (tangentCoordChange_self hs)
    exact h1.comp (contMDiffOn_extChartAt_symm x₀) fun z hz => by
      show (extChartAt (𝓡 3) x₀).symm z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source
      rw [← extChartAt_source (I := 𝓡 3)]
      exact (extChartAt (𝓡 3) x₀).map_target hz
  exact ((hsec v).inner_bundle (hsec w)).contDiffOn

/-- The metric of two smooth families of vectors read in a chart is smooth. -/
theorem contDiffOn_metricInChart {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiffOn ℝ ∞ v (extChartAt (𝓡 3) x₀).target)
    (hw : ContDiffOn ℝ ∞ w (extChartAt (𝓡 3) x₀).target) :
    ContDiffOn ℝ ∞ (fun z => metricInChart g x₀ z (v z) (w z)) (extChartAt (𝓡 3) x₀).target := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hb : ∀ z, metricInChart g x₀ z (v z) (w z) =
      ∑ i, ∑ j, v z i * (w z j * metricInChart g x₀ z (b i) (b j)) := fun z => by
    conv_lhs => rw [← b.sum_repr (v z), metricInChart_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [metricInChart_smul_left, metricInChart_symm]
    conv_lhs => rw [← b.sum_repr (w z), metricInChart_sum_left]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [metricInChart_smul_left, metricInChart_symm z (b j) (b i)]
    simp [b]
  refine ContDiffOn.congr ?_ fun z _ => hb z
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((contDiffOn_piLp 2).1 hv i).mul
      (((contDiffOn_piLp 2).1 hw j).mul (contDiffOn_metricInChart_const (b i) (b j)))

/-- Gram–Schmidt of the coordinate vectors for the metric in a chart. -/
theorem exists_gramSchmidt_inChart :
    ∃ q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiffOn ℝ ∞ (q i) (extChartAt (𝓡 3) x₀).target) ∧
      ∀ z ∈ (extChartAt (𝓡 3) x₀).target,
        (∀ i j, metricInChart g x₀ z (q i z) (q j z) = if i = j then 1 else 0) ∧
        0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => q i z := by
  set T := (extChartAt (𝓡 3) x₀).target with hT
  set G := metricInChart g x₀ with hG
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let q0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    (√(G z (b 0) (b 0)))⁻¹ • b 0
  let f1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    b 1 - G z (b 1) (q0 z) • q0 z
  let q1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    (√(G z (f1 z) (f1 z)))⁻¹ • f1 z
  let f2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    b 2 - G z (b 2) (q0 z) • q0 z - G z (b 2) (q1 z) • q1 z
  let q2 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z =>
    (√(G z (f2 z) (f2 z)))⁻¹ • f2 z
  have sub : ∀ z u v w, G z (u - v) w = G z u w - G z v w := fun z u v w => by
    rw [hG, sub_eq_add_neg, metricInChart_add_left, ← neg_one_smul ℝ v, metricInChart_smul_left]
    ring
  have gs : ∀ z (c : ℝ) u w, G z (c • u) w = c * G z u w := fun z c u w =>
    metricInChart_smul_left z u w c
  have gr : ∀ z (c : ℝ) u w, G z u (c • w) = c * G z u w := fun z c u w =>
    metricInChart_smul_right z u w c
  have unit : ∀ z v, 0 < G z v v → G z ((√(G z v v))⁻¹ • v) ((√(G z v v))⁻¹ • v) = 1 :=
    fun z v h => by
      have hs := Real.mul_self_sqrt h.le
      have hs0 : 0 < √(G z v v) := Real.sqrt_pos.2 h
      rw [gs, gr]
      field_simp
      linarith
  have hv : ∀ z, f1 z 1 = 1 ∧ f1 z 2 = 0 ∧ f2 z 2 = 1 ∧ q0 z 1 = 0 ∧ q0 z 2 = 0 ∧ q1 z 2 = 0 :=
    fun z => by simp [f1, f2, q0, q1, b]
  have p0 : ∀ z ∈ T, 0 < G z (b 0) (b 0) := fun z hz =>
    metricInChart_self_pos hz fun h => by
      simpa [b] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have p1 : ∀ z ∈ T, 0 < G z (f1 z) (f1 z) := fun z hz =>
    metricInChart_self_pos hz fun h => by
      simpa [(hv z).1] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
  have p2 : ∀ z ∈ T, 0 < G z (f2 z) (f2 z) := fun z hz =>
    metricInChart_self_pos hz fun h => by
      simpa [(hv z).2.2.1] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
  have hn : ∀ {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, ContDiffOn ℝ ∞ f T →
      (∀ z ∈ T, 0 < G z (f z) (f z)) →
      ContDiffOn ℝ ∞ (fun z => (√(G z (f z) (f z)))⁻¹ • f z) T := fun hf hp =>
    (((contDiffOn_metricInChart hf hf).sqrt fun z hz => (hp z hz).ne').inv
      fun z hz => (Real.sqrt_pos.2 (hp z hz)).ne').smul hf
  have s0 : ContDiffOn ℝ ∞ q0 T := hn contDiffOn_const p0
  have sf1 : ContDiffOn ℝ ∞ f1 T :=
    contDiffOn_const.sub ((contDiffOn_metricInChart contDiffOn_const s0).smul s0)
  have s1 : ContDiffOn ℝ ∞ q1 T := hn sf1 p1
  have sf2 : ContDiffOn ℝ ∞ f2 T :=
    (contDiffOn_const.sub ((contDiffOn_metricInChart contDiffOn_const s0).smul s0)).sub
      ((contDiffOn_metricInChart contDiffOn_const s1).smul s1)
  have s2 : ContDiffOn ℝ ∞ q2 T := hn sf2 p2
  refine ⟨fun i => ![q0, q1, q2] i, fun i => by fin_cases i <;> assumption, fun z hz => ?_⟩
  have u0 : G z (q0 z) (q0 z) = 1 := unit z _ (p0 z hz)
  have u1 : G z (q1 z) (q1 z) = 1 := unit z _ (p1 z hz)
  have u2 : G z (q2 z) (q2 z) = 1 := unit z _ (p2 z hz)
  have o10 : G z (q1 z) (q0 z) = 0 := by
    have h : G z (f1 z) (q0 z) = 0 := by
      refine ((sub z _ _ _).trans (congrArg (_ - ·) (gs z _ (q0 z) (q0 z)))).trans ?_
      rw [u0]
      ring
    refine (gs z _ (f1 z) (q0 z)).trans ?_
    rw [h, mul_zero]
  have o01 : G z (q0 z) (q1 z) = 0 := (metricInChart_symm z _ _).trans o10
  have o20 : G z (q2 z) (q0 z) = 0 := by
    have h : G z (f2 z) (q0 z) = 0 := by
      refine ((sub z _ _ _).trans (congrArg₂ (· - ·) ((sub z _ _ _).trans
        (congrArg (_ - ·) (gs z _ (q0 z) (q0 z)))) (gs z _ (q1 z) (q0 z)))).trans ?_
      rw [u0, o10]
      ring
    refine (gs z _ (f2 z) (q0 z)).trans ?_
    rw [h, mul_zero]
  have o21 : G z (q2 z) (q1 z) = 0 := by
    have h : G z (f2 z) (q1 z) = 0 := by
      refine ((sub z _ _ _).trans (congrArg₂ (· - ·) ((sub z _ _ _).trans
        (congrArg (_ - ·) (gs z _ (q0 z) (q1 z)))) (gs z _ (q1 z) (q1 z)))).trans ?_
      rw [u1, o01]
      ring
    refine (gs z _ (f2 z) (q1 z)).trans ?_
    rw [h, mul_zero]
  have o02 : G z (q0 z) (q2 z) = 0 := (metricInChart_symm z _ _).trans o20
  have o12 : G z (q1 z) (q2 z) = 0 := (metricInChart_symm z _ _).trans o21
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> assumption, ?_⟩
  obtain ⟨h11, h12, h22, h01, h02, h1₂⟩ := hv z
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val]
  have e0 : q0 z 0 = (√(G z (b 0) (b 0)))⁻¹ := by simp [q0, b]
  have e1 : q1 z 1 = (√(G z (f1 z) (f1 z)))⁻¹ := by simp [q1, h11]
  have e2 : q2 z 2 = (√(G z (f2 z) (f2 z)))⁻¹ := by simp [q2, h22]
  rw [h01, h02, h1₂, e0, e1, e2]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  have := p0 z hz
  have := p1 z hz
  have := p2 z hz
  positivity

variable (g) (x₀) in
/-- **A smooth positively oriented orthonormal frame over a chart.** -/
theorem exists_orthonormal_frame_inChart (o : Orientation (𝓡 3) M) :
    ∃ q : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiffOn ℝ ∞ (q i) (extChartAt (𝓡 3) x₀).target) ∧
      ∀ z ∈ (extChartAt (𝓡 3) x₀).target,
        ∃ B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z)),
          (∀ i, B i = tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
            ((extChartAt (𝓡 3) x₀).symm z) (q i z)) ∧
          (∀ i j, g.inner ((extChartAt (𝓡 3) x₀).symm z) (B i) (B j) = if i = j then 1 else 0) ∧
          (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
            o.toFun ((extChartAt (𝓡 3) x₀).symm z) := by
  classical
  obtain ⟨q, hq, hq'⟩ := exists_gramSchmidt_inChart (g := g) (x₀ := x₀)
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set τ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    (b.reindex (finCongr h3.symm)).orientation with hτ
  let φ := (extChartAt (𝓡 3) x₀).symm
  let D : EuclideanSpace ℝ (Fin 3) → ℝ := fun z =>
    o.sign τ (φ z) * (tangentCoordChange (𝓡 3) x₀ (φ z) (φ z)).det
  let σ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => if 0 < D z then 1 else -1
  have hD : ∀ z ∈ (extChartAt (𝓡 3) x₀).target, D z ≠ 0 := fun z hz => by
    have hs := (extChartAt (𝓡 3) x₀).map_target hz
    rw [extChartAt_source] at hs
    refine mul_ne_zero ?_ (left_ne_zero_of_mul_eq_one
      (det_tangentCoordChange_mul_det (I := 𝓡 3)
        (mem_chart_source (EuclideanSpace ℝ (Fin 3)) _) hs))
    rw [Orientation.sign]
    split_ifs <;> norm_num
  -- the sign is locally constant
  have hσ : ContDiffOn ℝ ∞ σ (extChartAt (𝓡 3) x₀).target := fun z hz => by
    have hs := (extChartAt (𝓡 3) x₀).map_target hz
    rw [extChartAt_source] at hs
    set x₁ := φ z
    have ev1 := o.eventually_sign_mul_det_pos τ x₁
    have ev2 := eventually_det_tangentCoordChange_mul_pos (I := 𝓡 3) hs
      (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x₁)
    have ev3 : ∀ᶠ x in 𝓝 x₁, x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source ∧
        x ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₁).source :=
      ((chartAt (EuclideanSpace ℝ (Fin 3)) x₀).open_source.inter
        (chartAt (EuclideanSpace ℝ (Fin 3)) x₁).open_source).mem_nhds
        ⟨hs, mem_chart_source (EuclideanSpace ℝ (Fin 3)) x₁⟩
    have hc : ContinuousAt φ z := continuousAt_extChartAt_symm'' hz
    have heq : σ =ᶠ[𝓝 z] fun _ => σ z := by
      filter_upwards [hc.eventually ev1, hc.eventually ev2, hc.eventually ev3,
        (isOpen_extChartAt_target x₀).mem_nhds hz] with z' h1 h2 h4 hz'
      have hc' : (tangentCoordChange (𝓡 3) x₀ x₁ (φ z')).det =
          (tangentCoordChange (𝓡 3) (φ z') x₁ (φ z')).det *
            (tangentCoordChange (𝓡 3) x₀ (φ z') (φ z')).det := by
        have h : (tangentCoordChange (𝓡 3) (φ z') x₁ (φ z')).comp
            (tangentCoordChange (𝓡 3) x₀ (φ z') (φ z')) =
              tangentCoordChange (𝓡 3) x₀ x₁ (φ z') := by
          ext1 v
          refine tangentCoordChange_comp ⟨⟨?_, mem_extChartAt_source _⟩, ?_⟩ <;>
            rw [extChartAt_source]
          exacts [h4.1, h4.2]
        rw [← h]
        exact LinearMap.det_comp _ _
      have e1 : o.sign τ (φ z) * o.sign τ (φ z) = 1 := by
        rw [Orientation.sign]; split_ifs <;> norm_num
      have hpos : 0 < D z' * D z := by
        rw [hc'] at h2
        have h12 := mul_pos h1 h2
        have hsq : 0 < (tangentCoordChange (𝓡 3) (φ z') x₁ (φ z')).det ^ 2 := by
          refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
          have h0 : (tangentCoordChange (𝓡 3) (φ z') x₁ (φ z')).det = 0 :=
            pow_eq_zero_iff two_ne_zero |>.1 h.symm
          simp only [h0, mul_zero, zero_mul, lt_irrefl] at h12
        by_contra hcon
        have hle := mul_nonpos_of_nonneg_of_nonpos hsq.le (not_lt.1 hcon)
        have : 0 < (tangentCoordChange (𝓡 3) (φ z') x₁ (φ z')).det ^ 2 * (D z' * D z) := by
          calc (0 : ℝ) < _ := h12
            _ = _ := by simp only [D, x₁]; ring
        linarith
      simp only [σ]
      rcases lt_or_gt_of_ne (hD z hz) with hneg | hpos'
      · rw [if_neg hneg.le.not_gt, if_neg (by nlinarith)]
      · rw [if_pos hpos', if_pos (by nlinarith)]
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  refine ⟨fun i z => if i = 2 then σ z • q i z else q i z, fun i => ?_, fun z hz => ?_⟩
  · dsimp only
    split_ifs
    exacts [hσ.smul (hq i), hq i]
  obtain ⟨hon, hdet⟩ := hq' z hz
  have hs := (extChartAt (𝓡 3) x₀).map_target hz
  have hs' := hs
  rw [extChartAt_source] at hs'
  let A : (EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] TangentSpace (𝓡 3) (φ z) := LinearEquiv.ofLinearMap
    (tangentCoordChange (𝓡 3) x₀ (φ z) (φ z)).toLinearMap
    (tangentCoordChange (𝓡 3) (φ z) x₀ (φ z)).toLinearMap
    (LinearMap.ext fun v => (tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source (φ z), hs⟩, mem_extChartAt_source (φ z)⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source (φ z))))
    (LinearMap.ext fun v => tangentCoordChange_inv_apply hz v)
  have hσ1 : σ z * σ z = 1 := by simp only [σ]; split_ifs <;> norm_num
  let c : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => if i = 2 then σ z • q i z else q i z
  have hdc : b.det c = σ z * b.det fun i => q i z := by
    have hup : c = Function.update (fun i => q i z) 2 (σ z • q 2 z) := by
      funext i
      fin_cases i <;> simp [c, Function.update]
    rw [hup, b.det.map_update_smul]
    simp [Function.update_eq_self]
  have hsgn : 0 < D z * σ z := by
    simp only [σ]
    rcases lt_or_gt_of_ne (hD z hz) with h | h
    · rw [if_neg h.le.not_gt]; linarith
    · rw [if_pos h]; linarith
  have hdne : b.det c ≠ 0 := by
    rw [hdc]
    exact mul_ne_zero (fun h => by simp [h] at hσ1) hdet.ne'
  have hli := (b.is_basis_iff_det (v := c)).2 (isUnit_iff_ne_zero.2 hdne)
  let C : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := Basis.mk hli.1 hli.2.ge
  have hC : ∀ i, C i = c i := fun i => Basis.mk_apply _ _ i
  refine ⟨C.map A, fun i => (congrArg A (hC i) :), fun i j => ?_, ?_⟩
  · show g.inner _ (A (C i)) (A (C j)) = _
    rw [hC, hC]
    show metricInChart g x₀ z (c i) (c j) = _
    have hm : ∀ i, c i = (if i = 2 then σ z else 1) • q i z := fun i => by
      simp only [c]; split_ifs <;> simp
    rw [hm, hm, metricInChart_smul_left, metricInChart_symm, metricInChart_smul_left,
      metricInChart_symm, hon]
    fin_cases i <;> fin_cases j <;> simp [hσ1]
  · let K : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      ((C.map A).reindex (finCongr h3.symm) :)
    let K₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
      b.reindex (finCongr h3.symm)
    show K.orientation = o.toFun (φ z)
    have hK : K₀.det K = (tangentCoordChange (𝓡 3) x₀ (φ z) (φ z)).det * b.det c := by
      have h1 : ⇑K = ((C.map A : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
          Fin 3 → EuclideanSpace ℝ (Fin 3)) ∘ (finCongr h3.symm).symm :=
        Basis.coe_reindex _ _
      rw [Basis.det_reindex, h1]
      have h2 : ((⇑(C.map A : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) ∘
          (finCongr h3.symm).symm) ∘
          finCongr h3.symm) = (tangentCoordChange (𝓡 3) x₀ (φ z) (φ z)).toLinearMap ∘ c := by
        funext i
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        exact (congrArg A (hC i) :)
      rw [h2, b.det_comp]
    let oz : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := o.toFun (φ z)
    show K.orientation = oz
    rcases _root_.Orientation.eq_or_eq_neg oz τ (by simp) with h | h
    · rw [h, hτ, eq_comm, Basis.orientation_eq_iff_det_pos, hK, hdc]
      have hs1 : o.sign τ (φ z) = 1 := Orientation.sign_of_eq h
      have : 0 < (tangentCoordChange (𝓡 3) x₀ (φ z) (φ z)).det * σ z := by
        simpa [D, hs1] using hsgn
      calc (0 : ℝ) < ((tangentCoordChange (𝓡 3) x₀ (φ z) (φ z)).det * σ z) *
            b.det fun i => q i z := mul_pos this hdet
        _ = _ := by ring
    · have hne : τ ≠ -τ := Module.Ray.ne_neg_self τ
      have hs1 : o.sign τ (φ z) = -1 :=
        Orientation.sign_of_ne fun h' => hne (h'.symm.trans h)
      have hneg : (tangentCoordChange (𝓡 3) x₀ (φ z) (φ z)).det * σ z < 0 := by
        simpa [D, hs1] using hsgn
      rw [h]
      suffices hK' : τ = -K.orientation by rw [hK']; exact (neg_neg K.orientation).symm
      refine (K.orientation_eq_or_eq_neg τ).resolve_left fun h' => ?_
      have hp := (K₀.orientation_eq_iff_det_pos K).1 h'
      rw [hK, hdc] at hp
      nlinarith [mul_pos (neg_pos.2 hneg) hdet]

end Manifold
