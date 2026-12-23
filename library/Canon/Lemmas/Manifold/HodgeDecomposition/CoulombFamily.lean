/-
The Coulomb gauge of a smooth family of one-forms.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Map
import Canon.Lemmas.Manifold.HodgeDecomposition.Coulomb

/-!
# The Coulomb gauge in families

The inverse of `d + δ` off the harmonic forms keeps families with jointly smooth readings. Its
component of degree zero at a smooth family of one-forms therefore gives functions, jointly
smooth in the parameter and the point, whose differentials make the one-forms coclosed.

## Main results

* `DiracSystem.Readings.IsDirac.exists_eq_add_apply_inverse`: the splitting by the inverse off
  the kernel.
* `Manifold.contDiffOn_reading_formSingle`: the readings of a smooth family of forms.
* `Manifold.exists_coulomb_function_family`: the Coulomb gauge of a smooth family.
-/

open Module Set Filter MeasureTheory DiracSystem.SectionCharts
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace DiracSystem.Readings.IsDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a b)

include h

/-- Every section is a section of the kernel plus the image of its inverse off the kernel. -/
theorem exists_eq_add_apply_inverse {R : S →ₗ[ℝ] S} (h0 : ∀ z, T z = 0 → R z = 0)
    (hR : ∀ u, (∀ z, T z = 0 → ⟪u, z⟫ = 0) → T (R u) = u) (f : S) :
    ∃ k, T k = 0 ∧ f = k + T (R f) := by
  obtain ⟨k, hk, w, rfl⟩ := h.exists_mem_ker_add_apply f
  refine ⟨k, LinearMap.mem_ker.1 hk, ?_⟩
  rw [map_add R, h0 k (LinearMap.mem_ker.1 hk), zero_add,
    hR _ fun z hz => by rw [h.isSymmetric w z, hz, inner_zero_right]]

end DiracSystem.Readings.IsDirac

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The readings of a family of forms of one degree are smooth in the parameter and the point
together if those of the forms in the chart are. -/
theorem contDiffOn_reading_formSingle {k : ℕ}
    {a : P → (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} {V : Set P} {c : M}
    (ha : ContDiffOn ℝ ∞
      (fun z : P × EuclideanSpace ℝ (Fin n) => formInChartB (𝓡 n) c (a z.1) z.2)
      (V ×ˢ (extChartAt (𝓡 n) c).target)) :
    ContDiffOn ℝ ∞
      (fun z : P × EuclideanSpace ℝ (Fin n) =>
        (formCharts g o).reading c (formSingle k (a z.1)) z.2)
      (V ×ˢ (extChartAt (𝓡 n) c).target) := by
  have hc : ContDiffOn ℝ ∞ (fun z : P × EuclideanSpace ℝ (Fin n) =>
      chartCoeff c (formSingle k (a z.1)) z.2) (V ×ˢ (extChartAt (𝓡 n) c).target) := by
    refine contDiffOn_euclidean.2 fun S => ?_
    have h : ContDiffOn ℝ ∞ (fun z : P × EuclideanSpace ℝ (Fin n) =>
        formInChartB (𝓡 n) c (fun x => formSingle k (a z.1) x S.card) z.2)
        (V ×ˢ (extChartAt (𝓡 n) c).target) := by
      rcases eq_or_ne S.card k with hk | hk
      · subst hk
        exact ha.congr fun z _ => by rw [formSingle_same]
      · refine (contDiffOn_const (c := 0)).congr fun z _ => ?_
        rw [formSingle_of_ne hk]
        exact ContinuousAlternatingMap.ext fun v => by rw [formInChart_apply]; rfl
    exact (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (FormCoeff.stdBasis n ∘ FormCoeff.enum S)).contDiff.comp_contDiffOn h
  exact ((FormCoeff.contDiff_pull.comp_contDiffOn ((contDiffOn_positiveFrameInChart c).comp
    contDiff_snd.contDiffOn fun z hz => hz.2)).clm_apply hc).congr fun z hz =>
      reading_formCharts c _ hz.2

variable [T2Space M] [CompactSpace M] [FiniteDimensional ℝ P]

/-- **The Coulomb gauge of a smooth family.**  A family of one-forms smooth in the parameter and
the point together becomes coclosed on adding the differentials of a family of functions that is
smooth in the same sense. -/
theorem exists_coulomb_function_family {V : Set P} (hV : IsOpen V)
    {a : P → (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : ∀ p, IsSmoothForm (𝓡 n) (a p))
    (hA : ∀ c, ContDiffOn ℝ ∞
      (fun z : P × EuclideanSpace ℝ (Fin n) => formInChartB (𝓡 n) c (a z.1) z.2)
      (V ×ˢ (extChartAt (𝓡 n) c).target)) :
    ∃ f : P → M → ℝ, (∀ p, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f p)) ∧
      ContMDiffOn (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : P × M => f q.1 q.2) (V ×ˢ univ) ∧
      ∀ p, codiff g o 0 (a p + extDeriv (𝓡 n) fun x =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f p x)) = 0 := by
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  have hD := isDirac_totalOperator g o
  obtain ⟨R, -, hTR, hR0, hRσ⟩ := hD.exists_linearMap_contDiffOn_read (P := P)
  set σ : P → (formCharts g o).SmoothSection := fun p => formSection g o (a p) (ha p) with hσdef
  set u := fun p => R (σ p) with hudef
  have hu := fun p => (mem_sections_formCharts_iff g o _).1 (u p).2
  have hζ : ∀ p, ((-1 : ℝ) • fun x => (u p).1 x 0) = fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0)
        (-((u p).1 x 0 ![])) := fun p => by
    rw [eq_constOfIsEmpty ((-1 : ℝ) • fun x => (u p).1 x 0)]
    simp
  refine ⟨fun p x => -((u p).1 x 0 ![]), fun p => ?_, fun q hq => ?_, fun p => ?_⟩
  · refine (isSmoothForm_constOfIsEmpty_iff _).1 ?_
    rw [← hζ]
    exact (hu p 0).const_smul _
  · obtain ⟨c, hc, hne⟩ : ∃ c ∈ chartIndex (𝓡 n) M,
        (Manifold.chartPartition (𝓡 n) M).1 c q.2 ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [sum_chartPartition]; norm_num)
    have hsrc : q.2 ∈ (extChartAt (𝓡 n) c).source :=
      tsupport_chartPartition c (subset_tsupport _ hne)
    have hread : ContDiffOn ℝ ∞ (fun z : P × EuclideanSpace ℝ (Fin n) =>
        (formCharts g o).reading c (u z.1).1 z.2) (V ×ˢ (extChartAt (𝓡 n) c).target) :=
      hRσ hV (σ := σ) (fun d => contDiffOn_reading_formSingle g o (hA d)) ⟨c, hc⟩
    have hcoeff : ContDiffOn ℝ ∞ (fun z : P × EuclideanSpace ℝ (Fin n) =>
        chartCoeff c (u z.1).1 z.2) (V ×ˢ (extChartAt (𝓡 n) c).target) := by
      refine ((FormCoeff.contDiff_pull.comp_contDiffOn
        (f := fun z : P × EuclideanSpace ℝ (Fin n) =>
          (positiveFrameInChart g o c z.2).inverse) fun z hz => ?_).clm_apply hread).congr
          fun z hz => chartCoeff_eq c _ hz.2
      exact (isInvertible_positiveFrameInChart hz.2).contDiffAt_map_inverse.comp_contDiffWithinAt z
        (((contDiffOn_positiveFrameInChart c).comp contDiff_snd.contDiffOn fun w hw => hw.2) z hz)
    set G : P × EuclideanSpace ℝ (Fin n) → ℝ := fun z => -(chartCoeff c (u z.1).1 z.2 ∅) with hG
    have hGs : ContDiffOn ℝ ∞ G (V ×ˢ (extChartAt (𝓡 n) c).target) :=
      ((contDiffOn_euclidean.1 hcoeff) ∅).neg
    have hFs : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, ℝ) ∞ G
        (V ×ˢ (extChartAt (𝓡 n) c).target) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hGs.contMDiffOn
    have h1 : ContMDiffWithinAt (𝓘(ℝ, P).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun r : P × M => G (r.1, extChartAt (𝓡 n) c r.2))
        (V ×ˢ (extChartAt (𝓡 n) c).source) q := by
      refine (hFs.comp (contMDiffOn_fst.prodMk (((contMDiffOn_extChartAt (I := 𝓡 n) (x := c)).mono
        (extChartAt_source (I := 𝓡 n) c).le).comp contMDiffOn_snd fun r hr => hr.2))
        fun r hr => ⟨hr.1, (extChartAt (𝓡 n) c).map_source hr.2⟩) q ⟨hq.1, hsrc⟩
    have heq : ∀ r ∈ V ×ˢ (extChartAt (𝓡 n) c).source,
        -((u r.1).1 r.2 0 ![]) = G (r.1, extChartAt (𝓡 n) c r.2) := fun r hr => by
      rw [hG]
      show _ = -(formInChartB (𝓡 n) c (fun x => (u r.1).1 x 0) (extChartAt (𝓡 n) c r.2) _)
      dsimp only [formInChartB]
      have hy := (extChartAt (𝓡 n) c).left_inv hr.2
      revert hy
      generalize (extChartAt (𝓡 n) c).symm (extChartAt (𝓡 n) c r.2) = y
      rintro rfl
      exact congrArg Neg.neg (congrArg ((u r.1).1 _ 0) (Subsingleton.elim _ _))
    refine (h1.congr heq (heq q ⟨hq.1, hsrc⟩)).mono_of_mem_nhdsWithin ?_
    rw [← Prod.mk.eta (p := q), nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds' hsrc))
  · obtain ⟨k, hk, hsum⟩ := hD.exists_eq_add_apply_inverse hR0 hTR (σ p)
    have ha1 : a p = (fun x => k.1 x 1) + (extDeriv (𝓡 n) (fun x => (u p).1 x 0) +
        codiff g o 1 fun x => (u p).1 x 2) := funext fun x => by
      have hx := congrFun (congrFun (congrArg Subtype.val hsum) x) 1
      change formSingle 1 (a p) x 1 = k.1 x 1 +
        (totalD (u p).1 x 1 + totalCodiff g o (u p).1 x 1) at hx
      rw [congrFun (formSingle_same 1 (a p)) x] at hx
      exact hx
    have hh := mem_harmonicForms_of_totalOperator_eq_zero hk 1
    rw [← hζ, extDeriv_smul, ha1,
      show (fun x => k.1 x 1) + (extDeriv (𝓡 n) (fun x => (u p).1 x 0) +
          codiff g o 1 fun x => (u p).1 x 2) + (-1 : ℝ) • extDeriv (𝓡 n) (fun x => (u p).1 x 0) =
        (fun x => k.1 x 1) + codiff g o 1 fun x => (u p).1 x 2 by module,
      codiff_add hh.1 (hu p 2).codiff, codiff_eq_zero_of_mem_harmonicForms hh,
      codiff_codiff (hu p 2), add_zero]

end Manifold

end
