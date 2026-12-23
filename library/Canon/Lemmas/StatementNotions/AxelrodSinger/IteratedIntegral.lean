/-
Integrals over configurations of two points, one point after the other.
-/
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Jacobi.Vacuum.IntegralMul

/-!
# Integrals over configurations of two points

By Fubini a form of top degree on configurations of two points can be integrated over the second
point first.

* `StatementNotions.AxelrodSinger.eq_of_iterated`.
-/

open MeasureTheory Module Set
open scoped Manifold ContDiff
open Jacobi.ConfigurationPartition (coordinateSign configurationSign_eq)
open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartFrame configurationSign
  configurationChartDomain weightedIntegrand)

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The frame of coordinate vectors of the chart at `c` at the point `x`. -/
def pointFrame (c x : M) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  tangentCoordChange (𝓡 3) c x x (EuclideanSpace.single i 1)

variable [T2Space M] [CompactSpace M]

/-- The multiple of a form has as integral the multiple of its integral. -/
theorem isIntegralOverConfigurations_const_mul {o : Manifold.Orientation (𝓡 3) M} {m : ℕ}
    {F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} {r : ℝ}
    (h : IsIntegralOverConfigurations o F r) (t : ℝ) :
    IsIntegralOverConfigurations o (fun x u => t * F x u) (t * r) := by
  intro ρ hρ
  have heq : ∀ c : Fin m → M, weightedIntegrand o (fun x u => t * F x u) (fun a b => ρ a b) c =
      fun y => t * weightedIntegrand o F (fun a b => ρ a b) c y := fun c => funext fun y => by
    simp only [weightedIntegrand]
    ring
  simp only [heq, integral_const_mul]
  exact ⟨fun c => ((h ρ hρ).1 c).const_mul t, by
    rw [← (h ρ hρ).2]
    exact (smul_finsum t _).symm⟩

/-- The integral over configurations of one point, in charts. -/
theorem finsum_point {o : Manifold.Orientation (𝓡 3) M}
    {F : M → (Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} {r : ℝ}
    (h : IsIntegralOverConfigurations o (fun (y : Fin 1 → M) w => F (y 0) fun i => w (0, i)) r)
    {ρ : SmoothPartitionOfUnity M (𝓡 3) M univ}
    (hρ : ρ.IsSubordinate fun c => (chartAt (EuclideanSpace ℝ (Fin 3)) c).source) :
    ∑ᶠ c : M, ∫ z in (extChartAt (𝓡 3) c).target,
      ρ c ((extChartAt (𝓡 3) c).symm z) * coordinateSign o c ((extChartAt (𝓡 3) c).symm z) *
        F ((extChartAt (𝓡 3) c).symm z) (pointFrame c ((extChartAt (𝓡 3) c).symm z)) = r := by
  rw [← (h ρ hρ).2]
  let e := MeasurableEquiv.funUnique (Fin 1) E₃
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) E₃
  refine (finsum_comp_equiv (Equiv.funUnique (Fin 1) M)).symm.trans (finsum_congr fun c => ?_)
  have hdom : configurationChartDomain c = e ⁻¹' (extChartAt (𝓡 3) (c 0)).target := by
    ext y
    exact ⟨fun hy => hy.1 0, fun hy => ⟨fun v => by rw [Subsingleton.elim v 0]; exact hy,
      Function.injective_of_subsingleton _⟩⟩
  rw [hdom]
  refine (he.setIntegral_preimage_emb e.measurableEmbedding _ _).symm.trans
    (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  simp only [weightedIntegrand, configurationSign_eq, Fin.prod_univ_one]
  rfl

/-- The integral over configurations of two points is the integral over the first point of the
integrals over the second. -/
theorem eq_of_iterated {o : Manifold.Orientation (𝓡 3) M}
    {F : (Fin 2 → M) → (Fin 2 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ}
    {H : M → (Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} {r s : ℝ}
    (hF : IsIntegralOverConfigurations o F r)
    (hH : ∀ x u, IsIntegralOverConfigurations o (fun (y : Fin 1 → M) w =>
      F ![x, y 0] fun a => ![u, fun i => w (0, i)] a.1 a.2) (H x u))
    (hs : IsIntegralOverConfigurations o (fun (x : Fin 1 → M) u => H (x 0) fun i => u (0, i)) s) :
    r = s := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  obtain ⟨hi, rfl⟩ := hF ρ hρ
  rw [← finsum_point hs hρ]
  set φ : M → E₃ → M := fun c => (extChartAt (𝓡 3) c).symm with hφ
  let T : M → Set E₃ := fun c => (extChartAt (𝓡 3) c).target
  let W : M → E₃ → ℝ := fun c z => ρ c (φ c z) * coordinateSign o c (φ c z)
  let K : M → M → (Fin 3 → E₃) → E₃ → ℝ := fun c x u z =>
    W c z * F ![x, φ c z] fun a => ![u, pointFrame c (φ c z)] a.1 a.2
  have hin : ∀ x u, ∑ᶠ c : M, ∫ z in T c, K c x u z = H x u := fun x u =>
    finsum_point (F := fun y w => F ![x, y] fun a => ![u, w] a.1 a.2) (hH x u) hρ
  let f : M × M → E₃ × E₃ → ℝ := fun c z =>
    W c.1 z.1 * K c.2 (φ c.1 z.1) (pointFrame c.1 (φ c.1 z.1)) z.2
  let e := MeasurableEquiv.finTwoArrow (α := E₃)
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow E₃
  have hw : ∀ (c : Fin 2 → M) (y : Fin 2 → E₃),
      weightedIntegrand o F (fun a b => ρ a b) c y = f (c 0, c 1) (e y) := by
    intro c y
    have h1 : (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) =
        ![φ (c 0) (y 0), φ (c 1) (y 1)] := by
      funext v
      fin_cases v <;> rfl
    have h2 : (configurationChartFrame c fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) =
        fun a => ![pointFrame (c 0) (φ (c 0) (y 0)), pointFrame (c 1) (φ (c 1) (y 1))] a.1 a.2 := by
      funext ⟨v, i⟩
      fin_cases v <;> rfl
    rw [weightedIntegrand, h2, configurationSign_eq, Fin.prod_univ_two, Fin.prod_univ_two, h1]
    refine (congrArg (· * _) (mul_mul_mul_comm _ _ _ _)).trans ((mul_assoc _ _ _).trans ?_)
    rfl
  have hfin : {i : M | (Function.support (ρ i)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  have hdom : ∀ c : Fin 2 → M,
      configurationChartDomain c =ᵐ[volume] e ⁻¹' (T (c 0) ×ˢ T (c 1)) := by
    intro c
    refine ae_eq_set.2 ⟨measure_mono_null (fun y hy => hy.2 ⟨hy.1.1 0, hy.1.1 1⟩) measure_empty,
      measure_mono_null ?_
        (Jacobi.Vacuum.volume_collision_eq_zero c (show (0 : Fin 2) ≠ 1 by simp))⟩
    rintro y ⟨⟨h0, h1⟩, hy⟩
    refine ⟨h0, h1, by_contra fun hne => hy ⟨fun v => ?_, fun v w hvw => ?_⟩⟩
    · fin_cases v
      exacts [h0, h1]
    · fin_cases v <;> fin_cases w
      exacts [rfl, (hne hvw).elim, (hne hvw.symm).elim, rfl]
  have hint : ∀ c : M × M, IntegrableOn (f c) (T c.1 ×ˢ T c.2) := by
    intro c
    have h := (hi ![c.1, c.2]).congr_set_ae (hdom _).symm
    rw [funext (hw _)] at h
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).1 h
  have hval : ∀ c : Fin 2 → M, ∫ y in configurationChartDomain c,
      weightedIntegrand o F (fun a b => ρ a b) c y =
        ∫ z in T (c 0), W (c 0) z *
          ∫ t in T (c 1), K (c 1) (φ (c 0) z) (pointFrame (c 0) (φ (c 0) z)) t := by
    intro c
    rw [setIntegral_congr_set (hdom c), funext (hw c),
      he.setIntegral_preimage_emb e.measurableEmbedding, Measure.volume_eq_prod,
      setIntegral_prod _ (hint (c 0, c 1))]
    simp only [f, integral_const_mul]
  have hW : ∀ c, c ∉ hfin.toFinset → ∀ z, W c z = 0 := fun c hc z => by
    refine mul_eq_zero_of_left (by_contra fun hz => hc ?_) _
    exact hfin.mem_toFinset.2 ⟨_, hz⟩
  have hK : ∀ c, c ∉ hfin.toFinset → ∀ x u, ∫ t in T c, K c x u t = 0 := fun c hc x u =>
    integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t => mul_eq_zero_of_left (hW c hc t) _)
  have hsum : ∀ c, ∑ᶠ c' : M, ∫ z in T c, W c z *
      ∫ t in T c', K c' (φ c z) (pointFrame c (φ c z)) t =
        ∫ z in T c, W c z * H (φ c z) (pointFrame c (φ c z)) := by
    intro c
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c' hc' => by_contra fun hn =>
      hc' (by simp only [hK c' hn, mul_zero, integral_zero]), ← integral_finsetSum]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← Finset.mul_sum, ← hin, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _
        fun c' hc' => by_contra fun hn => hc' (hK c' hn _ _)]
    · intro c' _
      have h := hint (c, c')
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
      simpa only [f, integral_const_mul] using h.integral_prod_left
  rw [finsum_congr hval, ← finsum_congr hsum]
  refine (finsum_comp_equiv (finTwoArrowEquiv M) (f := fun p : M × M => ∫ z in T p.1, W p.1 z *
    ∫ t in T p.2, K p.2 (φ p.1 z) (pointFrame p.1 (φ p.1 z)) t)).trans (finsum_curry _ ?_)
  refine ((hfin.toFinset ×ˢ hfin.toFinset).finite_toSet).subset fun p hp => ?_
  rw [Finset.mem_coe, Finset.mem_product]
  refine ⟨by_contra fun hn => hp ?_, by_contra fun hn => hp ?_⟩
  · simp only [hW _ hn, zero_mul, integral_zero]
  · simp only [hK _ hn, mul_zero, integral_zero]

end StatementNotions.AxelrodSinger

end
