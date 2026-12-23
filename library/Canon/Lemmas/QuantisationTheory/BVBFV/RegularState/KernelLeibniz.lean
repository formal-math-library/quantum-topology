/-
The Leibniz rule and Stokes' theorem for forms on configurations of points of a closed manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeListDeriv
import Canon.Lemmas.QuantisationTheory.BVBFV.LogFormAlgebra
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.KernelDifferential

/-!
# Products of forms on configurations and their differentials

The differential of a product of forms smooth at distinct points is given by the Leibniz rule, and
the differential of a form of one point is the pull-back of the exterior derivative.  The integral
of the differential of a form that vanishes outside a closed set of distinct points is zero.

## Main results

* `QuantisationTheory.BVBFV.kernelDifferential_wedgeForm`: the Leibniz rule.
* `QuantisationTheory.BVBFV.kernelDifferential_pointForm`: forms of one point.
* `QuantisationTheory.BVBFV.configurationIntegral_kernelDifferential`: Stokes' theorem.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A product of forms read in charts. -/
theorem kernelReading_wedgeForm (D : ℕ)
    (L : List (Σ d, (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)) (c : Fin m → N)
    (u : PowerVector n m) :
    kernelReading (fun y => wedgeForm D (L.map fun a => ⟨a.1, a.2 y⟩)) c u =
      wedgeForm D (L.map fun a => ⟨a.1, kernelReading a.2 c u⟩) := by
  ext w
  rw [wedgeForm_apply]
  refine Eq.trans (wedgeForm_apply _ _) ?_
  refine (wedgeValue_map_comp _ (powerTangent c u) w).symm.trans ?_
  rw [List.map_map]
  rfl

/-- **The Leibniz rule.** -/
theorem kernelDifferential_wedgeForm
    (L : List (Σ d, (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)) {y : Fin m → N}
    (hL : ∀ a ∈ L, DifferentiableAt ℝ (kernelReading a.2 y) fun v => extChartAt (𝓡 n) (y v) (y v))
    {D : ℕ} (hD : (L.map Sigma.fst).sum = D) (w : Fin (D + 1) → PowerVector n m) :
    kernelDifferential (fun y => wedgeForm D (L.map fun a => ⟨a.1, a.2 y⟩)) y w =
      ∑ i : Fin L.length, (-1) ^ ((L.take i).map Sigma.fst).sum *
        wedgeValue ((L.set i ⟨(L.get i).1 + 1, kernelDifferential (L.get i).2⟩).map fun a =>
          (⟨a.1, a.2 y⟩ : HomForm (PowerVector n m))) w := by
  let R : (Σ d, (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) → FormField (PowerVector n m) :=
    fun a => ⟨a.1, kernelReading a.2 y⟩
  have hR : ∀ a, (R a).at' (fun v => extChartAt (𝓡 n) (y v) (y v)) = ⟨a.1, a.2 y⟩ := fun a =>
    congrArg (Sigma.mk a.1) (kernelReading_self a.2 y)
  have h := extDerivWithin_wedgeForm (s := univ) (z := fun v => extChartAt (𝓡 n) (y v) (y v))
    (L.map R) uniqueDiffWithinAt_univ (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (hL b hb).differentiableWithinAt) (N := D)
      (by rw [totalDegree, List.map_map, ← hD]; rfl) w
  rw [extDerivWithin_univ] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [kernelDifferential,
      show kernelReading (fun y => wedgeForm D (L.map fun a => ⟨a.1, a.2 y⟩)) y = _ from
        funext fun u => kernelReading_wedgeForm D L y u]
    simp only [List.map_map]
    rfl
  · refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun i => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · simp only [totalDegree, List.map_take, List.map_map, finCongr_apply, Fin.val_cast]
      rfl
    · refine congrArg (wedgeValue · w) ?_
      rw [List.map_set, List.map_set, List.map_map]
      refine congrArg₂ (fun l a => List.set l i a) (List.map_congr_left fun a _ => hR a) ?_
      simp only [List.get_eq_getElem, List.getElem_map]
      refine congrArg (Sigma.mk _) ?_
      show extDerivWithin _ univ _ = _
      rw [extDerivWithin_univ]
      rfl

/-- **The Leibniz rule for a form times others** given by a function. -/
theorem kernelDifferential_wedgeForm_cons {k : ℕ}
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    {F : Fin k → Σ d, (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} {y : Fin m → N}
    (hγ : DifferentiableAt ℝ (kernelReading γ y) fun v => extChartAt (𝓡 n) (y v) (y v))
    (hF : ∀ a, DifferentiableAt ℝ (kernelReading (F a).2 y) fun v => extChartAt (𝓡 n) (y v) (y v))
    {D : ℕ} (hD : d + ∑ a, (F a).1 = D) (w : Fin (D + 1) → PowerVector n m) :
    kernelDifferential (fun y => wedgeForm D (((⟨d, γ⟩ :: List.ofFn F : List (Σ d, (Fin m → N) →
        PowerVector n m [⋀^Fin d]→L[ℝ] ℝ))).map fun a => ⟨a.1, a.2 y⟩)) y w =
      wedgeValue (⟨d + 1, kernelDifferential γ y⟩ :: List.ofFn fun a =>
          (⟨(F a).1, (F a).2 y⟩ : HomForm (PowerVector n m))) w +
        ∑ a, (-1) ^ (d + ∑ b ∈ Finset.univ.filter (fun b => b < a), (F b).1) *
          wedgeValue (⟨d, γ y⟩ :: List.ofFn (update (fun b =>
            (⟨(F b).1, (F b).2 y⟩ : HomForm (PowerVector n m))) a
              ⟨(F a).1 + 1, kernelDifferential (F a).2 y⟩)) w := by
  rw [kernelDifferential_wedgeForm (⟨d, γ⟩ :: List.ofFn F) (fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hγ
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ha
      exact hF b) (by simpa [List.sum_ofFn] using hD) w]
  refine (Fin.sum_univ_succ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · simp only [Fin.val_zero, List.take_zero, List.map_nil, List.sum_nil, pow_zero, one_mul,
      List.set_cons_zero, List.map_cons, List.map_ofFn]
    rfl
  refine Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun a => ?_
  set a' : Fin k := finCongr List.length_ofFn a
  refine congrArg₂ (· * ·) (congrArg ((-1 : ℝ) ^ ·) ?_) (congrArg (wedgeValue · w) ?_)
  · rw [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons, List.map_take,
      List.map_ofFn, List.sum_take_ofFn]
    rfl
  · have hset : ∀ (f : Fin k → HomForm (PowerVector n m)) x,
        (List.ofFn f).set (a : ℕ) x = List.ofFn (update f a' x) := fun f x => by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn, update_apply]
      exact if_congr (by rw [Fin.ext_iff]; exact eq_comm) rfl rfl
    have hget : (⟨d, γ⟩ :: List.ofFn F : List (Σ d, (Fin m → N) →
        PowerVector n m [⋀^Fin d]→L[ℝ] ℝ)).get a.succ = F a' := by
      rw [List.get_cons_succ', List.get_eq_getElem, List.getElem_ofFn]
      rfl
    rw [hget, Fin.val_succ, List.set_cons_succ, List.map_cons, List.map_set, List.map_ofFn, hset]
    rfl

/-- **The differential of a form of one point.** -/
theorem kernelDifferential_pointForm (i : Fin m)
    {α : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin d]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 n) α)
    (y : Fin m → N) :
    kernelDifferential (pointForm i α) y = pointForm i (Manifold.extDeriv (𝓡 n) α) y := by
  have hd : DifferentiableAt ℝ (Manifold.formInChartB (𝓡 n) (y i) α)
      (extChartAt (𝓡 n) (y i) (y i)) :=
    ((hα (y i)).contDiffAt ((isOpen_extChartAt_target (y i)).mem_nhds
      (mem_extChartAt_target (y i)))).differentiableAt (by simp)
  have h := extDeriv_pullback (f := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n)) i)
    (x := fun v => extChartAt (𝓡 n) (y v) (y v)) (r := 2) hd
    (ContinuousLinearMap.contDiff _).contDiffAt (by simp)
  simp only [ContinuousLinearMap.fderiv] at h
  refine Eq.trans h ?_
  rw [pointForm, Manifold.extDeriv, ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  rfl

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N)

/-- **Stokes' theorem** for a form that vanishes outside a closed set of distinct points: its
differential is integrable and has the integral zero. -/
theorem configurationIntegral_kernelDifferential (hn : n ≠ 0)
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : (formTerm γ).IsSmooth)
    {K : Set (Fin m → N)} (hK : IsClosed K) (hinj : ∀ y ∈ K, Injective y)
    (hsupp : ∀ y ∉ K, γ y = 0) (hd : d + 1 = 0 * (n + 1) + m * n) :
    IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
        (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
      ((kernelDifferential γ y fun a => (w (Fin.cast hd a)).2 : ℝ) : ℂ)) ∧
    configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
      ((kernelDifferential γ y fun a => (w (Fin.cast hd a)).2 : ℝ) : ℂ)) = 0 := by
  have hs : ∀ {c : Fin m → N} {u : PowerVector n m}, u ∈ distinctCoordinates c →
      ContDiffAt ℝ ∞ (kernelReading γ c) u := fun {c u} hu =>
    (isSmooth_formTerm_iff.1 hγ c).contDiffAt ((isOpen_distinctCoordinates c).mem_nhds hu)
  have hK' : IsClosed {p : (Fin 0 → Empty) × (Fin m → N) | p.2 ∈ K} := hK.preimage continuous_snd
  have hgood : ∀ p ∈ {p : (Fin 0 → Empty) × (Fin m → N) | p.2 ∈ K}, Injective p.1 ∧
      (n = 0 → Injective p.2) ∧ ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v) := fun p hp =>
    ⟨injective_of_subsingleton _, fun h => absurd h hn, fun v => v.elim0⟩
  have hη : ∀ (c : Fin 0 → Empty) (e : Fin m → N) (u : ConfigurationVector n 0 m),
      IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading (noBulkForm γ) c e) u := fun c e u hu _ _ => ?_
  · have hcongr := configurationIntegral_congr (oM := emptyOrientation n) (oN := oN)
      (F := fun (_ : Fin 0 → Empty) y (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((kernelDifferential γ y fun a => (w (Fin.cast hd a)).2 : ℝ) : ℂ))
      (F' := fun x y w =>
        ((configurationDifferential (noBulkForm γ) x y (w ∘ Fin.cast hd) : ℝ) : ℂ))
      fun x y _ hy _ w => by
        rw [configurationDifferential_noBulkForm ((hs (mem_distinctCoordinates hy)).differentiableAt
          (by simp))]
        rfl
    have hz : ∀ (x : Fin 0 → Empty) (y : Fin m → N),
        (x, y) ∉ {p : (Fin 0 → Empty) × (Fin m → N) | p.2 ∈ K} → noBulkForm γ x y = 0 :=
      fun x y hy => by rw [noBulkForm, hsupp y hy]; rfl
    exact ⟨hcongr.1.2 (isConfigurationIntegrable_configurationDifferential hK' hgood hz hη hd),
      hcongr.2.trans (configurationIntegral_configurationDifferential hK' hgood hz hη hd)⟩
  · have hlift : ∀ {r : WithTop ℕ∞} {θ : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ},
        ContDiffAt ℝ r θ u.2 → ContDiffAt ℝ r (fun u : ConfigurationVector n 0 m =>
          (θ u.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ _ _)) u := fun {r θ} hθ =>
      ((ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ
        (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) (PowerVector n m)) :
          (PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) →L[ℝ] _).contDiff.contDiffAt).comp u
            (ContDiffAt.comp u hθ contDiffAt_snd)
    refine hlift (θ := kernelReading γ e) ?_
    by_cases hy : configurationBoundaryPoint e u ∈ K
    · exact (hs ⟨hu.2, hinj _ hy⟩).of_le (by simp)
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun (v : PowerVector n m) b => (extChartAt (𝓡 n) (e b)).symm (v b))
          u.2 := continuousAt_pi.2 fun b => ContinuousAt.comp (f := fun v : PowerVector n m => v b)
        ((continuousOn_extChartAt_symm (e b)).continuousAt
          ((isOpen_extChartAt_target (e b)).mem_nhds (hu.2 b))) (continuous_apply b).continuousAt
      filter_upwards [hc.eventually_mem (hK.isOpen_compl.mem_nhds hy)] with v hv
      rw [kernelReading, hsupp _ hv]
      rfl

end QuantisationTheory.BVBFV

end
