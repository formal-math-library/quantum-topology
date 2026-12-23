/-
Principal kernels are determined at distinct points, and the pairing of states has one value.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Canon.FieldTheoryResults.BVBFV.BoundaryPairing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamKernelNull

/-!
# Principal kernels are unique at distinct points

The smooth test fields with supports near given distinct points of open parts separate the
kernels of a principal part, which are smooth there, so two principal kernels of one functional
agree at every configuration of distinct points.  As the configuration integral only sees these,
the pairing in each degree has at most one value.

## Main results

* `QuantisationTheory.BVBFV.eq_zero_of_forall_disjoint_integral_eq_zero`: the separation.
* `QuantisationTheory.BVBFV.PrincipalKernel.eq_of_injective`: kernels agree at distinct points.
* `QuantisationTheory.BVBFV.PrincipalKernel.isDegreePairing_unique`: at most one pairing.
* `QuantisationTheory.BVBFV.PrincipalKernel.isDegreePairing_eq_zero`: a functional without
  principal part pairs to zero.
-/

open MeasureTheory Module Set Filter Manifold Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {k : ℕ}

/-! ### The kernel on the other side of the fields -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- **Moving the kernel to the left of the fields** costs the sign of its degree times theirs. -/
theorem wedgeValue_kernel_left (κ : HomForm V) :
    ∀ (fs : List (HomForm V)) {m : ℕ} (w : Fin m → V),
      wedgeValue (fs ++ [κ]) w = (-1) ^ (κ.1 * degreeSum fs) * wedgeValue (κ :: fs) w
  | [], _, w => by simp [degreeSum]
  | a :: l, _, w => by
    rw [List.cons_append, wedgeValue_cons_congr a (l' := κ :: l)
      (by simp [degreeSum_append, degreeSum, add_comm]) (fun M v => wedgeValue_kernel_left κ l v) w,
      wedgeValue_swap, ← mul_assoc, ← pow_add, degreeSum]
    congr 2
    ring

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- A list of pulled back fields has the sum of their degrees. -/
theorem degreeSum_fields {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ {k : ℕ} (f : Fin k → HomForm V), degreeSum (List.ofFn f) = ∑ a, (f a).1
  | 0, _ => by simp [degreeSum]
  | k + 1, f => by rw [List.ofFn_succ, degreeSum, degreeSum_fields, Fin.sum_univ_succ]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- **The product with a kernel, with the kernel moved behind the fields**: it costs the sign of
its degree times theirs. -/
theorem kernelPairing_eq_append (fs : (Fin k → N) → List (HomForm (PowerVector n k)))
    (κ : ComplexKernel n N k) (x : Fin 0 → Empty) (y : Fin k → N)
    (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelPairing fs κ x y w = (-1 : ℂ) ^ (κ.1 * degreeSum (fs y)) *
      ((wedgeValue (fs y ++ [⟨κ.1, κ.2.1 y⟩]) (fun a => (w a).2) : ℂ) +
        Complex.I * (wedgeValue (fs y ++ [⟨κ.1, κ.2.2 y⟩]) fun a => (w a).2 : ℂ)) := by
  have h : ((-1 : ℂ) ^ (κ.1 * degreeSum (fs y))) * (-1) ^ (κ.1 * degreeSum (fs y)) = 1 := by
    rw [← mul_pow]; norm_num
  simp only [kernelPairing, wedgeValue_kernel_left]
  push_cast
  linear_combination (-((wedgeValue (⟨κ.1, κ.2.1 y⟩ :: fs y) fun a => (w a).2 : ℂ) +
    Complex.I * (wedgeValue (⟨κ.1, κ.2.2 y⟩ :: fs y) fun a => (w a).2 : ℂ))) * h

/-! ### Separation -/

/-- **Smooth kernels which integrate to zero against fields with disjoint supports in open
parts** vanish at every configuration of distinct points of the parts. -/
theorem eq_zero_of_forall_disjoint_integral_eq_zero (oN : Manifold.Orientation (𝓡 n) N)
    {D : ℕ} {deg q : Fin k → ℕ} (hq : ∀ r, q r + deg r = n)
    (δ δ' : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (hhom : ∀ (y : Fin k → N) (a : Fin k → ℝ) (w : Fin D → PowerVector n k),
      δ y (fun i r => a r • w i r) = (∏ r, a r ^ deg r) * δ y w ∧
        δ' y (fun i r => a r • w i r) = (∏ r, a r ^ deg r) * δ' y w)
    (hδ : CornerTerm.IsSmooth
      (⟨1, k, id, surjective_id, D, δ⟩ : CornerTerm n N k))
    (hδ' : CornerTerm.IsSmooth
      (⟨1, k, id, surjective_id, D, δ'⟩ : CornerTerm n N k))
    {s : Fin k → Set N} (hs : ∀ r, IsOpen (s r))
    (h : ∀ β : ∀ r, sideForms n N (s r) (q r),
      (∀ r r', r ≠ r' → ∀ z, (β r).1 z = 0 ∨ (β r').1 z = 0) →
        IsConfigurationIntegrable (emptyOrientation n) oN
            (kernelPairing (fun y => List.ofFn fun r =>
              (⟨q r, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from
                (β r).1 (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
                  HomForm (PowerVector n k))) ⟨D, δ, δ'⟩) ∧
          configurationIntegral (emptyOrientation n) oN
            (kernelPairing (fun y => List.ofFn fun r =>
              (⟨q r, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from
                (β r).1 (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
                  HomForm (PowerVector n k))) ⟨D, δ, δ'⟩) = 0)
    {y : Fin k → N} (hy : Injective y) (hys : ∀ r, y r ∈ s r) :
    δ y = 0 ∧ δ' y = 0 := by
  classical
  set c : Fin 0 → Empty := Fin.elim0 with hc
  set T := powerTangent (n := n) y
  set pt : PowerVector n k → Fin k → N := fun v r => (extChartAt (𝓡 n) (y r)).symm (v r) with hpt
  -- separated neighbourhoods inside the parts
  obtain ⟨O, hO, hOd⟩ := (Set.finite_range y).t2_separation
  set W : Fin k → Set N := fun r => O (y r) ∩ s r with hW
  have hWo : ∀ r, IsOpen (W r) := fun r => (hO (y r)).2.inter (hs r)
  have hWd : ∀ r r', r ≠ r' → Disjoint (W r) (W r') := fun r r' hr =>
    (hOd (mem_range_self r) (mem_range_self r') (hy.ne hr)).mono inter_subset_left inter_subset_left
  set U : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun r =>
    (extChartAt (𝓡 n) (y r)).target ∩ (extChartAt (𝓡 n) (y r)).symm ⁻¹' W r with hU
  have hUo : ∀ r, IsOpen (U r) := fun r =>
    (continuousOn_extChartAt_symm (y r)).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 n) (y r)) (hWo r)
  set v₀ : PowerVector n k := fun r => extChartAt (𝓡 n) (y r) (y r) with hv₀
  have hpt₀ : pt v₀ = y := funext fun r => extChartAt_to_inv (y r)
  have hv₀U : ∀ r, v₀ r ∈ U r := fun r => ⟨mem_extChartAt_target (y r), by
    show (extChartAt (𝓡 n) (y r)).symm _ ∈ W r
    rw [hv₀]
    simp only [extChartAt_to_inv]
    exact ⟨(hO (y r)).1, hys r⟩⟩
  have hUinj : ∀ v : PowerVector n k, (∀ r, v r ∈ U r) → Injective (pt v) := by
    intro v hv r r' hrr
    by_contra hne
    have h1 : pt v r ∈ W r' := by
      rw [hrr]
      exact (hv r').2
    exact Set.disjoint_left.1 (hWd r r' hne) (hv r).2 h1
  set S : Set (PowerVector n k) :=
    {v | (∀ r, v r ∈ (extChartAt (𝓡 n) (y r)).target) ∧ Injective (pt v)} with hS
  set V : Set (PowerVector n k) := Set.univ.pi U with hV
  have hVo : IsOpen V := isOpen_set_pi Set.finite_univ fun r _ => hUo r
  have hVS : V ⊆ S := fun v hv => ⟨fun r => (hv r trivial).1, hUinj v fun r => hv r trivial⟩
  have hv₀V : v₀ ∈ V := fun r _ => hv₀U r
  set tgt : Set (ConfigurationVector n 0 k) := configurationTarget (n := n) c y with htgt
  have htarget : tgt = {u : ConfigurationVector n 0 k | u.2 ∈ S} := by
    ext u
    exact ⟨fun hu => ⟨hu.2.1, hu.2.2.2⟩,
      fun hu => ⟨fun w => w.elim0, hu.1, fun w => w.elim0, hu.2⟩⟩
  have hSm : MeasurableSet S := by
    have : S = Prod.mk (0 : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' tgt := by
      rw [htarget]; rfl
    rw [this]
    exact (measurableSet_target (n := n) (c := c) (e := y)).preimage measurable_prodMk_left
  have hrestr : (volume : Measure (ConfigurationVector n 0 k)).restrict tgt =
      (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))).prod (volume.restrict S) := by
    rw [htarget, show {u : ConfigurationVector n 0 k | u.2 ∈ S} = Set.univ ×ˢ S from by
      ext u; simp, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  -- the components
  set comp : ((Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →
      (∀ r, Fin (q r) → Fin n) → PowerVector n k → ℝ := fun δ J v =>
    wedgeValue (List.ofFn (fun r => (⟨q r, (coordinateForm (J r)).compContinuousLinearMap
      (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k))) ++
        [⟨D, (δ (pt v)).compContinuousLinearMap (T v)⟩]) (seamBasis n k)
  have hcomp : ∀ J, ∀ᵐ v ∂(volume.restrict S), v ∈ V → comp δ J v = 0 ∧ comp δ' J v = 0 := by
    intro J
    set g : PowerVector n k → ℂ := fun v =>
      (configurationSign (emptyOrientation n) oN c
        (configurationBulkPoint c ((0, v) : ConfigurationVector n 0 k)) y (pt v) : ℂ) *
          ((comp δ J v : ℂ) + Complex.I * (comp δ' J v : ℂ))
    refine (ae_eq_zero_of_forall_integral_prod_smul_eq_zero (g := g)
      (μ := volume.restrict S) hUo fun φ hφ hφc hφU => ?_).mono fun v hv hvV => ?_
    swap
    · have h0 := hv fun r => hvV r trivial
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd (Complex.ofReal_eq_zero.1 h1) (configurationSign_ne_zero _ _ _ _ _ _)
      · simpa [Complex.ext_iff] using h1
    choose θ hθ hθ0 hθu using fun r => exists_isSmoothForm_chart (y r) (hφ r) (hφc r)
      ((hφU r).trans inter_subset_left) (coordinateForm (J r))
    -- the test forms live in the separated neighbourhoods
    have hθW : ∀ r, ∀ x ∉ W r, θ r x = 0 := fun r x hx => by
      by_cases hxs : x ∈ (extChartAt (𝓡 n) (y r)).source
      swap
      · exact hθ0 r x hxs
      have hφ0 : φ r (extChartAt (𝓡 n) (y r) x) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hx (by
          have h1 : (extChartAt (𝓡 n) (y r)).symm (extChartAt (𝓡 n) (y r) x) ∈ W r := (hφU r hm).2
          rwa [(extChartAt (𝓡 n) (y r)).left_inv hxs] at h1)
      have hu := hθu r _ ((extChartAt (𝓡 n) (y r)).map_source hxs)
      rw [hφ0, zero_smul, (extChartAt (𝓡 n) (y r)).left_inv hxs] at hu
      refine ContinuousAlternatingMap.ext fun w => ?_
      have hw := congrArg (fun a => a fun i => tangentCoordChange (𝓡 n) x (y r) x (w i)) hu
      refine Eq.trans (congrArg (θ r x) (funext fun i => ?_)) hw
      exact ((tangentCoordChange_comp (I := 𝓡 n)
        ⟨⟨mem_extChartAt_source (I := 𝓡 n) x, hxs⟩, mem_extChartAt_source (I := 𝓡 n) x⟩).trans
          (tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source (I := 𝓡 n) x))).symm
    obtain ⟨hint, hzero⟩ := h (fun r => ⟨θ r, hθ r, fun x hx => hθW r x fun hm => hx hm.2⟩)
      fun r r' hr z => by
        by_cases hz : z ∈ W r
        · exact Or.inr (hθW r' z (Set.disjoint_left.1 (hWd r r' hr) hz))
        · exact Or.inl (hθW r z hz)
    set fac : ∀ r, N → HomForm (PowerVector n k) := fun r x =>
      ⟨q r, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ from
        θ r x).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩
    set F : (Fin 0 → Empty) → (Fin k → N) →
        (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ := fun _ z w =>
      (wedgeValue (List.ofFn (fun r => fac r (z r)) ++ [⟨D, δ z⟩]) (fun a => (w a).2) : ℂ) +
        Complex.I *
          (wedgeValue (List.ofFn (fun r => fac r (z r)) ++ [⟨D, δ' z⟩]) fun a => (w a).2 : ℂ)
      with hF
    set sg : ℂ := (-1) ^ (D * ∑ r, q r) with hsg
    have hsq : sg * sg = 1 := by rw [hsg, ← mul_pow]; norm_num
    have hpair : kernelPairing (n := n) (N := N)
        (fun z => List.ofFn fun r => fac r (z r)) ⟨D, δ, δ'⟩ = fun x z w => sg * F x z w := by
      funext x z w
      rw [kernelPairing_eq_append, degreeSum_fields]
    rw [hpair] at hint hzero
    have hint : IsConfigurationIntegrable (emptyOrientation n) oN F := by
      simpa only [← mul_assoc, hsq, one_mul] using
        Supplements.isConfigurationIntegrable_const_mul sg hint
    have hzero : configurationIntegral (emptyOrientation n) oN F = 0 :=
      (mul_eq_zero.1 ((Supplements.configurationIntegral_const_mul sg F).symm.trans
        hzero)).resolve_left (left_ne_zero_of_mul_eq_one hsq)
    have htop : IsTopForm (n := n) F := fun x z => by
      obtain ⟨Ω₁, hΩ₁⟩ := exists_alternatingMap_eq_wedgeValue
        (List.ofFn (fun r => fac r (z r)) ++ [⟨D, δ z⟩]) (0 * (n + 1) + k * n)
      obtain ⟨Ω₂, hΩ₂⟩ := exists_alternatingMap_eq_wedgeValue
        (List.ofFn (fun r => fac r (z r)) ++ [⟨D, δ' z⟩]) (0 * (n + 1) + k * n)
      exact ⟨Complex.ofRealCLM.toLinearMap.compAlternatingMap
          (Ω₁.compLinearMap (LinearMap.snd ℝ _ _)) +
        Complex.I • Complex.ofRealCLM.toLinearMap.compAlternatingMap
          (Ω₂.compLinearMap (LinearMap.snd ℝ _ _)), fun w => by
          simp only [AlternatingMap.add_apply, AlternatingMap.smul_apply, smul_eq_mul,
            LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply, F,
            hΩ₁, hΩ₂]
          rfl⟩
    have hsupp : ∀ x z, ¬IsInCharts (n := n) c y x z → ∀ w, F x z w = 0 := by
      intro x z hxz w
      obtain ⟨r, hr⟩ : ∃ r, z r ∉ (extChartAt (𝓡 n) (y r)).source := by
        by_contra hne
        push Not at hne
        exact hxz ⟨fun w => w.elim0, hne⟩
      have hmem : ∀ tail : List (HomForm (PowerVector n k)),
          (⟨q r, 0⟩ : HomForm (PowerVector n k)) ∈
          List.ofFn (fun r => fac r (z r)) ++ tail := fun tail => by
        refine List.mem_append_left _ (List.mem_ofFn.2 ⟨r, ?_⟩)
        simp only [fac, hθ0 r (z r) hr]
        rfl
      show (_ : ℂ) + Complex.I * (_ : ℂ) = 0
      rw [wedgeValue_eq_zero_of_mem (hmem _), wedgeValue_eq_zero_of_mem (hmem _)]
      simp
    have hcoef : ∀ u ∈ configurationTarget (n := n) c y,
        chartCoefficient (emptyOrientation n) oN F c y u = (∏ r, φ r (u.2 r)) • g u.2 := by
      intro u hu
      have hval : ∀ δ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
          wedgeValue (List.ofFn (fun r => fac r (pt u.2 r)) ++ [⟨D, δ (pt u.2)⟩])
            (T u.2 ∘ seamBasis n k) = (∏ r, φ r (u.2 r)) * comp δ J u.2 := fun δ => by
        rw [← wedgeValue_map_comp, List.map_append, List.map_ofFn, List.map_singleton,
          List.ofFn_eq_map, show (List.finRange k).map (((fun a : HomForm (PowerVector n k) =>
            a.comp (T u.2)) ∘ fun r => fac r (pt u.2 r))) = (List.finRange k).map
              fun r => (⟨q r, φ r (u.2 r) • (coordinateForm (J r)).compContinuousLinearMap
                (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k)) from
            List.map_congr_left fun r _ => ?_, wedgeValue_map_smul, ← List.ofFn_eq_map,
          ← List.ofFn_eq_map, List.prod_ofFn]
        · rfl
        · refine congrArg (Sigma.mk (q r)) (ContinuousAlternatingMap.ext fun w => ?_)
          exact congrArg
            (fun a : EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ => a fun i => w i r)
            (hθu r (u.2 r) (hu.2.1 r))
      have hframe : (fun a => (configurationFrame c (configurationBulkPoint c u) y (pt u.2) a).2) =
          T u.2 ∘ seamBasis n k := snd_configurationFrame_eq c _ y u.2
      show (configurationSign (emptyOrientation n) oN c (configurationBulkPoint c u) y
        (pt u.2) : ℂ) * ((wedgeValue (List.ofFn (fun r => fac r (pt u.2 r)) ++
          [⟨D, δ (pt u.2)⟩]) (fun a => (configurationFrame c (configurationBulkPoint c u) y
            (pt u.2) a).2) : ℂ) + Complex.I *
          (wedgeValue (List.ofFn (fun r => fac r (pt u.2 r)) ++
            [⟨D, δ' (pt u.2)⟩]) (fun a => (configurationFrame c (configurationBulkPoint c u) y
              (pt u.2) a).2) : ℂ)) = _
      rw [hframe, hval, hval, Complex.real_smul]
      show _ = _ * ((configurationSign (emptyOrientation n) oN c
        (configurationBulkPoint c ((0, u.2) : ConfigurationVector n 0 k)) y (pt u.2) : ℂ) * _)
      rw [show ((0, u.2) : ConfigurationVector n 0 k) = u from
        Prod.ext (funext fun w => w.elim0) rfl]
      push_cast
      ring
    obtain ⟨hI, hI₀⟩ := configurationIntegral_eq_chart htop hint c y hsupp
    rw [hzero, setIntegral_congr_fun measurableSet_target hcoef, ← htgt, htarget,
      setIntegral_snd S fun v => (∏ r, φ r (v r)) • g v] at hI₀
    refine ⟨?_, hI₀.symm⟩
    have hI' : Integrable (fun u : ConfigurationVector n 0 k => (∏ r, φ r (u.2 r)) • g u.2)
        ((volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))).prod
          (volume.restrict S)) := hrestr ▸ hI.congr_fun hcoef measurableSet_target
    have : NeZero (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) :=
      ⟨fun h0 => by simpa [volume_pi] using congrArg (fun μ => μ Set.univ) h0⟩
    exact hI'.prod_right_ae.exists.choose_spec
  -- vanishing almost everywhere near the configuration, hence at it
  have key : ∀ δ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
      (∀ (z : Fin k → N) (a : Fin k → ℝ) (w : Fin D → PowerVector n k),
        δ z (fun i r => a r • w i r) = (∏ r, a r ^ deg r) * δ z w) →
      CornerTerm.IsSmooth (⟨1, k, id, surjective_id, D, δ⟩ : CornerTerm n N k) →
      (∀ J, ∀ᵐ v ∂(volume.restrict S), v ∈ V → comp δ J v = 0) → δ y = 0 := by
    intro δ hδh hδs hJ
    have hzero : ∀ᵐ v ∂(volume.restrict V), (δ (pt v)).compContinuousLinearMap (T v) = 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono hVS le_rfl) (ae_all_iff.2 hJ),
        ae_restrict_mem hVo.measurableSet] with v hv hvV
      refine eq_zero_of_forall_wedgeValue_coordinateForm hq (fun a w => ?_) (seamBasis n k)
        fun J => hv J hvV
      refine Eq.trans ?_ (hδh (pt v) a fun i => T v (w i))
      refine congrArg (δ (pt v)) (funext fun i => funext fun r => ?_)
      exact map_smul (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        tangentCoordChange (𝓡 n) (y r) (pt v r) (pt v r)) (a r) (w i r)
    have hcont : ContinuousOn (fun v => (δ (pt v)).compContinuousLinearMap (T v)) S :=
      (hδs y).continuousOn
    have h0 := Measure.eqOn_open_of_ae_eq (g := fun _ => 0) hzero hVo (hcont.mono hVS)
      continuousOn_const hv₀V
    refine ContinuousAlternatingMap.ext fun w => ?_
    choose w' hw' using fun i =>
      surjective_powerTangent (e := y) (fun r => (hv₀U r).1) (w i)
    have := congrArg (fun a => a w') h0
    simpa [Function.comp_def, T, hw', hpt₀] using this
  exact ⟨key δ (fun z a w => (hhom z a w).1) hδ fun J => (hcomp J).mono fun v hv hm => (hv hm).1,
    key δ' (fun z a w => (hhom z a w).2) hδ' fun J => (hcomp J).mono fun v hv hm => (hv hm).2⟩

namespace PrincipalKernel

variable {aPart : Set N} {oN : Manifold.Orientation (𝓡 n) N}
  {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
  {b : Fin k → Bool} {i : Fin k → ι} {q : Fin k → Fin (n + 1)} {e : ℤ}
  {κ κ' : ComplexKernel n N k}

omit [T2Space N] [CompactSpace N] in
/-- The part of the field of a representation in a clopen part is open. -/
theorem isOpen_part (hA : IsClopen aPart) (x : Bool) : IsOpen (bif x then aPart else aPartᶜ) := by
  cases x
  exacts [hA.compl.2, hA.2]

omit [T2Space N] [CompactSpace N] in
/-- A form with the scaling of the multidegree `deg` is zero unless its degree is the sum. -/
theorem eq_zero_of_scaling {D : ℕ} {deg : Fin k → ℕ} {δ : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ}
    (hδ : ∀ (a : Fin k → ℝ) (w : Fin D → PowerVector n k),
      δ (fun i r => a r • w i r) = (∏ r, a r ^ deg r) * δ w)
    (hD : D ≠ ∑ r, deg r) : δ = 0 := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  have h := hδ (fun _ => 2) w
  rw [Finset.prod_pow_eq_pow_sum, show δ (fun i r => (2 : ℝ) • w i r) =
    (∏ _i : Fin D, (2 : ℝ)) * δ w from δ.toMultilinearMap.map_smul_univ (fun _ => 2) w,
    Finset.prod_const, Finset.card_fin] at h
  rcases mul_eq_mul_right_iff.1 h with h | h
  · exact absurd (Nat.pow_right_injective le_rfl (by exact_mod_cast h)) hD
  · exact h

/-- **The zero kernel serves a functional without principal part.** -/
theorem isPrincipalKernel_zero
    (hF : ∀ β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a)),
      (∀ a a', a ≠ a' → ∀ z, (β a).1 z = 0 ∨ (β a').1 z = 0) →
        (F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩)).coeff e = 0) :
    IsPrincipalKernel aPart oN F b i q e ⟨∑ a, (n - (q a : ℕ)), 0, 0⟩ := by
  refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun y c w => ⟨(mul_zero _).symm, (mul_zero _).symm⟩,
    ⟨fun c => ?_, fun c => ?_⟩, fun β => ?_⟩
  · exact (contDiffOn_const (c := 0)).congr fun u _ => ContinuousAlternatingMap.ext fun _ => rfl
  · exact (contDiffOn_const (c := 0)).congr fun u _ => ContinuousAlternatingMap.ext fun _ => rfl
  have hz : kernelPairing (n := n) (N := N) (fun y => List.ofFn fun a =>
      (⟨(q a : ℕ), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q a : ℕ)]→L[ℝ] ℝ from
        (β a).1 (y a)).compContinuousLinearMap (ContinuousLinearMap.proj a)⟩ :
          HomForm (PowerVector n k))) (⟨∑ a, (n - (q a : ℕ)), 0, 0⟩ : ComplexKernel n N k) =
      fun _ _ _ => 0 := by
    funext x y w
    simp only [kernelPairing, Pi.zero_apply]
    rw [wedgeValue_eq_zero_of_mem (q := ∑ a, (n - (q a : ℕ))) (by simp)]
    simp
  rw [hz]
  exact ⟨Supplements.isConfigurationIntegrable_zero, fun hβ =>
    (hF β hβ).trans Supplements.configurationIntegral_zero.symm⟩

/-- **Two principal kernels of one functional agree at every configuration of distinct points**,
as factors of every product of forms: the part of the fields being open and closed. -/
theorem eq_of_injective (hA : IsClopen aPart) (hκ : IsPrincipalKernel aPart oN F b i q e κ)
    (hκ' : IsPrincipalKernel aPart oN F b i q e κ') {y : Fin k → N} (hy : Injective y)
    (pre post : List (HomForm (PowerVector n k))) {m : ℕ} (w : Fin m → PowerVector n k) :
    wedgeValue (pre ++ ⟨κ.1, κ.2.1 y⟩ :: post) w = wedgeValue (pre ++ ⟨κ'.1, κ'.2.1 y⟩ :: post) w ∧
      wedgeValue (pre ++ ⟨κ.1, κ.2.2 y⟩ :: post) w =
        wedgeValue (pre ++ ⟨κ'.1, κ'.2.2 y⟩ :: post) w := by
  by_cases hin : ∀ a, y a ∈ bif b a then aPart else aPartᶜ
  swap
  · rw [(hκ.1 y hin).1, (hκ.1 y hin).2, (hκ'.1 y hin).1, (hκ'.1 y hin).2,
      wedgeValue_eq_zero_of_mem (q := κ.1) (by simp),
      wedgeValue_eq_zero_of_mem (q := κ'.1) (by simp)]
    exact ⟨rfl, rfl⟩
  set D := ∑ a, (n - (q a : ℕ))
  -- bring both kernels to the degree of the fields
  have norm : ∀ κ₀ : ComplexKernel n N k, IsPrincipalKernel aPart oN F b i q e κ₀ →
      ∃ a a' : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
        IsPrincipalKernel aPart oN F b i q e ⟨D, a, a'⟩ ∧
        ∀ (z : Fin k → N) (pre post : List (HomForm (PowerVector n k))) (m : ℕ)
          (w : Fin m → PowerVector n k),
          wedgeValue (pre ++ ⟨κ₀.1, κ₀.2.1 z⟩ :: post) w =
              wedgeValue (pre ++ ⟨D, a z⟩ :: post) w ∧
            wedgeValue (pre ++ ⟨κ₀.1, κ₀.2.2 z⟩ :: post) w =
              wedgeValue (pre ++ ⟨D, a' z⟩ :: post) w := by
    rintro ⟨d, a, a'⟩ h₀
    by_cases hd : d = D
    · subst hd
      exact ⟨a, a', h₀, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    have h1 : ∀ z, a z = 0 := fun z => eq_zero_of_scaling (fun c w => (h₀.2.1 z c w).1) hd
    have h2 : ∀ z, a' z = 0 := fun z => eq_zero_of_scaling (fun c w => (h₀.2.1 z c w).2) hd
    refine ⟨0, 0, isPrincipalKernel_zero fun β hβ => ?_, fun z pre post m w => ?_⟩
    · rw [(h₀.2.2.2 β).2 hβ, ← Supplements.configurationIntegral_zero
        (oM := emptyOrientation n) (oN := oN)]
      refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
      simp only [kernelPairing, h1, h2]
      rw [wedgeValue_eq_zero_of_mem (q := d) (by simp)]
      simp
    · simp only [h1, h2, Pi.zero_apply]
      rw [wedgeValue_eq_zero_of_mem (q := d) (by simp),
        wedgeValue_eq_zero_of_mem (q := D) (by simp)]
      exact ⟨rfl, rfl⟩
  obtain ⟨a, a', ha, hw⟩ := norm κ hκ
  obtain ⟨c, c', hc, hw'⟩ := norm κ' hκ'
  have hsep : ∀ β : ∀ r, sideForms n N (bif b r then aPart else aPartᶜ) (q r : ℕ),
      (∀ r r', r ≠ r' → ∀ z, (β r).1 z = 0 ∨ (β r').1 z = 0) →
        IsConfigurationIntegrable (emptyOrientation n) oN
            (kernelPairing (fun y => List.ofFn fun r =>
              (⟨(q r : ℕ), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r : ℕ)]→L[ℝ] ℝ from
                (β r).1 (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
                  HomForm (PowerVector n k))) ⟨D, a - c, a' - c'⟩) ∧
          configurationIntegral (emptyOrientation n) oN
            (kernelPairing (fun y => List.ofFn fun r =>
              (⟨(q r : ℕ), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r : ℕ)]→L[ℝ] ℝ from
                (β r).1 (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
                  HomForm (PowerVector n k))) ⟨D, a - c, a' - c'⟩) = 0 := by
    intro β hβ
    obtain ⟨hia, hva⟩ := ha.2.2.2 β
    obtain ⟨hic, hvc⟩ := hc.2.2.2 β
    set fs : (Fin k → N) → List (HomForm (PowerVector n k)) := fun y => List.ofFn fun r =>
      (⟨(q r : ℕ), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q r : ℕ)]→L[ℝ] ℝ from
        (β r).1 (y r)).compContinuousLinearMap (ContinuousLinearMap.proj r)⟩ :
          HomForm (PowerVector n k))
    have hsum : kernelPairing fs (⟨D, a, a'⟩ : ComplexKernel n N k) = fun x z w =>
        kernelPairing fs (⟨D, a - c, a' - c'⟩ : ComplexKernel n N k) x z w +
          kernelPairing fs (⟨D, c, c'⟩ : ComplexKernel n N k) x z w := by
      funext x z w
      show (wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ) =
        ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ)) +
          ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ))
      dsimp only
      have hadd : ∀ x y : PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
          wedgeValue (⟨D, x + y⟩ :: fs z) (fun r => (w r).2) =
            wedgeValue (⟨D, x⟩ :: fs z) (fun r => (w r).2) +
              wedgeValue (⟨D, y⟩ :: fs z) (fun r => (w r).2) := fun x y =>
        wedgeValue_add [] (fs z) x y _
      conv_lhs => rw [show a z = (a - c) z + c z from (sub_add_cancel _ _).symm,
        show a' z = (a' - c') z + c' z from (sub_add_cancel _ _).symm, hadd, hadd]
      push_cast
      ring
    have hδ : IsConfigurationIntegrable (emptyOrientation n) oN
        (kernelPairing fs (⟨D, a - c, a' - c'⟩ : ComplexKernel n N k)) :=
      (Supplements.isConfigurationIntegrable_add_iff hic).1 (hsum ▸ hia)
    refine ⟨hδ, ?_⟩
    have h3 := (configurationIntegral_finsetSum (oM := emptyOrientation n) (oN := oN)
      (Finset.univ : Finset (Fin 2))
      ![kernelPairing fs (⟨D, a - c, a' - c'⟩ : ComplexKernel n N k),
        kernelPairing fs (⟨D, c, c'⟩ : ComplexKernel n N k)]
      fun j _ => by fin_cases j <;> assumption).2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    rw [← hsum] at h3
    have h4 := (hva hβ).symm.trans (hvc hβ)
    rw [h4] at h3
    simpa using h3
  obtain ⟨h1, h2⟩ := eq_zero_of_forall_disjoint_integral_eq_zero oN
    (deg := fun r => n - (q r : ℕ)) (q := fun r => (q r : ℕ))
    (fun r => Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (q r).isLt))
    (a - c) (a' - c')
    (fun z t w => ⟨by
      show a z _ - c z _ = _ * (a z w - c z w)
      rw [(ha.2.1 z t w).1, (hc.2.1 z t w).1, mul_sub], by
      show a' z _ - c' z _ = _ * (a' z w - c' z w)
      rw [(ha.2.1 z t w).2, (hc.2.1 z t w).2, mul_sub]⟩)
    (fun x => ((ha.2.2.1.1 x).sub (hc.2.2.1.1 x)).congr fun u _ =>
      ContinuousAlternatingMap.ext fun _ => rfl)
    (fun x => ((ha.2.2.1.2 x).sub (hc.2.2.1.2 x)).congr fun u _ =>
      ContinuousAlternatingMap.ext fun _ => rfl)
    (s := fun r => bif b r then aPart else aPartᶜ) (fun r => isOpen_part hA (b r))
    hsep hy hin
  rw [(hw y pre post m w).1, (hw y pre post m w).2, (hw' y pre post m w).1,
    (hw' y pre post m w).2, sub_eq_zero.1 h1, sub_eq_zero.1 h2]
  exact ⟨rfl, rfl⟩

/-- The product of two kernels at distinct points does not depend on the choice of either. -/
theorem kernelsProduct_eq_of_injective (hA : IsClopen aPart)
    (hκ : IsPrincipalKernel aPart oN F b i q e κ) (hκ' : IsPrincipalKernel aPart oN F b i q e κ')
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ}
    {b₂ : Fin k → Bool} {i₂ : Fin k → ι} {q₂ : Fin k → Fin (n + 1)} {e₂ : ℤ}
    {μ μ' : ComplexKernel n N k} (hμ : IsPrincipalKernel aPartᶜ oN G b₂ i₂ q₂ e₂ μ)
    (hμ' : IsPrincipalKernel aPartᶜ oN G b₂ i₂ q₂ e₂ μ') (x : Fin 0 → Empty) {y : Fin k → N}
    (hy : Injective y) (w : Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) :
    kernelsProduct κ μ x y w = kernelsProduct κ' μ' x y w := by
  have h1 : ∀ post, _ ∧ _ := fun post => eq_of_injective hA hκ hκ' hy [] post (fun a => (w a).2)
  have h2 : ∀ pre, _ ∧ _ := fun pre => eq_of_injective hA.compl hμ hμ' hy pre [] (fun a => (w a).2)
  show ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ)) +
      Complex.I * ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ)) =
    ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ)) +
      Complex.I * ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ))
  have h3 := fun a => h2 [a]
  simp only [List.cons_append, List.nil_append] at h1 h3 ⊢
  rw [(h3 _).1, (h3 _).2, (h3 _).1, (h3 _).2, (h1 _).1, (h1 _).1, (h1 _).2, (h1 _).2]

/-- **The pairing has at most one value**, whatever kernels compute it: the part in the
`A`-representation being open and closed. -/
theorem isDegreePairing_unique [Fintype ι] (hA : IsClopen aPart)
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ} {z z' : ℕ → LaurentSeries ℂ}
    (h : IsDegreePairing aPart oN F G z) (h' : IsDegreePairing aPart oN F G z') : z = z' := by
  funext k
  obtain ⟨κ, μ, hk, -, hz⟩ := h k
  obtain ⟨κ', μ', hk', -, hz'⟩ := h' k
  refine HahnSeries.ext (funext fun e => ?_)
  rw [hz e, hz' e]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => finsum_congr fun e₁ => ?_)
  refine (configurationIntegral_congr fun x y _ hy _ w => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun q _ => congrArg (HMul.hMul _) ?_).2
  exact kernelsProduct_eq_of_injective hA (hk b i q e₁).1 (hk' b i q e₁).1
    (hk b i q _).2 (hk' b i q _).2 _ hy _

/-- **A functional without principal part in a degree pairs to zero in that degree.** -/
theorem isDegreePairing_eq_zero [Fintype ι] (hA : IsClopen aPart)
    {G : List (boundarySpace n N ι aPartᶜ).Point → LaurentSeries ℂ} {z : ℕ → LaurentSeries ℂ}
    (hF : ∀ (b : Fin k → Bool) (i : Fin k → ι) (q : Fin k → Fin (n + 1))
      (β : ∀ a, KindForms n N aPart (oneLetter (b a) (i a) (q a))),
      (∀ a a', a ≠ a' → ∀ y, (β a).1 y = 0 ∨ (β a').1 y = 0) →
        F (List.ofFn fun a => ⟨Sum.inr (oneLetter (b a) (i a) (q a)), β a⟩) = 0)
    (h : IsDegreePairing aPart oN F G z) : z k = 0 := by
  obtain ⟨κ, μ, hk, -, hz⟩ := h k
  refine HahnSeries.ext (funext fun e => ?_)
  rw [hz e]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
    finsum_eq_zero_of_forall_eq_zero fun e₁ => Eq.trans (configurationIntegral_congr
      fun x y _ hy _ w => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun q _ =>
        mul_eq_zero_of_right _ ?_).2 Supplements.configurationIntegral_zero)
  rw [kernelsProduct_eq_of_injective hA (hk b i q e₁).1
    (isPrincipalKernel_zero fun β hβ => by rw [hF b i q β hβ, HahnSeries.coeff_zero])
    (hk b i q _).2 (hk b i q _).2 _ hy]
  simp only [kernelsProduct, kernelPairing, Pi.zero_apply]
  rw [wedgeValue_eq_zero_of_mem (q := ∑ a, (n - (q a : ℕ))) (by simp),
    wedgeValue_eq_zero_of_mem (q := ∑ a, (n - (q a : ℕ))) (by simp)]
  simp

end PrincipalKernel

end QuantisationTheory.BVBFV
