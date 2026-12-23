/-
Kernels are determined by their integrals against fields with disjoint supports.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.FreePoints.Integrals
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.KernelLeibniz
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.BlockParts

/-!
# Separation of kernels by fields

A form on configurations which is smooth at distinct points is determined there by its integrals
against fields placed at the points such that fields at different points have disjoint closed
supports.

## Main definitions

* `QuantisationTheory.BVBFV.AreSeparated`: fields with disjoint closed supports at different points.

## Main results

* `QuantisationTheory.BVBFV.eq_zero_of_forall_separated`: the kernel vanishes if the integrals do.

This file contains lemmas and auxiliary definitions only.
-/

open Function MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n m d k : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- Moving the first factor of a product behind the others. -/
theorem wedgeValue_cons_eq_append {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (κ : HomForm V) : ∀ (fs : List (HomForm V)) {e : ℕ} (w : Fin e → V),
      wedgeValue (κ :: fs) w = (-1) ^ (κ.1 * degreeSum fs) * wedgeValue (fs ++ [κ]) w
  | [], _, w => by simp [degreeSum]
  | a :: l, _, w => by
    rw [wedgeValue_swap, List.cons_append, wedgeValue_cons_congr a (l' := l ++ [κ])
      (by simp [degreeSum_append, degreeSum, add_comm])
      (fun M v => wedgeValue_cons_eq_append κ l v) w, ← mul_assoc, ← pow_add, degreeSum]
    congr 2
    ring

/-- The forms `β` have disjoint closed supports, one for each value of `p`. -/
def AreSeparated (p : Fin k → Fin m) {q : Fin k → ℕ}
    (β : ∀ a, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q a)]→L[ℝ] ℝ) : Prop :=
  ∃ C : Fin m → Set N, (∀ r, IsClosed (C r)) ∧ (∀ r r', r ≠ r' → Disjoint (C r) (C r')) ∧
    ∀ a, ∀ z ∉ C (p a), β a z = 0

variable [T2Space N] [CompactSpace N]

/-- **A kernel is determined by its integrals** against forms at its points: if they vanish for all
forms that live in disjoint open sets, the kernel vanishes at the configurations in these sets. -/
theorem eq_zero_of_forall_integral_eq_zero (oN : Manifold.Orientation (𝓡 n) N)
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : (formTerm γ).IsSmooth)
    {s : Fin m → Set N} (hs : ∀ r, IsOpen (s r)) (hd : ∀ r r', r ≠ r' → Disjoint (s r) (s r'))
    (h : ∀ (q : Fin m → ℕ) (β : ∀ r, sideForms n N (s r) (q r)),
      IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
          (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((wedgeValue (⟨d, γ y⟩ :: List.ofFn fun r => (⟨q r, pointForm r (β r).1 y⟩ :
          HomForm (PowerVector n m))) fun a => (w a).2 : ℝ) : ℂ)) ∧
      configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        ((wedgeValue (⟨d, γ y⟩ :: List.ofFn fun r => (⟨q r, pointForm r (β r).1 y⟩ :
          HomForm (PowerVector n m))) fun a => (w a).2 : ℝ) : ℂ)) = 0)
    {y : Fin m → N} (hys : ∀ r, y r ∈ s r) : γ y = 0 := by
  classical
  set c : Fin 0 → Empty := Fin.elim0 with hc
  set T := powerTangent (n := n) y
  set pt : PowerVector n m → Fin m → N := fun v r => (extChartAt (𝓡 n) (y r)).symm (v r) with hpt
  set U : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun r =>
    (extChartAt (𝓡 n) (y r)).target ∩ (extChartAt (𝓡 n) (y r)).symm ⁻¹' s r with hU
  have hUo : ∀ r, IsOpen (U r) := fun r =>
    (continuousOn_extChartAt_symm (y r)).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 n) (y r)) (hs r)
  set v₀ : PowerVector n m := fun r => extChartAt (𝓡 n) (y r) (y r) with hv₀
  have hv₀U : ∀ r, v₀ r ∈ U r := fun r => ⟨mem_extChartAt_target (y r), by
    show (extChartAt (𝓡 n) (y r)).symm _ ∈ s r
    rw [hv₀]
    simp only [extChartAt_to_inv]
    exact hys r⟩
  have hUinj : ∀ v : PowerVector n m, (∀ r, v r ∈ U r) → Injective (pt v) := by
    intro v hv r r' hrr
    by_contra hne
    have h1 : pt v r ∈ s r' := by
      rw [hrr]
      exact (hv r').2
    exact Set.disjoint_left.1 (hd r r' hne) (hv r).2 h1
  set S : Set (PowerVector n m) := distinctCoordinates y with hS
  set V : Set (PowerVector n m) := Set.univ.pi U with hV
  have hVo : IsOpen V := isOpen_set_pi Set.finite_univ fun r _ => hUo r
  have hVS : V ⊆ S := fun v hv => ⟨fun r => (hv r trivial).1, hUinj v fun r => hv r trivial⟩
  have hv₀V : v₀ ∈ V := fun r _ => hv₀U r
  set tgt : Set (ConfigurationVector n 0 m) := configurationTarget (n := n) c y with htgt
  have htarget : tgt = {u : ConfigurationVector n 0 m | u.2 ∈ S} := by
    ext u
    exact ⟨fun hu => ⟨hu.2.1, hu.2.2.2⟩,
      fun hu => ⟨fun w => w.elim0, hu.1, fun w => w.elim0, hu.2⟩⟩
  have hSm : MeasurableSet S := (isOpen_distinctCoordinates y).measurableSet
  have hrestr : (volume : Measure (ConfigurationVector n 0 m)).restrict tgt =
      (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))).prod (volume.restrict S) := by
    rw [htarget, show {u : ConfigurationVector n 0 m | u.2 ∈ S} = Set.univ ×ˢ S from by
      ext u; simp, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  -- the products with coordinate forms
  have hcomp : ∀ Z : CoordinateChoice n m, ∀ᵐ v ∂(volume.restrict S), v ∈ V →
      coordinateValue Z (kernelReading γ y v) = 0 := by
    rintro ⟨q, J⟩
    set sg : ℝ := (-1) ^ (d * ∑ r, (q r : ℕ)) with hsg
    have hsg0 : sg ≠ 0 := pow_ne_zero _ (by norm_num)
    set g : PowerVector n m → ℂ := fun v =>
      (configurationSign (emptyOrientation n) oN c
        (configurationBulkPoint c ((0, v) : ConfigurationVector n 0 m)) y (pt v) : ℂ) *
          ((sg * coordinateValue ⟨q, J⟩ (kernelReading γ y v) : ℝ) : ℂ)
    refine (ae_eq_zero_of_forall_integral_prod_smul_eq_zero (g := g)
      (μ := volume.restrict S) hUo fun φ hφ hφc hφU => ?_).mono fun v hv hvV => ?_
    swap
    · have h0 := hv fun r => hvV r trivial
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd (Complex.ofReal_eq_zero.1 h1) (configurationSign_ne_zero _ _ _ _ _ _)
      · exact (mul_eq_zero.1 (Complex.ofReal_eq_zero.1 h1)).resolve_left hsg0
    choose θ hθ hθ0 hθu using fun r => exists_isSmoothForm_chart (y r) (hφ r) (hφc r)
      ((hφU r).trans inter_subset_left) (coordinateForm (J r))
    -- the test forms live in the given sets
    have hθW : ∀ r, ∀ x ∉ s r, θ r x = 0 := fun r x hx => by
      by_cases hxs : x ∈ (extChartAt (𝓡 n) (y r)).source
      swap
      · exact hθ0 r x hxs
      have hφ0 : φ r (extChartAt (𝓡 n) (y r) x) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hx (by
          have h1 : (extChartAt (𝓡 n) (y r)).symm (extChartAt (𝓡 n) (y r) x) ∈ s r := (hφU r hm).2
          rwa [(extChartAt (𝓡 n) (y r)).left_inv hxs] at h1)
      have hu := hθu r _ ((extChartAt (𝓡 n) (y r)).map_source hxs)
      rw [hφ0, zero_smul, (extChartAt (𝓡 n) (y r)).left_inv hxs] at hu
      refine ContinuousAlternatingMap.ext fun w => ?_
      have hw := congrArg (fun a => a fun i => tangentCoordChange (𝓡 n) x (y r) x (w i)) hu
      refine Eq.trans (congrArg (θ r x) (funext fun i => ?_)) hw
      exact ((tangentCoordChange_comp (I := 𝓡 n)
        ⟨⟨mem_extChartAt_source (I := 𝓡 n) x, hxs⟩, mem_extChartAt_source (I := 𝓡 n) x⟩).trans
          (tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source (I := 𝓡 n) x))).symm
    obtain ⟨hint, hzero⟩ := h (fun r => q r) fun r => ⟨θ r, hθ r, hθW r⟩
    set F : (Fin 0 → Empty) → (Fin m → N) →
        (Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) → ℂ := fun _ z w =>
      ((wedgeValue (⟨d, γ z⟩ :: List.ofFn fun r => (⟨q r, pointForm r (θ r) z⟩ :
        HomForm (PowerVector n m))) fun a => (w a).2 : ℝ) : ℂ) with hF
    have htop : IsTopForm (n := n) F := fun x z => by
      obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
        (⟨d, γ z⟩ :: List.ofFn fun r => (⟨q r, pointForm r (θ r) z⟩ : HomForm (PowerVector n m)))
        (0 * (n + 1) + m * n)
      exact ⟨Complex.ofRealCLM.toLinearMap.compAlternatingMap
        (Ω.compLinearMap (LinearMap.snd ℝ _ _)), fun w => by
          simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.compLinearMap_apply, F, hΩ]
          rfl⟩
    have hsupp : ∀ x z, ¬IsInCharts (n := n) c y x z → ∀ w, F x z w = 0 := by
      intro x z hxz w
      obtain ⟨r, hr⟩ : ∃ r, z r ∉ (extChartAt (𝓡 n) (y r)).source := by
        by_contra hne
        push Not at hne
        exact hxz ⟨fun w => w.elim0, hne⟩
      refine Complex.ofReal_eq_zero.2 (wedgeValue_eq_zero_of_mem (q := q r)
        (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨r, ?_⟩)) _)
      simp only [pointForm, hθ0 r (z r) hr]
      rfl
    have hcoef : ∀ u ∈ configurationTarget (n := n) c y,
        chartCoefficient (emptyOrientation n) oN F c y u = (∏ r, φ r (u.2 r)) • g u.2 := by
      intro u hu
      have hdeg : degreeSum (List.ofFn fun r => (⟨q r, pointForm r (θ r) (pt u.2)⟩ :
          HomForm (PowerVector n m))) = ∑ r, (q r : ℕ) := degreeSum_ofFn _
      have hval : wedgeValue (⟨d, γ (pt u.2)⟩ :: List.ofFn fun r =>
          (⟨q r, pointForm r (θ r) (pt u.2)⟩ : HomForm (PowerVector n m))) (T u.2 ∘ seamBasis n m) =
            (∏ r, φ r (u.2 r)) * (sg * coordinateValue ⟨q, J⟩ (kernelReading γ y u.2)) := by
        rw [wedgeValue_cons_eq_append, hdeg, ← wedgeValue_map_comp, List.map_append, List.map_ofFn,
          List.map_singleton, List.ofFn_eq_map,
          show (List.finRange m).map (((fun a : HomForm (PowerVector n m) =>
            a.comp (T u.2)) ∘ fun r => ⟨q r, pointForm r (θ r) (pt u.2)⟩)) = (List.finRange m).map
              fun r => (⟨q r, φ r (u.2 r) • (coordinateForm (J r)).compContinuousLinearMap
                (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n m)) from
            List.map_congr_left fun r _ => ?_, wedgeValue_map_smul, ← List.ofFn_eq_map,
          ← List.ofFn_eq_map, List.prod_ofFn, mul_left_comm]
        · rfl
        · refine congrArg (Sigma.mk (q r : ℕ)) (ContinuousAlternatingMap.ext fun w => ?_)
          exact congrArg
            (fun a : EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ => a fun i => w i r)
            (hθu r (u.2 r) (hu.2.1 r))
      have hframe : (fun a => (configurationFrame c (configurationBulkPoint c u) y (pt u.2) a).2) =
          T u.2 ∘ seamBasis n m := snd_configurationFrame_eq c _ y u.2
      show (configurationSign (emptyOrientation n) oN c (configurationBulkPoint c u) y
        (pt u.2) : ℂ) * ((wedgeValue (⟨d, γ (pt u.2)⟩ :: List.ofFn fun r =>
          (⟨q r, pointForm r (θ r) (pt u.2)⟩ : HomForm (PowerVector n m))) (fun a =>
            (configurationFrame c (configurationBulkPoint c u) y (pt u.2) a).2) : ℝ) : ℂ) = _
      rw [hframe, hval, Complex.real_smul]
      show _ = _ * ((configurationSign (emptyOrientation n) oN c
        (configurationBulkPoint c ((0, u.2) : ConfigurationVector n 0 m)) y (pt u.2) : ℂ) * _)
      rw [show ((0, u.2) : ConfigurationVector n 0 m) = u from
        Prod.ext (funext fun w => w.elim0) rfl]
      push_cast
      ring
    obtain ⟨hI, hI₀⟩ := configurationIntegral_eq_chart htop hint c y hsupp
    rw [hzero, setIntegral_congr_fun measurableSet_target hcoef, ← htgt, htarget,
      setIntegral_snd S fun v => (∏ r, φ r (v r)) • g v] at hI₀
    refine ⟨?_, hI₀.symm⟩
    have hI' : Integrable (fun u : ConfigurationVector n 0 m => (∏ r, φ r (u.2 r)) • g u.2)
        ((volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))).prod
          (volume.restrict S)) := hrestr ▸ hI.congr_fun hcoef measurableSet_target
    have : NeZero (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) :=
      ⟨fun h0 => by simpa [volume_pi] using congrArg (fun μ => μ Set.univ) h0⟩
    exact hI'.prod_right_ae.exists.choose_spec
  -- vanishing almost everywhere near the configuration, hence at it
  obtain ⟨L, hL⟩ := exists_coordinateValue_leftInverse (n := n) (k := m) (D := d)
  have hzero : ∀ᵐ v ∂(volume.restrict V), kernelReading γ y v = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono hVS le_rfl) (ae_all_iff.2 hcomp),
      ae_restrict_mem hVo.measurableSet] with v hv hvV
    rw [← hL (kernelReading γ y v), show (fun Z => coordinateValue Z (kernelReading γ y v)) = 0 from
      funext fun Z => hv Z hvV, map_zero]
  have hcont : ContinuousOn (kernelReading γ y) S := (isSmooth_formTerm_iff.1 hγ y).continuousOn
  have h0 := Measure.eqOn_open_of_ae_eq (g := fun _ => 0) hzero hVo (hcont.mono hVS)
    continuousOn_const hv₀V
  exact (kernelReading_self γ y).symm.trans h0

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 n) ∞ N] in
/-- **Fields of which all but one at each point are functions**: their product is, up to a sign that
depends on the degrees only, that of the others times the functions. -/
theorem exists_wedgeValue_section {p : Fin k → Fin m} {σ : Fin m → Fin k} (hσ : ∀ r, p (σ r) = r)
    (q : Fin m → ℕ) (θ : ∀ r, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin (q r)]→L[ℝ] ℝ)
    (χ : Fin m → N → ℝ) (x : Fin k → Σ q, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ)
    (hx : ∀ r, x (σ r) = ⟨q r, θ r⟩) (hx' : ∀ a, σ (p a) ≠ a →
      x a = ⟨0, fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) z) (Fin 0)
        (χ (p a) z)⟩) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ (y : Fin m → N) (κ : HomForm (PowerVector n m)) {e : ℕ}
      (w : Fin e → PowerVector n m),
      wedgeValue (κ :: List.ofFn fun a => (⟨(x a).1, pointForm (p a) (x a).2 y⟩ :
          HomForm (PowerVector n m))) w =
        ε * ((∏ a ∈ Finset.univ.filter (fun a => σ (p a) ≠ a), χ (p a) (y (p a))) *
          wedgeValue (κ :: List.ofFn fun r => (⟨q r, pointForm r (θ r) y⟩ :
            HomForm (PowerVector n m))) w) := by
  classical
  set L' : List (Fin k) :=
    (List.finRange k).filter (fun a => σ (p a) ≠ a) ++ (List.finRange m).map σ
  have hinj : Injective σ := fun r r' h => by rw [← hσ r, h, hσ r']
  have hperm : (List.finRange k).Perm L' := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange k) ?_).2 fun a => ?_
    · refine List.nodup_append.2 ⟨(List.nodup_finRange k).filter _,
        (List.nodup_finRange m).map hinj, fun a ha b hb hab => ?_⟩
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hb
      subst hab
      simp [hσ] at ha
    · refine iff_of_true (List.mem_finRange a) (List.mem_append.2 ?_)
      by_cases h : σ (p a) = a
      · exact Or.inr (List.mem_map.2 ⟨p a, List.mem_finRange _, h⟩)
      · exact Or.inl (by simpa using h)
  set s₁ := signValue (sortingSign (keyed (fun a => ((x a).1 : ℤ)) id (List.finRange k)))
  set s₂ := signValue (sortingSign (keyed (fun a => ((x a).1 : ℤ)) id L'))
  have hs₁ : s₁ * s₁ = 1 := signValue_mul_self _
  have hs₂ : s₂ * s₂ = 1 := signValue_mul_self _
  refine ⟨s₁ * s₂, mul_ne_zero (left_ne_zero_of_mul_eq_one hs₁) (left_ne_zero_of_mul_eq_one hs₂),
    fun y κ e w => ?_⟩
  set F : Fin k → HomForm (PowerVector n m) := fun a => ⟨(x a).1, pointForm (p a) (x a).2 y⟩
  have hF : L'.map F = ((List.finRange k).filter (fun a => σ (p a) ≠ a)).map (fun a =>
      (⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector n m) (Fin 0)
        (χ (p a) (y (p a)))⟩ : HomForm (PowerVector n m))) ++
      List.ofFn fun r => (⟨q r, pointForm r (θ r) y⟩ : HomForm (PowerVector n m)) := by
    rw [List.map_append, List.map_map, List.ofFn_eq_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun a ha => ?_)
      (List.map_congr_left fun r _ => ?_)
    · simp only [F]
      rw [hx' a (by simpa using ha)]
      rfl
    · simp only [F, comp_apply]
      rw [hx, hσ]
  have hprod : (((List.finRange k).filter (fun a => σ (p a) ≠ a)).map
      fun a => χ (p a) (y (p a))).prod =
      ∏ a ∈ Finset.univ.filter (fun a => σ (p a) ≠ a), χ (p a) (y (p a)) := by
    rw [← List.prod_toFinset _ ((List.nodup_finRange k).filter _)]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  have htail : ∀ (M : ℕ) (w : Fin M → PowerVector n m), wedgeValue (List.ofFn F) w =
      (s₁ * s₂ * ∏ a ∈ Finset.univ.filter (fun a => σ (p a) ≠ a), χ (p a) (y (p a))) *
        wedgeValue (List.ofFn fun r =>
          (⟨q r, pointForm r (θ r) y⟩ : HomForm (PowerVector n m))) w :=
    fun M w => by
      have h := wedgeValue_perm F (g := id) hperm (by simpa using List.nodup_finRange k) w
      rw [hF, wedgeValue_constants_append, hprod, ← List.ofFn_eq_map] at h
      linear_combination s₁ * h - wedgeValue (List.ofFn F) w * hs₁
  rw [wedgeValue_cons_congr κ ?_ htail w, mul_assoc]
  rw [List.ofFn_eq_map, degreeSum_perm (hperm.map F), hF, degreeSum_append]
  refine (add_eq_right.2 ?_)
  rw [degreeSum_map]
  exact List.sum_eq_zero fun _ h => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
    rfl

variable {ι : Type} {aPart : Set N} {c : Fin k → WordKind ι}

/-- **A kernel is determined by its integrals against separated fields**, several of which may sit
at one point. -/
theorem eq_zero_of_forall_separated (oN : Manifold.Orientation (𝓡 n) N) (hA : IsClopen aPart)
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : (formTerm γ).IsSmooth)
    {p : Fin k → Fin m} (hp : Surjective p)
    (h : ∀ (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      AreSeparated p (fun a => (β a).1) →
      IsConfigurationIntegrable (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y
          (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        ((wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a => (⟨q a, pointForm (p a) (β a).1 y⟩ :
          HomForm (PowerVector n m))) fun a => (w a).2 : ℝ) : ℂ)) ∧
      configurationIntegral (emptyOrientation n) oN (fun (_ : Fin 0 → Empty) y w =>
        ((wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a => (⟨q a, pointForm (p a) (β a).1 y⟩ :
          HomForm (PowerVector n m))) fun a => (w a).2 : ℝ) : ℂ)) = 0)
    {y : Fin m → N} (hy : Injective y)
    (hys : ∀ a, y (p a) ∈ bif (c a).1 then aPart else aPartᶜ) : γ y = 0 := by
  classical
  have hopen : ∀ b : Bool, IsOpen (bif b then aPart else aPartᶜ) := fun b => by
    cases b
    exacts [hA.compl.2, hA.2]
  -- disjoint neighbourhoods in the parts of the fields, with functions equal to one at the points
  obtain ⟨O, hO, hOd⟩ := (Set.finite_range y).t2_separation
  set W : Fin m → Set N := fun r =>
    O (y r) ∩ ⋂ a, {z | p a = r → z ∈ bif (c a).1 then aPart else aPartᶜ}
  have hW : ∀ r, W r ∈ 𝓝 (y r) := fun r => by
    refine Filter.inter_mem ((hO (y r)).2.mem_nhds (hO (y r)).1) (Filter.iInter_mem.2 fun a => ?_)
    by_cases ha : p a = r
    · subst ha
      simpa using (hopen _).mem_nhds (hys a)
    · simp [ha]
  choose f hf using fun r =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (y r)).mem_iff.1 (hW r)
  set s : Fin m → Set N := fun r => interior {z | f r z = 1}
  have hs1 : ∀ r, ∀ z ∈ s r, f r z = 1 := fun r z hz =>
    (interior_subset hz : z ∈ {z | f r z = 1})
  have hsC : ∀ r, s r ⊆ tsupport (f r) := fun r z hz => subset_tsupport _ (by simp [hs1 r z hz])
  have hC : ∀ r r', r ≠ r' → Disjoint (tsupport (f r)) (tsupport (f r')) := fun r r' hr =>
    (hOd (mem_range_self r) (mem_range_self r') (hy.ne hr)).mono
      ((hf r).2.trans inter_subset_left) ((hf r').2.trans inter_subset_left)
  refine eq_zero_of_forall_integral_eq_zero oN hγ (s := s) (fun r => isOpen_interior)
    (fun r r' hr => (hC r r' hr).mono (hsC r) (hsC r')) (fun q' β' => ?_)
    fun r => mem_interior_iff_mem_nhds.2 (f r).eventuallyEq_one
  -- the other fields at a point are the functions
  set σ := surjInv hp
  have hσ : ∀ r, p (σ r) = r := surjInv_eq hp
  set x : Fin k → Σ q, (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ := fun a =>
    if σ (p a) = a then ⟨q' (p a), (β' (p a)).1⟩ else
      ⟨0, fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) z) (Fin 0)
        (f (p a) z)⟩ with hx
  have hx1 : ∀ a, σ (p a) = a → x a = ⟨q' (p a), (β' (p a)).1⟩ := fun a ha => if_pos ha
  have hx2 : ∀ a, σ (p a) ≠ a → x a = ⟨0, fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 n) z) (Fin 0) (f (p a) z)⟩ := fun a ha => if_neg ha
  have hx0 : ∀ a, ∀ z ∉ tsupport (f (p a)), (x a).2 z = 0 := fun a z hz => by
    by_cases ha : σ (p a) = a
    · rw [hx1 a ha]
      exact (β' (p a)).2.2 z fun h => hz (hsC _ h)
    · rw [hx2 a ha]
      simp only [image_eq_zero_of_notMem_tsupport hz]
      rfl
  have hxs : ∀ a, (x a).2 ∈ sideForms n N (bif (c a).1 then aPart else aPartᶜ) (x a).1 :=
      fun a => by
    refine ⟨?_, fun z hz => hx0 a z fun h => hz (by simpa using mem_iInter.1 ((hf (p a)).2 h).2 a)⟩
    by_cases ha : σ (p a) = a
    · rw [hx1 a ha]
      exact (β' (p a)).2.1
    · rw [hx2 a ha]
      exact (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 (f (p a)).contMDiff
  obtain ⟨hI, h0⟩ := h (fun a => (x a).1) (fun a => ⟨(x a).2, hxs a⟩)
    ⟨fun r => tsupport (f r), fun r => isClosed_tsupport _, hC, hx0⟩
  obtain ⟨ε, hε, hval⟩ := exists_wedgeValue_section hσ q' (fun r => (β' r).1) (fun r => f r) x
    (fun r => by rw [hx1 _ (congrArg σ (hσ r)), hσ]) hx2
  have hone : ∀ (y : Fin m → N) (w : Fin (0 * (n + 1) + m * n) → PowerVector n m),
      wedgeValue (⟨d, γ y⟩ :: List.ofFn fun a => (⟨(x a).1, pointForm (p a) (x a).2 y⟩ :
          HomForm (PowerVector n m))) w =
        ε * wedgeValue (⟨d, γ y⟩ :: List.ofFn fun r => (⟨q' r, pointForm r (β' r).1 y⟩ :
          HomForm (PowerVector n m))) w := fun y w => by
    rw [hval]
    by_cases hy : ∀ r, y r ∈ s r
    · rw [Finset.prod_eq_one fun a _ => hs1 _ _ (hy (p a)), one_mul]
    · obtain ⟨r, hr⟩ := not_forall.1 hy
      rw [wedgeValue_eq_zero_of_mem (q := q' r), mul_zero]
      refine List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨r, ?_⟩)
      rw [pointForm, (β' r).2.2 _ hr]
      rfl
  simp only [hone, Complex.ofReal_mul] at hI h0
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε
  rw [_root_.BVBFV.configurationIntegral_mul_left] at h0
  refine ⟨?_, (mul_eq_zero.1 h0).resolve_left hε'⟩
  simpa only [← mul_assoc, inv_mul_cancel₀ hε', one_mul] using hI.mul_left (ε : ℂ)⁻¹

end QuantisationTheory.BVBFV

end
