/-
A regular function of two one-form fields on a curve determines its kernel at distinct points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogStates
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OscillatingKernel

/-!
# Kernels of regular functions of two fields on a curve

On a closed curve the integral of a function of two distinct points against two one-form fields
determines that function at every pair of distinct points.  So if such an integral is a
configuration sum, the function is a combination of the values on zero vectors of the forms of
the terms of that sum.

## Main results

* `QuantisationTheory.BVBFV.value_eq_setIntegral`: a term at two points read in two charts.
* `QuantisationTheory.BVBFV.exists_eq_sum_kernel_of_isLogSum`: the kernel is determined.
-/

open MeasureTheory Module Set Function Manifold
open FieldTheoryResults.BVBFV BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The line form on `ℝ^1`. -/
def unitLineForm : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ :=
  coordinateForm fun _ => 0

/-- The value on the coordinate frame of the two line forms put at the points `σ`. -/
def pairVolume (σ : Fin 2 → Fin 2) : ℝ :=
  wedgeValue (List.ofFn fun a => (⟨1, unitLineForm.compContinuousLinearMap
    (ContinuousLinearMap.proj (σ a))⟩ : HomForm (PowerVector 1 2))) (seamBasis 1 2)

/-- The unit in degree zero as last factor changes no product. -/
theorem wedgeValue_append_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (HomForm V)) {p : ℕ} (w : Fin p → V) :
    wedgeValue (l ++ [⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1⟩]) w =
      wedgeValue l w := by
  induction l generalizing p with
  | nil =>
    rw [List.nil_append, wedgeValue_cons_scalar]
    exact one_mul _
  | cons a l ih =>
    refine (wedgeValue_cons_congr a ?_ (c := 1) (fun _ v => (ih v).trans (one_mul _).symm) w).trans
      (one_mul _)
    rw [degreeSum_append]
    rfl

/-- The two line forms at the two points fill the square. -/
theorem pairVolume_id_ne_zero : pairVolume id ≠ 0 := by
  intro h0
  have h := eq_zero_of_forall_wedgeValue_coordinateForm
    (δ := ContinuousAlternatingMap.constOfIsEmpty ℝ (PowerVector 1 2) (Fin 0) 1)
    (deg := fun _ => 0) (q := fun _ => 1) (fun _ => rfl) (fun c w => by simp)
    (seamBasis 1 2) fun J => ?_
  · exact one_ne_zero (congrArg (fun a : PowerVector 1 2 [⋀^Fin 0]→L[ℝ] ℝ => a fun _ => 0) h)
  · rw [wedgeValue_append_one]
    refine Eq.trans ?_ h0
    rw [show J = fun _ _ => 0 from Subsingleton.elim _ _]
    rfl

/-- Two fields in the `B`-representation with the words `I`. -/
abbrev bFields {ι : Type} (I : Fin 2 → {I : List ι // I ≠ []}) : Fin 2 → WordKind ι :=
  fun a => (false, I a)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  [IsManifold (𝓡 1) ∞ N]

/-- The sign of the frame of the charts at `e` at the points with given coordinates. -/
def pairSign (oN : Manifold.Orientation (𝓡 1) N) (e : Fin 2 → N) (v : PowerVector 1 2) : ℝ :=
  configurationSign (emptyOrientation 1) oN Fin.elim0 Fin.elim0 e
    fun r => (extChartAt (𝓡 1) (e r)).symm (v r)

/-- The value of a term on zero vectors depends continuously on distinct points. -/
theorem continuousOn_kernel_zero {t : CornerTerm 1 N 2} (ht : t.IsSmooth)
    (π : Fin t.points → Fin 2) (hπ : Injective π) (e : Fin 2 → N) :
    ContinuousOn (fun v : PowerVector 1 2 =>
        t.kernel ((fun r => (extChartAt (𝓡 1) (e r)).symm (v r)) ∘ π) fun _ => 0)
      (chartConfigurations (n := 1) e) := by
  have h := ((ContinuousAlternatingMap.apply ℝ (PowerVector 1 t.points) ℝ
    (fun _ : Fin t.degree => 0)).continuous.comp_continuousOn (ht (e ∘ π)).continuousOn).comp
      (continuous_pi fun r => continuous_apply (π r) :
        Continuous fun v : PowerVector 1 2 => (fun r => v (π r))).continuousOn
      fun v (hv : v ∈ chartConfigurations (n := 1) e) =>
        ⟨fun r => hv.1 (π r), hv.2.comp hπ⟩
  refine h.congr fun v _ => ?_
  refine congrArg (t.kernel _) (funext fun _ => ?_)
  exact (map_zero _).symm

variable [T2Space N] [CompactSpace N] {ι : Type} {oN : Manifold.Orientation (𝓡 1) N}

/-- **A term at two points in the coordinates of two charts**: on test one-forms supported in the
charts at `e` it is an integral of its kernel against the test functions. -/
theorem value_eq_setIntegral (I : Fin 2 → {I : List ι // I ≠ []}) (w : ℂ) (σ : Fin 2 ≃ Fin 2)
    (hs : Surjective σ) (κ : (Fin 2 → N) → PowerVector 1 2 [⋀^Fin 0]→L[ℝ] ℝ)
    (hint : ∀ (q : Fin 2 → ℕ)
      (β : ∀ a, KindForms 1 N (∅ : Set N) ((bFields I a).inDegree (q a))),
      IsConfigurationIntegrable (emptyOrientation 1) oN
        ((⟨w, 2, σ, hs, 0, κ⟩ : CornerTerm 1 N 2).integrand
          (fun a => (bFields I a).inDegree (q a)) β))
    (e : Fin 2 → N) {φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ}
    (β : ∀ a, KindForms 1 N (∅ : Set N) ((bFields I a).inDegree 1))
    (h0 : ∀ a, ∀ y ∉ (extChartAt (𝓡 1) (e a)).source, (β a).1 y = 0)
    (hβ : ∀ a, ∀ u ∈ (extChartAt (𝓡 1) (e a)).target,
      (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ from
        (β a).1 ((extChartAt (𝓡 1) (e a)).symm u)).compContinuousLinearMap
          (tangentCoordChange (𝓡 1) (e a) ((extChartAt (𝓡 1) (e a)).symm u)
            ((extChartAt (𝓡 1) (e a)).symm u)) = φ a u • unitLineForm) :
    let t : CornerTerm 1 N 2 := ⟨w, 2, σ, hs, 0, κ⟩
    let z : ℂ := w * (((t.parameterExponent (bFields I) fun _ => 1).negOnePow : ℤˣ) : ℤ)
      * (pairVolume σ : ℂ)
    let g : PowerVector 1 2 → ℂ := fun v => (∏ a, φ a (v a)) • ((pairSign oN e v : ℂ) *
      (z * (κ ((fun r => (extChartAt (𝓡 1) (e r)).symm (v r)) ∘ σ.symm) (fun _ => 0) : ℂ)))
    IntegrableOn g (chartConfigurations (n := 1) e) ∧
      t.value oN (bFields I) (fun _ => 1) β =
        ∫ v in chartConfigurations (n := 1) e, g v := by
  intro t z g
  classical
  set e' : Fin 2 → N := e ∘ σ.symm with he'
  set pt' : PowerVector 1 2 → Fin 2 → N := fun v r => (extChartAt (𝓡 1) (e' r)).symm (v r)
  set F := t.integrand (fun a => (bFields I a).inDegree 1) β
  have hsupp : ∀ x y, ¬IsInCharts (n := 1) (Fin.elim0 : Fin 0 → Empty) e' x y →
      ∀ u, F x y u = 0 := by
    intro x y hxy u
    obtain ⟨r, hr⟩ : ∃ r, y r ∉ (extChartAt (𝓡 1) (e' r)).source := by
      by_contra hne
      push Not at hne
      exact hxy ⟨fun v => v.elim0, hne⟩
    refine Complex.ofReal_eq_zero.2 (wedgeValue_eq_zero_of_mem (q := 1)
      (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨σ.symm r, ?_⟩)) _)
    refine congrArg (Sigma.mk 1) ?_
    have h : (β (σ.symm r)).1 (y (σ (σ.symm r))) = 0 := h0 _ _ (by
      rw [σ.apply_symm_apply]
      exact hr)
    ext v
    exact congrArg (fun a : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ =>
      a fun i => v i (σ (σ.symm r))) h
  have htop : IsTopForm (n := 1) F := fun x y => by
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (⟨t.degree, t.kernel y⟩ ::
      List.ofFn fun a => (⟨1, (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ from
          (β a).1 (y (t.place a))).compContinuousLinearMap
            (ContinuousLinearMap.proj (t.place a))⟩ : HomForm (PowerVector 1 t.points)))
      (0 * (1 + 1) + t.points * 1)
    exact ⟨Complex.ofRealCLM.toLinearMap.compAlternatingMap
      (Ω.compLinearMap (LinearMap.snd ℝ _ _)), fun u => congrArg Complex.ofReal (hΩ _).symm⟩
  obtain ⟨hI, hV⟩ := configurationIntegral_eq_chart htop (hint (fun _ => 1) β) Fin.elim0 e' hsupp
  -- the coefficient in the coordinates of the points
  set G : PowerVector 1 2 → ℂ := fun v => ((∏ a, φ a (v (σ a)) : ℝ) : ℂ) *
    ((pairSign oN e' v : ℂ) * ((pairVolume σ : ℂ) * (κ (pt' v) (fun _ => 0) : ℂ)))
  have hcoef : ∀ u ∈ configurationTarget (n := 1) (Fin.elim0 : Fin 0 → Empty) e',
      chartCoefficient (emptyOrientation 1) oN F Fin.elim0 e' u = G u.2 := by
    intro u hu
    have hval : wedgeValue (⟨0, κ (pt' u.2)⟩ :: List.ofFn fun a =>
        (⟨1, (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ from
          (β a).1 (pt' u.2 (σ a))).compContinuousLinearMap
            (ContinuousLinearMap.proj (σ a))⟩ : HomForm (PowerVector 1 2)))
        (powerTangent e' u.2 ∘ seamBasis 1 2) =
          κ (pt' u.2) (fun _ => 0) * ((∏ a, φ a (u.2 (σ a))) * pairVolume σ) := by
      rw [wedgeValue_cons_scalar, ← wedgeValue_map_comp, List.map_ofFn, List.ofFn_eq_map,
        show (List.finRange 2).map ((fun a : HomForm (PowerVector 1 2) =>
            a.comp (powerTangent e' u.2)) ∘ fun a =>
            (⟨1, (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ
              from (β a).1 (pt' u.2 (σ a))).compContinuousLinearMap
              (ContinuousLinearMap.proj (σ a))⟩ : HomForm (PowerVector 1 2))) =
          (List.finRange 2).map fun a => (⟨1, φ a (u.2 (σ a)) • unitLineForm.compContinuousLinearMap
            (ContinuousLinearMap.proj (σ a))⟩ : HomForm (PowerVector 1 2)) from
          List.map_congr_left fun a _ => ?_,
        ← List.append_nil ((List.finRange 2).map _), wedgeValue_map_smul, List.append_nil,
        ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.prod_ofFn]
      · refine congrArg (· * _) (congrArg (κ (pt' u.2)) (Subsingleton.elim _ _))
      · refine congrArg (Sigma.mk 1) (ContinuousAlternatingMap.ext fun v => ?_)
        have key : ∀ x : N, x = e a → ∀ z ∈ (extChartAt (𝓡 1) x).target,
            (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ from
              (β a).1 ((extChartAt (𝓡 1) x).symm z)).compContinuousLinearMap
              (tangentCoordChange (𝓡 1) x ((extChartAt (𝓡 1) x).symm z)
                ((extChartAt (𝓡 1) x).symm z)) = φ a z • unitLineForm := by
          rintro x rfl
          exact hβ a
        exact congrArg (fun b : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ => b fun i => v i (σ a))
          (key (e' (σ a)) (congrArg e (σ.symm_apply_apply a)) (u.2 (σ a)) (hu.2.1 (σ a)))
    show (_ : ℂ) * (_ : ℂ) = _
    show (configurationSign (emptyOrientation 1) oN Fin.elim0
        (configurationBulkPoint Fin.elim0 u) e' (pt' u.2) : ℂ) *
      (wedgeValue (⟨0, κ (pt' u.2)⟩ :: List.ofFn fun a =>
        (⟨1, (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ from
          (β a).1 (pt' u.2 (σ a))).compContinuousLinearMap
            (ContinuousLinearMap.proj (σ a))⟩ : HomForm (PowerVector 1 2)))
        (fun i => (configurationFrame Fin.elim0 (configurationBulkPoint Fin.elim0 u) e'
          (pt' u.2) i).2) : ℂ) = _
    rw [snd_configurationFrame_eq, hval,
      Subsingleton.elim (configurationBulkPoint Fin.elim0 u) Fin.elim0]
    show _ = ((∏ a, φ a (u.2 (σ a)) : ℝ) : ℂ) * _
    simp only [pairSign, pt']
    push_cast
    ring
  have hset : configurationTarget (n := 1) (Fin.elim0 : Fin 0 → Empty) e' =
      {u | u.2 ∈ chartConfigurations (n := 1) e'} := by
    ext u
    exact ⟨fun h => ⟨h.2.1, h.2.2.2⟩,
      fun h => ⟨fun v => v.elim0, h.1, injective_of_subsingleton _, h.2⟩⟩
  rw [setIntegral_congr_fun measurableSet_target hcoef, hset, setIntegral_snd] at hV
  have hG : IntegrableOn G (chartConfigurations (n := 1) e') := by
    have h := hI.congr_fun hcoef measurableSet_target
    rw [hset, show {u : ConfigurationVector 1 0 2 | u.2 ∈ chartConfigurations (n := 1) e'} =
      Set.univ ×ˢ chartConfigurations (n := 1) e' from by ext u; simp, IntegrableOn,
      Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h
    have : NeZero (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (1 + 1)))) :=
      ⟨fun h0 => by simpa [volume_pi] using congrArg (fun μ => μ Set.univ) h0⟩
    exact Integrable.prod_right_ae h |>.exists.choose_spec
  -- renumbering the points
  let Ψ := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 1)) σ
  have hΨ : ∀ v a, Ψ v (σ a) = v a := fun v a =>
    Equiv.piCongrLeft_apply_apply (P := fun _ : Fin 2 => EuclideanSpace ℝ (Fin 1)) σ v a
  have hΨ' : ∀ v r, Ψ v r = v (σ.symm r) := fun v r => by
    rw [← hΨ v (σ.symm r), σ.apply_symm_apply]
  have hpt : ∀ v, pt' (Ψ v) = (fun r => (extChartAt (𝓡 1) (e r)).symm (v r)) ∘ σ.symm :=
    fun v => funext fun r => by simp only [pt', hΨ', he', comp_apply]
  have hpre : Ψ ⁻¹' chartConfigurations (n := 1) e' = chartConfigurations (n := 1) e := by
    ext v
    refine and_congr ⟨fun h a => ?_, fun h r => ?_⟩ ?_
    · simpa [he', hΨ] using h (σ a)
    · simpa [he', hΨ'] using h (σ.symm r)
    · show Injective (pt' (Ψ v)) ↔ _
      rw [hpt, Equiv.injective_comp]
  have hsign : ∀ v, pairSign oN e' (Ψ v) = pairSign oN e v := fun v => by
    simp only [pairSign, configurationSign]
    refine congrArg _ (Fintype.prod_equiv σ.symm _ _ fun r => ?_)
    exact congrArg (fun z => Manifold.frameSign (oN.toFun ((extChartAt (𝓡 1) (e' r)).symm z))
      fun a => tangentCoordChange (𝓡 1) (e' r) ((extChartAt (𝓡 1) (e' r)).symm z)
        ((extChartAt (𝓡 1) (e' r)).symm z)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)) (hΨ' v r)
  have hmp : MeasurePreserving Ψ volume volume := volume_measurePreserving_piCongrLeft _ σ
  have hprod : ∀ v, ∏ a, φ a (Ψ v (σ a)) = ∏ a, φ a (v a) := fun v => by simp only [hΨ]
  have hGg : ∀ v, (w * ((((t.parameterExponent (bFields I) fun _ => 1).negOnePow :
      ℤˣ) : ℤ) : ℂ)) * G (Ψ v) = g v := fun v => by
    simp only [G, g, z, hpt, hsign, hprod, Complex.real_smul]
    ring
  refine ⟨?_, ?_⟩
  · refine ((((hmp.integrableOn_comp_preimage Ψ.measurableEmbedding).2 hG).const_mul
      (w * ((((t.parameterExponent (bFields I) fun _ => 1).negOnePow : ℤˣ) : ℤ) : ℂ))
      ).congr (Filter.Eventually.of_forall hGg)).mono_measure ?_
    rw [hpre]
  · rw [CornerTerm.value]
    erw [hV]
    rw [← hmp.setIntegral_preimage_emb Ψ.measurableEmbedding G, hpre, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hGg)

/-- A term at two points, at fields of degree one, is an integral of its values on zero vectors. -/
theorem exists_value_eq_setIntegral (I : Fin 2 → {I : List ι // I ≠ []})
    (t : CornerTerm 1 N 2) :
    ∃ z : ℂ,
      (∀ (q : Fin 2 → ℕ)
        (β : ∀ a, KindForms 1 N (∅ : Set N) ((bFields I a).inDegree (q a))),
        IsConfigurationIntegrable (emptyOrientation 1) oN
          (t.integrand (fun a => (bFields I a).inDegree (q a)) β)) →
      ∀ (e : Fin 2 → N) (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
        (β : ∀ a, KindForms 1 N (∅ : Set N) ((bFields I a).inDegree 1)),
        (∀ a, ∀ y ∉ (extChartAt (𝓡 1) (e a)).source, (β a).1 y = 0) →
        (∀ a, ∀ u ∈ (extChartAt (𝓡 1) (e a)).target,
          (show EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ from
            (β a).1 ((extChartAt (𝓡 1) (e a)).symm u)).compContinuousLinearMap
              (tangentCoordChange (𝓡 1) (e a) ((extChartAt (𝓡 1) (e a)).symm u)
                ((extChartAt (𝓡 1) (e a)).symm u)) = φ a u • unitLineForm) →
        IntegrableOn (fun v => (∏ a, φ a (v a)) • ((pairSign oN e v : ℂ) *
            (z * (t.kernel ((fun r => (extChartAt (𝓡 1) (e r)).symm (v r)) ∘
              surjInv t.surjective_place) (fun _ => 0) : ℂ)))) (chartConfigurations (n := 1) e) ∧
          t.value oN (bFields I) (fun _ => 1) β =
            ∫ v in chartConfigurations (n := 1) e, (∏ a, φ a (v a)) • ((pairSign oN e v : ℂ) *
              (z * (t.kernel ((fun r => (extChartAt (𝓡 1) (e r)).symm (v r)) ∘
                surjInv t.surjective_place) (fun _ => 0) : ℂ))) := by
  by_cases hd : t.degree + 2 = t.points
  · have hle : t.points ≤ 2 := by simpa using Fintype.card_le_of_surjective _ t.surjective_place
    obtain ⟨w, m, p, hs, d, κ⟩ := t
    obtain rfl : d = 0 := by simp only at hd hle; omega
    obtain rfl : m = 2 := by simp only at hd; omega
    obtain ⟨σ, rfl⟩ : ∃ σ : Fin 2 ≃ Fin 2, ⇑σ = p :=
      ⟨Equiv.ofBijective p ⟨Finite.injective_iff_surjective.2 hs, hs⟩, rfl⟩
    refine ⟨w * (((((⟨w, 2, σ, hs, 0, κ⟩ : CornerTerm 1 N 2).parameterExponent
      (bFields I) fun _ => 1).negOnePow : ℤˣ) : ℤ)) * (pairVolume σ : ℂ),
      fun hint e φ β h0 hβ => ?_⟩
    have h := value_eq_setIntegral I w σ hs κ hint e β h0 hβ
    rw [show surjInv hs = σ.symm from funext fun r =>
      σ.injective ((surjInv_eq hs r).trans (σ.apply_symm_apply r).symm)]
    exact h
  · refine ⟨0, fun _ e φ β _ _ => ?_⟩
    simp only [zero_mul, mul_zero, smul_zero, integral_zero]
    refine ⟨integrableOn_zero, value_eq_zero_of_degree_ne t _ _ _ ?_⟩
    simp only [Fin.sum_univ_two, mul_one]
    exact hd

/-- A finite sum of integrable functions, listed. -/
theorem integral_listSum {X A : Type*} [MeasurableSpace X] {μ : Measure X} (l : List A)
    {f : A → X → ℂ} (hf : ∀ a ∈ l, Integrable (f a) μ) :
    Integrable (fun x => (l.map fun a => f a x).sum) μ ∧
      ∫ x, (l.map fun a => f a x).sum ∂μ = (l.map fun a => ∫ x, f a x ∂μ).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(hf a (List.mem_cons_self ..)).add h1,
      by rw [integral_add (hf a (List.mem_cons_self ..)) h1, h2]⟩

/-- **The kernel of a regular function of two fields is determined**: if the integral of a
function `h` of two distinct points against two fields is a configuration sum, then `h` is a
combination of the values on zero vectors of terms with logarithmic corners. -/
theorem exists_eq_sum_kernel_of_isLogSum (I : Fin 2 → {I : List ι // I ≠ []})
    {h : (Fin 2 → N) → ℝ}
    (hh : ∀ e : Fin 2 → N, ContinuousOn (fun v : PowerVector 1 2 =>
      h fun r => (extChartAt (𝓡 1) (e r)).symm (v r)) (chartConfigurations (n := 1) e))
    (hint : ∀ (q : Fin 2 → ℕ)
      (β : ∀ a, KindForms 1 N (∅ : Set N) ((bFields I a).inDegree (q a))),
      IsConfigurationIntegrable (emptyOrientation 1) oN
        ((⟨1, 2, id, surjective_id, 0, fun y =>
            ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (h y)⟩ :
          CornerTerm 1 N 2).integrand
            (fun a => (bFields I a).inDegree (q a)) β))
    (H : IsLogSum (aPart := (∅ : Set N)) oN (bFields I) fun q β =>
      (⟨1, 2, id, surjective_id, 0, fun y =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (h y)⟩ :
          CornerTerm 1 N 2).value oN (bFields I) q β) :
    ∃ ts : List (CornerTerm 1 N 2), (∀ t ∈ ts, t.HasLogarithmicCorners) ∧
      ∃ a : CornerTerm 1 N 2 → ℝ, ∀ y, Injective y →
        h y = (ts.map fun t =>
          a t * t.kernel (y ∘ surjInv t.surjective_place) fun _ => 0).sum := by
  obtain ⟨ts, hts, hΦ⟩ := H
  choose z hz using fun t => exists_value_eq_setIntegral (oN := oN) I t
  set t₀ : CornerTerm 1 N 2 := ⟨1, 2, id, surjective_id, 0, fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (h y)⟩ with ht₀
  set r₀ : ℝ := ((((t₀.parameterExponent (bFields I) fun _ => 1).negOnePow : ℤˣ) : ℤ) :
    ℝ) * pairVolume id with hr₀
  have hr : r₀ ≠ 0 := mul_ne_zero (by simp) pairVolume_id_ne_zero
  refine ⟨ts, fun t ht => (hts t ht).2.1, fun t => (z t).re / r₀, fun y hy => ?_⟩
  set pt : PowerVector 1 2 → Fin 2 → N := fun v r => (extChartAt (𝓡 1) (y r)).symm (v r)
  set U : Set (PowerVector 1 2) := chartConfigurations (n := 1) y
  set K : PowerVector 1 2 → ℂ := fun v => (r₀ : ℂ) * (h (pt v) : ℂ) - (ts.map fun t =>
    z t * (t.kernel (pt v ∘ surjInv t.surjective_place) (fun _ => 0) : ℂ)).sum
  have hU : IsOpen U := isOpen_chartConfigurations y
  have hK : ContinuousOn K U := by
    refine (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hh y))).sub ?_
    refine continuousOn_list_sum ts fun t ht => continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_kernel_zero (hts t ht).1 _ (injective_surjInv _) y))
  have hae : ∀ᵐ v ∂(volume.restrict U), K v = 0 := by
    refine ((ae_eq_zero_of_forall_integral_prod_smul_eq_zero
      (g := fun v => (pairSign oN y v : ℂ) * K v) (μ := volume.restrict U)
      (fun r => isOpen_extChartAt_target (I := 𝓡 1) (y r)) fun φ hφ hφc hφU => ?_).and
        (ae_restrict_mem hU.measurableSet)).mono fun v hv => ?_
    swap
    · rcases mul_eq_zero.1 (hv.1 hv.2.1) with h1 | h1
      · exact absurd (Complex.ofReal_eq_zero.1 h1) (configurationSign_ne_zero _ _ _ _ _ _)
      · exact h1
    choose θ hθ hθ0 hθu using fun r =>
      exists_isSmoothForm_chart (y r) (hφ r) (hφc r) (hφU r) unitLineForm
    let β : ∀ a, KindForms 1 N (∅ : Set N) ((bFields I a).inDegree 1) := fun a =>
      ⟨θ a, hθ a, fun x hx => absurd (show x ∈ (∅ : Set N)ᶜ from fun h => h) hx⟩
    have hL : IntegrableOn (fun v => (∏ a, φ a (v a)) • ((pairSign oN y v : ℂ) *
          ((r₀ : ℂ) * (h (pt v) : ℂ)))) U ∧
        t₀.value oN (bFields I) (fun _ => 1) β =
          ∫ v in U, (∏ a, φ a (v a)) • ((pairSign oN y v : ℂ) *
            ((r₀ : ℂ) * (h (pt v) : ℂ))) := by
      have h1 := value_eq_setIntegral I 1 (Equiv.refl (Fin 2)) surjective_id _ hint y β hθ0 hθu
      simp only [one_mul, Equiv.coe_refl, Equiv.refl_symm, comp_id,
        ContinuousAlternatingMap.constOfIsEmpty_apply] at h1
      simpa [hr₀, ht₀, pt] using h1
    have hR : ∀ t ∈ ts, IntegrableOn (fun v => (∏ a, φ a (v a)) • ((pairSign oN y v : ℂ) *
          (z t * (t.kernel (pt v ∘ surjInv t.surjective_place) (fun _ => 0) : ℂ)))) U ∧
        t.value oN (bFields I) (fun _ => 1) β =
          ∫ v in U, (∏ a, φ a (v a)) • ((pairSign oN y v : ℂ) *
            (z t * (t.kernel (pt v ∘ surjInv t.surjective_place) (fun _ => 0) : ℂ))) :=
      fun t ht => hz t (hts t ht).2.2 y φ β hθ0 hθu
    obtain ⟨hS, hSv⟩ := integral_listSum ts fun t ht => (hR t ht).1
    have heq : (fun v => (∏ a, φ a (v a)) • ((pairSign oN y v : ℂ) * K v)) = fun v =>
        (∏ a, φ a (v a)) • ((pairSign oN y v : ℂ) * ((r₀ : ℂ) * (h (pt v) : ℂ))) -
          (ts.map fun t => (∏ a, φ a (v a)) • ((pairSign oN y v : ℂ) *
            (z t * (t.kernel (pt v ∘ surjInv t.surjective_place) (fun _ => 0) : ℂ)))).sum := by
      funext v
      simp only [K, Complex.real_smul, List.sum_map_mul_left, mul_sub]
    rw [heq]
    refine ⟨hL.1.sub hS, ?_⟩
    rw [integral_sub hL.1 hS, hSv, ← hL.2, sub_eq_zero]
    exact (hΦ (fun _ => 1) β).trans
      (congrArg List.sum (List.map_congr_left fun t ht => (hR t ht).2))
  have hzero := Measure.eqOn_open_of_ae_eq (μ := volume) hae hU hK
    (continuousOn_const (c := (0 : ℂ)))
    (x := fun r => extChartAt (𝓡 1) (y r) (y r))
    ⟨fun r => (extChartAt (𝓡 1) (y r)).map_source (mem_extChartAt_source _), by
      simpa only [extChartAt_to_inv] using hy⟩
  have hre := congrArg Complex.re hzero
  simp only [K, pt, extChartAt_to_inv, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.zero_re, sub_eq_zero] at hre
  rw [show (ts.map fun t => (z t).re / r₀ * t.kernel (y ∘ surjInv t.surjective_place) fun _ => 0) =
      ts.map fun t => r₀⁻¹ * ((z t).re * t.kernel (y ∘ surjInv t.surjective_place) fun _ => 0) from
    List.map_congr_left fun t _ => by ring, List.sum_map_mul_left, eq_inv_mul_iff_mul_eq₀ hr, hre]
  rw [← Complex.reCLM_apply, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => by simp [Function.comp_def])

end QuantisationTheory.BVBFV

end
