/-
Integrals over two bulk points of products of forms at each of them.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.OnePointIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.VacuumFubini
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SplitIntegrand
import Canon.Lemmas.FieldTheory.BVBFV.ResidualKernel

/-!
# Products at two points

The integral over the configurations of two bulk points of a product of forms at the first and
forms at the second is, up to a sign that depends on the dimension alone, the product of their
integrals over the manifold.

## Main definitions

* `QuantisationTheory.BVBFV.TwoVertexThree.productIntegral`: the integral of the product of a list
  of forms.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.productIntegral_pair`: the product of two forms.
* `QuantisationTheory.BVBFV.TwoVertexThree.configurationIntegral_oneBulkPoint`: one point.
* `QuantisationTheory.BVBFV.TwoVertexThree.configurationIntegral_pointPair`: **two points.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A form of some degree on the manifold. -/
abbrev SomeForm (P : PolarisedManifold n) : Type :=
  Σ q : ℕ, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ

/-- The values at a point of some forms. -/
def formsAt (L : List (SomeForm P)) (x : P.M) : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))) :=
  L.map fun f => ⟨f.1, f.2 x⟩

/-- The integral over the manifold of the product of some forms. -/
def productIntegral (L : List (SomeForm P)) : ℝ :=
  Manifold.integral (𝓡∂ (n + 1)) P.orientation fun x => wedgeForm (n + 1) (formsAt L x)

open Manifold.LocalCohomology in
/-- The product of two forms. -/
theorem productIntegral_pair {p q : ℕ}
    (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
    (β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    productIntegral [⟨p, α⟩, ⟨q, β⟩] = P.wedgeIntegral α β := by
  by_cases h : p + q = n + 1
  · rw [PolarisedManifold.wedgeIntegral, ← integral_castForm P.orientation h
      (Manifold.wedgeForms α β)]
    refine congrArg (Manifold.integral (𝓡∂ (n + 1)) P.orientation) (funext fun x =>
      ContinuousAlternatingMap.ext fun w => ?_)
    refine (wedgeForm_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ w).trans ?_
    exact (wedgeValue_pair (V := EuclideanSpace ℝ (Fin (n + 1))) (α x) (β x) h w).trans
      (castForm_apply h (Manifold.wedgeForms α β) x w).symm
  · have h0 : (fun x => wedgeForm (n + 1) (formsAt [⟨p, α⟩, ⟨q, β⟩] x)) =
        fun x : P.M => (0 : ℝ) • (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) :=
      funext fun x => by
        rw [zero_smul, wedgeForm, dif_neg]
        simpa [formsAt, degreeSum] using h
    rw [PolarisedManifold.wedgeIntegral, Manifold.integral,
      dif_neg (by rwa [finrank_euclideanSpace_fin]), productIntegral, h0]
    exact (integral_smul_form P.orientation 0
      (fun _ : P.M => (0 : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ))
      finrank_euclideanSpace_fin.symm).trans (zero_mul _)

/-- Forms at one of two bulk points, as forms on configurations. -/
def formsOnPair (L : List (SomeForm P)) (x : Fin 2 → P.M) (v : Fin 2) :
    List (HomForm (ConfigurationVector n 2 0)) :=
  L.map fun f => HomForm.comp
    (V := EuclideanSpace ℝ (Fin (n + 1))) ⟨f.1, f.2 (x v)⟩
    ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The integral over one bulk point of an integrable form is its integral over the manifold. -/
theorem configurationIntegral_oneBulkPoint
    (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℂ)
    (hα : IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (fun (x : Fin 1 → P.M) (_ : Fin 0 → P.N)
        (w : Fin (1 * (n + 1) + 0 * n) → ConfigurationVector n 1 0) =>
        α (x 0) fun a => (w (Fin.cast (by simp) a)).1 0)) :
    configurationIntegral (k := 1) (m := 0) P.orientation P.boundaryOrientation
        (fun x _ w => α (x 0) fun a => (w (Fin.cast (by simp) a)).1 0) =
      Manifold.integral (𝓡∂ (n + 1)) P.orientation α := by
  have h : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := finrank_euclideanSpace_fin.symm
  have hR : Manifold.integral (𝓡∂ (n + 1)) P.orientation α =
      Manifold.chartSum (𝓡∂ (n + 1)) P.orientation α h (stdBasis (n + 1))
        (stdBasis (n + 1)).addHaar
        (fun c => ⇑((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 c)) id := by
    rw [Manifold.chartSum_basis _ _ _ _ (finBasis ℝ _) (stdBasis (n + 1))]
    unfold Manifold.integral
    rw [dif_pos h]
    rfl
  rw [hR, stdBasis_addHaar]
  unfold configurationIntegral Manifold.chartSum
  let e : P.M ≃ (Fin 1 → P.M) × (Fin 0 → P.N) :=
    ⟨fun c => (fun _ => c, Fin.elim0), fun p => p.1 0, fun _ => rfl,
      fun p =>
        Prod.ext (funext fun i => congrArg p.1 (Subsingleton.elim _ _)) (Subsingleton.elim _ _)⟩
  rw [← finsum_comp_equiv e, if_pos]
  swap
  · exact hα
  apply finsum_congr
  intro c
  let π : ((Fin 1 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin n))) ≃ᵐ
      EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun u => u.1 0
      invFun := fun z => (fun _ => z, Fin.elim0)
      left_inv := fun u => Prod.ext (funext fun i => congrArg u.1 (Subsingleton.elim _ _))
        (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_pi_apply 0).comp measurable_fst
      measurable_invFun := (measurable_pi_lambda _ fun _ => measurable_id).prodMk measurable_const }
  have hπ : MeasurePreserving π volume volume := by
    have h1 : MeasurePreserving (Prod.fst :
        (Fin 1 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin n)) → _)
        volume volume := by
      refine ⟨measurable_fst, ?_⟩
      rw [Measure.volume_eq_prod, Measure.map_fst_prod]
      simp [volume_pi]
    exact (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (n + 1)))).comp h1
  have ht : configurationTarget (M := P.M) (e c).1 (e c).2 =
      π ⁻¹' (extChartAt (𝓡∂ (n + 1)) c).target := by
    ext u
    exact ⟨fun hu => hu.1 0, fun hu => ⟨fun v => (Subsingleton.elim 0 v) ▸ hu, fun v => v.elim0,
      Function.injective_of_subsingleton _, Function.injective_of_subsingleton _⟩⟩
  rw [ht, ← hπ.setIntegral_preimage_emb π.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [configurationIntegrand, configurationSign, Finset.univ_eq_empty, Finset.prod_empty,
    Finset.univ_unique, Finset.prod_singleton, mul_one, Complex.real_smul, id_eq]
  congr 2
  · simp only [stdBasis_apply]; rfl
  · simp only [stdBasis_apply]
    funext a
    have ha : (Fin.cast (by simp) a : Fin (1 * (n + 1) + 0 * n)) =
        Fin.castAdd (0 * n) (finProdFinEquiv ((0 : Fin 1), a)) := by
      apply Fin.ext
      simp [finProdFinEquiv]
    rw [ha]
    simp only [configurationFrame, coordinateIndex, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply, Pi.single_eq_same]
    rfl

/-- The integrand of one list of forms at the only bulk point. -/
def oneListIntegrand (L : List (SomeForm P)) (x : Fin 1 → P.M) (_ : Fin 0 → P.N)
    (w : Fin (1 * (n + 1) + 0 * n) → ConfigurationVector n 1 0) : ℂ :=
  ((wedgeValue (formsAt L (x 0)) fun a => (w a).1 0 : ℝ) : ℂ)

/-- If it is integrable, it integrates to the integral of the product. -/
theorem configurationIntegral_oneListIntegrand (L : List (SomeForm P))
    (hL : IsConfigurationIntegrable P.orientation P.boundaryOrientation (oneListIntegrand L)) :
    configurationIntegral P.orientation P.boundaryOrientation (oneListIntegrand L) =
      (productIntegral L : ℂ) := by
  let β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ := fun x =>
    wedgeForm (n + 1) (formsAt L x)
  have key : oneListIntegrand L = fun (x : Fin 1 → P.M) (_ : Fin 0 → P.N)
      (w : Fin (1 * (n + 1) + 0 * n) → ConfigurationVector n 1 0) =>
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)).compContinuousAlternatingMap (β (x 0)))
        fun a => (w (Fin.cast (by simp) a)).1 0 := by
    refine funext fun x => funext fun y => funext fun w => ?_
    refine Eq.trans ?_ (((Complex.real_smul ..).trans (mul_one _)).symm :)
    refine congrArg Complex.ofReal ?_
    refine Eq.trans ?_ (wedgeForm_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ _).symm
    exact wedgeValue_congr_cast (formsAt L (x 0)) (show n + 1 = 1 * (n + 1) + 0 * n by simp)
      fun a => (w a).1 0
  rw [key] at hL ⊢
  have h := configurationIntegral_oneBulkPoint (P := P) (fun x =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)).compContinuousAlternatingMap (β x)) hL
  rw [Manifold.integral_compReal, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Complex.real_smul, mul_one] at h
  exact h

/-- Smooth forms at one point make an integrable product. -/
theorem isConfigurationIntegrable_oneListIntegrand {G : GaugeData n P.M P.N}
    (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta) {L : List (SomeForm P)}
    (hL : ∀ f ∈ L, Manifold.IsSmoothForm (𝓡∂ (n + 1)) f.2) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (oneListIntegrand L) := by
  have h := isConfigurationIntegrable_regular (k := 1) (m := 0) hincl heta
    (L.map fun f => PointFactor.point (Sum.inl 0) f.1 f.2) (fun j hj => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hj
      exact hL f hf) 1
  refine (congrArg (IsConfigurationIntegrable P.orientation P.boundaryOrientation) ?_).mp h
  funext x y w
  rw [one_mul, oneListIntegrand, List.map_map]
  refine congrArg Complex.ofReal ?_
  rw [show (fun a => (w a).1 0) = ⇑((ContinuousLinearMap.proj (0 : Fin 1)).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → EuclideanSpace ℝ (Fin (n + 1)))
        (Fin 0 → EuclideanSpace ℝ (Fin n)))) ∘ w from rfl, ← wedgeValue_map_comp, formsAt,
    List.map_map]
  rfl

variable (n) in
/-- The two bulk points, one in each group. -/
abbrev pointSplit : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  finSumFinEquiv

variable (n) in
/-- The sign of two bulk points. -/
def pairSign : ℝ :=
  splitSign n (pointSplit) (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)

/-- It is not zero. -/
theorem pairSign_ne_zero : pairSign n ≠ 0 := fun h => by
  obtain ⟨π, hπ⟩ := exists_perm_pairedFrame (n := n) pointSplit
    (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)
  rw [pairSign, splitSign, hπ, AlternatingMap.map_perm, Module.Basis.det_self] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e] at h

/-- **Products at two points.** -/
theorem configurationIntegral_pointPair {G : GaugeData n P.M P.N}
    (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    {F : (Fin 2 → P.M) → (Fin 0 → P.N) →
      (Fin (2 * (n + 1) + 0 * n) → ConfigurationVector n 2 0) → ℂ}
    {A B : List (SomeForm P)} (hA : ∀ f ∈ A, Manifold.IsSmoothForm (𝓡∂ (n + 1)) f.2)
    (hB : ∀ f ∈ B, Manifold.IsSmoothForm (𝓡∂ (n + 1)) f.2) (s : ℂ)
    (hF : ∀ x y w, F x y w =
      s * (wedgeValue (formsOnPair A x 0 ++ formsOnPair B x 1) w : ℂ)) :
    configurationIntegral P.orientation P.boundaryOrientation F =
      (pairSign n : ℂ) * s * ((productIntegral A : ℂ) * (productIntegral B : ℂ)) := by
  have hFtop : IsTopForm F := fun x y => by
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue
      (formsOnPair A x 0 ++ formsOnPair B x 1) (2 * (n + 1) + 0 * n)
    exact ⟨s • (Complex.ofRealCLM.toLinearMap.compAlternatingMap Ω), fun u => by
      rw [hF, ← hΩ]; rfl⟩
  obtain ⟨-, hI⟩ := ClusterLimit.configurationIntegral_twoGroups (P := P) pointSplit
    (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0) (.inr inferInstance) hFtop s
    (isConfigurationIntegrable_oneListIntegrand hincl heta hA)
    (isConfigurationIntegrable_oneListIntegrand hincl heta hB)
    fun x₁ x₂ y₁ y₂ _ _ _ w₁ w₂ => by
      rw [hF, oneListIntegrand, oneListIntegrand, ← Complex.ofReal_mul]
      refine congrArg (fun r : ℝ => s * (r : ℂ)) ?_
      have hx : splitFamily pointSplit x₁ x₂ 0 = x₁ 0 ∧ splitFamily pointSplit x₁ x₂ 1 = x₂ 0 :=
        ⟨splitFamily_inl pointSplit x₁ x₂ 0, splitFamily_inr pointSplit x₁ x₂ 0⟩
      refine Eq.trans (congrArg (wedgeValue · _) ?_)
        (Union.wedgeValue_split
          ((ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _))
          ((ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _))
          (formsAt A (x₁ 0)) (formsAt B (x₂ 0))
          (show 2 * (n + 1) + 0 * n = 1 * (n + 1) + 0 * n + (1 * (n + 1) + 0 * n) by ring)
          (by rw [finrank_euclideanSpace_fin]; simp) (by rw [finrank_euclideanSpace_fin]; simp)
          (fun i => ?_) fun i => ?_)
      · simp only [formsOnPair, formsAt, List.map_map, comp_def]
        exact congrArg₂ (· ++ ·)
          (List.map_congr_left fun f _ => congrArg (fun p => HomForm.comp (V :=
            EuclideanSpace ℝ (Fin (n + 1))) ⟨f.1, f.2 p⟩ _) hx.1)
          (List.map_congr_left fun f _ => congrArg (fun p => HomForm.comp (V :=
            EuclideanSpace ℝ (Fin (n + 1))) ⟨f.1, f.2 p⟩ _) hx.2)
      all_goals
        simp only [pairedFrame, comp_apply, splitVector_apply, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst']
        refine Fin.addCases (fun j => ?_) (fun j => ?_)
          (Fin.cast (splitVector_dimension n pointSplit
            (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)) i) <;>
          simp only [Fin.append_left, Fin.append_right]
        all_goals first
          | exact splitFamily_inl pointSplit _ _ 0
          | exact splitFamily_inr pointSplit _ _ 0
  rw [hI, configurationIntegral_oneListIntegrand A
      (isConfigurationIntegrable_oneListIntegrand hincl heta hA),
    configurationIntegral_oneListIntegrand B
      (isConfigurationIntegrable_oneListIntegrand hincl heta hB)]
  rfl

end QuantisationTheory.BVBFV.TwoVertexThree

end
