/-
The witness of gluing where the seam is empty.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPairRegion
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSphere
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearedForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamWitness
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SquashedFamilies
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.Lemmas.Manifold.Orientation.Flow

/-!
# Gluing along an empty seam

Without seam points the joined forms are smooth and the families that restrict to the pieces.
They are forms on the complex of their space with its classes, so the joined state is killed by
its master equation and the combined forms give the state of the reduced space exactly.

## Main results

* `QuantisationTheory.BVBFV.IsJoinedForms.exists_isPropagatedComplex_of_isEmpty`
* `QuantisationTheory.BVBFV.feynmanMaster_joined_eq_zero_of_complexForms`
* `QuantisationTheory.BVBFV.exists_primitive_reduced_of_complexForms`
* `QuantisationTheory.BVBFV.IsJoinedForms.hasClassesOf_shearedSpace_of_isEmpty`
* `QuantisationTheory.BVBFV.IsJoinedForms.isSymmetricUpToSmooth_of_isEmpty`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Classical
open Manifold FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {m : ℕ} {P₁ P₂ P : PolarisedManifold (m + 1)} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta : P.PairForm (m + 1)} [IsEmpty G.S]

/-- **Without seam the joined forms are families that restrict to the pieces and, with the joined
propagator, a complex with a propagator.** -/
theorem IsJoinedForms.exists_isPropagatedComplex_of_isEmpty
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) :
    ∃ (χ : ∀ R, relativeForms (𝓡∂ (m + 1 + 1)) P.M (𝓡 (m + 1)) P.incl P.aPart
        (joinedDegree c₁ c₂ R))
      (ψ : ∀ R, relativeForms (𝓡∂ (m + 1 + 1)) P.M (𝓡 (m + 1)) P.incl P.bPart
        (m + 1 + 1 - joinedDegree c₁ c₂ R)),
      IsRestrictingFamilies G c₁ c₂ χ ψ ∧
      IsPropagatedComplex χ ψ (chiDifferential G c₁ c₂) eta ∧
      (∀ R, (χ R).1 = chi R) ∧ ∀ R, (ψ R).1 = chiDual R := by
  have hz : ∀ z : P.M, z ∉ range G.seam := fun z ⟨s, _⟩ => isEmptyElim s
  have hu : (range G.seam)ᶜ = univ := eq_univ_of_forall hz
  have h₁ : ∀ x, x ∉ range (seamPointFst G) := fun x ⟨s, _⟩ => isEmptyElim s
  have h₂ : ∀ x, x ∉ range (seamPointSnd G) := fun x ⟨s, _⟩ => isEmptyElim s
  have hfA : ∀ R, IsSmoothForm (𝓡∂ (m + 1 + 1)) (chi R) := fun R =>
    IsSmoothFormOn.isSmoothForm (hu ▸ hJ.isSmoothFormOn_chi R)
  have hfB : ∀ R, IsSmoothForm (𝓡∂ (m + 1 + 1)) (chiDual R) := fun R =>
    IsSmoothFormOn.isSmoothForm (hu ▸ hJ.isSmoothFormOn_chiDual R)
  refine ⟨fun R => ⟨chi R, hfA R, fun z hz => hJ.pullback_incl_chi_eq_zero R hz⟩,
    fun R => ⟨chiDual R, hfB R, fun z hz => hJ.pullback_incl_chiDual_eq_zero R hz⟩, ?_, ?_,
    fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun k => funext fun x => hJ.pullback_chi_fst (.inl k) (h₁ x),
      fun k => funext fun x => hJ.pullback_chi_fst (.inr k) (h₁ x),
      fun k => funext fun x => hJ.pullback_chi_snd (.inr k) (h₂ x),
      fun k => funext fun x => hJ.pullback_chiDual_fst (.inl k) (h₁ x),
      fun k => funext fun x => hJ.pullback_chiDual_snd (.inl k) (h₂ x),
      fun k => funext fun x => hJ.pullback_chiDual_snd (.inr k) (h₂ x),
      fun R => funext fun z => hJ.extDeriv_chi R (hz z),
      fun R => funext fun z => hJ.extDeriv_chiDual R (hz z)⟩
  obtain ⟨N, A, -, -, -, -, -, hA, -⟩ := exists_seamImmersion G
  have hη : IsSmoothOnTwoPoints P eta := by
    have h := hJ.isSmoothOnTwoPointsIn_eta
    rw [hu, univ_prod_univ] at h
    exact isSmoothOnTwoPointsIn_univ_iff.1 h
  refine IsRestrictingFamilies.isPropagatedComplex ?_ hη
    (fun z hz' y hne u w => hJ.eta_incl_fst_eq_zero hz' (hz y) hne u w)
    (fun z hz' x hne u w => hJ.eta_incl_snd_eq_zero hz' (hz x) hne u w)
    (fun x hne w => ?_) fun y hy => hJ.tendsto_integral_spherePair_eta A hA hy (hz y)
  · exact ⟨fun k => funext fun x => hJ.pullback_chi_fst (.inl k) (h₁ x),
      fun k => funext fun x => hJ.pullback_chi_fst (.inr k) (h₁ x),
      fun k => funext fun x => hJ.pullback_chi_snd (.inr k) (h₂ x),
      fun k => funext fun x => hJ.pullback_chiDual_fst (.inl k) (h₁ x),
      fun k => funext fun x => hJ.pullback_chiDual_snd (.inl k) (h₂ x),
      fun k => funext fun x => hJ.pullback_chiDual_snd (.inr k) (h₂ x),
      fun R => funext fun z => hJ.extDeriv_chi R (hz z),
      fun R => funext fun z => hJ.extDeriv_chiDual R (hz z)⟩
  · rw [hJ.extDeriv_eta (hz _) (hz _) hne]
    exact leafKernel_apply _ _ _ _ x w

/-- **The joined forms have the classes of their sheared space**: without seam the shear
vanishes. -/
theorem IsJoinedForms.hasClassesOf_shearedSpace_of_isEmpty
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    {χ : ∀ R, relativeForms (𝓡∂ (m + 1 + 1)) P.M (𝓡 (m + 1)) P.incl P.aPart
      (joinedDegree c₁ c₂ R)}
    {ψ : ∀ R, relativeForms (𝓡∂ (m + 1 + 1)) P.M (𝓡 (m + 1)) P.incl P.bPart
      (m + 1 + 1 - joinedDegree c₁ c₂ R)}
    (hχ : ∀ R, (χ R).1 = chi R) (hψ : ∀ R, (ψ R).1 = chiDual R) {η : P.PairForm (m + 1)}
    (hF : IsRestrictingFamilies G c₁ c₂ χ ψ)
    (h : IsPropagatedComplex χ ψ (chiDifferential G c₁ c₂) η) :
    HasClassesOf h.shearedSpace (fun r => (χ r).1) (fun r => (ψ r).1) := by
  have h₁ : ∀ x, x ∉ range (seamPointFst G) := fun x ⟨s, _⟩ => isEmptyElim s
  have h₂ : ∀ x, x ∉ range (seamPointSnd G) := fun x ⟨s, _⟩ => isEmptyElim s
  have hop : ∀ r, pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) (G.fold ∘ Sum.inl)
      (ψ (.inr r)).1 = 0 := fun r => funext fun x => by
    rw [hψ, hJ.pullback_chiDual_fst (.inr r) (h₁ x)]
    exact seamFibre_eq_zero_of_mem G fun s => isEmptyElim s
  have hop' : ∀ k, pullback (𝓡∂ (m + 1 + 1)) (𝓡∂ (m + 1 + 1)) (G.fold ∘ Sum.inr)
      (χ (.inl k)).1 = 0 := fun k => funext fun x => by
    rw [hχ, hJ.pullback_chi_snd (.inl k) (h₂ x)]
    exact smul_eq_zero_of_right _ (seamFibre_eq_zero_of_mem G fun s => isEmptyElim s)
  have hs : ∀ R K, pairingShear χ ψ R K = 0 := by
    intro R K
    by_cases hRK : ∃ r k, R = .inr r ∧ K = .inl k
    · obtain ⟨r, k, rfl, rfl⟩ := hRK
      rw [pairingShear, sub_eq_zero, G.wedgeIntegral_eq_add (ψ _).2.1 (χ _).2.1, hop, hop',
        P₁.wedgeIntegral_eq_zero_left _ rfl, P₂.wedgeIntegral_eq_zero_right _ rfl, add_zero,
        if_neg (by simp)]
    · exact hF.pairingShear_eq_zero R K fun r k e e' => hRK ⟨r, k, e, e'⟩
  have he : ∀ R, shearedFamily χ ψ R = χ R := fun R => by
    rw [shearedFamily, sub_eq_self, show (fun u => pairingShear χ ψ u R) = 0 from
      funext fun u => hs u R, map_zero]
  refine ⟨fun q v β β' _ _ hβ => ?_, fun q v β β' _ _ hβ => ?_⟩ <;>
    refine congrArg _ (Subtype.ext (Subtype.ext (funext fun x =>
      ContinuousAlternatingMap.ext fun w => ((hβ x w).1).trans (Eq.trans ?_ (hβ x w).2.symm))))
  · exact Finset.sum_congr rfl fun r _ => by rw [show h.shearedSpace.chi r = χ r from he r]
  · rfl

section Symmetric

omit [IsEmpty G.S] in
/-- **A form with a pull-back smooth at a point by local diffeomorphisms is smooth** at its
image. -/
theorem contDiffWithinAt_formInChartB_of_pullback_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {A : Type*} [TopologicalSpace A]
    [ChartedSpace H A] [IsManifold I ∞ A] {k : ℕ} {f : A → M}
    {η : (y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ}
    {θ : (x : A) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hloc : ∀ x, IsLocalDiffeomorphAt I I ∞ f x) (heq : ∀ x, pullback I I f η x = θ x) {x : A}
    (hθ : ContDiffWithinAt ℝ ∞ (formInChartB I x θ) (range I) (extChartAt I x x)) :
    ContDiffWithinAt ℝ ∞ (formInChartB I (f x) η) (range I) (extChartAt I (f x) (f x)) := by
  set g := (hloc x).localInverse
  have hsrc := g.open_source.mem_nhds (hloc x).localInverse_mem_source
  have hback : g (f x) = x :=
    (hloc x).localInverse_left_inv (hloc x).localInverse_mem_target
  have hg : ∀ y ∈ g.source, ContMDiffAt I I ∞ g y := fun y hy =>
    (hloc x).localInverse_contMDiffOn.contMDiffAt (g.open_source.mem_nhds hy)
  have he : ∀ y ∈ g.source, pullback I I g θ y = η y := fun y hy => by
    have h1 : f (g y) = y := (hloc x).localInverse_right_inv hy
    have h3 := mfderiv_comp y ((hloc (g y)).mdifferentiableAt (by simp))
      ((hg y hy).mdifferentiableAt (by simp))
    rw [(Filter.eventuallyEq_of_mem (g.open_source.mem_nhds hy)
      (hloc x).localInverse_eqOn_right : f ∘ g =ᶠ[𝓝 y] id).mfderiv_eq, mfderiv_id] at h3
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [pullback_apply, ← heq (g y), pullback_apply]
    have key : ∀ y₁ y₂ : M, y₁ = y₂ → ∀ u : Fin k → E,
        (show E [⋀^Fin k]→L[ℝ] ℝ from η y₁) u = (show E [⋀^Fin k]→L[ℝ] ℝ from η y₂) u := by
      rintro y₁ _ rfl u
      rfl
    refine (key (f (g y)) y h1 _).trans (congrArg (η y) (funext fun i => ?_))
    exact (congrArg (fun T : E →L[ℝ] E => T (w i)) h3).symm
  have hb : ContDiffWithinAt ℝ ∞ (formInChartB I (g (f x)) θ) (range I)
      (extChartAt I (g (f x)) (g (f x))) := by rw [hback]; exact hθ
  refine (contDiffWithinAt_formInChart_pullback (Filter.eventually_of_mem hsrc hg) hb
    ).congr_of_eventuallyEq ?_ ?_
  · have ht : Tendsto (extChartAt I (f x)).symm (𝓝[range I] extChartAt I (f x) (f x))
        (𝓝 (f x)) :=
      (tendsto_extChartAt_symm_of_mem_source (mem_extChartAt_source (f x))).mono_left
        nhdsWithin_le_nhds
    filter_upwards [ht hsrc] with u hu
    rw [formInChartB, formInChartB, he _ hu]
  · rw [formInChartB, formInChartB, he _ ?_]
    rw [extChartAt_to_inv]
    exact (hloc x).localInverse_mem_source

/-- **Without seam the joined propagator is symmetric up to smooth forms** where those of the
pieces are. -/
theorem IsJoinedForms.isSymmetricUpToSmooth_of_isEmpty
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) (h₁ : IsSymmetricUpToSmooth gf₁.propagator)
    (h₂ : IsSymmetricUpToSmooth gf₂.propagator) : IsSymmetricUpToSmooth eta := by
  obtain ⟨D₁, hD₁, hv₁⟩ := h₁
  obtain ⟨D₂, hD₂, hv₂⟩ := h₂
  have hx₁ : ∀ x, x ∉ range (seamPointFst G) := fun x ⟨s, _⟩ => isEmptyElim s
  have hx₂ : ∀ x, x ∉ range (seamPointSnd G) := fun x ⟨s, _⟩ => isEmptyElim s
  have b₁ := bijective_foldTangentFst G
  have b₂ := bijective_foldTangentSnd G
  have hl₁ := fun x => isLocalDiffeomorphAt_fold_inl G (hx₁ x)
  have hl₂ := fun x => isLocalDiffeomorphAt_fold_inr G (hx₂ x)
  have hcross : ∀ x y, ∀ w : Fin (m + 1) → PointVector (m + 1) × PointVector (m + 1),
      eta (G.fold (.inr x), G.fold (.inl y))
      (fun i => (foldTangentSnd G x (w i).1, foldTangentFst G y (w i).2)) = 0 := fun x y w => by
    refine (congrArg (fun a : (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ =>
      a w) (hJ.eta_cross x y (hx₂ x) (hx₁ y))).trans ?_
    rw [seamFibre_eq_zero_of_mem G fun s => isEmptyElim s]
    rfl
  let T₁ := fun x => (foldTangentFst G x).inverse
  let T₂ := fun x => (foldTangentSnd G x).inverse
  let D : P.PairForm (m + 1) := fun p => joinedValue G
    (fun x => joinedValue G
      (fun x' => ContinuousAlternatingMap.compContinuousLinearMap
        (show (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ from D₁ (x, x'))
        ((T₁ x).prodMap (T₁ x')))
      (fun _ => 0) p.2)
    (fun x => joinedValue G (fun _ => 0)
      (fun x' => ContinuousAlternatingMap.compContinuousLinearMap
        (show (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ from D₂ (x, x'))
        ((T₂ x).prodMap (T₂ x'))) p.2) p.1
  have hpair₁ : ∀ x x' w, D (G.fold (.inl x), G.fold (.inl x'))
      (fun i => (foldTangentFst G x (w i).1, foldTangentFst G x' (w i).2)) = D₁ (x, x') w := by
    intro x x' w
    simp only [D, joinedValue_inl G _ _ (hx₁ x), joinedValue_inl G _ _ (hx₁ x')]
    refine congrArg (D₁ (x, x')) (funext fun i => Prod.ext ?_ ?_)
    · exact ContinuousLinearMap.IsInvertible.inverse_apply_self
        ⟨(LinearEquiv.ofBijective _ (b₁ x)).toContinuousLinearEquiv, rfl⟩ _
    · exact ContinuousLinearMap.IsInvertible.inverse_apply_self
        ⟨(LinearEquiv.ofBijective _ (b₁ x')).toContinuousLinearEquiv, rfl⟩ _
  have hpair₂ : ∀ x x' w, D (G.fold (.inr x), G.fold (.inr x'))
      (fun i => (foldTangentSnd G x (w i).1, foldTangentSnd G x' (w i).2)) = D₂ (x, x') w := by
    intro x x' w
    simp only [D, joinedValue_inr G _ _ (hx₂ x), joinedValue_inr G _ _ (hx₂ x')]
    refine congrArg (D₂ (x, x')) (funext fun i => Prod.ext ?_ ?_)
    · exact ContinuousLinearMap.IsInvertible.inverse_apply_self
        ⟨(LinearEquiv.ofBijective _ (b₂ x)).toContinuousLinearEquiv, rfl⟩ _
    · exact ContinuousLinearMap.IsInvertible.inverse_apply_self
        ⟨(LinearEquiv.ofBijective _ (b₂ x')).toContinuousLinearEquiv, rfl⟩ _
  refine ⟨D, fun z hz => ?_, fun p hp w => ?_⟩
  · have hrange : range ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ∈
        𝓝 (extChartAt ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) (z, z) (z, z)) := by
      refine mem_of_superset (mem_interior_iff_mem_nhds.1 ?_)
        (extChartAt_target_subset_range (z, z))
      refine (ModelWithCorners.isInteriorPoint_iff (x := (z, z))).1 ?_
      show (z, z) ∈ ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))).interior (P.M × P.M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨hz, hz⟩
    rcases exists_fold_eq_of_notMem_seam G (z := z) (fun ⟨s, _⟩ => isEmptyElim s) with
      ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩
    · exact (contDiffWithinAt_formInChartB_of_pullback_eq (η := D) (θ := D₁)
        (fun q => (hl₁ q.1).prodMap (hl₁ q.2))
        (fun q => ContinuousAlternatingMap.ext fun w => by
          rw [pullback_apply, mfderiv_prodMap ((hl₁ q.1).mdifferentiableAt (by simp))
            ((hl₁ q.2).mdifferentiableAt (by simp))]
          exact hpair₁ q.1 q.2 w)
        (x := (x, x)) (hD₁ x (((hl₁ x).isInteriorPoint_iff (by simp)).2 hz)).contDiffWithinAt
        ).contDiffAt hrange
    · exact (contDiffWithinAt_formInChartB_of_pullback_eq (η := D) (θ := D₂)
        (fun q => (hl₂ q.1).prodMap (hl₂ q.2))
        (fun q => ContinuousAlternatingMap.ext fun w => by
          rw [pullback_apply, mfderiv_prodMap ((hl₂ q.1).mdifferentiableAt (by simp))
            ((hl₂ q.2).mdifferentiableAt (by simp))]
          exact hpair₂ q.1 q.2 w)
        (x := (x, x)) (hD₂ x (((hl₂ x).isInteriorPoint_iff (by simp)).2 hz)).contDiffWithinAt
        ).contDiffAt hrange
  · obtain ⟨a, b⟩ := p
    rcases exists_fold_eq_of_notMem_seam G (z := a) (fun ⟨s, _⟩ => isEmptyElim s) with
      ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;>
    rcases exists_fold_eq_of_notMem_seam G (z := b) (fun ⟨s, _⟩ => isEmptyElim s) with
      ⟨x', -, rfl⟩ | ⟨x', -, rfl⟩
    · obtain ⟨v, rfl⟩ : ∃ v : Fin (m + 1) → PointVector (m + 1) × PointVector (m + 1),
          w = fun i => (foldTangentFst G x (v i).1, foldTangentFst G x' (v i).2) :=
        ⟨fun i => (((b₁ x).2 (w i).1).choose, ((b₁ x').2 (w i).2).choose), funext fun i =>
          Prod.ext ((b₁ x).2 _).choose_spec.symm ((b₁ x').2 _).choose_spec.symm⟩
      refine (hpair₁ x x' v).trans ?_
      have hne : x ≠ x' := fun h => hp (by rw [h])
      rw [hv₁ (x, x') hne v]
      exact (congrArg₂ (fun a b : ℝ => a - (-1) ^ (m + 1 + 1) * b)
        (congrArg (fun a : (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ =>
          a v) (hJ.eta_fst x x' (hx₁ x) (hx₁ x')))
        (congrArg (fun a : (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ =>
          a fun i => ((v i).2, (v i).1)) (hJ.eta_fst x' x (hx₁ x') (hx₁ x)))).symm
    · obtain ⟨v, rfl⟩ : ∃ v : Fin (m + 1) → PointVector (m + 1) × PointVector (m + 1),
          w = fun i => (foldTangentFst G x (v i).1, foldTangentSnd G x' (v i).2) :=
        ⟨fun i => (((b₁ x).2 (w i).1).choose, ((b₂ x').2 (w i).2).choose), funext fun i =>
          Prod.ext ((b₁ x).2 _).choose_spec.symm ((b₂ x').2 _).choose_spec.symm⟩
      have e1 := hcross x' x fun i => ((v i).2, (v i).1)
      simp only [D, joinedValue_inl G _ _ (hx₁ x), joinedValue_inr G _ _ (hx₂ x'), Prod.swap]
      show (0 : ℝ) = _
      exact ((congrArg₂ (fun a b : ℝ => a - (-1) ^ (m + 1 + 1) * b)
        (congrArg (fun a : (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ =>
          a _) (hJ.eta_opposite x x' (hx₁ x) (hx₂ x'))) e1).trans (by simp)).symm
    · obtain ⟨v, rfl⟩ : ∃ v : Fin (m + 1) → PointVector (m + 1) × PointVector (m + 1),
          w = fun i => (foldTangentSnd G x (v i).1, foldTangentFst G x' (v i).2) :=
        ⟨fun i => (((b₂ x).2 (w i).1).choose, ((b₁ x').2 (w i).2).choose), funext fun i =>
          Prod.ext ((b₂ x).2 _).choose_spec.symm ((b₁ x').2 _).choose_spec.symm⟩
      have e1 := hcross x x' v
      simp only [D, joinedValue_inl G _ _ (hx₁ x'), joinedValue_inr G _ _ (hx₂ x), Prod.swap]
      show (0 : ℝ) = _
      exact ((congrArg₂ (fun a b : ℝ => a - (-1) ^ (m + 1 + 1) * b) e1
        (congrArg (fun a : (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ =>
          a _) (hJ.eta_opposite x' x (hx₁ x') (hx₂ x)))).trans (by simp)).symm
    · obtain ⟨v, rfl⟩ : ∃ v : Fin (m + 1) → PointVector (m + 1) × PointVector (m + 1),
          w = fun i => (foldTangentSnd G x (v i).1, foldTangentSnd G x' (v i).2) :=
        ⟨fun i => (((b₂ x).2 (w i).1).choose, ((b₂ x').2 (w i).2).choose), funext fun i =>
          Prod.ext ((b₂ x).2 _).choose_spec.symm ((b₂ x').2 _).choose_spec.symm⟩
      refine (hpair₂ x x' v).trans ?_
      have hne : x ≠ x' := fun h => hp (by rw [h])
      rw [hv₂ (x, x') hne v]
      exact (congrArg₂ (fun a b : ℝ => a - (-1) ^ (m + 1 + 1) * b)
        (congrArg (fun a : (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ =>
          a v) (hJ.eta_snd x x' (hx₂ x) (hx₂ x')))
        (congrArg (fun a : (PointVector (m + 1) × PointVector (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ =>
          a fun i => ((v i).2, (v i).1)) (hJ.eta_snd x' x (hx₂ x') (hx₂ x)))).symm

end Symmetric

variable {ι : Type} [Fintype ι] {V : Interaction (m + 1) P.M ι} {U : ResidualSpace P}
  {gf : GaugeFixing P} {c : ResidualBases gf}
  {chi0 : (r : U.Res) → (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
  {chiDual0 : (r : U.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - U.deg r)]→L[ℝ] ℝ}

omit [IsEmpty G.S] in
/-- **The joined state is killed** where the joined forms are forms on the complex. -/
theorem feynmanMaster_joined_eq_zero_of_complexForms
    {σ : U.Res ≃ c₁.gaugeData.Res ⊕ c₂.gaugeData.Res}
    {hσ : ∀ r, U.deg r = joinedDegree c₁ c₂ (σ r)}
    (hchi : ∀ r x (v : Fin (U.deg r) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      chi0 r x v = chi (σ r) x (v ∘ Fin.cast (hσ r).symm))
    (hchiDual : ∀ r x (v : Fin (m + 1 + 1 - U.deg r) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      chiDual0 r x v = chiDual (σ r) x (v ∘ Fin.cast (by rw [hσ r])))
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hU : IsComplexForms U eta chi0 chiDual0)
    (hhidden : HiddenFacesVanish V (U.gaugeData.withForms eta chi0 chiDual0)) :
    feynmanMaster V U (comap (pairCoordinates G c₁ c₂ U σ hσ)
      (feynmanState V (joinedData c₁ c₂ G chi chiDual eta) P.orientation
        P.boundaryOrientation)) = 0 :=
  (congrArg (feynmanMaster V U) (comap_pairCoordinates_feynmanState hchi hchiDual).1).trans
    (hU.feynmanMaster_feynmanState_eq_zero hcme hV hhidden)

omit [IsEmpty G.S] in
/-- **The combinations of forms on the complex with the classes of the space give the state of
the reduced space** up to an exact term. -/
theorem exists_primitive_reduced_of_complexForms {η : P.PairForm (m + 1)}
    {M : Bool → (ResidualSpace.ofBases c).Res → U.Res → ℝ} {K : U.Res → U.Res → ℝ}
    (hM : IsResidualReduction U (ResidualSpace.ofBases c) M)
    (hK : IsReducedKernel U (ResidualSpace.ofBases c) M K)
    (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : ∀ (ν : P.PairForm (m + 1)) χ₁ χ₂,
      Manifold.IsSmoothForm ((𝓡∂ (m + 1 + 1)).prod (𝓡∂ (m + 1 + 1))) ν →
        HiddenFacesVanish V ((reducedSpace hM hK).gaugeData.withForms
          ((reducedSpace hM hK).propagator + ν) χ₁ χ₂))
    (hU : IsComplexForms U η chi0 chiDual0) (hcls : HasClassesOf U chi0 chiDual0)
    {μ : P.PairForm (m + 1)}
    {χ : (t : (ResidualSpace.ofBases c).Res) → (x : P.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin ((ResidualSpace.ofBases c).deg t)]→L[ℝ] ℝ}
    {χ' : (t : (ResidualSpace.ofBases c).Res) → (x : P.M) →
      TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin (m + 1 + 1 - (ResidualSpace.ofBases c).deg t)]→L[ℝ] ℝ}
    (hμ : ∀ (p : P.M × P.M)
        (w : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1 + 1)) × EuclideanSpace ℝ (Fin (m + 1 + 1))),
      μ p w = ∑ s : NeighbourPair U, K s.1.1 s.1.2 * (-1) ^ (U.deg s.1.1 + 1) *
        _root_.BVBFV.crossValue (chi0 s.1.1 p.1) (chiDual0 s.1.2 p.2) w)
    (hχ : ∀ t x (v : Fin ((ResidualSpace.ofBases c).deg t) → EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ t x (v : Fin (m + 1 + 1 - (ResidualSpace.ofBases c).deg t) →
        EuclideanSpace ℝ (Fin (m + 1 + 1))),
      χ' t x v = ∑ r, if h : U.deg r = (ResidualSpace.ofBases c).deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0) :
    ∃ ξ ∈ formalFunctionals ((ResidualSpace.ofBases c).gaugeData.variables ι) StateRing,
      IsWordSymmetric (ResidualSpace.ofBases c).gaugeData ξ ∧ HasDegree (-1) ξ ∧
      ∀ l : List ((ResidualSpace.ofBases c).gaugeData.variables ι).Point,
        masterOperator V { (ResidualSpace.ofBases c).gaugeData with eta := U.propagator }
            P.boundaryOrientation ξ l =
          feynmanState V ((ResidualSpace.ofBases c).gaugeData.withForms (η + μ) χ χ') P.orientation
              P.boundaryOrientation l -
            1 * feynmanState V (reducedSpace hM hK).gaugeData P.orientation
              P.boundaryOrientation l := by
  obtain ⟨Λ, hΛ⟩ := exists_isLimitFunctional (pure () : Filter Unit)
  have h := exists_primitive_sub_reducedSpace hM hK hcme hV hhidden (fun _ : Unit => chi0)
    (fun _ : Unit => chiDual0) (fun _ : Unit => η) (fun _ => hU) (fun _ => hcls) hΛ (fun _ => {0})
    (fun _ _ _ he => seriesCoefficient_one_eq_zero he) (isFunctionalValue_one hΛ) (one_mul 1) hμ hχ
    hχ' (hU.isStokesGaugeData.feynmanStateConverges V) fun l k e => tendsto_pure_nhds _ _
  rwa [one_mul] at h

end QuantisationTheory.BVBFV

end
