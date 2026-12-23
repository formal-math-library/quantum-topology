/-
The existence of formal adjoints of differential operators.
-/
import Canon.Lemmas.Analysis.DifferentialOperator.Adjoint
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointSymbol
import Canon.Lemmas.Manifold.EllipticPatch.Gram
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Formal adjoints exist

In a patch a differential operator is `∑ a α ∂ᵅ`, and integration by parts gives its adjoint
against sections cut off in the patch.  A partition of unity subordinate to finitely many patches
gives the adjoint on the closed manifold, linear because it is unique.

## Main results

* `Manifold.IsDifferentialOperator.exists_adjointSection`: the adjoint against a cut-off section.
* `Manifold.IsDifferentialOperator.exists_isFormalAdjoint`: the formal adjoint.
* `Manifold.IsEllipticOperator.exists_isFormalAdjoint`: the elliptic formal adjoint.
-/

open Bundle MeasureTheory Manifold EllipticPatch EllipticTorus Filter Set Module
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)] [FiberBundle F' W]
  [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W} {m : ℕ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- A cut-off that is one near a compact part of an open set. -/
theorem exists_cutoff_one_near {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ θ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, (∀ x ∈ K, ∀ᶠ y in 𝓝 x, θ y = 1) ∧ tsupport θ ⊆ U := by
  obtain ⟨θ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 n) (n := (⊤ : ℕ∞))
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKU)
  refine ⟨θ, fun x hx => eventually_nhdsSet_iff_forall.1 h1 x hx, fun x hx => ?_⟩
  by_contra h
  exact (notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 x h)) hx

/-- The adjoint of a differential operator against a section cut off in a patch. -/
theorem IsDifferentialOperator.exists_adjointSection (hD : IsDifferentialOperator m D)
    (P : Patch n M) (eV : Trivialization F (π F V)) [MemTrivializationAtlas eV]
    (eW : Trivialization F' (π F' W)) [MemTrivializationAtlas eW]
    (heV : P.chart.source ⊆ eV.baseSet) (heW : P.chart.source ⊆ eW.baseSet)
    (χ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (hχ : tsupport χ ⊆ P.chart.source)
    (t : contMDiffSections (𝓡 n) 𝕜 F' W) :
    ∃ q : contMDiffSections (𝓡 n) 𝕜 F V, ∀ s,
      sectionInner g (D s) (contMDiffSections.smulFun χ t) = sectionInner g s q := by
  classical
  obtain ⟨θ, hθ1, hθs⟩ := exists_cutoff_one_near (n := n) (isClosed_tsupport χ)
    P.chart.open_source hχ
  obtain ⟨a, ha, hform, -⟩ := hD.exists_localForm P eV eW heV heW
  set LV := innerCoord 𝕜 F
  set LW := innerCoord 𝕜 F'
  set a' : (Fin n → ℕ) → (Fin n → ℝ) →
      EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) →L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F')) :=
    fun α y => (LW : F' →L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F'))) ∘L a α y ∘L
      (LV.symm : EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) →L[𝕜] F)
  set S := DifferentialOperator.multiIndices (Fin n) m
  have ha' : ∀ α ∈ S, ContDiffOn ℝ ∞ (a' α) P.chart.target := fun α hα =>
    DifferentialOperator.contDiffOn_comp_real contDiffOn_const
      (DifferentialOperator.contDiffOn_comp_real (ha α hα) contDiffOn_const)
  obtain ⟨T, b, hb, -, -, -, hpair⟩ := DifferentialOperator.exists_formalAdjoint
    P.chart.open_target S (fun α hα => DifferentialOperator.mem_multiIndices.1 hα) ha'
    (P.contDiffOn_density g) (fun y hy => (P.density_pos g hy).ne')
    (P.contDiffOn_gram heV) (fun y hy => P.isUnit_gram heV hy) (P.contDiffOn_gram heW)
  set tχ := contMDiffSections.smulFun χ t
  have htχ : ∀ x, x ∉ tsupport χ → tχ.1 x = 0 := fun x hx => by
    simp [tχ, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨hw1, -, hw3⟩ := P.contDiff_read heW tχ.2 (isClosed_tsupport χ).isCompact hχ htχ
  set w : (Fin n → ℝ) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 F')) := P.vread 𝕜 eW tχ.1
  have hw : ContDiff ℝ ∞ w :=
    ((LW : F' →L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F'))).restrictScalars ℝ).contDiff.comp hw1
  have hwK : tsupport w ⊆ P.chart '' tsupport χ :=
    (tsupport_comp_subset (map_zero LW) (P.read eW tχ.1)).trans hw3
  have hKc : IsCompact (P.chart '' tsupport χ) :=
    (isClosed_tsupport χ).isCompact.image_of_continuousOn (P.chart.continuousOn.mono hχ)
  have hKt : P.chart '' tsupport χ ⊆ P.chart.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact P.chart.map_source (hχ hx)
  have hwc : HasCompactSupport w := hKc.of_isClosed_subset isClosed_closure hwK
  set v : (Fin n → ℝ) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) :=
    fun y => ∑ γ ∈ T, b γ y (multiPartial γ w y)
  have hv : ContDiffOn ℝ ∞ v P.chart.target :=
    DifferentialOperator.contDiffOn_sum_multiPartial P.chart.open_target T (fun γ _ => hb γ)
      hw.contDiffOn
  have hvK : tsupport v ⊆ P.chart '' tsupport χ := by
    refine closure_minimal (fun y hy => ?_) hKc.isClosed
    by_contra h
    refine hy (Finset.sum_eq_zero fun γ _ => ?_)
    rw [image_eq_zero_of_notMem_tsupport fun h' =>
      h (hwK ((DifferentialOperator.test_multiPartial γ hw hwc).2.2 h')), map_zero]
  have hvc : HasCompactSupport v := hKc.of_isClosed_subset isClosed_closure hvK
  set u₀ : (Fin n → ℝ) → F := fun y => LV.symm (v y)
  have hu₀K : tsupport u₀ ⊆ P.chart '' tsupport χ :=
    (tsupport_comp_subset (map_zero LV.symm) v).trans hvK
  let q : contMDiffSections (𝓡 n) 𝕜 F V := ⟨P.unread eV u₀, P.contMDiff_unread heV
    (((LV.symm : EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) →L[𝕜] F).restrictScalars ℝ).contDiff
      |>.comp_contDiffOn hv) (hKc.of_isClosed_subset isClosed_closure hu₀K) (hu₀K.trans hKt)⟩
  have hq0 : ∀ x, x ∉ tsupport χ → q.1 x = 0 := fun x hx => by
    show P.unread eV u₀ x = 0
    by_cases hxs : x ∈ P.chart.source
    · have h0 : u₀ (P.chart x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (by
        obtain ⟨z, hz, hzy⟩ := hu₀K h
        rwa [← P.chart.injOn (hχ hz) hxs hzy])
      rw [P.unread_of_mem _ hxs, h0, ← eV.symmₗ_apply (R := 𝕜) (heV hxs), map_zero]
    · exact P.unread_of_notMem _ hxs
  refine ⟨q, fun s => ?_⟩
  set s' := contMDiffSections.smulFun θ s
  have hs'1 : ∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, s.1 y = s'.1 y := fun x hx =>
    (hθ1 x hx).mono fun y hy => by simp [s', hy]
  have hs'0 : ∀ x, x ∉ tsupport θ → s'.1 x = 0 := fun x hx => by
    simp [s', image_eq_zero_of_notMem_tsupport hx]
  have e1 : sectionInner g (D s) tχ = sectionInner g (D s') tχ :=
    integral_congr_ae (.of_forall fun x => by
      by_cases hx : x ∈ tsupport χ
      · simp only [hD.apply_congr_of_eventuallyEq (hs'1 x hx)]
      · simp [htχ x hx])
  have e2 : sectionInner g s q = sectionInner g s' q :=
    integral_congr_ae (.of_forall fun x => by
      by_cases hx : x ∈ tsupport χ
      · simp only [(hs'1 x hx).self_of_nhds]
      · simp [hq0 x hx])
  rw [e1, e2, P.sectionInner_eq heW g _ _ fun x hx => Or.inr (htχ x fun h => hx (hχ h)),
    P.sectionInner_eq heV g _ _ fun x hx => Or.inr (hq0 x fun h => hx (hχ h))]
  obtain ⟨hu1, hu2, hu3⟩ := P.contDiff_read heV s'.2 (isClosed_tsupport θ).isCompact hθs hs'0
  set u : (Fin n → ℝ) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) := P.vread 𝕜 eV s'.1
  have hu : ContDiff ℝ ∞ u :=
    ((LV : F →L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))).restrictScalars ℝ).contDiff.comp hu1
  have huU : tsupport u ⊆ P.chart.target :=
    ((tsupport_comp_subset (map_zero LV) (P.read eV s'.1)).trans hu3).trans (by
      rintro _ ⟨x, hx, rfl⟩
      exact P.chart.map_source (hθs hx))
  refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_))
    ((hpair u w hu (hu2.comp_left (map_zero LV)) huU hw.contDiffOn).trans
      (integral_congr_ae (.of_forall fun y => ?_)))
  · by_cases hy : y ∈ P.chart.target
    · simp only [Patch.vread, hform s' y hy, map_sum, sum_inner]
      refine congrArg (P.density g y • ·) (Finset.sum_congr rfl fun α _ => ?_)
      have hc := DifferentialOperator.multiPartial_clm_comp P.chart.open_target α
        ((LV : F →L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))).restrictScalars ℝ)
        (P.contDiffOn_read heV s'.2) hy
      simp only [a', u, Patch.vread, w]
      rw [show multiPartial α (P.vread 𝕜 eV s'.1) y =
        LV (multiPartial α (P.read eV s'.1) y) from hc]
      simp [LV, LW]
    · have : w y = 0 := by simp [w, Patch.vread, Patch.read, Set.indicator_of_notMem hy]
      simp only [show P.vread 𝕜 eW tχ.1 y = w y from rfl, this, inner_zero_right]
  · by_cases hy : y ∈ P.chart.target
    · refine congrArg (fun z => P.density g y • ⟪P.gram 𝕜 eV y (u y), z⟫_𝕜) ?_
      show v y = innerCoord 𝕜 F (P.read eV (P.unread eV u₀) y)
      rw [P.read_unread heV u₀ hy, ContinuousLinearEquiv.apply_symm_apply]
    · have : u y = 0 := by simp [u, Patch.vread, Patch.read, Set.indicator_of_notMem hy]
      simp [this, u]

/-- Every differential operator on a closed manifold has a formal adjoint of the same order. -/
theorem IsDifferentialOperator.exists_isFormalAdjoint (hD : IsDifferentialOperator m D) :
    ∃ D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V,
      IsDifferentialOperator m D' ∧ IsFormalAdjoint g D D' := by
  classical
  choose P hP hPs using fun p : M => exists_patch (n := n) p
    (((trivializationAt F V p).open_baseSet.inter (trivializationAt F' W p).open_baseSet).mem_nhds
      ⟨mem_baseSet_trivializationAt F V p, mem_baseSet_trivializationAt F' W p⟩)
  obtain ⟨c, hc⟩ := isCompact_univ.elim_finite_subcover (fun p : M => (P p).chart.source)
    (fun p => (P p).chart.open_source) fun x _ => mem_iUnion.2 ⟨x, hP x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 n) isClosed_univ
    (fun p : c => (P p.1).chart.source) (fun p => (P p.1).chart.open_source) fun x hx => by
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hc hx)
      exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  have hex : ∀ t : contMDiffSections (𝓡 n) 𝕜 F' W, ∃ q : contMDiffSections (𝓡 n) 𝕜 F V,
      ∀ s, sectionInner g (D s) t = sectionInner g s q := fun t => by
    choose q hq using fun p : c => hD.exists_adjointSection (g := g) (P p.1)
      (trivializationAt F V p.1) (trivializationAt F' W p.1)
      ((hPs p.1).trans inter_subset_left) ((hPs p.1).trans inter_subset_right)
      (f p) (hf p) t
    refine ⟨∑ p, q p, fun s => ?_⟩
    have hsum : t = ∑ p : c, contMDiffSections.smulFun (f p) t := Subtype.ext (funext fun x => by
      have h1 : ∑ p : c, f p x = 1 :=
        (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (mem_univ x))
      simp only [Submodule.coe_sum, Finset.sum_apply, contMDiffSections.smulFun_apply,
        ← Finset.sum_smul, ← map_sum (RCLike.ofRealCLM (K := 𝕜)), ← RCLike.ofRealCLM_apply, h1]
      simp)
    conv_lhs => rw [hsum]
    rw [sectionInner_sum_right, sectionInner_sum_right]
    exact Finset.sum_congr rfl fun p _ => hq p s
  choose q hq using hex
  have huniq : ∀ t r, (∀ s, sectionInner g (D s) t = sectionInner g s r) → r = q t :=
    fun t r hr => sub_eq_zero.1 (eq_zero_of_sectionInner_self g _ (by
      rw [sectionInner_sub_right, ← hr, ← hq, sub_self]))
  let D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V :=
    { toFun := q
      map_add' := fun t t' => (huniq _ _ fun s => by
        rw [sectionInner_add_right, sectionInner_add_right, hq, hq]).symm
      map_smul' := fun a t => (huniq _ _ fun s => by
        rw [RingHom.id_apply, sectionInner_smul_right, sectionInner_smul_right, hq]).symm }
  have h : IsFormalAdjoint g D D' := fun s t => hq t s
  exact ⟨D', h.isDifferentialOperator hD, h⟩

/-- An elliptic operator has an elliptic formal adjoint. -/
theorem IsEllipticOperator.exists_isFormalAdjoint (hD : IsEllipticOperator m D) :
    ∃ D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V,
      IsEllipticOperator m D' ∧ IsFormalAdjoint g D D' := by
  have := fun x => finiteDimensional_fibre (𝕜 := 𝕜) (F := F) (V := V) x
  have := fun x => finiteDimensional_fibre (𝕜 := 𝕜) (F := F') (V := W) x
  obtain ⟨D', -, h⟩ := hD.1.exists_isFormalAdjoint (g := g)
  exact ⟨D', h.isEllipticOperator hD, h⟩

end Manifold
