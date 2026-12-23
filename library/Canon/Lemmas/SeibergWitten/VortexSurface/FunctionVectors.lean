/-
Test fields as unknowns and equations on surfaces near holomorphic curves.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphValues

/-!
# Vectors and linear forms that are given by test fields

A test field gives an unknown and an equation on finitely many surfaces near holomorphic curves.
These are continuous functions with compact support, so they give a vector and a linear form on the
spaces of the linearised equations. If the surfaces are disjoint, the vectors are dense, and only
zero is in the kernels of all the linear forms.

## Main results

* `SeibergWitten.VortexSurface.exists_memLp_graphUnknown`: the vectors and linear forms.
* `SeibergWitten.VortexSurface.exists_norm_functionVector_sub_le`: they are dense.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory Set Topology
open FurtherProofs.InstantonKnot (MetricBundle)
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- A function on a properly embedded surface is zero if its integrals against the restrictions of
all test functions are zero. -/
private theorem ae_eq_zero_of_forall_integral [T2Space Y] [CompactSpace Y] {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] {μ : Measure S} {W : S → ℝ × Y}
    (hW : IsClosedEmbedding W) {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω) (hWΩ : ∀ z, W z ∈ Ω) {f : S → ℝ}
    (hf : LocallyIntegrable f μ)
    (h : ∀ g : ℝ → Y → ℝ, IsTestField Ω g → ∫ z, g (W z).1 (W z).2 * f z ∂μ = 0) :
    ∀ᵐ z ∂μ, f z = 0 := by
  borelize Y
  have hWm := hW.measurableEmbedding
  let F := Function.extend W f 0
  have hF (z : S) : F (W z) = f z := hW.injective.extend_apply _ _ _
  have h1 : LocallyIntegrable F (μ.map W) := fun p => by
    obtain ⟨K, hK, hpK⟩ := exists_compact_mem_nhds p
    refine ⟨K, hpK, hWm.integrableOn_map_iff.2 ?_⟩
    rw [show F ∘ W = f from funext hF]
    exact hf.integrableOn_isCompact (hW.isCompact_preimage hK)
  have h2 := hΩ.ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓘(ℝ, ℝ).prod (𝓡 3))
    (h1.locallyIntegrableOn Ω) fun g hg hgc hgs => by
      rw [hWm.integral_map]
      simp only [hF]
      exact h (fun t y => g (t, y)) ⟨hg, hgc, hgs⟩
  filter_upwards [hWm.ae_map_iff.1 h2] with z hz
  rw [← hF]
  exact hz (hWΩ z)

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {E : TangentBundle (𝓡 3) Y → Y} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {n : ℕ} (G : Fin n → NormalGraph α J (leftMul he v) E)

/-- The points of the surfaces. -/
private def graphsMap : (graphsCurve G).Domain → ℝ × Y := onSum (.refl _) fun k => (G k).map

private theorem continuousOn_graphsMap : ContinuousOn (graphsMap G) (graphsCurve G).interior :=
  have (k : Fin n) := (G k).t2Space
  continuousOn_onSum fun k => (G k).contMDiffOn_map.continuousOn

/-- Pointwise linear maps on the surfaces give such maps on their union. -/
private theorem exists_onSum_eq {F : (k : Fin n) → (ℝ → Y → ℍ[ℝ]) → (G k).curve.Domain → ℂ}
    (hF : ∀ k, ∃ A : (G k).curve.Domain → ℍ[ℝ] →L[ℝ] ℂ, ContinuousOn A (G k).curve.interior ∧
      ∀ z ∈ (G k).curve.interior, (∀ H, F k H z = A z (H ((G k).map z).1 ((G k).map z).2)) ∧
        ∀ c : ℂ, (∀ q, ⟪A z q, c⟫ = 0) → c = 0) :
    ∃ A : (graphsCurve G).Domain → ℍ[ℝ] →L[ℝ] ℂ, ContinuousOn A (graphsCurve G).interior ∧
      ∀ z ∈ (graphsCurve G).interior, (∀ H, onSum (.refl _) (fun k => F k H) z =
        A z (H (graphsMap G z).1 (graphsMap G z).2)) ∧ ∀ c : ℂ, (∀ q, ⟪A z q, c⟫ = 0) → c = 0 := by
  have (k : Fin n) := (G k).t2Space
  choose A hA hA' using hF
  exact ⟨onSum (.refl _) A, continuousOn_onSum hA, fun ⟨k, z⟩ hz =>
    hA' k z (toSum_mem_interior.1 hz)⟩

variable [T2Space Y]

include hv

/-- The union of the surfaces is proper. -/
private theorem isCompact_setOf_graphsMap_mem {K : Set (ℝ × Y)} (hK : IsCompact K) :
    IsCompact {z : surface (graphsCurve G) | graphsMap G z ∈ K} := by
  have h1 : {z ∈ (graphsCurve G).interior | graphsMap G z ∈ K} =
      ⋃ k, toSum (.refl (Fin n)) (fun k => (G k).curve) k ''
        {z ∈ (G k).curve.interior | (G k).map z ∈ K} := by
    refine Set.ext fun ⟨k, z⟩ => ⟨fun hz => mem_iUnion.2 ⟨k, z, ⟨toSum_mem_interior.1 hz.1, hz.2⟩,
      rfl⟩, fun hz => ?_⟩
    obtain ⟨k', z', hz', h⟩ := mem_iUnion.1 hz
    exact h ▸ ⟨toSum_mem_interior.2 hz'.1, hz'.2⟩
  have h2 : IsCompact {z ∈ (graphsCurve G).interior | graphsMap G z ∈ K} := by
    rw [h1]
    exact isCompact_iUnion fun k => ((G k).isCompact_setOf_map_mem hv hK).image
      isOpenEmbedding_toSum.continuous
  have h3 : {z : surface (graphsCurve G) | graphsMap G z ∈ K} =
      (↑) ⁻¹' {z ∈ (graphsCurve G).interior | graphsMap G z ∈ K} :=
    Set.ext fun z => ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩
  rw [h3]
  exact (IsInducing.subtypeVal.isCompact_preimage_iff fun z hz => ⟨⟨z, hz.1⟩, rfl⟩).2 h2

include hv1 in
/-- **The vectors and linear forms** that are given by test fields. -/
theorem exists_memLp_graphUnknown {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField univ H) :
    let μ := (surfaceMetric (isSurfaceField_graphs G)).volume
    let f (z : (graphsCurve G).Domain) : ℂ := onSum (.refl _) (fun k => graphUnknown (G k) H) z
    let g (z : (graphsCurve G).Domain) : ℂ := onSum (.refl _) (fun k => graphEquation (G k) H) z
    (∃ Q ⊆ (graphsCurve G).interior, IsCompact Q ∧ ∀ z ∈ (graphsCurve G).interior, z ∉ Q →
      f z = 0 ∧ g z = 0) ∧
    ContinuousOn f (graphsCurve G).interior ∧ ContinuousOn g (graphsCurve G).interior ∧
    functionVector G H =ᵐ[μ] (fun z => f z) ∧ ∀ x : GraphsSobolev G, functionForm G H x =
      ∫ z, ⟪g z, (MetricBundle.trivial (surfaceMetric (isSurfaceField_graphs G)) ℂ).jetValue x z⟫
        ∂μ := by
  intro μ f g
  obtain ⟨A, hA, hA'⟩ := exists_onSum_eq G fun k => exists_graphUnknown_eq (G k)
  obtain ⟨B, hB, hB'⟩ := exists_onSum_eq G fun k => exists_graphEquation_eq (G k) hv hv1
  have hHc := hH.1.continuous.comp_continuousOn (continuousOn_graphsMap G)
  have hf : ContinuousOn f (graphsCurve G).interior :=
    (hA.clm_apply hHc).congr fun z hz => (hA' z hz).1 H
  have hg : ContinuousOn g (graphsCurve G).interior :=
    (hB.clm_apply hHc).congr fun z hz => (hB' z hz).1 H
  let Q : Set (surface (graphsCurve G)) := {z | graphsMap G z ∈ tsupport fun p : ℝ × Y => H p.1 p.2}
  have hQ : IsCompact Q := isCompact_setOf_graphsMap_mem hv G hH.2.1
  have hQ0 (z : surface (graphsCurve G)) (hz : z ∉ Q) : f z = 0 ∧ g z = 0 := by
    have h1 : H (graphsMap G z).1 (graphsMap G z).2 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => H p.1 p.2) hz
    exact ⟨((hA' z z.2).1 H).trans ((congrArg (A z) h1).trans (map_zero _)),
      ((hB' z z.2).1 H).trans ((congrArg (B z) h1).trans (map_zero _))⟩
  have hm {F : (graphsCurve G).Domain → ℂ} (hF : ContinuousOn F (graphsCurve G).interior)
      (h0 : ∀ z : surface (graphsCurve G), z ∉ Q → F z = 0) :
      MemLp (fun z : surface (graphsCurve G) => F z) 2 μ := by
    have h1 : Continuous fun z : surface (graphsCurve G) => F z :=
      hF.comp_continuous continuous_subtype_val fun z => z.2
    exact h1.memLp_of_hasCompactSupport (.intro hQ h0)
  refine ⟨⟨(↑) '' Q, fun _ ⟨z, _, hz⟩ => hz ▸ z.2, hQ.image continuous_subtype_val,
    fun z hz h => hQ0 ⟨z, hz⟩ fun hzQ => h ⟨_, hzQ, rfl⟩⟩, hf, hg, ?_, fun x => ?_⟩
  · have h1 := hm hf fun z hz => (hQ0 z hz).1
    rw [functionVector, dif_pos h1]
    exact h1.coeFn_toLp
  · have h1 := hm hg fun z hz => (hQ0 z hz).2
    rw [functionForm, dif_pos h1]
    refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
    filter_upwards [h1.coeFn_toLp] with z hz
    rw [hz]
    rfl

variable [CompactSpace Y] (hG : Pairwise fun i j => Disjoint ((G i).map '' (G i).curve.interior)
  ((G j).map '' (G j).curve.interior)) {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω)
  (hGΩ : ∀ k, ∀ z ∈ (G k).curve.interior, (G k).map z ∈ Ω)

include hG hΩ hGΩ

/-- A square integrable function is zero if it is orthogonal to the functions given by all test
fields. -/
private theorem eq_zero_of_forall_integral_inner {A : (graphsCurve G).Domain → ℍ[ℝ] →L[ℝ] ℂ}
    (hA : ContinuousOn A (graphsCurve G).interior)
    (hA0 : ∀ z ∈ (graphsCurve G).interior, ∀ c : ℂ, (∀ q, ⟪A z q, c⟫ = 0) → c = 0)
    {y : GraphsSquare G} (h : ∀ H, IsTestField Ω H → ∫ z : surface (graphsCurve G),
      ⟪A z (H (graphsMap G z).1 (graphsMap G z).2), y z⟫
        ∂(surfaceMetric (isSurfaceField_graphs G)).volume = 0) : y = 0 := by
  have hW : Continuous fun z : surface (graphsCurve G) => graphsMap G z :=
    (continuousOn_graphsMap G).comp_continuous continuous_subtype_val fun z => z.2
  have hWi : Function.Injective fun z : surface (graphsCurve G) => graphsMap G z := by
    rintro ⟨⟨i, z⟩, hz⟩ ⟨⟨j, w⟩, hw⟩ hzw
    have h1 : z ∈ (G i).curve.interior := toSum_mem_interior.1 hz
    have h2 : w ∈ (G j).curve.interior := toSum_mem_interior.1 hw
    obtain rfl | hij := eq_or_ne i j
    · obtain rfl := (G i).injOn h1 h2 hzw
      rfl
    · exact (disjoint_left.1 (hG hij) (mem_image_of_mem _ h1) ⟨w, h2, hzw.symm⟩).elim
  have h1 (k : Fin 4) : ∀ᵐ z : surface (graphsCurve G)
      ∂(surfaceMetric (isSurfaceField_graphs G)).volume, ⟪A z (unit k), y z⟫ = 0 := by
    refine ae_eq_zero_of_forall_integral (.of_continuous_injective_isClosedMap hW hWi
      (isProperMap_iff_isCompact_preimage.2 ⟨hW, fun K hK =>
        isCompact_setOf_graphsMap_mem hv G hK⟩).isClosedMap) hΩ
      (fun ⟨⟨k, z⟩, hz⟩ => hGΩ k z (toSum_mem_interior.1 hz)) ?_ fun g hg => ?_
    · have : LocallyCompactSpace (surface (graphsCurve G)) :=
        (surface (graphsCurve G)).isOpen.locallyCompactSpace
      have h2 : LocallyIntegrable y (surfaceMetric (isSurfaceField_graphs G)).volume :=
        (Lp.memLp y).locallyIntegrable one_le_two
      have h3 : Continuous fun z : surface (graphsCurve G) => conj (A z (unit k)) :=
        continuous_conj.comp ((hA.clm_apply continuousOn_const).comp_continuous
          continuous_subtype_val fun z => z.2)
      have h4 := (locallyIntegrableOn_univ.2 h2).continuousOn_mul h3.continuousOn
        isOpen_univ.isLocallyClosed
      exact fun z => (locallyIntegrableOn_univ.1 h4 z).imp fun U hU => ⟨hU.1, hU.2.re.congr
        (.of_forall fun z => (congrArg re (mul_comm _ _)).trans (Complex.inner _ _).symm)⟩
    · have h2 : IsTestField Ω fun t y => g t y • unit k :=
        ⟨hg.1.smul contMDiff_const, hg.2.1.smul_right, (tsupport_smul_subset_left _ _).trans hg.2.2⟩
      refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) (h _ h2)
      simp only [map_smul, real_inner_smul_left]
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 h1,
    Lp.coeFn_zero ℂ 2 (surfaceMetric (isSurfaceField_graphs G)).volume] with z hz hz0
  rw [hz0]
  refine hA0 z z.2 _ fun q => ?_
  rw [← sum_inner_unit_smul q, map_sum, sum_inner]
  exact Finset.sum_eq_zero fun k _ => by rw [map_smul, real_inner_smul_left, hz k, mul_zero]

include hv1 in
/-- **The vectors and linear forms** that are given by test fields are dense. -/
theorem exists_norm_functionVector_sub_le :
    (∀ (x : GraphsSquare G) (ε : ℝ), 0 < ε →
      ∃ H, IsTestField Ω H ∧ ‖functionVector G H - x‖ ≤ ε) ∧
    ∀ x : GraphsSobolev G, (∀ H, IsTestField Ω H → functionForm G H x = 0) → x = 0 := by
  obtain ⟨A, hA, hA'⟩ := exists_onSum_eq G fun k => exists_graphUnknown_eq (G k)
  obtain ⟨B, hB, hB'⟩ := exists_onSum_eq G fun k => exists_graphEquation_eq (G k) hv hv1
  have hT {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) := exists_memLp_graphUnknown hv hv1 G
    (H := H) ⟨hH.1, hH.2.1, subset_univ _⟩
  constructor
  · intro x ε hε
    have h1 {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) :
        functionVector G H =ᵐ[(surfaceMetric (isSurfaceField_graphs G)).volume]
          fun z => A z (H (graphsMap G z).1 (graphsMap G z).2) :=
      (hT hH).2.2.2.1.trans (.of_forall fun z => (hA' z z.2).1 H)
    have h2 {H H' : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) (hH' : IsTestField Ω H') (a b : ℝ) :
        IsTestField Ω (fun t y => a • H t y + b • H' t y) ∧
          functionVector G (fun t y => a • H t y + b • H' t y) =
            a • functionVector G H + b • functionVector G H' := by
      have h3 (c : ℝ) {F : ℝ → Y → ℍ[ℝ]} (hF : IsTestField Ω F) :
          IsTestField Ω fun t y => c • F t y :=
        ⟨(c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hF.1,
          hF.2.1.smul_left (f := fun _ => c), (tsupport_smul_subset_right _ _).trans hF.2.2⟩
      have h4 : IsTestField Ω (fun t y => a • H t y + b • H' t y) :=
        ⟨(h3 a hH).1.add (h3 b hH').1, (h3 a hH).2.1.add (h3 b hH').2.1,
          (tsupport_add _ _).trans (union_subset (h3 a hH).2.2 (h3 b hH').2.2)⟩
      refine ⟨h4, Lp.ext ?_⟩
      filter_upwards [h1 h4, h1 hH, h1 hH', Lp.coeFn_add (a • functionVector G H)
        (b • functionVector G H'), Lp.coeFn_smul a (functionVector G H),
        Lp.coeFn_smul b (functionVector G H')] with z e1 e2 e3 e4 e5 e6
      rw [e1, e4, Pi.add_apply, e5, e6, Pi.smul_apply, Pi.smul_apply, e2, e3, map_add, map_smul,
        map_smul]
    let V : Submodule ℝ (GraphsSquare G) :=
      { carrier := {y | ∃ H, IsTestField Ω H ∧ functionVector G H = y}
        add_mem' := by
          rintro _ _ ⟨H, hH, rfl⟩ ⟨H', hH', rfl⟩
          exact ⟨_, (h2 hH hH' 1 1).1, by rw [(h2 hH hH' 1 1).2, one_smul, one_smul]⟩
        zero_mem' := by
          have h3 : IsTestField Ω fun (_ : ℝ) (_ : Y) => (0 : ℍ[ℝ]) := ⟨contMDiff_const, .zero,
            (tsupport_eq_empty_iff.2 rfl).trans_subset (empty_subset Ω)⟩
          exact ⟨_, (h2 h3 h3 0 0).1, by rw [(h2 h3 h3 0 0).2, zero_smul, add_zero]⟩
        smul_mem' := by
          rintro c _ ⟨H, hH, rfl⟩
          exact ⟨_, (h2 hH hH c 0).1, by rw [(h2 hH hH c 0).2, zero_smul, add_zero]⟩ }
    have h3 : V.topologicalClosure = ⊤ := by
      refine Submodule.topologicalClosure_eq_top_iff.2 ((Submodule.eq_bot_iff _).2 fun y hy => ?_)
      refine eq_zero_of_forall_integral_inner hv G hG hΩ hGΩ hA (fun z hz => (hA' z hz).2)
        fun H hH => ?_
      refine Eq.trans (integral_congr_ae ?_) ((L2.inner_def _ _).symm.trans
        ((Submodule.mem_orthogonal _ _).1 hy _ ⟨H, hH, rfl⟩))
      filter_upwards [h1 hH] with z hz
      rw [hz]
    have h4 : x ∈ closure (V : Set (GraphsSquare G)) := by
      rw [← Submodule.topologicalClosure_coe, h3]
      trivial
    obtain ⟨_, ⟨H, hH, rfl⟩, h5⟩ := Metric.mem_closure_iff.1 h4 ε hε
    exact ⟨H, hH, by rw [← dist_eq_norm, dist_comm]; exact h5.le⟩
  · intro x hx
    refine (MetricBundle.trivial (surfaceMetric (isSurfaceField_graphs G)) ℂ).injective_jetValue
      (Eq.trans ?_ (map_zero _).symm)
    refine eq_zero_of_forall_integral_inner hv G hG hΩ hGΩ hB (fun z hz => (hB' z hz).2)
      fun H hH => ?_
    refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_))
      (((hT hH).2.2.2.2 x).symm.trans (hx H hH))
    exact congrArg (⟪·, _⟫) ((hB' z z.2).1 H).symm

end SeibergWitten.VortexSurface
