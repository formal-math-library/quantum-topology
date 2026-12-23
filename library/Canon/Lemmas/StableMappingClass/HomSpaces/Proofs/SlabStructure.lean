/-
A structure of complex lines on a slab embedding with a given one near the boundary.
-/
import Canon.Lemmas.StableMappingClass.Classifying.BundleMaps
import Canon.Lemmas.StableMappingClass.Classifying.Padding
import Canon.Lemmas.StableMappingClass.HomSpaces.ComplexOrientation
import Canon.Lemmas.StableMappingClass.HomSpaces.PlaneRotation
import Mathlib.Topology.UrysohnsLemma

/-!
# Structures with given values near the boundary

A slab embedding of an oriented surface that is, near the boundary, an embedding into a family
with a structure of complex lines giving the same orientation has a structure of complex lines
with the given values near the boundary.

## Main results

* `StableMappingClass.HomSpaces.chartFrame_eq_tangentCoordChange`
* `StableMappingClass.HomSpaces.exists_slabStructure`
-/

open Bundle Set Filter Topology Function Module HigherBord CobordismProgram
open CobordismProgram.TangentialFibre (vec)
open StableMappingClass.Classifying (IsSlabEmbedding SlabBase slabDifferential chartFrame
  chartDomain PlaneField IsFinitary exists_linear_of_bundleMap isFinitary_vec padTo
  oneTime)
open StableMappingClass.Classifying.PlaneField (blockEmbedding blockEmbedding_slot)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

/-- A map that is finitary on the sets of an open cover is finitary. -/
theorem isFinitary_of_forall_exists_open {Z : Type*} [TopologicalSpace Z] {h : Z → ℕ →₀ ℝ}
    (H : ∀ z, ∃ O : Set Z, IsOpen O ∧ z ∈ O ∧ IsFinitary fun x : O => h x) : IsFinitary h := by
  refine ⟨fun k => continuous_iff_continuousAt.2 fun z => ?_, fun z => ?_⟩
  · obtain ⟨O, hO, hz, hf⟩ := H z
    exact (continuousOn_iff_continuous_domRestrict.2 (hf.continuous_apply k)).continuousAt
      (hO.mem_nhds hz)
  · obtain ⟨O, hO, hz, hf⟩ := H z
    obtain ⟨N, hN⟩ := hf.exists_bound ⟨z, hz⟩
    refine ⟨N, ?_⟩
    rw [← map_nhds_subtype_coe_eq_nhds hz (hO.mem_nhds hz)]
    exact hN

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {a b : ℝ}

/-- The frames of a chart are changes of coordinates of tangent vectors. -/
theorem chartFrame_eq_tangentCoordChange {l : ℕ} {z₀ z : SlabBase S l} (hz : z ∈ chartDomain z₀)
    (v : EuclideanSpace ℝ (Fin 2)) :
    chartFrame z₀ z v = tangentCoordChange (𝓡∂ 2) z₀.1.1 z.1.1 z.1.1 v := by
  set φ := extChartAt (𝓡∂ 2) z₀.1.1
  set y := φ z.1.1
  have hr : range (𝓡∂ 2) ∈ 𝓝 y := mem_of_superset (mem_interior_iff_mem_nhds.1 hz.2)
    (extChartAt_target_subset_range z₀.1.1)
  have hsym : φ.symm y = z.1.1 := φ.left_inv hz.1
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) φ.symm y :=
    ((contMDiffOn_extChartAt_symm (n := 1) z₀.1.1).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hz.2)).mdifferentiableAt one_ne_zero
  rw [tangentCoordChange_def, fderivWithin_of_mem_nhds hr]
  show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) φ.symm y v = _
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, hsym, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ]
  rfl

/-- The first index of the bases of the tangent planes. -/
def planeFst : Fin planeRank :=
  ⟨0, by rw [show planeRank = 2 from finrank_euclideanSpace_fin]; omega⟩

/-- The second index of the bases of the tangent planes. -/
def planeSnd : Fin planeRank :=
  ⟨1, by rw [show planeRank = 2 from finrank_euclideanSpace_fin]; omega⟩

variable {r : ℕ}

/-- Cutting down to the coordinates of a family. -/
def cutCoords (hrn : r ≤ n) : ((Fin n → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ) :=
  (ContinuousLinearMap.pi fun i : Fin r =>
    ContinuousLinearMap.proj (R := ℝ) (Fin.castLE hrn i)).prodMap (ContinuousLinearMap.id ℝ _)

/-- Padding the coordinates of a family by zeros. -/
def padCoords (r n : ℕ) : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin n → ℝ) × (Fin 1 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (fun i : Fin n => extendZero r v.1 i, v.2)
      map_add' := fun u v => Prod.ext (funext fun i => by
        by_cases h : (i : ℕ) < r <;> simp [extendZero, h]) rfl
      map_smul' := fun t v => Prod.ext (funext fun i => by
        by_cases h : (i : ℕ) < r <;> simp [extendZero, h]) rfl }

/-- Cutting down after padding gives back the coordinates. -/
theorem cutCoords_padCoords (hrn : r ≤ n) (v : (Fin r → ℝ) × (Fin 1 → ℝ)) :
    cutCoords hrn (padCoords r n v) = v :=
  Prod.ext (funext fun i => by
    show extendZero r v.1 (Fin.castLE hrn i : Fin n) = v.1 i
    simp [extendZero, i.isLt]) rfl

/-- Each tangent plane of an oriented surface has a positively oriented basis. -/
theorem exists_positiveBasis (o : Manifold.Orientation (𝓡∂ 2) S) (z : S) :
    ∃ bas : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) z), bas.orientation = o.toFun z := by
  have : Nonempty (Fin planeRank) := ⟨planeFst⟩
  exact ⟨Basis.adjustToOrientation (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))) (o.toFun z),
    Basis.orientation_adjustToOrientation _ _⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Where the slab embedding is the padded map into the family, so is its differential. -/
theorem slabDifferential_eq_padCoords {U : Set S} (hU : IsOpen U)
    {Γ : S → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hΓ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ Γ U)
    {g : S → ExtSimplex 0 → (Fin n → ℝ) × ℝ}
    (hgΓ : ∀ x ∈ U, ∀ s, g x s = padTo r n ((Γ x).1, (Γ x).2 0)) (z : SlabBase S 0)
    (hz : z.1.1 ∈ U) (w : TangentSpace (𝓡∂ 2) z.1.1) :
    slabDifferential g z w =
      padCoords r n (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z.1.1 w) := by
  let Lr : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin n → ℝ) × ℝ :=
    (padTo r n).comp ((ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0))
  have heq : (fun q => g q z.2) =ᶠ[𝓝 z.1.1] fun q => Lr (Γ q) :=
    eventually_of_mem (hU.mem_nhds hz) fun q hq => hgΓ q hq z.2
  have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z.1.1 :=
    (hΓ.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  show oneTime n (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1 w) = _
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℝ) × ℝ) (fun q => g q z.2) z.1.1 w =
      Lr (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z.1.1 w) :=
    (DFunLike.congr_fun heq.mfderiv_eq w).trans (DFunLike.congr_fun
      ((Lr.hasMFDerivAt (x := Γ z.1.1)).comp z.1.1 hd.hasMFDerivAt).mfderiv w)
  refine (congrArg (oneTime n) h1).trans ?_
  exact Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

variable {g : S → ExtSimplex 0 → (Fin n → ℝ) × ℝ}

/-- Two vectors of a plane of a slab embedding are the images of a positively oriented basis. -/
def IsPositivePair (o : Manifold.Orientation (𝓡∂ 2) S) (hg : IsSlabEmbedding a b g)
    (z : SlabBase S 0) (u w : hg.field.plane z) : Prop :=
  ∃ bas : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) z.1.1),
    bas.orientation = o.toFun z.1.1 ∧
      (u : (Fin n → ℝ) × (Fin 1 → ℝ)) = slabDifferential g z (bas planeFst) ∧
      (w : (Fin n → ℝ) × (Fin 1 → ℝ)) = slabDifferential g z (bas planeSnd)

variable {o : Manifold.Orientation (𝓡∂ 2) S} {hg : IsSlabEmbedding a b g}

/-- Positive pairs depend continuously on the point near each point. -/
theorem exists_positiveFrame (z₀ : SlabBase S 0) :
    ∃ (O : Set (SlabBase S 0)) (w₁ w₂ : SlabBase S 0 → _),
      IsOpen O ∧ z₀ ∈ O ∧ ContinuousOn w₁ O ∧ ContinuousOn w₂ O ∧
        ∀ x ∈ O, ∃ (h₁ : w₁ x ∈ hg.field.plane x) (h₂ : w₂ x ∈ hg.field.plane x),
          IsPositivePair o hg x ⟨w₁ x, h₁⟩ ⟨w₂ x, h₂⟩ := by
  obtain ⟨O₁, hO₁, hO₁o, hz₀⟩ := eventually_nhds_iff.1 (o.locally_const z₀.1.1)
  obtain ⟨bas, hbas⟩ := exists_positiveBasis o z₀.1.1
  have hs : Continuous fun z : SlabBase S 0 => z.1.1 :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨chartDomain z₀ ∩ {z | z.1.1 ∈ O₁},
    fun z => slabDifferential g z (chartFrame z₀ z (bas planeFst)),
    fun z => slabDifferential g z (chartFrame z₀ z (bas planeSnd)),
    (Classifying.isOpen_chartDomain z₀).inter (hO₁o.preimage hs),
    ⟨Classifying.mem_chartDomain z₀, hz₀⟩,
    (hg.continuousOn_slabDifferential_frame z₀ _).mono inter_subset_left,
    (hg.continuousOn_slabDifferential_frame z₀ _).mono inter_subset_left,
    fun z hz => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩⟩
  obtain ⟨A, hA, hAo⟩ := hO₁ z.1.1 hz.2
  have hsymm : ∀ v, A.symm v = chartFrame z₀ z v := fun v =>
    ((LinearEquiv.symm_apply_eq A).2 ((hA _).trans ((tangentCoordChange_comp
      ⟨⟨hz.1.1, mem_extChartAt_source z.1.1⟩, hz.1.1⟩).trans
        (tangentCoordChange_self hz.1.1))).symm).trans
      (chartFrame_eq_tangentCoordChange hz.1 v).symm
  refine ⟨bas.map A.symm, ?_, ?_, ?_⟩
  · rw [Basis.orientation_map, hbas, ← hAo]
    exact (_root_.Orientation.map (Fin planeRank) A).symm_apply_apply _
  · exact congrArg (slabDifferential g z) ((Basis.map_apply _ _ _).trans (hsymm _)).symm
  · exact congrArg (slabDifferential g z) ((Basis.map_apply _ _ _).trans (hsymm _)).symm

/-- A positive pair is independent. -/
theorem IsPositivePair.eq_zero {z : SlabBase S 0} {u w : hg.field.plane z}
    (huw : IsPositivePair o hg z u w) (s t : ℝ) (h : s • u + t • w = 0) : s = 0 ∧ t = 0 := by
  obtain ⟨bas, -, hu, hw⟩ := huw
  have h' : slabDifferential g z (s • bas planeFst + t • bas planeSnd) = 0 := by
    erw [map_add, map_smul, map_smul]
    rw [← hu, ← hw]
    exact congrArg Subtype.val h
  have h'' : s • bas planeFst + t • bas planeSnd = 0 :=
    hg.injective_slabDifferential z (h'.trans (map_zero _).symm)
  have e := fun k => congrArg (fun v => bas.repr v k) h''
  have e0 := e planeFst
  have e1 := e planeSnd
  have hne : planeFst ≠ planeSnd := fun h => by simpa [planeFst, planeSnd] using congrArg Fin.val h
  simp [Basis.repr_self, hne, hne.symm] at e0 e1
  exact ⟨e0, e1⟩

/-- The change between positive pairs has positive determinant. -/
theorem IsPositivePair.det_pos {z : SlabBase S 0} {u w u' w' : hg.field.plane z}
    (huw : IsPositivePair o hg z u w) (huw' : IsPositivePair o hg z u' w') (p q s t : ℝ)
    (h1 : u' = p • u + q • w) (h2 : w' = s • u + t • w) : 0 < p * t - q * s := by
  have hν : planeRank = 2 := finrank_euclideanSpace_fin
  obtain ⟨bas, hbas, hu, hw⟩ := huw
  obtain ⟨bas', hbas', hu', hw'⟩ := huw'
  have e1 : bas' planeFst = p • bas planeFst + q • bas planeSnd :=
      hg.injective_slabDifferential z (by
    rw [← hu', h1]
    erw [map_add, map_smul, map_smul]
    rw [← hu, ← hw]
    rfl)
  have e2 : bas' planeSnd = s • bas planeFst + t • bas planeSnd :=
      hg.injective_slabDifferential z (by
    rw [← hw', h2]
    erw [map_add, map_smul, map_smul]
    rw [← hu, ← hw]
    rfl)
  have hd : 0 < (bas.reindex (finCongr hν)).det (bas'.reindex (finCongr hν)) :=
    (Basis.orientation_eq_iff_det_pos _ _).1 (by
      rw [Basis.orientation_reindex, Basis.orientation_reindex, hbas, hbas'])
  rw [Basis.det_apply, Matrix.det_fin_two] at hd
  have h0 : (finCongr hν).symm (0 : Fin 2) = planeFst := Fin.ext rfl
  have h1' : (finCongr hν).symm (1 : Fin 2) = planeSnd := Fin.ext rfl
  have hne : planeFst ≠ planeSnd := fun h => by simpa [planeFst, planeSnd] using congrArg Fin.val h
  simp only [Basis.toMatrix_apply, Basis.reindex_apply, h0, h1', e1, e2, map_add, map_smul] at hd
  simpa [Finsupp.single_apply, Fin.ext_iff, planeFst, planeSnd, mul_comm] using hd

/-- A complex structure on a plane pulled back by an injective map which pairs positive pairs
positively turns vectors in the positive sense. -/
theorem exists_isPositivePair_complex {z : SlabBase S 0} {L : hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hL : Injective L) {J' : hg.field.plane z →ₗ[ℝ] hg.field.plane z}
    (hJ' : ∀ v, L (J' v) = complexJ (L v))
    (hpair : ∀ u w, IsPositivePair o hg z u w → 0 < coordDot (complexJ (L u)) (L w)) :
    ∃ u, IsPositivePair o hg z u (J' u) := by
  have hν : planeRank = 2 := finrank_euclideanSpace_fin
  have hJ'2 : ∀ v, J' (J' v) = -v := fun v => hL (by
    rw [hJ', hJ', complexJ_complexJ, map_neg])
  obtain ⟨u, hu0⟩ := PlaneField.exists_ne_zero (P := hg.field) z
  obtain ⟨x, hxd⟩ : ∃ x : TangentSpace (𝓡∂ 2) z.1.1,
      (u : (Fin n → ℝ) × (Fin 1 → ℝ)) = slabDifferential g z x := by
    obtain ⟨_, x, rfl⟩ := u
    exact ⟨x, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y : TangentSpace (𝓡∂ 2) z.1.1,
      (J' u : (Fin n → ℝ) × (Fin 1 → ℝ)) = slabDifferential g z y := by
    obtain ⟨x, hx⟩ := (J' u).2
    exact ⟨x, hx.symm⟩
  have hdot : 0 < coordDot (complexJ (L u)) (L (J' u)) := by
    rw [hJ', coordDot_complexJ]
    exact coordDot_self_pos fun h => hu0 (hL (h.trans (map_zero _).symm))
  have hli : LinearIndependent ℝ (fun k : Fin planeRank => if k = planeFst then x else y) := by
    rw [← linearIndependent_equiv (finCongr hν).symm]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_two, Function.comp_apply] at hc
    have hc' : c 0 • x + c 1 • y = 0 := by
      simpa [planeFst, Fin.ext_iff] using hc
    have h2 : c 0 • u + c 1 • J' u = 0 := Subtype.ext (by
      show c 0 • (u : (Fin n → ℝ) × (Fin 1 → ℝ)) + c 1 • (J' u : _ × _) = 0
      rw [hxd, hyd]
      erw [← map_smul, ← map_smul, ← map_add]
      exact (congrArg _ hc').trans (map_zero _))
    have h3 := congrArg J' h2
    rw [map_add, map_smul, map_smul, hJ'2, map_zero] at h3
    have h4 : (c 0 * c 0 + c 1 * c 1) • u = 0 := by
      linear_combination (norm := module) c 0 • h2 - c 1 • h3
    have h5 := mul_self_add_mul_self_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hu0)
    exact Fin.forall_fin_two.2 h5
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) z.1.1) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  have : Nonempty (Fin planeRank) := ⟨planeFst⟩
  let bas : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) z.1.1) :=
    basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
  have hbv : bas planeFst = x ∧ bas planeSnd = y :=
    ⟨(congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) planeFst).trans (if_pos rfl),
      (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) planeSnd).trans
          (if_neg fun h => by
        simpa [planeFst, planeSnd] using congrArg Fin.val h)⟩
  refine ⟨u, bas, by_contra fun hne => ?_, hbv.1.symm ▸ hxd, hbv.2.symm ▸ hyd⟩
  -- the other sign would make the pairing negative
  have hneg : bas.orientation = -o.toFun z.1.1 :=
    (bas.orientation_ne_iff_eq_neg (o.toFun z.1.1)).1 (Ne.symm hne) |> fun h => by
      rw [h]; exact (neg_neg bas.orientation).symm
  let flip := bas.unitsSMul fun k => if k = planeFst then 1 else -1
  have hflip : flip.orientation = o.toFun z.1.1 := by
    rw [Basis.orientation_unitsSMul, hneg]
    rw [Finset.prod_eq_single planeSnd (fun k _ hk => by
      have : k = planeFst := Fin.ext (by
        have := k.isLt
        have h1 : k.1 ≠ 1 := fun h => hk (Fin.ext h)
        show k.1 = 0
        omega)
      simp [this]) (by simp)]
    simp [planeFst, planeSnd, Module.Ray.units_smul_of_neg]
    exact neg_neg (o.toFun z.1.1)
  have hflipv : flip planeFst = x ∧ flip planeSnd = -y := by
    simp [flip, Basis.unitsSMul_apply, hbv.1, hbv.2, show planeSnd ≠ planeFst from
      fun h => by simpa [planeFst, planeSnd] using congrArg Fin.val h]
  have hlt := hpair u (-J' u) ⟨flip, hflip, hflipv.1.symm ▸ hxd, by
    rw [hflipv.2]
    exact (congrArg Neg.neg hyd).trans (map_neg _ _).symm⟩
  rw [map_neg, map_neg] at hlt
  linarith

variable [CompactSpace S] [T2Space S]

/-- Cut-offs inside an open set around the boundary, the second within where the first is one,
and both one on a smaller neighbourhood of the boundary. -/
theorem exists_cutoffs {U : Set S} (hU : IsOpen U) (hbU : (𝓡∂ 2).boundary S ⊆ U) :
    ∃ (V U₁ : Set S) (χ₁ χ₂ : SlabBase S 0 → ℝ), closure V ⊆ U ∧ IsOpen U₁ ∧
      (𝓡∂ 2).boundary S ⊆ U₁ ∧ U₁ ⊆ U ∧ Continuous χ₁ ∧ Continuous χ₂ ∧
      (∀ z, z.1.1 ∉ V → χ₁ z = 0) ∧ (∀ z, z.1.1 ∉ V → χ₂ z = 0) ∧
      (∀ z, χ₁ z ≠ 0 → z.1.1 ∈ U) ∧ (∀ z, χ₂ z ≠ 0 → χ₁ z = 1) ∧
        ∀ z : SlabBase S 0, z.1.1 ∈ U₁ → χ₂ z = 1 := by
  have hbd : IsClosed ((𝓡∂ 2).boundary S) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)
  obtain ⟨V, hVo, hbV, hVU⟩ := normal_exists_closure_subset hbd hU hbU
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl hbd
    (disjoint_left.2 fun x hx hx' => hx (hbV hx'))
  let χ₁ : SlabBase S 0 → ℝ := fun z => max 0 (min 1 (4 * φ z.1.1))
  let χ₂ : SlabBase S 0 → ℝ := fun z => max 0 (min 1 (4 * φ z.1.1 - 2))
  have hφc : Continuous fun z : SlabBase S 0 => φ z.1.1 :=
    φ.continuous.comp (continuous_subtype_val.comp continuous_fst)
  have hχ₁c : Continuous χ₁ :=
    continuous_const.max (continuous_const.min (continuous_const.mul hφc))
  have hχ₂c : Continuous χ₂ :=
    continuous_const.max (continuous_const.min ((continuous_const.mul hφc).sub continuous_const))
  have hχ₁U : ∀ z, χ₁ z ≠ 0 → z.1.1 ∈ U := fun z hz => hVU (subset_closure (by_contra fun h => hz
    (by simp [χ₁, show φ z.1.1 = 0 from hφ0 h])))
  have hχ₂₁ : ∀ z, χ₂ z ≠ 0 → χ₁ z = 1 := fun z hz => by
    have : 2 < 4 * φ z.1.1 := by
      by_contra h
      exact hz (max_eq_left (le_trans (min_le_right _ _) (by linarith [not_lt.1 h])))
    simp only [χ₁]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  refine ⟨V, φ ⁻¹' Ioi (3 / 4), χ₁, χ₂, hVU, isOpen_Ioi.preimage φ.continuous,
    fun x hx => show (3 / 4 : ℝ) < φ x by rw [show φ x = 1 from hφ1 hx]; norm_num,
    fun x hx => hVU (subset_closure (by_contra fun h => by
      rw [mem_preimage, show φ x = 0 from hφ0 h] at hx
      exact absurd hx (by norm_num))), hχ₁c, hχ₂c,
    fun z hz => by simp [χ₁, show φ z.1.1 = 0 from hφ0 hz],
    fun z hz => by simp [χ₂, show φ z.1.1 = 0 from hφ0 hz], hχ₁U, hχ₂₁, fun z hz => ?_⟩
  have h34 : (3 / 4 : ℝ) < φ z.1.1 := hz
  simp only [χ₂]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

omit [CompactSpace S] [T2Space S] in
/-- A multiple of the block embedding is a continuous homomorphism of the planes. -/
theorem isContinuousHom_smul_blockEmbedding {χ : SlabBase S 0 → ℝ} (hχ : Continuous χ) :
    hg.field.IsContinuousHom fun z => χ z • (blockEmbedding 0 ∘ₗ (hg.field.plane z).subtype) :=
  IsFinitary.smul
    (hχ.comp (continuous_fst.comp continuous_subtype_val)) ⟨fun k =>
      ((Finsupp.lapply k ∘ₗ blockEmbedding (W := (Fin n → ℝ) × (Fin 1 → ℝ))
        0).continuous_of_finiteDimensional).comp (continuous_snd.comp continuous_subtype_val),
      fun x => ⟨2 * (0 * Module.finrank ℝ ((Fin n → ℝ) × (Fin 1 → ℝ)) +
        Module.finrank ℝ ((Fin n → ℝ) × (Fin 1 → ℝ))), Eventually.of_forall fun y k hk =>
          Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => by
            have := j.isLt
            simp only at hj
            omega⟩⟩

variable {M : Set (Total r 1 0)}
  {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre} {U : Set S}
  {Γ : S → (Fin r → ℝ) × (Fin 1 → ℝ)}

omit [CompactSpace S] [T2Space S] in
/-- Where the orientation of a family is given by pairing tangent vectors of the surface, these
map into the vertical spaces of the family. -/
theorem mem_verticalSpace_of_pairing
    (hΓo : ∀ z ∈ U, ∀ bas : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) z),
      bas.orientation = o.toFun z → ∀ i j : Fin planeRank, i.1 = 0 → j.1 = 1 →
        ∃ (hy : ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0) ∈ M)
          (hu : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z (bas i) ∈
            verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0))
          (hw : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z (bas j) ∈
            verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0)),
          0 < coordDot (complexJ (vec (f ⟨(_, _), hy, hu⟩).snd))
            (vec (f ⟨(_, _), hy, hw⟩).snd))
    {z : S} (hz : z ∈ U) : ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0) ∈ M ∧
      ∀ w, mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z w ∈
        verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0) := by
  have hν : planeRank = 2 := finrank_euclideanSpace_fin
  obtain ⟨bas, hbas⟩ := exists_positiveBasis o z
  refine ⟨(hΓo z hz bas hbas planeFst planeSnd rfl rfl).1, fun w => ?_⟩
  obtain ⟨-, hu, hw, -⟩ := hΓo z hz bas hbas planeFst planeSnd rfl rfl
  rw [← bas.sum_repr w, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have := k.isLt
  rcases Nat.lt_or_ge k.1 1 with hk | hk
  · rwa [show k = planeFst from Fin.ext (show k.1 = 0 by omega)]
  · rwa [show k = planeSnd from Fin.ext (show k.1 = 1 by omega)]

/-- The structure of the family, on the planes over the open set where the embedding is the
padded map into it: injective, continuous when cut off, closed under the complex structure, with
values of the structure of the family, and pairing positive pairs positively. -/
theorem exists_planeHom (hf : IsBundleMap ComplexModel M f)
    (hdim : ∀ x : M, finrank ℝ (verticalSpace M x.1) = 2) (hU : IsOpen U)
    (hΓ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ Γ U)
    (hΓi : ∀ z ∈ U, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z))
    (hΓo : ∀ z ∈ U, ∀ bas : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) z),
      bas.orientation = o.toFun z → ∀ i j : Fin planeRank, i.1 = 0 → j.1 = 1 →
        ∃ (hy : ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0) ∈ M)
          (hu : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z (bas i) ∈
            verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0))
          (hw : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z (bas j) ∈
            verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0)),
          0 < coordDot (complexJ (vec (f ⟨(_, _), hy, hu⟩).snd))
            (vec (f ⟨(_, _), hy, hw⟩).snd))
    (hrn : r ≤ n) (hg : IsSlabEmbedding a b g)
    (hgΓ : ∀ x ∈ U, ∀ s, g x s = padTo r n ((Γ x).1, (Γ x).2 0)) :
    ∃ Lbar : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ),
      (∀ {V : Set S}, closure V ⊆ U → ∀ {χ : SlabBase S 0 → ℝ}, Continuous χ →
        (∀ z, z.1.1 ∉ V → χ z = 0) → hg.field.IsContinuousHom fun z => χ z • Lbar z) ∧
      ∀ z : SlabBase S 0, z.1.1 ∈ U → Injective (Lbar z) ∧
        (∀ v, complexJ (Lbar z v) ∈ LinearMap.range (Lbar z)) ∧
        (∀ v : hg.field.plane z, ∃ q : verticalBundle M,
          q.1.1 = ((Γ z.1.1).1, (Γ z.1.1).2, ExtSimplex.vertex 0) ∧
          padCoords r n q.1.2 = (v : (Fin n → ℝ) × (Fin 1 → ℝ)) ∧ Lbar z v = vec (f q).snd) ∧
        ∀ u w, IsPositivePair o hg z u w → 0 < coordDot (complexJ (Lbar z u)) (Lbar z w) := by
  classical
  let pr := cutCoords (n := n) hrn
  let pad := padCoords r n
  have hpr : ∀ v, pr (pad v) = v := cutCoords_padCoords hrn
  have hdiff := slabDifferential_eq_padCoords hU hΓ hgΓ
  have hbase : Continuous fun x : hg.field.Point => x.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hMem : ∀ z ∈ U, ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0) ∈ M := fun z hz =>
    (mem_verticalSpace_of_pairing hΓo hz).1
  have hVert := fun z (hz : z ∈ U) => (mem_verticalSpace_of_pairing hΓo hz).2
  have hPlane : ∀ z : SlabBase S 0, ∀ v : hg.field.plane z, z.1.1 ∈ U → ∃ w,
      pr v = mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z.1.1 w ∧
        (v : (Fin n → ℝ) × (Fin 1 → ℝ)) = slabDifferential g z w := by
    rintro z ⟨v, w, rfl⟩ hz
    refine ⟨w, ?_, rfl⟩
    show pr (slabDifferential g z w) = _
    exact (congrArg pr (hdiff z hz w)).trans (hpr _)
  -- the given structure, on the planes over the open set
  obtain ⟨line, LM, hLM⟩ := exists_linear_of_bundleMap hf
  let pt : ∀ z : SlabBase S 0, z.1.1 ∈ U → M := fun z hz => ⟨_, hMem _ hz⟩
  have hmem : ∀ z : SlabBase S 0, ∀ hz : z.1.1 ∈ U, ∀ v : hg.field.plane z,
      pr v ∈ verticalSpace M (pt z hz).1 := fun z hz v => by
    obtain ⟨w, hw, -⟩ := hPlane z v hz
    rw [hw]
    exact hVert _ hz w
  let P : ∀ (z : SlabBase S 0) (hz : z.1.1 ∈ U),
      hg.field.plane z →ₗ[ℝ] verticalSpace M (pt z hz).1 := fun z hz =>
    (pr.toLinearMap ∘ₗ (hg.field.plane z).subtype).codRestrict _ (hmem z hz)
  have hP : ∀ z hz, Bijective (P z hz) := fun z hz => by
    have hi : Injective (P z hz) := (injective_iff_map_eq_zero _).2 fun v hv => by
      obtain ⟨w, hw, hv'⟩ := hPlane z v hz
      have h0 : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z.1.1 w = 0 :=
        hw.symm.trans (congrArg Subtype.val hv)
      have : w = 0 := hΓi _ hz (h0.trans (map_zero _).symm)
      exact Subtype.ext ((hv'.trans (congrArg (slabDifferential g z) this)).trans (map_zero _))
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((PlaneField.finrank_plane z).trans (hdim (pt z hz)).symm)).1 hi⟩
  let Lbar : ∀ z : SlabBase S 0, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ) := fun z =>
    if hz : z.1.1 ∈ U then LM (pt z hz) ∘ₗ P z hz else 0
  have hLbar : ∀ z (hz : z.1.1 ∈ U), Lbar z = LM (pt z hz) ∘ₗ P z hz := fun z hz => dif_pos hz
  have hLinj : ∀ z : SlabBase S 0, z.1.1 ∈ U → Injective (Lbar z) := fun z hz => by
    rw [hLbar z hz]
    exact (hLM _).1.comp (hP z hz).1
  refine ⟨Lbar, fun {V} hVU => ?_, fun z hzU => ⟨hLinj z hzU, fun v => ?_, fun v => ?_, ?_⟩⟩
  · intro χ hχ hχ0
    refine isFinitary_of_forall_exists_open fun x => ?_
    by_cases hx : x.1.1.1.1 ∈ U
    · let O : Set hg.field.Point := {x | x.1.1.1.1 ∈ U}
      have hO : IsOpen O :=
        hU.preimage (continuous_subtype_val.comp (continuous_fst.comp hbase))
      refine ⟨O, hO, hx, ?_⟩
      let B : Set (SlabBase S 0) := {z | z.1.1 ∈ U}
      have hBo : IsOpen B := hU.preimage (continuous_subtype_val.comp continuous_fst)
      have : LocallyCompactSpace B := hBo.locallyCompactSpace
      let Φ : O → verticalBundle M := fun x =>
        ⟨((pt x.1.1.1 x.2).1, pr x.1.1.2), (pt x.1.1.1 x.2).2,
          hmem x.1.1.1 x.2 (hg.field.vector x.1)⟩
      have hΓc : Continuous fun x : O => Γ x.1.1.1.1.1 :=
        hΓ.continuousOn.comp_continuous ((continuous_subtype_val.comp
          (continuous_fst.comp hbase)).comp continuous_subtype_val) fun x => x.2
      have hΦ : Continuous Φ := (((continuous_fst.comp hΓc).prodMk
        ((continuous_snd.comp hΓc).prodMk continuous_const)).prodMk (pr.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val))).subtype_mk _
      have h := isFinitary_vec (B := B)
        (pr := fun x : O => (⟨x.1.1.1, x.2⟩ : B))
        ((hbase.comp continuous_subtype_val).subtype_mk _)
        (s := fun z : B => (⟨hg.field.point z.1 0, z.2⟩ : O))
        (((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _)
        (hf.1.comp hΦ) (fun x =>
            ((hLM (pt x.1.1.1 x.2)).2.2 (P _ x.2 (hg.field.vector x.1))).1.trans
          ((hLM (pt x.1.1.1 x.2)).2.2
              (P _ x.2 (hg.field.vector (hg.field.point x.1.1.1 0)))).1.symm)
      refine IsFinitary.congr_local fun _ => ⟨_,
        IsFinitary.smul (hχ.comp (hbase.comp continuous_subtype_val)) h,
        Eventually.of_forall fun x => Eq.symm ?_⟩
      show χ x.1.1.1 • vec (f (Φ x)).snd = χ x.1.1.1 • Lbar x.1.1.1 (hg.field.vector x.1)
      rw [hLbar x.1.1.1 x.2]
      exact congrArg (χ x.1.1.1 • ·)
        ((hLM (pt x.1.1.1 x.2)).2.2 (P _ x.2 (hg.field.vector x.1))).2
    · refine ⟨{x | x.1.1.1.1 ∈ (closure V)ᶜ}, isClosed_closure.isOpen_compl.preimage
        (continuous_subtype_val.comp (continuous_fst.comp hbase)), fun h => hx (hVU h), ?_⟩
      refine IsFinitary.congr_local fun _ =>
        ⟨_, IsFinitary.const 0, Eventually.of_forall fun y => Eq.symm ?_⟩
      show (0 : ℕ →₀ ℝ) = χ y.1.1.1 • Lbar y.1.1.1 (hg.field.vector y.1)
      rw [hχ0 _ fun h => y.2 (subset_closure h), zero_smul]
  · rw [hLbar z hzU]
    obtain ⟨w, hw⟩ := (hLM _).2.1 (P z hzU v)
    obtain ⟨u, rfl⟩ := (hP z hzU).2 w
    exact ⟨u, hw⟩
  · refine ⟨⟨((pt z hzU).1, pr v), (pt z hzU).2, hmem z hzU v⟩, rfl, ?_, ?_⟩
    · obtain ⟨w, hw, hw'⟩ := hPlane z v hzU
      exact (congrArg pad hw).trans ((hdiff _ hzU w).symm.trans hw'.symm)
    · rw [hLbar z hzU]
      exact ((hLM (pt z hzU)).2.2 (P z hzU v)).2.symm
  · rintro u w ⟨bas, hbas, hu, hw⟩
    obtain ⟨hy₀, hu₁, hw₁, hlt⟩ := hΓo z.1.1 hzU bas hbas planeFst planeSnd rfl rfl
    have e : ∀ (v : hg.field.plane z) k, (v : (Fin n → ℝ) × (Fin 1 → ℝ)) =
        slabDifferential g z (bas k) → ∀ h,
          vec (f ⟨(((Γ z.1.1).1, (Γ z.1.1).2, ExtSimplex.vertex 0),
          mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z.1.1 (bas k)), hy₀, h⟩).snd =
            Lbar z v := fun v k hv h => by
      rw [hLbar z hzU]
      refine Eq.trans ?_ ((hLM (pt z hzU)).2.2 (P z hzU v)).2
      refine congrArg (fun q => vec (f q).snd) (Subtype.ext (Prod.ext rfl ?_))
      show _ = pr v
      exact ((hpr _).symm.trans (congrArg pr (hdiff z hzU (bas k)).symm)).trans
        (congrArg pr hv.symm)
    rwa [e u planeFst hu hu₁, e w planeSnd hw hw₁] at hlt

/-- **A structure with given values near the boundary.** -/
theorem exists_slabStructure (o : Manifold.Orientation (𝓡∂ 2) S) {r : ℕ}
    {M : Set (Total r 1 0)} {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre}
    (hf : IsBundleMap ComplexModel M f) (hdim : ∀ x : M, finrank ℝ (verticalSpace M x.1) = 2)
    {U : Set S} (hU : IsOpen U) (hbU : (𝓡∂ 2).boundary S ⊆ U)
    {Γ : S → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hΓ : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ Γ U)
    (hΓi : ∀ z ∈ U, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z))
    (hΓo : ∀ z ∈ U, ∀ bas : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) z),
      bas.orientation = o.toFun z → ∀ i j : Fin planeRank, i.1 = 0 → j.1 = 1 →
        ∃ (hy : ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0) ∈ M)
          (hu : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z (bas i) ∈
            verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0))
          (hw : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) Γ z (bas j) ∈
            verticalSpace M ((Γ z).1, (Γ z).2, ExtSimplex.vertex 0)),
          0 < coordDot (complexJ (vec (f ⟨(_, _), hy, hu⟩).snd))
            (vec (f ⟨(_, _), hy, hw⟩).snd))
    (hrn : r ≤ n) {g : S → ExtSimplex 0 → (Fin n → ℝ) × ℝ} (hg : IsSlabEmbedding a b g)
    (hgΓ : ∀ x ∈ U, ∀ s, g x s = padTo r n ((Γ x).1, (Γ x).2 0)) :
    ∃ L : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ), hg.field.IsStructure L ∧
      ∃ U₁ : Set S, IsOpen U₁ ∧ (𝓡∂ 2).boundary S ⊆ U₁ ∧ U₁ ⊆ U ∧
        ∀ x : hg.field.Point, x.1.1.1.1 ∈ U₁ →
          ∃ q : verticalBundle M, q.1.1 = ((Γ x.1.1.1.1).1, (Γ x.1.1.1.1).2, ExtSimplex.vertex 0) ∧
            (fun i : Fin n => extendZero r q.1.2.1 i, q.1.2.2) = x.1.2 ∧
            L x.1.1 (hg.field.vector x) = vec (f q).snd := by
  classical
  obtain ⟨Lbar, hfin, hLbar⟩ := exists_planeHom hf hdim hU hΓ hΓi hΓo hrn hg hgΓ
  obtain ⟨V, U₁, χ₁, χ₂, hVU, hU₁, hbU₁, hU₁U, hχ₁c, hχ₂c, hχ₁0, hχ₂0, hχ₁U, hχ₂₁, hχ₂1⟩ :=
    exists_cutoffs hU hbU
  have hχ₂U : ∀ z, χ₂ z ≠ 0 → z.1.1 ∈ U := fun z hz =>
    hχ₁U z (by rw [hχ₂₁ z hz]; exact one_ne_zero)
  have hLinj : ∀ z : SlabBase S 0, z.1.1 ∈ U → Injective (Lbar z) := fun z hz => (hLbar z hz).1
  -- the metric
  let K₀ : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ) := fun z =>
    (1 - χ₁ z) • (blockEmbedding 0 ∘ₗ (hg.field.plane z).subtype)
  let K₁ : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ) := fun z => χ₁ z • Lbar z
  have hblock : ∀ v : (Fin n → ℝ) × (Fin 1 → ℝ), blockEmbedding 0 v = 0 → v = 0 := fun v h => by
    refine (Module.finBasis ℝ _).equivFun.map_eq_zero_iff.1 (funext fun j => ?_)
    exact ((blockEmbedding_slot 0 0 v j).trans (if_pos rfl)).symm.trans
      (DFunLike.congr_fun h _)
  have hK₀ : hg.field.IsContinuousHom K₀ :=
    isContinuousHom_smul_blockEmbedding (continuous_const.sub hχ₁c)
  have hK₁ : hg.field.IsContinuousHom K₁ := hfin hVU hχ₁c hχ₁0
  have hK : ∀ z v, K₀ z v = 0 → K₁ z v = 0 → v = 0 := fun z v h₀ h₁ => by
    by_cases h : χ₁ z = 1
    · refine hLinj z (hχ₁U z (by rw [h]; exact one_ne_zero)) (Eq.trans ?_ (map_zero _).symm)
      simpa [K₁, h] using h₁
    · exact Subtype.ext (hblock v.1 ((smul_eq_zero.1 h₀).resolve_left (sub_ne_zero.2 (Ne.symm h))))
  obtain ⟨J, hJc, hJ2, hJu⟩ := exists_rotation hK₀ hK₁ hK (IsPositivePair o hg)
    exists_positiveFrame (fun z _ _ h => h.eq_zero) fun z _ _ _ _ h h' => h.det_pos h'
  -- where the metric comes from the given structure the rotation is its complex structure
  have hJA : ∀ z, χ₁ z = 1 → ∀ v, Lbar z (J z v) = complexJ (Lbar z v) := by
    intro z hz1
    have hzU : z.1.1 ∈ U := hχ₁U z (by rw [hz1]; exact one_ne_zero)
    obtain ⟨hinj, hin, -, hpair⟩ := hLbar z hzU
    let e := LinearEquiv.ofInjective (Lbar z) (hLinj z hzU)
    let J' : hg.field.plane z →ₗ[ℝ] hg.field.plane z :=
      e.symm.toLinearMap ∘ₗ (complexJ ∘ₗ Lbar z).codRestrict _ hin
    have hJ' : ∀ v, Lbar z (J' v) = complexJ (Lbar z v) := fun v =>
      congrArg Subtype.val (e.apply_symm_apply ⟨_, hin v⟩)
    have hm : ∀ u w, planeMetric K₀ K₁ z u w = coordDot (Lbar z u) (Lbar z w) := fun u w => by
      simp [planeMetric_apply, K₀, K₁, hz1]
    have hJ'2 : ∀ v, J' (J' v) = -v := fun v => hLinj z hzU (by
      rw [hJ', hJ', complexJ_complexJ, map_neg])
    have hJJ : J z = J' := hJu z J' hJ'2
      (fun v => by rw [hm, hm, hJ', coordDot_complexJ])
      (fun v => by rw [hm, hJ', coordDot_self_complexJ])
      (exists_isPositivePair_complex hinj hJ' hpair)
    intro v
    rw [hJJ, hJ']
  -- the structure
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have : SecondCountableTopology (SlabBase S 0) :=
    inferInstanceAs (SecondCountableTopology (↥((𝓡∂ 2).boundary S)ᶜ × ExtSimplex 0))
  obtain ⟨L, hL, -, hLρ⟩ := PlaneField.exists_isStructure hJc hJ2 (hfin hVU hχ₂c hχ₂0)
    (fun z v => by
      show χ₂ z • Lbar z (J z v) = complexJ (χ₂ z • Lbar z v)
      rw [map_smul]
      by_cases h : χ₂ z = 0
      · rw [h, zero_smul, zero_smul]
      · rw [hJA z (hχ₂₁ z h)])
    (ρ := fun z => 1 - χ₂ z) (continuous_const.sub hχ₂c)
    (fun z hz => by
      have h1 : χ₂ z = 1 := (sub_eq_zero.1 hz).symm
      obtain ⟨v, hv⟩ := PlaneField.exists_ne_zero (P := hg.field) z
      refine ⟨v, fun h => hv (hLinj z (hχ₂U z (by rw [h1]; exact one_ne_zero))
        (Eq.trans ?_ (map_zero _).symm))⟩
      simpa [h1] using h)
  refine ⟨L, hL, U₁, hU₁, hbU₁, hU₁U, fun x hx => ?_⟩
  have h1 : χ₂ x.1.1 = 1 := hχ₂1 _ hx
  obtain ⟨q, hq, hqv, hqL⟩ := (hLbar _ (hU₁U hx)).2.2.1 (hg.field.vector x)
  refine ⟨q, hq, hqv, ?_⟩
  rw [hLρ _ (by rw [h1, sub_self]), h1, one_smul, hqL]

end StableMappingClass.HomSpaces
