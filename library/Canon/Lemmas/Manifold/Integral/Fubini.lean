/-
Fubini's theorem for integrals of differential forms on products of compact manifolds.
-/
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Manifold.Integral
import Canon.Manifold.Orientation.Prod

/-!
# Fubini's theorem for forms on products

The integral of a form of top degree `γ` on the product of two compact oriented manifolds is an
iterated integral: evaluate `γ` on a frame `v` at `x` of the first factor followed by frames of
the second, integrate the resulting form over the second factor, and integrate over the first
the form whose value on `v` is the result.  In particular the integral of the exterior product
of pull-backs is the product of the integrals.

* `Manifold.frameSign_prod`: the sign of a concatenated frame is the product of the signs.
* `Manifold.integral_prod_eq_integral_integral`, `Manifold.integral_prod_eq_integral_integral_swap`:
  Fubini's theorem in both orders.
* `Manifold.integral_prod_eq_mul`: the case of an exterior product.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

/-- A basis has sign `-1` for the reverse of its orientation. -/
theorem frameSign_neg_orientation_basis {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℝ V) : frameSign (-b.orientation) b = -1 :=
  frameSign_basis_of_ne (Ray.ne_neg_self _)

/-- The sign of a basis of the first factor followed by a basis of the second, for the product
orientation, is the product of the signs. -/
theorem frameSign_prod {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (o : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    (o' : _root_.Orientation ℝ W (Fin (finrank ℝ W)))
    (b : Basis (Fin (finrank ℝ V)) ℝ V) (b' : Basis (Fin (finrank ℝ W)) ℝ W) :
    frameSign (_root_.Orientation.prod o o')
        ⇑((b.prod b').reindex (_root_.Orientation.finSumFinrankEquiv ℝ V W)) =
      frameSign o b * frameSign o' b' := by
  rcases b.orientation_eq_or_eq_neg o with h | h <;>
    rcases b'.orientation_eq_or_eq_neg o' with h' | h' <;> subst h h' <;>
    simp only [_root_.Orientation.prod_neg_left, _root_.Orientation.prod_neg_right,
      _root_.Orientation.neg_neg_eq, _root_.Orientation.prod_basis_orientation,
      frameSign_neg_orientation_basis, frameSign_basis_of_eq rfl] <;>
    norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- The frame of `M × N` made of a family of tangent vectors of `M` followed by one of `N`. -/
def concatFrame {x : M} {y : N} (v : Fin (finrank ℝ E) → TangentSpace I x)
    (w : Fin (finrank ℝ F) → TangentSpace J y) :
    Fin (finrank ℝ (E × F)) → TangentSpace (I.prod J) (x, y) :=
  fun i => Sum.elim (fun a => ((v a, 0) : E × F)) (fun c => ((0, w c) : E × F))
    ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm i)

/-- The basis of `E × F` made of the chosen basis of `E` followed by that of `F`. -/
def prodModelBasis (E F : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] :
    Basis (Fin (finrank ℝ (E × F))) ℝ (E × F) :=
  ((finBasis ℝ E).prod (finBasis ℝ F)).reindex (_root_.Orientation.finSumFinrankEquiv ℝ E F)

/-- The frame of the product chart is the frame of the first chart followed by that of the
second. -/
theorem tangentCoordChange_prodModelBasis {c x : M} {c' y : N}
    (hx : x ∈ (extChartAt I c).source) (hy : y ∈ (extChartAt J c').source) :
    (fun i => (tangentCoordChange (I.prod J) (c, c') (x, y) (x, y) (prodModelBasis E F i) :
      TangentSpace (I.prod J) (x, y))) =
      concatFrame (chartFrame I c x) (chartFrame J c' y) := by
  funext i
  rw [tangentCoordChange_prod (p := (c, c')) (q := (x, y)) (z := (x, y))
    ⟨hx, mem_extChartAt_source (I := I) x⟩ ⟨hy, mem_extChartAt_source (I := J) y⟩]
  simp only [prodModelBasis, concatFrame, Basis.reindex_apply]
  rcases (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm i with a | a <;>
    · simp [chartFrame]
      rfl

/-- The sign of the frame of a product chart is the product of the signs of the factors. -/
theorem frameSign_prodFrame_chartFrame (o : Orientation I M) (o' : Orientation J N) {c x : M}
    {c' y : N} (hx : x ∈ (extChartAt I c).source) (hy : y ∈ (extChartAt J c').source) :
    frameSign ((o.prod o').toFun (x, y)) (concatFrame (chartFrame I c x) (chartFrame J c' y)) =
      frameSign (o.toFun x) (chartFrame I c x) * frameSign (o'.toFun y) (chartFrame J c' y) := by
  let A : E ≃ₗ[ℝ] E := LinearMap.equivOfDetNeZero (tangentCoordChange I c x x : E →ₗ[ℝ] E)
    (det_tangentCoordChange_ne_zero' I hx (mem_extChartAt_source (I := I) x))
  let A' : F ≃ₗ[ℝ] F := LinearMap.equivOfDetNeZero (tangentCoordChange J c' y y : F →ₗ[ℝ] F)
    (det_tangentCoordChange_ne_zero' J hy (mem_extChartAt_source (I := J) y))
  let b : Basis (Fin (finrank ℝ E)) ℝ E := (finBasis ℝ E).map A
  let b' : Basis (Fin (finrank ℝ F)) ℝ F := (finBasis ℝ F).map A'
  have hb : concatFrame (chartFrame I c x) (chartFrame J c' y) =
      ⇑((b.prod b').reindex (_root_.Orientation.finSumFinrankEquiv ℝ E F)) := by
    funext i
    simp only [concatFrame, Basis.reindex_apply]
    rcases (_root_.Orientation.finSumFinrankEquiv ℝ E F).symm i with a | a <;>
      · simp [b, b', A, A', chartFrame]
        rfl
  rw [hb]
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace J y) := inferInstanceAs (FiniteDimensional ℝ F)
  exact frameSign_prod (V := TangentSpace I x) (W := TangentSpace J y) (o.toFun x) (o'.toFun y)
    b b'

variable {k l m : ℕ}
  {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
  {β : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] ℝ}
  {γ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] ℝ}

/-- A form on `M × N` which on a frame of `M` followed by one of `N` is the product of forms
continuous in charts is continuous in charts. -/
theorem continuousInCharts_of_prod (hk : k = finrank ℝ E) (hl : l = finrank ℝ F)
    (hm : m = finrank ℝ (E × F)) (hα : ContinuousInCharts I α) (hβ : ContinuousInCharts J β)
    (hγ : ∀ (x : M) (y : N) (v : Fin (finrank ℝ E) → TangentSpace I x)
      (w : Fin (finrank ℝ F) → TangentSpace J y),
      γ (x, y) (fun i => concatFrame v w (Fin.cast hm i)) =
        α x (fun i => v (Fin.cast hk i)) * β y (fun i => w (Fin.cast hl i))) :
    ContinuousInCharts (I.prod J) γ := by
  subst hk hl hm
  rintro ⟨c, c'⟩ v
  have hsrc : (extChartAt (I.prod J) (c, c')).source =
      (extChartAt I c).source ×ˢ (extChartAt J c').source := by
    rw [extChartAt_prod]; rfl
  rw [hsrc]
  refine ContinuousOn.congr (f := fun p => (prodModelBasis E F).det v *
    (α p.1 (chartFrame I c p.1) * β p.2 (chartFrame J c' p.2))) ?_ ?_
  · exact continuousOn_const.mul
      (((hα c (finBasis ℝ E)).comp continuousOn_fst fun p hp => hp.1).mul
        ((hβ c' (finBasis ℝ F)).comp continuousOn_snd fun p hp => hp.2))
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    let T : (E × F) →ₗ[ℝ] (E × F) := tangentCoordChange (I.prod J) (c, c') (x, y) (x, y)
    let g : (E × F) [⋀^Fin (finrank ℝ (E × F))]→ₗ[ℝ] ℝ :=
      ((γ (x, y)).toAlternatingMap : (E × F) [⋀^Fin (finrank ℝ (E × F))]→ₗ[ℝ] ℝ).compLinearMap T
    refine (alternatingMap_eq_det_smul (prodModelBasis E F) g v).trans ?_
    show _ • γ (x, y) (fun i => tangentCoordChange (I.prod J) (c, c') (x, y) (x, y)
      (prodModelBasis E F i)) = _
    rw [tangentCoordChange_prodModelBasis hx hy, smul_eq_mul]
    congr 1
    exact hγ x y _ _

/-- The product of two partitions of unity on compact spaces. -/
def prodPartition {ι ι' X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (ρ : PartitionOfUnity ι X) (ρ' : PartitionOfUnity ι' Y) :
    PartitionOfUnity (ι × ι') (X × Y) where
  toFun i := ⟨fun p => ρ i.1 p.1 * ρ' i.2 p.2, by fun_prop⟩
  locallyFinite' p :=
    ⟨univ, Filter.univ_mem, (ρ.locallyFinite.finite_nonempty_of_compact.prod
      ρ'.locallyFinite.finite_nonempty_of_compact).subset fun i hi => by
        obtain ⟨q, hq, -⟩ := hi
        exact ⟨⟨q.1, left_ne_zero_of_mul hq⟩, ⟨q.2, right_ne_zero_of_mul hq⟩⟩⟩
  nonneg' i p := mul_nonneg (ρ.nonneg i.1 p.1) (ρ'.nonneg i.2 p.2)
  sum_eq_one' p _ := by
    have h : HasFiniteSupport fun i : ι × ι' => ρ i.1 p.1 * ρ' i.2 p.2 :=
      ((ρ.locallyFinite.point_finite p.1).prod (ρ'.locallyFinite.point_finite p.2)).subset
        fun i hi => ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩
    show ∑ᶠ i : ι × ι', ρ i.1 p.1 * ρ' i.2 p.2 = 1
    rw [finsum_curry _ h]
    simp only
    have hin (a : ι) : ∑ᶠ c : ι', ρ a p.1 * ρ' c p.2 = ρ a p.1 := by
      rw [← mul_finsum, ρ'.sum_eq_one (mem_univ _),
        mul_one]
    rw [finsum_congr hin, ρ.sum_eq_one (mem_univ _)]
  sum_le_one' p := by
    have h : HasFiniteSupport fun i : ι × ι' => ρ i.1 p.1 * ρ' i.2 p.2 :=
      ((ρ.locallyFinite.point_finite p.1).prod (ρ'.locallyFinite.point_finite p.2)).subset
        fun i hi => ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩
    show ∑ᶠ i : ι × ι', ρ i.1 p.1 * ρ' i.2 p.2 ≤ 1
    rw [finsum_curry _ h]
    simp only
    have hin (a : ι) : ∑ᶠ c : ι', ρ a p.1 * ρ' c p.2 = ρ a p.1 := by
      rw [← mul_finsum, ρ'.sum_eq_one (mem_univ _),
        mul_one]
    rw [finsum_congr hin, ρ.sum_eq_one (mem_univ _)]

/-- The product of subordinate partitions of unity is subordinate to the product chart domains. -/
theorem prodPartition_isSubordinate [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N] :
    (prodPartition (chartPartition I M).1.toPartitionOfUnity
      (chartPartition J N).1.toPartitionOfUnity).IsSubordinate
        fun i : M × N => (extChartAt (I.prod J) i).source := by
  rintro ⟨c, c'⟩
  show tsupport _ ⊆ (extChartAt (I.prod J) (c, c')).source
  rw [extChartAt_prod]
  refine subset_trans ?_ (Set.prod_mono (chartPartition_isSubordinate I c)
    (chartPartition_isSubordinate J c'))
  refine closure_minimal (fun p hp => ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
    subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
    ((isClosed_tsupport _).prod (isClosed_tsupport _))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [T2Space M] in
/-- On a compact space only finitely many functions of a partition of unity are nonzero. -/
theorem finite_partition_ne_zero (ρ : PartitionOfUnity M M) : {c : M | ⇑(ρ c) ≠ 0}.Finite :=
  ρ.locallyFinite.finite_nonempty_of_compact.subset fun _ hc => support_nonempty_iff.2 hc

/-- The integral over a compact manifold through the charts of its partition of unity, as a
finite sum. -/
theorem integral_eq_sum_chartTerm (o' : Orientation J N)
    (β : (y : N) → TangentSpace J y [⋀^Fin (finrank ℝ F)]→L[ℝ] V) :
    integral J o' β = ∑ c ∈
        (finite_partition_ne_zero (chartPartition J N).1.toPartitionOfUnity).toFinset,
      ∫ z in (extChartAt J c).target,
        ((chartPartition J N).1 c ((extChartAt J c).symm z) *
          frameSign (o'.toFun ((extChartAt J c).symm z))
            (chartFrame J c ((extChartAt J c).symm z))) •
          β ((extChartAt J c).symm z) (chartFrame J c ((extChartAt J c).symm z))
          ∂(finBasis ℝ F).addHaar := by
  rw [integral, dif_pos rfl]
  refine finsum_eq_sum_of_support_subset _ fun c hc => ?_
  simp only [Finite.coe_toFinset, mem_ofPred_eq]
  intro h0
  refine hc (setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_)
  have : (chartPartition J N).1 c ((extChartAt J c).symm z) = 0 := congrFun h0 _
  rw [this, zero_mul, zero_smul]

/-- The integrand of the integral of a form of top degree on a product in the product of the
charts at `c` and `c'`, weighted by the product of the partitions of unity of the factors. -/
def prodChartTerm (o : Orientation I M) (o' : Orientation J N)
    (γ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin (finrank ℝ (E × F))]→L[ℝ] V)
    (c : M) (c' : N) (z : E × F) : V :=
  ((chartPartition I M).1 c ((extChartAt I c).symm z.1) *
      (chartPartition J N).1 c' ((extChartAt J c').symm z.2) *
      (frameSign (o.toFun ((extChartAt I c).symm z.1))
          (chartFrame I c ((extChartAt I c).symm z.1)) *
        frameSign (o'.toFun ((extChartAt J c').symm z.2))
          (chartFrame J c' ((extChartAt J c').symm z.2)))) •
    γ ((extChartAt I c).symm z.1, (extChartAt J c').symm z.2)
      (concatFrame (chartFrame I c ((extChartAt I c).symm z.1))
        (chartFrame J c' ((extChartAt J c').symm z.2)))

/-- The integral of a form of top degree continuous in charts on a product of compact oriented
manifolds through the products of the charts of the factors. -/
theorem integral_prod_eq_sum_prodChartTerm [CompleteSpace V] (o : Orientation I M)
    (o' : Orientation J N)
    {γ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin (finrank ℝ (E × F))]→L[ℝ] V}
    (hγc : ContinuousInCharts (I.prod J) γ) :
    (∀ c c', Integrable (prodChartTerm o o' γ c c')
      (((finBasis ℝ E).addHaar.restrict (extChartAt I c).target).prod
        ((finBasis ℝ F).addHaar.restrict (extChartAt J c').target))) ∧
    integral (I.prod J) (o.prod o') γ =
      ∑ c ∈ (finite_partition_ne_zero (chartPartition I M).1.toPartitionOfUnity).toFinset,
        ∑ c' ∈ (finite_partition_ne_zero (chartPartition J N).1.toPartitionOfUnity).toFinset,
          ∫ z, prodChartTerm o o' γ c c' z
            ∂(((finBasis ℝ E).addHaar.restrict (extChartAt I c).target).prod
              ((finBasis ℝ F).addHaar.restrict (extChartAt J c').target)) := by
  set ρ := (chartPartition I M).1 with hρ
  set ρ' := (chartPartition J N).1 with hρ'
  set S := (finite_partition_ne_zero ρ.toPartitionOfUnity).toFinset with hS
  set S' := (finite_partition_ne_zero ρ'.toPartitionOfUnity).toFinset with hS'
  set P := prodPartition ρ.toPartitionOfUnity ρ'.toPartitionOfUnity with hP
  set f : M → N → E × F → V := prodChartTerm o o' γ with hf
  have hμ : (prodModelBasis E F).addHaar = (finBasis ℝ E).addHaar.prod (finBasis ℝ F).addHaar := by
    rw [prodModelBasis, Basis.addHaar_reindex, Basis.prod_addHaar]
  have hcpt : IsCompact (closure {p | γ p ≠ 0}) := isClosed_closure.isCompact
  have htgt (c : M) (c' : N) : (extChartAt (I.prod J) (c, c')).target =
      (extChartAt I c).target ×ˢ (extChartAt J c').target := by
    rw [extChartAt_prod]; rfl
  -- the integrand in a product chart, in two forms
  have hkey (c : M) (c' : N) : ∀ z ∈ (extChartAt I c).target ×ˢ (extChartAt J c').target,
      (P (c, c') ((extChartAt (I.prod J) (c, c')).symm z) *
          chartJac (I.prod J) (c, c') ((extChartAt (I.prod J) (c, c')).symm z)) •
        formDensity (I.prod J) (o.prod o') γ rfl (prodModelBasis E F)
          ((extChartAt (I.prod J) (c, c')).symm z) = f c c' z := by
    intro z hz
    have hsymm : (extChartAt (I.prod J) (c, c')).symm z =
        ((extChartAt I c).symm z.1, (extChartAt J c').symm z.2) := by
      rw [extChartAt_prod]; rfl
    rw [hsymm]
    set x := (extChartAt I c).symm z.1 with hx'
    set y := (extChartAt J c').symm z.2 with hy'
    have hx : x ∈ (extChartAt I c).source := (extChartAt I c).map_target hz.1
    have hy : y ∈ (extChartAt J c').source := (extChartAt J c').map_target hz.2
    have h1 := frameSign_smul_apply_comp (I.prod J) (o.prod o') γ rfl (prodModelBasis E F) (x, y)
      (tangentCoordChange (I.prod J) (c, c') (x, y) (x, y) : E × F →ₗ[ℝ] E × F)
    simp only [ContinuousLinearMap.coe_coe, Fin.cast_refl, id_eq] at h1
    rw [tangentCoordChange_prodModelBasis hx hy, frameSign_prodFrame_chartFrame o o' hx hy] at h1
    rw [mul_smul, chartJac, ContinuousLinearMap.det, ← h1, ← mul_smul]
    rfl
  have hint (c : M) (c' : N) : IntegrableOn (f c c')
      ((extChartAt I c).target ×ˢ (extChartAt J c').target)
      ((finBasis ℝ E).addHaar.prod (finBasis ℝ F).addHaar) := by
    have h := integrableOn_chart (I.prod J) (prodModelBasis E F).addHaar
      (hasCompactSupport_formDensity (I.prod J) (o.prod o') hcpt rfl (prodModelBasis E F))
      (isContinuousDensity_formDensity (I.prod J) (o.prod o') hγc rfl (prodModelBasis E F))
      (c, c') (P (c, c')).continuous (prodPartition_isSubordinate (c, c'))
    rw [htgt, hμ] at h
    exact h.congr_fun (hkey c c')
      ((measurableSet_extChartAt_target I c).prod (measurableSet_extChartAt_target J c'))
  -- the integral over the product, through the product charts
  have hL : integral (I.prod J) (o.prod o') γ = ∑ c ∈ S, ∑ c' ∈ S',
      ∫ z in (extChartAt I c).target ×ˢ (extChartAt J c').target, f c c' z
        ∂((finBasis ℝ E).addHaar.prod (finBasis ℝ F).addHaar) := by
    have h1 : integral (I.prod J) (o.prod o') γ = chartSum (I.prod J) (o.prod o') γ rfl
        (prodModelBasis E F) (prodModelBasis E F).addHaar (fun i => ⇑(P i)) id := by
      rw [← chartSum_basis (I.prod J) (o.prod o') γ rfl (prodModelBasis E F)
        (finBasis ℝ (E × F))]
      refine Eq.trans ?_ (chartSum_eq_of_partition (I.prod J) (o.prod o') hγc hcpt rfl _
        (chartPartition (I.prod J) (M × N)).1.toPartitionOfUnity id
        (chartPartition_isSubordinate (I.prod J)) _ id prodPartition_isSubordinate)
      rw [integral, dif_pos rfl]
      rfl
    rw [h1, chartSum_eq_finsum_chartIntegral,
      finsum_eq_sum_of_support_subset _ (s := S ×ˢ S') ?_, Finset.sum_product]
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
      rw [← hμ, ← htgt]
      refine setIntegral_congr_fun (measurableSet_extChartAt_target _ _) fun z hz => ?_
      exact hkey c c' z (htgt c c' ▸ hz)
    · rintro ⟨c, c'⟩ hc
      simp only [Finset.coe_product, mem_prod, hS, hS', Finite.coe_toFinset, mem_ofPred_eq]
      constructor <;> intro h0 <;> refine hc (chartIntegral_eq_zero _ _ _ _ _ fun p => Or.inl ?_)
      · exact mul_eq_zero_of_left (congrFun h0 p.1) _
      · exact mul_eq_zero_of_right _ (congrFun h0 p.2)
  refine ⟨fun c c' => ?_, hL.trans ?_⟩
  · rw [Measure.prod_restrict]
    exact hint c c'
  · simp only [Measure.prod_restrict, hf]

/-- **Fubini's theorem.**  Let `γ` be a form of top degree continuous in charts on the product of
two compact oriented manifolds, let `β x v` be for each frame `v` at `x` the form on the second
factor obtained by putting `v` first, and `α` a form whose value on `v` is the integral of
`β x v`.  Then the integral of `γ` is the integral of `α`. -/
theorem integral_prod_eq_integral_integral [CompleteSpace V] (o : Orientation I M)
    (o' : Orientation J N) (hk : k = finrank ℝ E) (hl : l = finrank ℝ F)
    (hm : m = finrank ℝ (E × F))
    {γ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] V}
    (hγc : ContinuousInCharts (I.prod J) γ)
    {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    {β : (x : M) → (Fin (finrank ℝ E) → TangentSpace I x) →
      (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] V}
    (hβ : ∀ (x : M) (y : N) (v : Fin (finrank ℝ E) → TangentSpace I x)
      (w : Fin (finrank ℝ F) → TangentSpace J y),
      γ (x, y) (fun i => concatFrame v w (Fin.cast hm i)) =
        β x v y (fun i => w (Fin.cast hl i)))
    (hα : ∀ (x : M) (v : Fin (finrank ℝ E) → TangentSpace I x),
      α x (fun i => v (Fin.cast hk i)) = integral J o' (β x v)) :
    integral (I.prod J) (o.prod o') γ = integral I o α := by
  subst hk hl hm
  set ρ := (chartPartition I M).1 with hρ
  set ρ' := (chartPartition J N).1 with hρ'
  set S := (finite_partition_ne_zero ρ.toPartitionOfUnity).toFinset with hS
  set S' := (finite_partition_ne_zero ρ'.toPartitionOfUnity).toFinset with hS'
  obtain ⟨hint, hL⟩ := integral_prod_eq_sum_prodChartTerm o o' hγc
  rw [hL, integral_eq_sum_chartTerm o α, ← hρ, ← hS, ← hρ', ← hS']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun c' (_ : c' ∈ S') => integral_prod _ (hint c c')]
  rw [← integral_finsetSum S' fun c' _ => ?_]
  · refine setIntegral_congr_fun (measurableSet_extChartAt_target I c) fun z _ => ?_
    set x := (extChartAt I c).symm z with hx
    have hv := hα x (chartFrame I c x)
    simp only [Fin.cast_refl, id_eq] at hv
    rw [hv, integral_eq_sum_chartTerm o' (β x (chartFrame I c x)), ← hρ', ← hS', Finset.smul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← integral_smul]
    refine setIntegral_congr_fun (measurableSet_extChartAt_target J c') fun w _ => ?_
    have hw := hβ x ((extChartAt J c').symm w) (chartFrame I c x)
      (chartFrame J c' ((extChartAt J c').symm w))
    simp only [Fin.cast_refl, id_eq] at hw
    simp only [prodChartTerm, ← hx]
    rw [hw, smul_smul]
    congr 1
    show (ρ c x * ρ' c' _) * _ = _
    ring
  · exact (hint c c').integral_prod_left

/-- **Fubini's theorem**, the second factor first: let `β y w` be for each frame `w` at `y` of the
second factor the form on the first obtained by putting `w` last, and `α` a form whose value on
`w` is the integral of `β y w`.  Then the integral of `γ` is the integral of `α`. -/
theorem integral_prod_eq_integral_integral_swap [CompleteSpace V] (o : Orientation I M)
    (o' : Orientation J N) (hk : k = finrank ℝ E) (hl : l = finrank ℝ F)
    (hm : m = finrank ℝ (E × F))
    {γ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin m]→L[ℝ] V}
    (hγc : ContinuousInCharts (I.prod J) γ)
    {α : (y : N) → TangentSpace J y [⋀^Fin l]→L[ℝ] V}
    {β : (y : N) → (Fin (finrank ℝ F) → TangentSpace J y) →
      (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hβ : ∀ (x : M) (y : N) (v : Fin (finrank ℝ E) → TangentSpace I x)
      (w : Fin (finrank ℝ F) → TangentSpace J y),
      γ (x, y) (fun i => concatFrame v w (Fin.cast hm i)) =
        β y w x (fun i => v (Fin.cast hk i)))
    (hα : ∀ (y : N) (w : Fin (finrank ℝ F) → TangentSpace J y),
      α y (fun i => w (Fin.cast hl i)) = integral I o (β y w)) :
    integral (I.prod J) (o.prod o') γ = integral J o' α := by
  subst hk hl hm
  set ρ := (chartPartition I M).1 with hρ
  set ρ' := (chartPartition J N).1 with hρ'
  set S := (finite_partition_ne_zero ρ.toPartitionOfUnity).toFinset with hS
  set S' := (finite_partition_ne_zero ρ'.toPartitionOfUnity).toFinset with hS'
  obtain ⟨hint, hL⟩ := integral_prod_eq_sum_prodChartTerm o o' hγc
  rw [hL, integral_eq_sum_chartTerm o' α, ← hρ', ← hS', ← hρ, ← hS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_congr rfl fun c (_ : c ∈ S) => integral_prod_symm _ (hint c c'),
    ← integral_finsetSum S fun c _ => (hint c c').integral_prod_right]
  refine setIntegral_congr_fun (measurableSet_extChartAt_target J c') fun w _ => ?_
  set y := (extChartAt J c').symm w with hy
  have hv := hα y (chartFrame J c' y)
  simp only [Fin.cast_refl, id_eq] at hv
  rw [hv, integral_eq_sum_chartTerm o (β y (chartFrame J c' y)), ← hρ, ← hS, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun (measurableSet_extChartAt_target I c) fun z _ => ?_
  have hz := hβ ((extChartAt I c).symm z) y (chartFrame I c ((extChartAt I c).symm z))
    (chartFrame J c' y)
  simp only [Fin.cast_refl, id_eq] at hz
  simp only [prodChartTerm, ← hy]
  rw [hz, smul_smul]
  congr 1
  show (ρ c _ * ρ' c' y) * _ = _
  ring

/-- The integral over a product of compact oriented manifolds of the exterior product of forms
of top degree on the factors is the product of their integrals. -/
theorem integral_prod_eq_mul (o : Orientation I M) (o' : Orientation J N) (hk : k = finrank ℝ E)
    (hl : l = finrank ℝ F) (hm : m = finrank ℝ (E × F)) (hα : ContinuousInCharts I α)
    (hβ : ContinuousInCharts J β)
    (hγ : ∀ (x : M) (y : N) (v : Fin (finrank ℝ E) → TangentSpace I x)
      (w : Fin (finrank ℝ F) → TangentSpace J y),
      γ (x, y) (fun i => concatFrame v w (Fin.cast hm i)) =
        α x (fun i => v (Fin.cast hk i)) * β y (fun i => w (Fin.cast hl i))) :
    integral (I.prod J) (o.prod o') γ = integral I o α * integral J o' β := by
  subst hk hl hm
  have hsmul (r : ℝ) : integral J o' (r • β) = r * integral J o' β := by
    rw [integral_eq_sum_chartTerm, integral_eq_sum_chartTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show _ * (r * β _ _) = r * (_ * β _ _)
    ring
  rw [integral_prod_eq_integral_integral o o' rfl rfl rfl
    (continuousInCharts_of_prod rfl rfl rfl hα hβ hγ)
    (α := fun x => integral J o' β • α x) (β := fun x v => α x v • β)
    (fun x y v w => by simpa using hγ x y v w) fun x v => ?_]
  · rw [integral_eq_sum_chartTerm, integral_eq_sum_chartTerm (J := I), Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show _ * (integral J o' β * α _ _) = _ * α _ _ * _
    rw [integral_eq_sum_chartTerm]
    simp only [smul_eq_mul]
    ring
  · show integral J o' β * α x _ = integral J o' ((α x v) • β)
    rw [hsmul, mul_comm]
    rfl

end Manifold
