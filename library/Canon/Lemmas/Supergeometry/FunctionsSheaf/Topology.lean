import Canon.Lemmas.Supergeometry.FunctionsSheaf.Coefficient
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The topology of the functions on a supermanifold

The topology of uniform convergence on compact sets of all derivatives of all coefficients makes
the functions on an open set a Hausdorff, locally convex topological algebra, with continuous
restrictions and parity.

## Main results

* `Supermanifold.functionsTopology_eq`: the topology as induced by the derivative maps.
* `Supermanifold.t2Space_functions`, `Supermanifold.locallyConvexSpace_functions`: it is Hausdorff
  and locally convex.
* `Supermanifold.continuous_mul_functions`: multiplication is continuous.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace Supermanifold

variable (S : Supermanifold.{u})

/-- The values of the `k`-th derivatives of real functions of the coordinates. -/
abbrev JetSpace (k : ℕ) : Type :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin S.evenDim)) ℝ

/-- An index of a defining seminorm on the functions on `U`: a coefficient in a chart, an order
of derivatives and a compact set. -/
structure DerivIndex (U : Opens S.space) where
  /-- The trivialisation. -/
  triv : Trivialization S
  /-- The open set of coordinates. -/
  region : Opens (EuclideanSpace ℝ (Fin S.evenDim))
  region_le : region ≤ triv.image
  preimage_le : chartPreimage triv.chart region ≤ U
  /-- The monomial in the odd generators. -/
  monomial : Finset (Fin S.oddDim)
  /-- The order of the derivative. -/
  order : ℕ
  /-- The compact set. -/
  compactSet : Set (EuclideanSpace ℝ (Fin S.evenDim))
  isCompact : IsCompact compactSet
  subset : compactSet ⊆ region

variable {S} {U U' : Opens S.space}

instance (i : DerivIndex S U) : CompactSpace i.compactSet :=
  isCompact_iff_compactSpace.1 i.isCompact

namespace Trivialization

variable (t : Trivialization S) {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
  (hV : V ≤ t.image) (hU : chartPreimage t.chart V ≤ U)

theorem continuousOn_iteratedFDeriv_coefficient (s : Finset (Fin S.oddDim)) (a : S.functions U)
    (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k (t.coefficient hV hU s a)) V :=
  ((t.contDiffOn_coefficient hV hU s a).continuousOn_iteratedFDerivWithin
    (by exact_mod_cast le_top) V.2.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_of_isOpen k V.2 hx).symm

theorem contDiffAt_coefficient (s : Finset (Fin S.oddDim)) (a : S.functions U) {k : ℕ}
    {z : EuclideanSpace ℝ (Fin S.evenDim)} (hz : z ∈ V) :
    ContDiffAt ℝ k (t.coefficient hV hU s a) z :=
  ((t.contDiffOn_coefficient hV hU s a).contDiffAt (V.2.mem_nhds hz)).of_le
    (by exact_mod_cast le_top)

theorem coefficient_restrict (h : U ≤ U') (hU' : chartPreimage t.chart V ≤ U)
    (s : Finset (Fin S.oddDim)) (a : S.functions U') :
    t.coefficient hV hU' s (S.restrict h a) = t.coefficient hV (hU'.trans h) s a := by
  funext z
  simp only [coefficient, S.restrict_restrict]

end Trivialization

/-- The derivatives of a coefficient on a compact set. -/
def DerivIndex.deriv (i : DerivIndex S U) :
    S.functions U →ₗ[ℝ] (i.compactSet →ᵇ JetSpace S i.order) where
  toFun a := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => iteratedFDeriv ℝ i.order
        (i.triv.coefficient i.region_le i.preimage_le i.monomial a) z.1,
      ((i.triv.continuousOn_iteratedFDeriv_coefficient i.region_le i.preimage_le i.monomial a
        i.order).mono i.subset).comp_continuous continuous_subtype_val fun z => z.2⟩
  map_add' a b := by
    ext1 z
    show iteratedFDeriv ℝ i.order
        (i.triv.coefficient i.region_le i.preimage_le i.monomial (a + b)) z.1 = _
    rw [Trivialization.coefficient_add]
    exact iteratedFDeriv_add_apply
      (i.triv.contDiffAt_coefficient _ _ _ a (i.subset z.2))
      (i.triv.contDiffAt_coefficient _ _ _ b (i.subset z.2))
  map_smul' r a := by
    ext1 z
    show iteratedFDeriv ℝ i.order
        (i.triv.coefficient i.region_le i.preimage_le i.monomial (r • a)) z.1 = _
    rw [Trivialization.coefficient_smul]
    exact iteratedFDeriv_const_smul_apply
      (i.triv.contDiffAt_coefficient _ _ _ a (i.subset z.2))

@[simp]
theorem DerivIndex.deriv_apply (i : DerivIndex S U) (a : S.functions U) (z : i.compactSet) :
    i.deriv a z = iteratedFDeriv ℝ i.order
      (i.triv.coefficient i.region_le i.preimage_le i.monomial a) z.1 :=
  rfl

theorem functionsTopology_eq (U : Opens S.space) :
    functionsTopology S U =
      ⨅ i : DerivIndex S U, TopologicalSpace.induced i.deriv inferInstance := by
  have e : ∀ i : DerivIndex S U, TopologicalSpace.induced i.deriv inferInstance =
      TopologicalSpace.induced
        (fun a => UniformFun.ofFun fun z : i.compactSet => iteratedFDeriv ℝ i.order
          (i.triv.coefficient i.region_le i.preimage_le i.monomial a) z.1) inferInstance := fun i => by
    rw [BoundedContinuousFunction.isInducing_coeFn.eq_induced, induced_compose]
    rfl
  simp only [e]
  unfold functionsTopology
  refine le_antisymm (le_iInf fun i => ?_) ?_
  · exact iInf_le_of_le i.triv (iInf_le_of_le i.region (iInf_le_of_le i.region_le
      (iInf_le_of_le i.preimage_le (iInf_le_of_le i.monomial (iInf_le_of_le i.order
        (iInf_le_of_le i.compactSet (iInf_le_of_le i.isCompact (iInf_le_of_le i.subset le_rfl))))))))
  · exact le_iInf fun t => le_iInf fun V => le_iInf fun hV => le_iInf fun hU => le_iInf fun s =>
      le_iInf fun k => le_iInf fun K => le_iInf fun hK => le_iInf fun hKV =>
        iInf_le_of_le ⟨t, V, hV, hU, s, k, K, hK, hKV⟩ le_rfl

theorem isTopologicalAddGroup_functions (U : Opens S.space) :
    @IsTopologicalAddGroup (S.functions U) (functionsTopology S U) _ := by
  rw [functionsTopology_eq]
  exact topologicalAddGroup_iInf fun i => topologicalAddGroup_induced i.deriv

theorem continuousSMul_functions (U : Opens S.space) :
    @ContinuousSMul ℝ (S.functions U) _ _ (functionsTopology S U) := by
  rw [functionsTopology_eq]
  exact continuousSMul_iInf fun i => continuousSMul_induced i.deriv

theorem locallyConvexSpace_functions (U : Opens S.space) :
    @LocallyConvexSpace ℝ (S.functions U) _ _ _ _ (functionsTopology S U) := by
  rw [functionsTopology_eq]
  exact LocallyConvexSpace.iInf fun i => LocallyConvexSpace.induced i.deriv

theorem tendsto_functions_iff {ι : Type*} {l : Filter ι} {f : ι → S.functions U}
    {a : S.functions U} :
    Tendsto f l (@nhds _ (functionsTopology S U) a) ↔
      ∀ i : DerivIndex S U, Tendsto (fun j => i.deriv (f j)) l (𝓝 (i.deriv a)) := by
  rw [functionsTopology_eq, nhds_iInf, tendsto_iInf]
  simp only [nhds_induced, tendsto_comap_iff]
  rfl

theorem isInducing_deriv (U : Opens S.space) :
    @Topology.IsInducing _ (∀ i : DerivIndex S U, i.compactSet →ᵇ JetSpace S i.order)
      (functionsTopology S U) _ fun a i => i.deriv a := by
  rw [functionsTopology_eq]
  exact inducing_iInf_to_pi fun (i : DerivIndex S U) a => i.deriv a

/-- Two functions with the same derivatives in all charts are equal. -/
theorem ext_deriv {a b : S.functions U} (h : ∀ i : DerivIndex S U, i.deriv a = i.deriv b) :
    a = b := by
  refine S.ext_chartEval fun x p hp hpU => ?_
  let t := Trivialization.ofChart S x
  have hz : (t.chart ⟨p, hp⟩).1 ∈ t.coords U := t.mem_coords (p := ⟨p, hp⟩) hpU
  refine (grassmannBasis S.oddDim).repr.injective (Finsupp.ext fun s => ?_)
  have h1 := DFunLike.congr_fun (h ⟨t, t.coords U, t.coords_le U, t.chartPreimage_coords_le U, s,
    0, {(t.chart ⟨p, hp⟩).1}, isCompact_singleton, singleton_subset_iff.2 hz⟩) ⟨_, rfl⟩
  have h2 := congrArg (fun M : JetSpace S 0 => M ![]) h1
  have h3 : t.coefficient (t.coords_le U) (t.chartPreimage_coords_le U) s a (t.chart ⟨p, hp⟩).1 =
      t.coefficient (t.coords_le U) (t.chartPreimage_coords_le U) s b (t.chart ⟨p, hp⟩).1 := h2
  rw [t.coefficient_eq _ _ s a hz, t.coefficient_eq _ _ s b hz] at h3
  exact h3

theorem t2Space_functions (U : Opens S.space) :
    @T2Space (S.functions U) (functionsTopology S U) :=
  let _ := functionsTopology S U
  T2Space.of_injective_continuous
    (f := fun a (i : DerivIndex S U) => i.deriv a)
    (fun _ _ h => ext_deriv fun i => congrFun h i) (isInducing_deriv U).continuous

theorem continuous_restrict_functions (h : U ≤ U') :
    @Continuous _ _ (functionsTopology S U') (functionsTopology S U) (S.restrict h) := by
  let _ := functionsTopology S U'
  rw [functionsTopology_eq U, continuous_iInf_rng]
  intro i
  rw [continuous_induced_rng]
  have e : (i.deriv ∘ S.restrict h) = (⟨i.triv, i.region, i.region_le, i.preimage_le.trans h,
      i.monomial, i.order, i.compactSet, i.isCompact, i.subset⟩ : DerivIndex S U').deriv := by
    funext a
    ext1 z
    show iteratedFDeriv ℝ i.order _ z.1 = iteratedFDeriv ℝ i.order _ z.1
    rw [i.triv.coefficient_restrict i.region_le h i.preimage_le]
  rw [e]
  exact (continuous_apply _).comp (isInducing_deriv U').continuous

theorem continuous_parity_functions (U : Opens S.space) :
    @Continuous _ _ (functionsTopology S U) (functionsTopology S U) (S.functions U).parity := by
  let _ := functionsTopology S U
  have key : ∀ (i : DerivIndex S U) (a : S.functions U),
      i.deriv ((S.functions U).parity a) = ∑ v, ((grassmannBasis S.oddDim).repr
        (CliffordAlgebra.involute (grassmannBasis S.oddDim v)) i.monomial) •
          (⟨i.triv, i.region, i.region_le, i.preimage_le, v, i.order, i.compactSet, i.isCompact,
            i.subset⟩ : DerivIndex S U).deriv a := by
    intro i a
    ext1 z
    refine Eq.trans ?_ (map_sum (BoundedContinuousFunction.evalCLM ℝ z) _ _).symm
    simp only [BoundedContinuousFunction.evalCLM_apply, BoundedContinuousFunction.coe_smul,
      DerivIndex.deriv_apply]
    have hz : z.1 ∈ i.region := i.subset z.2
    have e : i.triv.coefficient i.region_le i.preimage_le i.monomial ((S.functions U).parity a)
        =ᶠ[𝓝 z.1] fun y => ∑ v, ((grassmannBasis S.oddDim).repr
          (CliffordAlgebra.involute (grassmannBasis S.oddDim v)) i.monomial) •
            i.triv.coefficient i.region_le i.preimage_le v a y := by
      filter_upwards [i.region.2.mem_nhds hz] with y hy
      simp only [i.triv.coefficient_eq _ _ _ _ hy, Trivialization.eval_parity]
      refine (congrArg (fun w => (grassmannBasis S.oddDim).repr (CliffordAlgebra.involute w)
        i.monomial) ((grassmannBasis S.oddDim).sum_repr _).symm).trans ?_
      rw [map_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul, map_smul]
      simp [mul_comm]
    rw [(e.iteratedFDeriv ℝ i.order).self_of_nhds, iteratedFDeriv_fun_sum_apply
      fun v _ => (i.triv.contDiffAt_coefficient _ _ v a hz).const_smul _]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact iteratedFDeriv_const_smul_apply' (i.triv.contDiffAt_coefficient _ _ v a hz)
  refine continuous_iff_continuousAt.2 fun a => tendsto_functions_iff.2 fun i => ?_
  simp only [key]
  exact tendsto_finsetSum _ fun v _ => (((continuous_apply _).comp
    (isInducing_deriv U).continuous).tendsto a).const_smul _

/-- The product is continuous. -/
theorem continuous_mul_functions (U : Opens S.space) :
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (functionsTopology S U) (functionsTopology S U))
      (functionsTopology S U) fun p : S.functions U × S.functions U => p.1 * p.2 := by
  let _ := functionsTopology S U
  have := isTopologicalAddGroup_functions U
  let B : Finset (Fin S.oddDim) → Finset (Fin S.oddDim) → Finset (Fin S.oddDim) → ℝ :=
    fun v w s => (grassmannBasis S.oddDim).repr
      (grassmannBasis S.oddDim v * grassmannBasis S.oddDim w) s
  have bound : ∀ (i : DerivIndex S U) (a b : S.functions U),
      ‖i.deriv (a * b)‖ ≤ ∑ v, ∑ w, |B v w i.monomial| * ∑ m ∈ Finset.range (i.order + 1),
        (i.order.choose m : ℝ) *
          ‖(⟨i.triv, i.region, i.region_le, i.preimage_le, v, m, i.compactSet, i.isCompact,
            i.subset⟩ : DerivIndex S U).deriv a‖ *
          ‖(⟨i.triv, i.region, i.region_le, i.preimage_le, w, i.order - m, i.compactSet,
            i.isCompact, i.subset⟩ : DerivIndex S U).deriv b‖ := by
    intro i a b
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
    have hz : z.1 ∈ i.region := i.subset z.2
    let f := fun v => i.triv.coefficient i.region_le i.preimage_le v a
    let g := fun v => i.triv.coefficient i.region_le i.preimage_le v b
    have e : i.triv.coefficient i.region_le i.preimage_le i.monomial (a * b) =ᶠ[𝓝 z.1]
        fun y => ∑ v, ∑ w, B v w i.monomial • (f v y * g w y) := by
      filter_upwards [i.region.2.mem_nhds hz] with y hy
      simp only [f, g, B, i.triv.coefficient_eq _ _ _ _ hy, map_mul]
      conv_lhs => rw [← (grassmannBasis S.oddDim).sum_repr (i.triv.eval _ a),
        ← (grassmannBasis S.oddDim).sum_repr (i.triv.eval _ b)]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply, smul_mul_assoc,
        mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
    have hf : ∀ v, ContDiffAt ℝ i.order (f v) z.1 := fun v =>
      i.triv.contDiffAt_coefficient _ _ v a hz
    have hg : ∀ v, ContDiffAt ℝ i.order (g v) z.1 := fun v =>
      i.triv.contDiffAt_coefficient _ _ v b hz
    rw [DerivIndex.deriv_apply, (e.iteratedFDeriv ℝ i.order).self_of_nhds,
      iteratedFDeriv_fun_sum_apply fun v _ =>
        ContDiffAt.sum fun w _ => ((hf v).mul (hg w)).const_smul _]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [iteratedFDeriv_fun_sum_apply fun w _ => ((hf v).mul (hg w)).const_smul _]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [iteratedFDeriv_const_smul_apply' ((hf v).mul (hg w)), norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← iteratedFDerivWithin_of_isOpen i.order i.region.isOpen hz]
    refine (norm_iteratedFDerivWithin_mul_le
      (i.triv.contDiffOn_coefficient _ _ v a) (i.triv.contDiffOn_coefficient _ _ w b)
      i.region.isOpen.uniqueDiffOn hz (by exact_mod_cast le_top)).trans
      (Finset.sum_le_sum fun m _ => ?_)
    rw [iteratedFDerivWithin_of_isOpen m i.region.isOpen hz,
      iteratedFDerivWithin_of_isOpen (i.order - m) i.region.isOpen hz]
    gcongr
    · exact BoundedContinuousFunction.norm_coe_le_norm ((⟨i.triv, i.region, i.region_le,
        i.preimage_le, v, m, i.compactSet, i.isCompact, i.subset⟩ : DerivIndex S U).deriv a) z
    · exact BoundedContinuousFunction.norm_coe_le_norm ((⟨i.triv, i.region, i.region_le,
        i.preimage_le, w, i.order - m, i.compactSet, i.isCompact, i.subset⟩ :
          DerivIndex S U).deriv b) z
  refine continuous_iff_continuousAt.2 fun ⟨a₀, b₀⟩ => ?_
  refine tendsto_functions_iff.2 fun i => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd : ∀ j : DerivIndex S U, Continuous fun a => ‖j.deriv a‖ := fun j =>
    continuous_norm.comp ((continuous_apply j).comp (isInducing_deriv U).continuous)
  have h : ∀ (j j' : DerivIndex S U) (c : ℝ),
      Tendsto (fun p : S.functions U × S.functions U => c * ‖j.deriv (p.1 - a₀)‖ * ‖j'.deriv p.2‖ +
        c * ‖j.deriv a₀‖ * ‖j'.deriv (p.2 - b₀)‖) (𝓝 (a₀, b₀)) (𝓝 0) := by
    intro j j' c
    have hcont : Continuous fun p : S.functions U × S.functions U =>
        c * ‖j.deriv (p.1 - a₀)‖ * ‖j'.deriv p.2‖ +
          c * ‖j.deriv a₀‖ * ‖j'.deriv (p.2 - b₀)‖ :=
      ((continuous_const.mul ((hd j).comp (continuous_fst.sub continuous_const))).mul
        ((hd j').comp continuous_snd)).add
        (continuous_const.mul ((hd j').comp (continuous_snd.sub continuous_const)))
    simpa using hcont.tendsto (a₀, b₀)
  have hlim := tendsto_finsetSum Finset.univ fun v (_ : v ∈ Finset.univ) =>
    tendsto_finsetSum Finset.univ fun w (_ : w ∈ Finset.univ) =>
      (tendsto_finsetSum (Finset.range (i.order + 1)) fun m _ =>
        h ⟨i.triv, i.region, i.region_le, i.preimage_le, v, m, i.compactSet, i.isCompact,
          i.subset⟩ ⟨i.triv, i.region, i.region_le, i.preimage_le, w, i.order - m, i.compactSet,
          i.isCompact, i.subset⟩ (i.order.choose m)).const_mul |B v w i.monomial|
  simp only [Finset.sum_const_zero, mul_zero] at hlim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hlim
  have e : p.1 * p.2 - a₀ * b₀ = (p.1 - a₀) * p.2 + a₀ * (p.2 - b₀) := by
    rw [sub_mul, mul_sub]
    abel
  rw [← map_sub, e, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (bound i _ _) (bound i _ _)).trans (le_of_eq ?_))
  simp only [Finset.sum_add_distrib, mul_add]

end Supermanifold

end
