import Canon.Lemmas.Supergeometry.FunctionsSheaf.Topology
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Completeness of the functions on a supermanifold

The functions on an open set are complete for the uniformity of their topology, and their topology
is induced by the restrictions to the members of any open cover.

## Main results

* `Supermanifold.completeSpace_functions`: completeness.
* `Supermanifold.isInducing_restrict_functions`: the topology is local.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

universe u

/-- If all derivatives of smooth functions converge uniformly on compact subsets of an open set,
the limit is smooth there and its derivatives are the limits. -/
theorem contDiffOn_of_tendstoUniformlyOn_iteratedFDeriv {E F ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyCompactSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} [l.NeBot] {V : Set E} (hV : IsOpen V) {f : ι → E → F}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) V) {P : ∀ k, E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F}
    (hP : ∀ k K, IsCompact K → K ⊆ V →
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (f j)) (P k) l K) :
    ContDiffOn ℝ ∞ (fun z => P 0 z 0) V ∧
      ∀ k, ∀ z ∈ V, iteratedFDeriv ℝ k (fun z => P 0 z 0) z = P k z := by
  have hl : ∀ k, TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ k (f j)) (P k) l V := fun k =>
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).2 fun K hKV hK => hP k K hK hKV
  have hat : ∀ j (k : ℕ), ∀ z ∈ V, ContDiffAt ℝ k (f j) z := fun j k z hz =>
    ((hf j).contDiffAt (hV.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  have hT : HasFTaylorSeriesUpToOn ∞ (fun z => P 0 z 0) (fun z k => P k z) V := by
    refine ⟨fun z _ => rfl, fun m _ z hz => ?_, fun m _ => ?_⟩
    · let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
      have hd : ∀ j, ∀ y ∈ V, HasFDerivAt (iteratedFDeriv ℝ m (f j))
          (e (iteratedFDeriv ℝ (m + 1) (f j) y)) y := fun j y hy => by
        have h := ((hat j (m + 1) y hy).differentiableAt_iteratedFDeriv
          (by exact_mod_cast Nat.lt_succ_self m)).hasFDerivAt
        rwa [congrFun fderiv_iteratedFDeriv y] at h
      have h : HasFDerivAt (P m) (e (P (m + 1) z)) z :=
        hasFDerivAt_of_tendstoLocallyUniformlyOn hV
          (e.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hl (m + 1)))
          hd (fun y hy => ((hl m).tendsto_at hy)) hz
      exact h.hasFDerivWithinAt
    · exact (hl m).continuousOn (Frequently.of_forall fun j y hy =>
        (((hat j (m + 1) y hy).continuousAt_iteratedFDeriv
          (by exact_mod_cast Nat.le_succ m))).continuousWithinAt)
  refine ⟨hT.contDiffOn, fun k z hz => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k hV hz]
  exact (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast le_top) hV.uniqueDiffOn
    hz).symm

namespace Supermanifold

variable {S : Supermanifold.{u}} {U : Opens S.space}

namespace Trivialization

variable (t : Trivialization S)

theorem coords_mono {U U' : Opens S.space} (h : U ≤ U') : t.coords U ≤ t.coords U' :=
  Set.image_mono fun _ hw => h hw

end Trivialization

/-- Two functions with the same values in all trivialisations are equal. -/
theorem ext_eval {a b : S.functions U}
    (h : ∀ (t : Trivialization S) z (hz : z ∈ t.coords U), t.eval hz a = t.eval hz b) : a = b :=
  S.ext_chartEval fun x p hp hpU =>
    h (Trivialization.ofChart S x) _
      ((Trivialization.ofChart S x).mem_coords (p := ⟨p, hp⟩) hpU)

section Limit

variable {l : Filter (S.functions U)} {c : ∀ i : DerivIndex S U, i.compactSet →ᵇ JetSpace S i.order}

theorem exists_coefficient_limit [l.NeBot] (h : ∀ i, Tendsto (fun a => i.deriv a) l (𝓝 (c i)))
    (t : Trivialization S) {V : Opens (EuclideanSpace ℝ (Fin S.evenDim))} (hV : V ≤ t.image)
    (hU : chartPreimage t.chart V ≤ U) (s : Finset (Fin S.oddDim)) :
    ∃ g : EuclideanSpace ℝ (Fin S.evenDim) → ℝ, ContDiffOn ℝ ∞ g V ∧
      (∀ k K (hK : IsCompact K) (hKV : K ⊆ V) (z : K),
        iteratedFDeriv ℝ k g z = c ⟨t, V, hV, hU, s, k, K, hK, hKV⟩ z) ∧
      ∀ k, ∀ z ∈ V, Tendsto (fun a => iteratedFDeriv ℝ k (t.coefficient hV hU s a) z) l
        (𝓝 (iteratedFDeriv ℝ k g z)) := by
  classical
  let P : ∀ k, EuclideanSpace ℝ (Fin S.evenDim) → JetSpace S k := fun k z =>
    if hz : z ∈ V then
      c ⟨t, V, hV, hU, s, k, {z}, isCompact_singleton, singleton_subset_iff.2 hz⟩ ⟨z, rfl⟩
    else 0
  have hpt : ∀ k, ∀ z ∈ V,
      Tendsto (fun a => iteratedFDeriv ℝ k (t.coefficient hV hU s a) z) l (𝓝 (P k z)) := by
    intro k z hz
    simp only [P, dif_pos hz]
    exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (h ⟨t, V, hV, hU, s, k, {z}, isCompact_singleton, singleton_subset_iff.2 hz⟩)).tendsto_at
        ⟨z, rfl⟩
  have hc : ∀ k K (hK : IsCompact K) (hKV : K ⊆ V) (z : K),
      P k z = c ⟨t, V, hV, hU, s, k, K, hK, hKV⟩ z := fun k K hK hKV z =>
    tendsto_nhds_unique (hpt k z (hKV z.2))
      ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
        (h ⟨t, V, hV, hU, s, k, K, hK, hKV⟩)).tendsto_at z)
  have hP : ∀ k K, IsCompact K → K ⊆ V →
      TendstoUniformlyOn (fun a => iteratedFDeriv ℝ k (t.coefficient hV hU s a)) (P k) l K := by
    intro k K hK hKV
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe,
      show P k ∘ Subtype.val = ⇑(c ⟨t, V, hV, hU, s, k, K, hK, hKV⟩) from funext (hc k K hK hKV)]
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (h ⟨t, V, hV, hU, s, k, K, hK, hKV⟩)
  obtain ⟨hg, hD⟩ := contDiffOn_of_tendstoUniformlyOn_iteratedFDeriv V.2
    (t.contDiffOn_coefficient hV hU s) hP
  refine ⟨_, hg, fun k K hK hKV z => (hD k z (hKV z.2)).trans (hc k K hK hKV z),
    fun k z hz => ?_⟩
  rw [hD k z hz]
  exact hpt k z hz

/-- A function near a point whose values in all trivialisations are the limits. -/
theorem exists_local_limit [l.NeBot] (h : ∀ i, Tendsto (fun a => i.deriv a) l (𝓝 (c i)))
    {x : S.space} (hx : x ∈ U) :
    ∃ (W : Opens S.space) (hW : W ≤ U) (b : S.functions W), x ∈ W ∧
      ∀ (t' : Trivialization S) z (hz : z ∈ t'.coords W) (s' : Finset (Fin S.oddDim)),
        Tendsto (fun a => (grassmannBasis S.oddDim).repr
            (t'.eval (t'.coords_mono hW hz) a) s') l
          (𝓝 ((grassmannBasis S.oddDim).repr (t'.eval hz b) s')) := by
  let t := Trivialization.ofChart S x
  let V := t.coords U
  have hV : V ≤ t.image := t.coords_le U
  have hU : chartPreimage t.chart V ≤ U := t.chartPreimage_coords_le U
  choose g hg hgc hgt using fun s => exists_coefficient_limit h t hV hU s
  have hrepr : ∀ (z : EuclideanSpace ℝ (Fin S.evenDim)) r,
      (grassmannBasis S.oddDim).repr (∑ s, g s z • grassmannBasis S.oddDim s) r = g r z := by
    intro z r
    rw [Module.Basis.repr_sum_self]
  let G : grassmannFunctions S.evenDim S.oddDim V :=
    ⟨fun z => ∑ s, g s z.1 • grassmannBasis S.oddDim s, fun r => by
      simp only [hrepr]
      exact fun z => contMDiffAt_subtype_iff.2
        ((hg r).contDiffAt (V.2.mem_nhds z.2)).contMDiffAt⟩
  refine ⟨chartPreimage t.chart V, hU, (t.triv V hV).symm G,
    t.mem_chartPreimage (p := ⟨x, S.mem_chartDomain x⟩) (t.mem_coords hx), fun t' z hz s' => ?_⟩
  obtain ⟨p', hp', rfl⟩ := t'.exists_eq_chart hz
  obtain ⟨p, hp, hpp⟩ := hp'
  have e : ∀ s, ∀ y ∈ V, t.coefficient hV le_rfl s ((t.triv V hV).symm G) y = g s y := by
    intro s y hy
    rw [Trivialization.coefficient, dif_pos hy, S.restrict_refl, AlgEquiv.apply_symm_apply]
    exact hrepr y s
  have key := Trivialization.tendsto_coefficient t t' hV le_rfl (t'.coords_le _)
    (t'.chartPreimage_coords_le _) hpp hp hz (l := l)
    (a := fun a => S.restrict hU a) (b := (t.triv V hV).symm G) (fun s m v => ?_) s'
  · simp only [Trivialization.coefficient_eq _ _ _ _ _ hz, t'.eval_restrict hU _
      (t'.coords_mono hU hz)] at key
    exact key
  · simp only [t.coefficient_restrict hV hU le_rfl]
    rw [((Filter.eventuallyEq_of_mem (V.2.mem_nhds hp) (e s)).iteratedFDeriv ℝ m).self_of_nhds]
    exact ((continuous_eval_const v).tendsto _).comp (hgt s m _ hp)

/-- The limits of the derivatives are the derivatives of a function. -/
theorem exists_deriv_eq [l.NeBot] (h : ∀ i, Tendsto (fun a => i.deriv a) l (𝓝 (c i))) :
    ∃ b : S.functions U, ∀ i, i.deriv b = c i := by
  choose W hW B hxW hB using fun x : U => exists_local_limit h x.2
  obtain ⟨b', hb', -⟩ := S.glue W B fun x y => ext_eval fun t z hz => by
    refine (grassmannBasis S.oddDim).repr.injective (Finsupp.ext fun s => ?_)
    rw [t.eval_restrict _ hz (t.coords_mono inf_le_left hz),
      t.eval_restrict _ hz (t.coords_mono inf_le_right hz)]
    exact tendsto_nhds_unique (hB x t z _ s) (hB y t z _ s)
  have hsup : U ≤ iSup W := fun p hp => Opens.mem_iSup.2 ⟨⟨p, hp⟩, hxW ⟨p, hp⟩⟩
  refine ⟨S.restrict hsup b', fun i => BoundedContinuousFunction.ext fun z => ?_⟩
  obtain ⟨g, hg, hgc, hgt⟩ :=
    exists_coefficient_limit h i.triv i.region_le i.preimage_le i.monomial
  rw [DerivIndex.deriv_apply, ← hgc i.order i.compactSet i.isCompact i.subset z]
  refine ((Filter.eventuallyEq_of_mem (i.region.2.mem_nhds (i.subset z.2))
    (fun y hy => ?_)).iteratedFDeriv ℝ i.order).self_of_nhds
  have hyU := i.triv.le_coords i.region_le i.preimage_le hy
  obtain ⟨p, hp, hpy⟩ := i.triv.exists_eq_chart hyU
  have hyW : y ∈ i.triv.coords (W ⟨p.1, hp⟩) := hpy ▸ i.triv.mem_coords (hxW ⟨p.1, hp⟩)
  have e : S.restrict (hW ⟨p.1, hp⟩) (S.restrict hsup b') = B ⟨p.1, hp⟩ :=
    (S.restrict_restrict _ _ _).trans (hb' _)
  show i.triv.coefficient _ _ _ _ y = g y
  rw [i.triv.coefficient_eq _ _ _ _ hy, ← i.triv.eval_restrict (hW ⟨p.1, hp⟩) hyW hyU, e]
  refine tendsto_nhds_unique (hB ⟨p.1, hp⟩ i.triv y hyW i.monomial) ?_
  have h0 : Tendsto _ l _ := ((continuous_eval_const (0 : Fin 0 → _)).tendsto _).comp (hgt 0 y hy)
  simp only [Function.comp_def, iteratedFDeriv_zero_apply,
    i.triv.coefficient_eq _ _ _ _ hy] at h0
  exact h0

end Limit

/-- The functions on an open set are complete. -/
theorem completeSpace_functions (U : Opens S.space) :
    letI := functionsTopology S U
    letI := isTopologicalAddGroup_functions U
    @CompleteSpace (S.functions U) (IsTopologicalAddGroup.rightUniformSpace (S.functions U)) := by
  let _ := functionsTopology S U
  have := isTopologicalAddGroup_functions U
  let _ := IsTopologicalAddGroup.rightUniformSpace (S.functions U)
  have := isUniformAddGroup_of_addCommGroup (G := S.functions U)
  let D : S.functions U →+ ∀ i : DerivIndex S U, i.compactSet →ᵇ JetSpace S i.order :=
    { toFun := fun a i => i.deriv a
      map_zero' := funext fun i => map_zero i.deriv
      map_add' := fun a b => funext fun i => map_add i.deriv a b }
  rw [completeSpace_iff_isComplete_range
    (AddMonoidHom.isUniformInducing_of_isInducing (f := D) (isInducing_deriv U))]
  refine (isClosed_of_closure_subset fun c hc => ?_).isComplete
  have : (comap D (𝓝 c)).NeBot := comap_neBot fun s hs => by
    obtain ⟨_, hs', a, rfl⟩ := mem_closure_iff_nhds.1 hc s hs
    exact ⟨a, hs'⟩
  obtain ⟨b, hb⟩ := exists_deriv_eq fun i =>
    ((continuous_apply i).tendsto c).comp (tendsto_comap (f := D))
  exact ⟨b, funext hb⟩

/-- The topology of the functions on a union is induced by the restrictions to the members. -/
theorem isInducing_restrict_functions {ι : Type*} (U : ι → Opens S.space) :
    @Topology.IsInducing _ (∀ i, S.functions (U i)) (functionsTopology S (iSup U))
      (@Pi.topologicalSpace _ _ fun i => functionsTopology S (U i))
      fun a i => S.restrict (le_iSup U i) a := by
  let _ := fun V => functionsTopology S V
  have hcont : Continuous fun (a : S.functions (iSup U)) i => S.restrict (le_iSup U i) a :=
    continuous_pi fun i => continuous_restrict_functions (le_iSup U i)
  refine Topology.isInducing_iff_nhds.2 fun x => le_antisymm (hcont.tendsto x).le_comap ?_
  refine tendsto_id'.1 (tendsto_functions_iff.2 fun i => ?_)
  simp only [id_eq]
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
  suffices TendstoUniformlyOn
      (fun a z => iteratedFDeriv ℝ i.order
        (i.triv.coefficient i.region_le i.preimage_le i.monomial a) z)
      (fun z => iteratedFDeriv ℝ i.order
        (i.triv.coefficient i.region_le i.preimage_le i.monomial x) z)
      (comap (fun (a : S.functions (iSup U)) i => S.restrict (le_iSup U i) a)
        (𝓝 fun i => S.restrict (le_iSup U i) x)) i.compactSet from
    tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.1 this
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact i.isCompact).1
    fun u hu z hz => ?_
  obtain ⟨p, hp, rfl⟩ := i.triv.exists_eq_chart
    (i.triv.le_coords i.region_le i.preimage_le (i.subset hz))
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 hp
  let W := i.triv.coords (U j) ⊓ i.region
  have hW : W ≤ i.triv.image := inf_le_right.trans i.region_le
  have hWU : chartPreimage i.triv.chart W ≤ U j :=
    (chartPreimage_mono _ inf_le_left).trans (i.triv.chartPreimage_coords_le _)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (W.2.mem_nhds ⟨i.triv.mem_coords hj, i.subset hz⟩)
  refine ⟨i.compactSet ∩ Metric.closedBall (i.triv.chart p).1 r,
    inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds _ hr), ?_⟩
  let k : DerivIndex S (U j) := ⟨i.triv, W, hW, hWU, i.monomial, i.order,
    i.compactSet ∩ Metric.closedBall (i.triv.chart p).1 r,
    i.isCompact.inter_right Metric.isClosed_closedBall, fun y hy => hball hy.2⟩
  have h : Tendsto (fun a => k.deriv (S.restrict (le_iSup U j) a))
      (comap (fun (a : S.functions (iSup U)) i => S.restrict (le_iSup U i) a)
        (𝓝 fun i => S.restrict (le_iSup U i) x)) (𝓝 (k.deriv (S.restrict (le_iSup U j) x))) :=
    (((continuous_apply k).comp (isInducing_deriv (U j)).continuous).tendsto _).comp
      ((tendsto_pi_nhds.1 (tendsto_comap (f := fun (a : S.functions (iSup U)) i =>
        S.restrict (le_iSup U i) a))) j)
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at h
  have e : ∀ (a : S.functions (iSup U)) (y : k.compactSet), k.deriv (S.restrict (le_iSup U j) a) y =
      iteratedFDeriv ℝ i.order
        (i.triv.coefficient i.region_le i.preimage_le i.monomial a) y.1 := fun a y => by
    refine ((Filter.eventuallyEq_of_mem (W.2.mem_nhds (hball y.2.2)) fun w hw => ?_).iteratedFDeriv ℝ
      i.order).self_of_nhds
    show i.triv.coefficient hW hWU i.monomial (S.restrict (le_iSup U j) a) w = _
    rw [i.triv.coefficient_eq _ _ _ _ hw, i.triv.eval_restrict (le_iSup U j) _
      (i.triv.le_coords i.region_le i.preimage_le hw.2), i.triv.coefficient_eq _ _ _ _ hw.2]
  filter_upwards [h u hu] with a ha y hy
  have h2 := ha ⟨y, hy⟩
  rwa [e, e] at h2

end Supermanifold

end
