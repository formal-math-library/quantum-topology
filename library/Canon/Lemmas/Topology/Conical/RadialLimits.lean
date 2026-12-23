/-
Derivatives along cone-loci from limits of quotients and from radial derivatives.
-/
import Canon.Lemmas.Topology.Conical.LimitsOfMaps
import Canon.Lemmas.Topology.Conical.Radial
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.ExtendFrom

/-!
# Derivatives along cone-loci from radial derivatives

Let a map `g` of basics preserve the cone-loci and be smooth there. If its difference quotients have
limits, then it is `C^k` along the cone-locus for every `k`: the quotients of the derivative are
values of the derivative at nearby tangents, so they have limits too.

The limits exist if `ψ' ∘ g = ψ` for maps `ψ` and `ψ'` to a normed space that have derivatives along
the rays from the cone-locus, where that of `ψ'` takes each value finitely often. So `g` may be a
change between two charts of a subset of this space.

## Main definitions

* `Topology.HasRadialDeriv U ψ A`: the map `ψ` has the derivatives `A` along the rays from the
  cone-locus.

## Main results

* `Topology.ConicallyContDiffAlong.of_tendsto`: the quotients have limits.
* `Topology.ConicallyContDiffAlong.of_hasRadialDeriv`: changes between maps with radial derivatives.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology

/-- Let a map be continuous on small connected sets and tend, along each ultrafilter, to a point of
one finite set. Then it has a limit. -/
theorem exists_tendsto_of_ultrafilter {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {l : Filter α} [l.NeBot] {f : α → β} {s : Set α} (hs : s ∈ l)
    (hf : ContinuousOn f s) (hl : ∀ t ∈ l, ∃ u ∈ l, u ⊆ t ∧ IsPreconnected u) {Φ : Set β}
    (hΦ : Φ.Finite)
    (h : ∀ 𝒰 : Ultrafilter α, ↑𝒰 ≤ l → ∃ y ∈ Φ, Tendsto f 𝒰 (𝓝 y)) : ∃ y, Tendsto f l (𝓝 y) := by
  obtain ⟨y, hy, hfy⟩ := h (.of l) (Ultrafilter.of_le l)
  obtain ⟨V, W, hV, hW, hyV, hΦW, hVW⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := y)) (hΦ.subset (sdiff_subset (t := {y}))).isCompact
    disjoint_sdiff_right
  have hVW' : f ⁻¹' (V ∪ W) ∈ l := mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => by
    obtain ⟨z, hz, hfz⟩ := h 𝒰 h𝒰
    refine hfz ((hV.union hW).mem_nhds ?_)
    by_cases hzy : z = y
    · exact Or.inl (hyV hzy)
    · exact Or.inr (hΦW ⟨hz, hzy⟩)
  obtain ⟨u, hu, hus, huc⟩ := hl _ (inter_mem hs hVW')
  have hV' : f ⁻¹' V ∈ l := by
    refine ((huc.image f (hf.mono fun x hx => (hus hx).1)).subset_or_subset hV hW hVW
      (image_subset_iff.2 fun x hx => (hus hx).2)).elim
        (fun h => mem_of_superset hu (image_subset_iff.1 h)) fun h => ?_
    obtain ⟨x, hx, hx'⟩ := (hfy.eventually (hV.mem_nhds (hyV rfl))).and
      (Ultrafilter.of_le l (mem_of_superset hu (image_subset_iff.1 h))) |>.exists
    exact (disjoint_left.1 hVW hx hx').elim
  refine ⟨y, (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 => ?_⟩
  obtain ⟨z, hz, hfz⟩ := h 𝒰 h𝒰
  by_cases hzy : z = y
  · exact hzy ▸ hfz
  · obtain ⟨x, hx, hx'⟩ := ((hfz.eventually (hW.mem_nhds (hΦW ⟨hz, hzy⟩))).and (h𝒰 hV')).exists
    exact (disjoint_left.1 hVW hx' hx).elim

/-- The cone of a locally connected space is locally connected. -/
instance OpenCone.locallyConnectedSpace {Y : Type} [TopologicalSpace Y] [LocallyConnectedSpace Y] :
    LocallyConnectedSpace (OpenCone Y) :=
  have := (convex_Ici (0 : ℝ)).locallyPathConnectedSpace
  have : LocallyConnectedSpace ℝ≥0 := inferInstanceAs (LocallyConnectedSpace (Ici (0 : ℝ)))
  IsCoinducing.locallyConnectedSpace (f := fun p : ℝ≥0 × Y => OpenCone.mk p.1 p.2)
    ⟨TopologicalSpace.ext_iff.2 fun _ => OpenCone.isOpen_iff⟩

variable {Y Z E F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The quotient at a sum of a tangent along the cone-locus and another one. -/
theorem coneQuotient_add_smul (g : E × OpenCone Y → F × OpenCone Z) {s t : ℝ≥0} (hs : 0 < s)
    (p v u : E) (c : OpenCone Y) :
    coneQuotient g (t, ((p, v + (s : ℝ) • u), OpenCone.scale s c)) =
      ((s : ℝ) • (coneQuotient g (t * s, ((p + (t : ℝ) • v, u), c))).1 +
        (t : ℝ)⁻¹ • ((g (p + (t : ℝ) • v, OpenCone.apex)).1 - (g (p, OpenCone.apex)).1),
      OpenCone.scale s (coneQuotient g (t * s, ((p + (t : ℝ) • v, u), c))).2) := by
  have hs' : (s : ℝ) ≠ 0 := (NNReal.coe_pos.2 hs).ne'
  have h : coneRay (t, ((p, v + (s : ℝ) • u), OpenCone.scale s c)) =
      coneRay (t * s, ((p + (t : ℝ) • v, u), c)) :=
    Prod.ext (by simp only [coneRay, NNReal.coe_mul]; module) (OpenCone.scale_scale ..)
  simp only [coneQuotient, h]
  refine Prod.ext ?_ ?_
  · simp only [NNReal.coe_mul, mul_inv_rev, smul_smul]
    rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul, ← smul_add]
    congr 1
    abel
  · simp only [OpenCone.scale_scale]
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

theorem tendsto_mul_nhdsGT_zero {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun t => t * s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.mul continuous_const).tendsto' 0 _
    (zero_mul s)).mono_left inf_le_left, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos ht hs

variable [TopologicalSpace Y] [TopologicalSpace Z] [CompactSpace Y] [CompactSpace Z] [T2Space Z]

/-- **Limits of the quotients suffice.** A map of basics that preserves the cone-loci and is smooth
there is `C^k` along the cone-locus for every `k` as soon as its difference quotients have limits at
all tangents based at the cone-locus. -/
theorem ConicallyContDiffAlong.of_tendsto {U : Set (E × OpenCone Y)} (hU : IsOpen U)
    {g : E × OpenCone Y → F × OpenCone Z} (hg : ContinuousOn g U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f {p | (p, OpenCone.apex) ∈ U})
    (hfg : ∀ p, (p, OpenCone.apex) ∈ U → g (p, OpenCone.apex) = (f p, OpenCone.apex))
    (h : ∀ x : (E × E) × OpenCone Y, (x.1.1, OpenCone.apex) ∈ U →
      ∃ y, Tendsto (coneQuotient g) (𝓝[quotientDomain U] (0, x)) (𝓝 y)) (k : ℕ) :
    ConicallyContDiffAlong k E F U g := by
  induction k generalizing E F with
  | zero => exact hg
  | succ k ih =>
    have hU₀ : IsOpen {p : E | (p, OpenCone.apex) ∈ U} :=
      hU.preimage (continuous_id.prodMk continuous_const)
    have hU₁ : IsOpen {x : (E × E) × OpenCone Y | (x.1.1, OpenCone.apex) ∈ U} :=
      hU.preimage (continuous_fst.fst.prodMk continuous_const)
    let A : (E × E) × OpenCone Y → F × OpenCone Z := fun x =>
      extendFrom (quotientDomain U) (coneQuotient g) (0, x)
    have hA (x : (E × E) × OpenCone Y) (hx : (x.1.1, OpenCone.apex) ∈ U) :
        Tendsto (coneQuotient g) (𝓝[quotientDomain U] (0, x)) (𝓝 (A x)) :=
      tendsto_extendFrom (h x hx)
    have hAc : ContinuousOn A {x | (x.1.1, OpenCone.apex) ∈ U} := by
      have hc : ContinuousOn (extendFrom (quotientDomain U) (coneQuotient g))
          {q | q.1 = 0 ∧ (q.2.1.1, OpenCone.apex) ∈ U} := by
        refine continuousOn_extendFrom ?_ ?_
        · rintro ⟨t, x⟩ ⟨rfl, hx⟩
          exact mem_closure_iff_nhdsWithin_neBot.2 (neBot_quotientDomain hU hx)
        · rintro ⟨t, x⟩ ⟨rfl, hx⟩
          exact h x hx
      exact hc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨rfl, hx⟩
    have hfD (p : E) (hp : (p, OpenCone.apex) ∈ U) : HasStrictFDerivAt f (fderiv ℝ f p) p :=
      (hf.contDiffAt (hU₀.mem_nhds hp)).hasStrictFDerivAt (by simp)
    have hray (x : (E × E) × OpenCone Y) (hx : (x.1.1, OpenCone.apex) ∈ U) :
        Tendsto (fun t : ℝ≥0 => (t, x)) (𝓝[>] 0) (𝓝[quotientDomain U] (0, x)) := by
      rw [nhdsWithin_quotientDomain hU hx]
      exact tendsto_id.prodMk tendsto_const_nhds
    -- the limits at sums of tangents
    have hadd (p v u : E) (c : OpenCone Y) (s : ℝ≥0) (hs : 0 < s) (hp : (p, OpenCone.apex) ∈ U) :
        A ((p, v + (s : ℝ) • u), OpenCone.scale s c) =
          ((s : ℝ) • (A ((p, u), c)).1 + fderiv ℝ f p v, OpenCone.scale s (A ((p, u), c)).2) := by
      have hr : Tendsto (fun t : ℝ≥0 => (t * s, ((p + (t : ℝ) • v, u), c))) (𝓝[>] 0)
          (𝓝[quotientDomain U] (0, ((p, u), c))) := by
        have hc : Continuous fun t : ℝ≥0 => ((p + (t : ℝ) • v, u), c) := by fun_prop
        rw [nhdsWithin_quotientDomain hU hp]
        exact (tendsto_mul_nhdsGT_zero hs).prodMk
          ((hc.tendsto' 0 _ (by simp)).mono_left inf_le_left)
      have h1 := (hA _ hp).comp hr
      have hd : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (f (p + (t : ℝ) • v) - f p)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ f p v)) :=
        (tendsto_smul_sub_smul (hfD p hp) U v c).comp (hray ((p, v), c) hp)
      refine tendsto_nhds_unique ((hA _ hp).comp (hray _ hp))
        ((((h1.fst_nhds.const_smul (s : ℝ)).add hd).prodMk_nhds
          (((OpenCone.continuous_scale s).tendsto _).comp h1.snd_nhds)).congr' ?_)
      filter_upwards [hr.eventually_mem self_mem_nhdsWithin] with t ht
      simp only [Function.comp_apply]
      rw [coneQuotient_add_smul g hs, hfg _ ht.2.1, hfg _ hp]
    have hzero (p : E) (hp : (p, OpenCone.apex) ∈ U) :
        A ((p, 0), OpenCone.apex) = (0, OpenCone.apex) := by
      refine tendsto_nhds_unique ((hA _ hp).comp (hray _ hp)) (tendsto_const_nhds.congr fun t => ?_)
      simp [coneQuotient, coneRay, hfg p hp]
    have hf' : ContDiffOn ℝ ∞ (fun y : E × E => (f y.1, fderiv ℝ f y.1 y.2))
        {y | (y.1, OpenCone.apex) ∈ U} :=
      have hm : MapsTo (fun y : E × E => y.1) {y : E × E | (y.1, OpenCone.apex) ∈ U}
          {p | (p, OpenCone.apex) ∈ U} := fun y hy => hy
      (hf.comp contDiffOn_fst hm).prodMk
        (((hf.fderiv_of_isOpen hU₀ (by simp)).comp contDiffOn_fst hm).clm_apply contDiffOn_snd)
    have hbase (y : E × E) (hy : (y.1, OpenCone.apex) ∈ U) :
        A (y, OpenCone.apex) = (fderiv ℝ f y.1 y.2, OpenCone.apex) := by
      have h1 := hadd y.1 y.2 0 OpenCone.apex 1 one_pos hy
      rwa [smul_zero, add_zero, OpenCone.scale_one, hzero _ hy, smul_zero, zero_add,
        OpenCone.scale_one] at h1
    refine ⟨hg, fun p hp => congrArg Prod.snd (hfg p hp), fun x => ((f x.1.1, (A x).1), (A x).2),
      ih hU₁ ?_ hf' (fun y hy => by simp only [hbase y hy]) fun x hx => ?_,
      fun x hx => ⟨congrArg Prod.fst (hfg _ hx).symm, hA x hx⟩⟩
    · exact ((hf.continuousOn.comp continuous_fst.fst.continuousOn fun x hx => hx).prodMk
        hAc.fst).prodMk hAc.snd
    · have hb : Tendsto (fun q : ℝ≥0 × (((E × E) × (E × E)) × OpenCone Y) =>
          ((q.2.1.1.1 + (q.1 : ℝ) • q.2.1.2.1, q.2.1.2.2), q.2.2))
          (𝓝[quotientDomain {x | (x.1.1, OpenCone.apex) ∈ U}] (0, x))
          (𝓝 ((x.1.1.1, x.1.2.2), x.2)) := by
        have hc : Continuous fun q : ℝ≥0 × (((E × E) × (E × E)) × OpenCone Y) =>
            ((q.2.1.1.1 + (q.1 : ℝ) • q.2.1.2.1, q.2.1.2.2), q.2.2) := by fun_prop
        exact (hc.tendsto' _ _ (by simp)).mono_left inf_le_left
      have h1 := tendsto_smul_sub_smul ((hf'.contDiffAt ((hU₀.preimage continuous_fst).mem_nhds
        hx)).hasStrictFDerivAt (by simp)) {x | (x.1.1, OpenCone.apex) ∈ U} x.1.2 x.2
      have h2 := (hAc.continuousAt
        (hU₁.mem_nhds (x := ((x.1.1.1, x.1.2.2), x.2)) hx)).tendsto.comp hb
      have h3 := (hf'.continuousOn.snd.continuousAt ((hU₀.preimage continuous_fst).mem_nhds
        (x := (x.1.1.1, x.1.2.2)) hx)).tendsto.comp hb.fst_nhds
      refine ⟨_, ((h1.add ((tendsto_const_nhds (x := (0 : F))).prodMk_nhds
        (h2.fst_nhds.sub h3))).prodMk_nhds h2.snd_nhds).congr'
          (eventually_nhdsWithin_of_forall fun q hq => ?_)⟩
      obtain ⟨t, ⟨⟨p, v⟩, ⟨w, u⟩⟩, c⟩ := q
      have ht : (t : ℝ) ≠ 0 := (NNReal.coe_pos.2 hq.1).ne'
      have h4 := hadd (p + (t : ℝ) • w) v u c t hq.1 hq.2.2
      simp only [coneQuotient, coneRay, Function.comp_apply, Prod.smul_mk, Prod.mk_add_mk, h4,
        hbase (p, v) hq.2.1, OpenCone.scale_scale, inv_mul_cancel₀ hq.1.ne', OpenCone.scale_one]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, map_add, map_smul, smul_sub, smul_add,
          inv_smul_smul₀ ht]
        abel

omit [T2Space Z] in
/-- On the tangents and times at which it is taken, the quotient of a continuous map is continuous.
-/
theorem continuousOn_coneQuotient {U : Set (E × OpenCone Y)}
    {g : E × OpenCone Y → F × OpenCone Z} (hg : ContinuousOn g U) :
    ContinuousOn (coneQuotient g) (quotientDomain U) := by
  have hr : Continuous (coneRay : ℝ≥0 × ((E × E) × OpenCone Y) → E × OpenCone Y) :=
    (by fun_prop : Continuous fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
      q.2.1.1 + (q.1 : ℝ) • q.2.1.2).prodMk
        (Conical.continuous_scale₂.comp (continuous_fst.prodMk continuous_snd.snd))
  have h1 : ContinuousOn (fun q => g (coneRay q)) (quotientDomain U) :=
    hg.comp hr.continuousOn fun q hq => hq.2.2
  have h2 : ContinuousOn (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => g (q.2.1.1, OpenCone.apex))
      (quotientDomain U) :=
    hg.comp (continuous_snd.fst.fst.prodMk continuous_const).continuousOn fun q hq => hq.2.1
  have h3 : ContinuousOn (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => q.1⁻¹) (quotientDomain U) :=
    continuousOn_fst.inv₀ fun q hq => hq.1.ne'
  exact ((NNReal.continuous_coe.comp_continuousOn h3).smul (h1.fst.sub h2.fst)).prodMk
    (Conical.continuous_scale₂.comp_continuousOn (h3.prodMk h1.snd))

/-- A map `ψ` on an open part `U` of a basic has the derivatives `A` along the rays from the
cone-locus: the quotients `(ψ (p + tv, tc) - ψ (p, 0)) / t` tend to `A p (v, c)` as `t` tends to `0`
and `p`, `v` and `c` are near given ones. -/
def HasRadialDeriv {Y E M : Type} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] (U : Set (E × OpenCone Y)) (ψ : E × OpenCone Y → M)
    (A : E → E × OpenCone Y → M) : Prop :=
  ∀ x : (E × E) × OpenCone Y, (x.1.1, OpenCone.apex) ∈ U →
    Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
        (q.1 : ℝ)⁻¹ • (ψ (coneRay q) - ψ (q.2.1.1, OpenCone.apex)))
      (𝓝[quotientDomain U] (0, x)) (𝓝 (A x.1.1 (x.1.2, x.2)))

/-- Radial derivatives are homogeneous. -/
theorem HasRadialDeriv.map_smul {U : Set (E × OpenCone Y)} {ψ : E × OpenCone Y → M}
    {A : E → E × OpenCone Y → M} (hψ : HasRadialDeriv U ψ A) (hU : IsOpen U) {p : E}
    (hp : (p, OpenCone.apex) ∈ U) (w : E × OpenCone Y) {s : ℝ≥0} (hs : 0 < s) :
    A p ((s : ℝ) • w.1, OpenCone.scale s w.2) = (s : ℝ) • A p w := by
  have h1 := hψ ((p, (s : ℝ) • w.1), OpenCone.scale s w.2) hp
  have h2 := hψ ((p, w.1), w.2) hp
  rw [nhdsWithin_quotientDomain hU hp] at h1 h2
  refine tendsto_nhds_unique (h1.comp (tendsto_id.prodMk tendsto_const_nhds))
    (((h2.comp ((tendsto_mul_nhdsGT_zero hs).prodMk tendsto_const_nhds)).const_smul
      (s : ℝ)).congr fun t => ?_)
  have h3 : coneRay (t, ((p, (s : ℝ) • w.1), OpenCone.scale s w.2)) =
      coneRay (t * s, ((p, w.1), w.2)) := by
    simp only [coneRay, OpenCone.scale_scale, smul_smul, NNReal.coe_mul]
  simp only [Function.comp_apply, id_eq, h3, NNReal.coe_mul, mul_inv_rev, mul_smul,
    smul_inv_smul₀ (NNReal.coe_pos.2 hs).ne']

/-- **Changes between maps with radial derivatives.** Let `ψ' ∘ g = ψ` for a map `g` of basics that
preserves the cone-loci and is smooth there, where `ψ` and `ψ'` have radial derivatives and that of
`ψ'` takes each value finitely often. Then `g` is `C^k` along the cone-locus for every `k`. -/
theorem ConicallyContDiffAlong.of_hasRadialDeriv [FiniteDimensional ℝ F] [LocallyConnectedSpace Y]
    {U : Set (E × OpenCone Y)} {U' : Set (F × OpenCone Z)} (hU : IsOpen U) (hU' : IsOpen U')
    {ψ : E × OpenCone Y → M} {ψ' : F × OpenCone Z → M} {A : E → E × OpenCone Y → M}
    {A' : F → F × OpenCone Z → M} (hψ : HasRadialDeriv U ψ A) (hψ' : HasRadialDeriv U' ψ' A')
    (hA' : ∀ p, (p, OpenCone.apex) ∈ U' → ∀ m, {w | A' p w = m}.Finite)
    {g : E × OpenCone Y → F × OpenCone Z} (hg : ContinuousOn g U) (hgU : MapsTo g U U')
    (hgψ : ∀ x ∈ U, ψ' (g x) = ψ x) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f {p | (p, OpenCone.apex) ∈ U})
    (hfg : ∀ p, (p, OpenCone.apex) ∈ U → g (p, OpenCone.apex) = (f p, OpenCone.apex)) (k : ℕ) :
    ConicallyContDiffAlong k E F U g := by
  refine .of_tendsto hU hg hf hfg (fun x hx => ?_) k
  have hfx : (f x.1.1, OpenCone.apex) ∈ U' := hfg _ hx ▸ hgU hx
  have := neBot_quotientDomain hU hx
  -- the derivative of `ψ'` at a limit of rescaled quotients
  have hlim {𝒰 : Filter (ℝ≥0 × ((E × E) × OpenCone Y))} (h𝒰 : 𝒰 ≤ 𝓝[quotientDomain U] (0, x))
      {s : ℝ≥0 × ((E × E) × OpenCone Y) → ℝ≥0} (hs : ∀ q, 0 < s q)
      (hs0 : Tendsto (fun q => q.1 * s q) 𝒰 (𝓝 0)) {y : F × OpenCone Z}
      (hy : Tendsto (fun q => ((s q : ℝ)⁻¹ • (coneQuotient g q).1,
        OpenCone.scale (s q)⁻¹ (coneQuotient g q).2)) 𝒰 (𝓝 y)) :
      Tendsto (fun q => (s q : ℝ)⁻¹ • (q.1 : ℝ)⁻¹ •
        (ψ (coneRay q) - ψ (q.2.1.1, OpenCone.apex))) 𝒰 (𝓝 (A' (f x.1.1) y)) := by
    have hq : ∀ᶠ q in 𝒰, q ∈ quotientDomain U := h𝒰 self_mem_nhdsWithin
    have hb : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => f q.2.1.1) 𝒰 (𝓝 (f x.1.1)) :=
      ((hf.continuousOn.continuousAt ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds
        hx)).tendsto.comp (continuous_snd.fst.fst.tendsto (0, x))).mono_left
          (h𝒰.trans nhdsWithin_le_nhds)
    have hr : Tendsto (fun q => (q.1 * s q, ((f q.2.1.1, (s q : ℝ)⁻¹ • (coneQuotient g q).1),
        OpenCone.scale (s q)⁻¹ (coneQuotient g q).2))) 𝒰
        (𝓝[quotientDomain U'] (0, ((f x.1.1, y.1), y.2))) := by
      rw [nhdsWithin_quotientDomain hU' hfx]
      exact (tendsto_nhdsWithin_iff.2 ⟨hs0, hq.mono fun q hq => mul_pos hq.1 (hs q)⟩).prodMk
        ((hb.prodMk_nhds hy.fst_nhds).prodMk_nhds hy.snd_nhds)
    refine ((hψ' _ hfx).comp hr).congr' (hq.mono fun q hq => ?_)
    have h0 : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 hq.1).ne'
    have h1 : (s q : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hs q)).ne'
    have h2 : coneRay (q.1 * s q, ((f q.2.1.1, (s q : ℝ)⁻¹ • (coneQuotient g q).1),
        OpenCone.scale (s q)⁻¹ (coneQuotient g q).2)) = g (coneRay q) := by
      refine Prod.ext ?_ ?_
      · simp only [coneRay, coneQuotient, hfg _ hq.2.1, NNReal.coe_mul, mul_smul, smul_inv_smul₀ h1,
          smul_inv_smul₀ h0, add_sub_cancel]
      · simp only [coneRay, coneQuotient, OpenCone.scale_scale]
        rw [mul_assoc, mul_inv_cancel_left₀ (hs q).ne', mul_inv_cancel₀ hq.1.ne',
          OpenCone.scale_one]
    simp only [Function.comp_apply, h2, hgψ _ hq.2.2, ← hfg _ hq.2.1, hgψ _ hq.2.1, NNReal.coe_mul,
      mul_inv_rev, mul_smul]
  -- by homogeneity, only the zero tangent has derivative zero
  have hzero (w : F × OpenCone Z) (hw : A' (f x.1.1) w = 0) :
      ‖w.1‖₊ + OpenCone.radius w.2 = 0 := by
    by_contra h
    refine infinite_of_injOn_mapsTo (s := Ioi (0 : ℝ≥0))
      (f := fun s => ((s : ℝ) • w.1, OpenCone.scale s w.2)) ?_ ?_ (Ioi_infinite 0) (hA' _ hfx 0)
    · intro s _ t _ hst
      have h1 := congrArg (fun w : F × OpenCone Z => ‖w.1‖₊ + OpenCone.radius w.2) hst
      simpa [nnnorm_smul, ← mul_add, h] using h1
    · exact fun s hs => (hψ'.map_smul hU' hfx w hs).trans (by rw [hw, smul_zero])
  refine exists_tendsto_of_ultrafilter self_mem_nhdsWithin (continuousOn_coneQuotient hg) ?_
    (hA' _ hfx (A x.1.1 (x.1.2, x.2))) fun 𝒰 h𝒰 => ?_
  · intro t ht
    rw [nhdsWithin_quotientDomain hU hx] at ht ⊢
    obtain ⟨⟨ε, V⟩, ⟨hε, hV⟩, h⟩ := ((nhdsGT_basis (0 : ℝ≥0)).prod
      (LocallyConnectedSpace.open_connected_basis x)).mem_iff.1 ht
    exact ⟨_, prod_mem_prod (Ioo_mem_nhdsGT hε) (hV.1.mem_nhds hV.2.1), h,
      isPreconnected_Ioo.prod hV.2.2.isPreconnected⟩
  · let N : ℝ≥0 × ((E × E) × OpenCone Y) → ℝ≥0 := fun q =>
      1 + ‖(coneQuotient g q).1‖₊ + OpenCone.radius (coneQuotient g q).2
    have hN (q) : 0 < N q := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos zero_le)
      zero_le
    have hN0 : Tendsto (fun q => q.1 * N q) 𝒰 (𝓝 0) := by
      have h1 := (hg.continuousAt (hU.mem_nhds hx)).tendsto
      rw [hfg _ hx] at h1
      have h2 := h1.comp (tendsto_coneRay x)
      have h3 := h1.comp ((continuous_snd.fst.fst.prodMk continuous_const).tendsto'
        ((0 : ℝ≥0), x) (x.1.1, (OpenCone.apex : OpenCone Y)) rfl)
      have h4 := (continuous_fst.tendsto ((0 : ℝ≥0), x)).add (h2.fst_nhds.sub h3.fst_nhds).nnnorm
        |>.add ((OpenCone.continuous_radius.tendsto _).comp h2.snd_nhds)
      simp only [sub_self, nnnorm_zero, OpenCone.radius_apex, add_zero] at h4
      refine (h4.mono_left (h𝒰.trans nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [h𝒰 self_mem_nhdsWithin] with q hq
      simp only [N, coneQuotient, nnnorm_smul, OpenCone.radius_scale, mul_add, mul_one, nnnorm_inv,
        NNReal.nnnorm_eq, Function.comp_apply, mul_inv_cancel_left₀ hq.1.ne']
    have hN1 (q) : (N q)⁻¹ + ‖(N q : ℝ)⁻¹ • (coneQuotient g q).1‖₊ +
        OpenCone.radius (OpenCone.scale (N q)⁻¹ (coneQuotient g q).2) = 1 := by
      rw [nnnorm_smul, nnnorm_inv, NNReal.nnnorm_eq, OpenCone.radius_scale]
      nth_rw 1 [← mul_one (N q)⁻¹]
      rw [← mul_add, ← mul_add]
      exact inv_mul_cancel₀ (hN q).ne'
    obtain ⟨⟨ν, y⟩, -, hy⟩ := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).prod
      ((isCompact_closedBall (0 : F) 1).prod (OpenCone.isCompact_radius_le (X := Z) 1)))
        |>.ultrafilter_le_nhds (𝒰.map fun q => ((N q)⁻¹, (((N q : ℝ)⁻¹ • (coneQuotient g q).1,
          OpenCone.scale (N q)⁻¹ (coneQuotient g q).2)))) <| by
      refine tendsto_principal.2 (.of_forall fun q => ⟨⟨zero_le, ?_⟩, ?_, ?_⟩)
      · exact (le_add_right (le_add_right le_rfl)).trans_eq (hN1 q)
      · exact mem_closedBall_zero_iff.2
          (NNReal.coe_le_coe.2 ((le_add_right (le_add_left le_rfl)).trans_eq (hN1 q)))
      · exact (le_add_left le_rfl).trans_eq (hN1 q)
    change Tendsto _ _ _ at hy
    have hy1 : ν + ‖y.1‖₊ + OpenCone.radius y.2 = 1 := by
      refine tendsto_nhds_unique ((hy.fst_nhds.add hy.snd_nhds.fst_nhds.nnnorm).add
        ((OpenCone.continuous_radius.tendsto _).comp hy.snd_nhds.snd_nhds)) ?_
      exact tendsto_const_nhds.congr fun q => (hN1 q).symm
    have hA := (hψ _ hx).mono_left h𝒰
    have hν : ν ≠ 0 := by
      rintro rfl
      have h1 := hlim h𝒰 hN hN0 hy.snd_nhds
      have h2 := ((NNReal.continuous_coe.tendsto _).comp hy.fst_nhds).smul hA
      have h3 := hzero y (tendsto_nhds_unique h1 (by simpa using h2))
      rw [add_assoc, h3] at hy1
      simp at hy1
    have hlim' : Tendsto (coneQuotient g) 𝒰 (𝓝 ((ν⁻¹ : ℝ≥0) • y.1, OpenCone.scale ν⁻¹ y.2)) := by
      have h1 : Tendsto N 𝒰 (𝓝 ν⁻¹) := (hy.fst_nhds.inv₀ hν).congr fun q => inv_inv _
      refine ((h1.smul hy.snd_nhds.fst_nhds).prodMk_nhds
        ((Conical.continuous_scale₂.tendsto (ν⁻¹, y.2)).comp
          (h1.prodMk_nhds hy.snd_nhds.snd_nhds))).congr fun q => ?_
      refine Prod.ext ?_ ?_
      · simp only [NNReal.smul_def]
        exact smul_inv_smul₀ (NNReal.coe_pos.2 (hN q)).ne' _
      · simp only [Function.comp_apply, OpenCone.scale_scale, mul_inv_cancel₀ (hN q).ne',
          OpenCone.scale_one]
    refine ⟨_, ?_, hlim'⟩
    refine tendsto_nhds_unique (hlim h𝒰 (s := fun _ => 1) (fun _ => one_pos) ?_ ?_) ?_
    · simpa using (continuous_fst.tendsto ((0 : ℝ≥0), x)).mono_left (h𝒰.trans nhdsWithin_le_nhds)
    · simpa using hlim'
    · simpa using hA

end Topology
