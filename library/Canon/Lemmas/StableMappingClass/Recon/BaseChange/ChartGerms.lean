/-
Cocycles over balls and spheres of an orbifold chart.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ChartBall
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GroupCover
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Spanned
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Over a chart

Let `S` be closed in `P × X` and `c` a chart of `P` of dimension `d + 1`.  Pulling back to the
domain, where the coordinates tell the points apart, and averaging over the group of the chart
gives: over a part of a ball outside `Z` the classes of degree `2 + 2 (d + 1)` are null, those of
`P` of degree `2 (d + 1)` are, and over a part of a sphere the classes of degree one less are
spanned; over the part of a ball in `Z`, covered by hyperplanes, the classes of degree at least
`2 d + 3` are null.

## Main results

* `isNullNear_over_chartBall`, `isNullNear_chartBall`, `isSpannedOver_chartSphere`;
* `isNullNear_over_hyperplanes`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u w

noncomputable section

namespace StableMappingClass.Recon

variable {d : ℕ} {P X : Type u} [TopologicalSpace P] [TopologicalSpace X]

/-- The points of the domain have contractible neighbourhoods. -/
theorem isLocallyContractibleAt_source (c : OrbifoldChart d P) (v : c.source) :
    IsLocallyContractibleAt v :=
  (isLocallyContractibleAt_normedSpace (v : Fin d → ℂ)).subtype c.isOpen_source

/-- The real coordinates on the domain. -/
def sourceCoord (c : OrbifoldChart d P) (v : c.source) : Fin (2 * d) → ℝ :=
  fun j => realCoord d v j

/-- The real coordinates are continuous. -/
theorem continuous_sourceCoord (c : OrbifoldChart d P) : Continuous (sourceCoord c) :=
  continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
    ((realCoord d).continuous.comp continuous_subtype_val)

/-- The real coordinates tell the points apart. -/
theorem sourceCoord_injective (c : OrbifoldChart d P) : Function.Injective (sourceCoord c) :=
  fun _ _ h => Subtype.ext ((realCoord d).injective (PiLp.ext fun j => congrFun h j))

/-- Two vectors with one projection along `u` differ by a multiple of `u`. -/
theorem eq_add_smul_of_projection {u v v' : Fin (d + 1) → ℂ} {i₀ : Fin (d + 1)} (hi₀ : u i₀ ≠ 0)
    (h : ∀ l, v (Fin.succAbove i₀ l) - v i₀ / u i₀ * u (Fin.succAbove i₀ l) =
      v' (Fin.succAbove i₀ l) - v' i₀ / u i₀ * u (Fin.succAbove i₀ l)) :
    v' = v + ((v' i₀ - v i₀) / u i₀) • u := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨l, rfl⟩
  · rw [div_mul_cancel₀ _ hi₀]
    ring
  · rw [sub_div]
    linear_combination -(h l)

/-- The projection to `ℂ^d` along `u`, given by its coordinate `i₀`. -/
def projectionAlong (u : Fin (d + 1) → ℂ) (i₀ : Fin (d + 1)) (v : Fin (d + 1) → ℂ) :
    Fin (2 * d) → ℝ :=
  fun i => realCoord d (fun l => v (Fin.succAbove i₀ l) -
    v i₀ / u i₀ * u (Fin.succAbove i₀ l)) i

/-- The projection along a vector is continuous. -/
theorem continuous_projectionAlong (u : Fin (d + 1) → ℂ) (i₀ : Fin (d + 1)) :
    Continuous (projectionAlong u i₀) := by
  have hi : ∀ i : Fin (d + 1), Continuous fun v : Fin (d + 1) → ℂ => v i := fun i =>
    continuous_apply i
  have hq : Continuous fun v : Fin (d + 1) → ℂ => fun l => v (Fin.succAbove i₀ l) -
      v i₀ / u i₀ * u (Fin.succAbove i₀ l) := by
    refine continuous_pi fun l => ?_
    exact (hi _).sub (((hi i₀).div_const _).mul continuous_const)
  exact continuous_pi fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp ((realCoord d).continuous.comp hq)

/-- A projection along a general vector is injective on each of finitely many hyperplanes. -/
theorem exists_injOn_hyperplanes {κ : Type*} [Finite κ]
    {ℓ : κ → Module.Dual ℂ (Fin (d + 1) → ℂ)} (hℓ : ∀ k, ℓ k ≠ 0) :
    ∃ p : (Fin (d + 1) → ℂ) → Fin (2 * d) → ℝ, Continuous p ∧
      ∀ k, InjOn p {v | ℓ k v = 0} := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨fun _ => 0, continuous_const, isEmptyElim⟩
  obtain ⟨u, hu⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun k => LinearMap.ker (ℓ k)) fun k hk => hℓ k (LinearMap.ker_eq_top.1 hk)
  have hu' : ∀ k, ℓ k u ≠ 0 := fun k h => hu k (LinearMap.mem_ker.2 h)
  obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.1 fun h : u = 0 =>
    hu' (Classical.arbitrary κ) (by rw [h, map_zero])
  refine ⟨projectionAlong u i₀, continuous_projectionAlong u i₀, fun k v hv v' hv' h => ?_⟩
  have hdiff := eq_add_smul_of_projection hi₀
    (congrFun ((realCoord d).injective (PiLp.ext fun i => congrFun h i)))
  have hv0 : ℓ k v = 0 := hv
  have hv0' : ℓ k v' = 0 := hv'
  rw [hdiff, map_add, hv0, map_smul, zero_add, smul_eq_mul, mul_eq_zero] at hv0'
  rw [hdiff, hv0'.resolve_right (hu' k), zero_smul, add_zero]

variable [T2Space P] [T2Space X] {c : OrbifoldChart d P} {r : ℝ} {K : Set P} {j : ℕ}

/-- A cocycle over a part of a ball is null when its pull-back to the domain is. -/
theorem isNullNear_of_chart_prod [CompactSpace X] (hP : ∀ p : P, IsLocallyContractibleAt p)
    (hX : ∀ x : X, IsLocallyContractibleAt x) {S : Set (P × X)} (hS : IsClosed S)
    (hr : IsSmallRadius c r) (hK : IsCompact K) (hKr : K ⊆ chartBall c r)
    {u : singularCochain (P × X) ℂ j} (hu : IsClosedNear (S ∩ Prod.fst ⁻¹' K) u)
    (h : IsNullNear ((c.map.prodMap (ContinuousMap.id X) ⁻¹' S) ∩
        Prod.fst ⁻¹' (c.map ⁻¹' K))
      (singularCochainTransport ℂ (c.map.prodMap (ContinuousMap.id X)) j u)) :
    IsNullNear (S ∩ Prod.fst ⁻¹' K) u := by
  let := Fintype.ofFinite c.G
  refine isNullNear_of_pullback_prodMap (π := c.map) (A := c.G) c.map_smul
    (fun y y' h => (c.map_eq_iff y y').1 h) c.isOpenMap_map
    (fun z => ((hP z.1).prod (hX z.2)).isAcyclicAt)
    (fun z => ((isLocallyContractibleAt_source c z.1).prod (hX z.2)).isAcyclicAt)
    (isCompact_inter_preimage_fst hS hK)
    (fun z hz => chartBall_subset_range hr (hKr hz.2)) hu h

/-- A cocycle of the orbifold over a part of a ball is null when its pull-back to the domain is. -/
theorem isNullNear_of_chart (hP : ∀ p : P, IsLocallyContractibleAt p)
    (hr : IsSmallRadius c r) (hK : IsCompact K) (hKr : K ⊆ chartBall c r)
    {u : singularCochain P ℂ j} (hu : IsClosedNear K u)
    (h : IsNullNear (c.map ⁻¹' K) (singularCochainTransport ℂ c.map j u)) :
    IsNullNear K u := by
  let := Fintype.ofFinite c.G
  refine isNullNear_of_pullback (π := c.map) (A := c.G) c.map_smul
    (fun y y' h => (c.map_eq_iff y y').1 h) c.isOpenMap_map (fun z => (hP z).isAcyclicAt)
    (fun z => (isLocallyContractibleAt_source c z).isAcyclicAt) hK
    (fun z hz => chartBall_subset_range hr (hKr hz)) hu h

section Top

variable {d : ℕ} {c : OrbifoldChart (d + 1) P} {r : ℝ} {T : Set P}

/-- **The orbifold over a ball.**  Over a part of a ball the classes of the top degree are null. -/
theorem isNullNear_chartBall (hP : ∀ p : P, IsLocallyContractibleAt p) (hr : IsSmallRadius c r)
    (hK : IsCompact K) (hKr : K ⊆ chartBall c r) (hj : j = 2 * d + 1 + 1)
    {u : singularCochain P ℂ j} (hu : IsClosedNear K u) : IsNullNear K u := by
  refine isNullNear_of_chart hP hr hK hKr hu ?_
  have hacyc := fun y : c.source => (isLocallyContractibleAt_source c y).isAcyclicAt
  have hpt : ∀ a : Fin (2 * d + 1 + 1) → ℝ,
      (c.map ⁻¹' K ∩ sourceCoord c ⁻¹' {a}).Subsingleton := fun a x hx y hy =>
    sourceCoord_injective c (hx.2.trans hy.2.symm)
  refine isNullNear_of_coordinates_of_isExtendable (m := 2 * d + 1) (b := 0) (f := sourceCoord c)
    (isCompact_preimage_of_subset_chartBall hr hK hKr) (continuous_sourceCoord c).continuousOn
    (fun a i hi v hv => ?_) (fun a v hv => ?_) (by omega) (hu.transport c.map)
  · obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    obtain h | ⟨y, h⟩ := (hpt a).eq_empty_or_singleton
    · rw [h]
      exact isNullNear_empty v
    · rw [h] at hv ⊢
      obtain ⟨N, hN, hyN, hv⟩ := hv
      obtain ⟨N', hN', hyN', -, hk⟩ := (hacyc y).exists_null N hN (hyN rfl) i v hv
      exact ⟨N', hN', singleton_subset_iff.2 hyN', hk⟩
  · obtain h | ⟨y, h⟩ := (hpt a).eq_empty_or_singleton
    · exact ⟨0, isClosedNear_zero _, h ▸ isNullNear_empty _⟩
    · rw [h] at hv ⊢
      obtain ⟨N, hN, hyN, hv⟩ := hv
      obtain ⟨N', a', hN', hyN', -, hk⟩ := (hacyc y).exists_const N hN (hyN rfl) v hv
      refine ⟨fun _ => a', ⟨univ, isOpen_univ, subset_univ _,
        isRelCocycleOn_univ_iff.2 fun σ _ => ?_⟩,
        isNullNear_of_isVanishingOn hN' (singleton_subset_iff.2 hyN') hk⟩
      rw [singularCoboundary_apply, Fin.sum_univ_two]
      simp

variable [CompactSpace X] {ι : Type w} [Fintype ι] {e : ι → singularCocyclesB ℂ X ℂ 2}
  {S : Set (P × X)}

omit [T2Space P] [T2Space X] [CompactSpace X] in
/-- The bound passes to the domain. -/
theorem FibreBound.domain {b : ℕ} (h : FibreBound S T b) :
    FibreBound (c.map.prodMap (ContinuousMap.id X) ⁻¹' S) (c.map ⁻¹' T) b :=
  fun q hq => h (c.map q) hq

omit [T2Space P] [T2Space X] [CompactSpace X] in
/-- The spanning passes to the domain. -/
theorem FibreSpan.domain (h : FibreSpan S T fun i => (e i).1) :
    FibreSpan (c.map.prodMap (ContinuousMap.id X) ⁻¹' S) (c.map ⁻¹' T)
      fun i => (e i).1 :=
  fun q hq => h (c.map q) hq

/-- **Over a ball.**  Over a part of a ball with spanned fibres the classes of degree two more
than the top are null. -/
theorem isNullNear_over_chartBall (hP : ∀ p : P, IsLocallyContractibleAt p)
    (hX : ∀ x : X, IsLocallyContractibleAt x) (hspan : FibreSpan S T fun i => (e i).1)
    (hfib : FibreBound S T 3) (hS : IsClosed S) (hr : IsSmallRadius c r) (hK : IsCompact K)
    (hKr : K ⊆ chartBall c r) (hKT : K ⊆ T) (hj : j = 2 + (2 * d + 1 + 1))
    {u : singularCochain (P × X) ℂ j} (hu : IsClosedNear (S ∩ Prod.fst ⁻¹' K) u) :
    IsNullNear (S ∩ Prod.fst ⁻¹' K) u :=
  isNullNear_of_chart_prod hP hX hS hr hK hKr hu <|
    hspan.domain.isNullNear (n := 2 * d + 1) (g := sourceCoord c) hfib.domain
      (fun i => LinearMap.mem_ker.1 (e i).2) (hS.preimage (map_continuous _))
      (isCompact_preimage_of_subset_chartBall hr hK hKr) (preimage_mono hKT)
      (continuous_sourceCoord c).continuousOn (sourceCoord_injective c).injOn
      (fun y _ => isLocallyContractibleAt_source c y) (by omega)
      ((hu.transport (c.map.prodMap (ContinuousMap.id X))).mono fun y hy => hy)

/-- **Over a sphere.**  Over a part of a sphere with spanned fibres the classes of degree one more
than the top are spanned. -/
theorem isSpannedOver_chartSphere (hP : ∀ p : P, IsLocallyContractibleAt p)
    (hX : ∀ x : X, IsLocallyContractibleAt x) (hspan : FibreSpan S T fun i => (e i).1)
    (hfib : FibreBound S T 3) (hS : IsClosed S) (h0 : 0 < r) (hr : IsSmallRadius c r)
    (hK : IsCompact K) (hKr : K ⊆ chartSphere c r) (hKT : K ⊆ T) :
    IsSpannedOver e S K (2 * d + 1) := by
  intro u hu
  have hKb : K ⊆ chartBall c r := hKr.trans ((chartSphere_eq hr).le.trans sdiff_subset)
  let := Fintype.ofFinite c.G
  set L := c.map ⁻¹' K
  set S' := c.map.prodMap (ContinuousMap.id X) ⁻¹' S
  have hsize : ∀ v ∈ L, chartSize c (v : Fin (d + 1) → ℂ) = r := fun v hv =>
    chartSize_eq_of_mem_chartSphere hr v.2 (hKr hv)
  have hup : IsSpannedOver e S' L (2 * d + 1) := by
    refine isSpannedOver_of_directions e hspan.domain hfib.domain (hS.preimage (map_continuous _))
      (f := sourceCoord c) (isCompact_preimage_of_subset_chartBall hr hK hKb) (preimage_mono hKT)
      (fun y _ => isLocallyContractibleAt_source c y) (continuous_sourceCoord c).continuousOn
      (fun v hv h => ?_) fun v hv v' hv' t ht h => ?_
    · refine ne_zero_of_chartSize_pos c (h0.trans_eq (hsize v hv).symm)
        ((realCoord (d + 1)).injective ?_)
      rw [map_zero]
      exact PiLp.ext fun i => congrFun h i
    · have hv't : (v' : Fin (d + 1) → ℂ) = t • (v : Fin (d + 1) → ℂ) :=
        (realCoord (d + 1)).injective (by
          rw [map_smul]
          exact PiLp.ext fun i => congrFun h i)
      have := hsize v' hv'
      rw [hv't, chartSize_smul c ht.le, hsize v hv] at this
      have ht1 : t = 1 := by
        have h' : t * r = 1 * r := by rw [this, one_mul]
        exact mul_right_cancel₀ h0.ne' h'
      exact Subtype.ext (by rw [hv't, ht1, one_smul])
  set p' := c.map.prodMap (ContinuousMap.id X) with hp'
  set u' := singularCochainTransport ℂ p' (2 + (2 * d + 1)) u with hu'
  obtain ⟨v, hv, hn⟩ := hup u' ((hu.transport p').mono fun y hy => hy)
  -- the average is a solution as well
  let vbar : ι → singularCochain c.source ℂ (2 * d + 1) := fun i =>
    GermTarget.groupAverage c.G (2 * d + 1) (v i)
  have hvbar : ∀ i, IsClosedNear L (vbar i) := fun i => by
    simp only [vbar, GermTarget.groupAverage_apply]
    refine (isClosedNear_sum _ fun γ _ => ?_).smul _
    refine ((hv i).transport (translateMap c.G γ)).mono fun y hy => ?_
    show c.map (γ • y) ∈ K
    exact (c.map_smul γ y).symm ▸ hy
  have hnull : IsNullNear (S' ∩ Prod.fst ⁻¹' L) (u' - crossSum e vbar) := by
    have htr : ∀ γ : c.G, IsNullNear (S' ∩ Prod.fst ⁻¹' L) (u' - crossSum e fun i =>
        singularCochainTransport ℂ (translateMap c.G γ) (2 * d + 1) (v i)) := fun γ => by
      have h := hn.transport ((translateMap c.G γ).prodMap (ContinuousMap.id X))
      rw [map_sub, transport_crossSum, hu', singularCochainTransport_comp,
        show p'.comp ((translateMap c.G γ).prodMap (ContinuousMap.id X)) = p' from
          ContinuousMap.ext fun y => Prod.ext (c.map_smul γ y.1) rfl, ← hu'] at h
      refine h.mono fun y hy => ⟨?_, ?_⟩
      · show (c.map (γ • y.1), y.2) ∈ S
        exact (c.map_smul γ y.1).symm ▸ hy.1
      · show c.map (γ • y.1) ∈ K
        exact (c.map_smul γ y.1).symm ▸ hy.2
    have hsum := (isNullNear_sum Finset.univ fun γ _ => htr γ).smul (Fintype.card c.G : ℂ)⁻¹
    have hcard : (Fintype.card c.G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hvb : vbar = (Fintype.card c.G : ℂ)⁻¹ • ∑ γ : c.G, fun i =>
        singularCochainTransport ℂ (translateMap c.G γ) (2 * d + 1) (v i) := funext fun i => by
      simp only [vbar, GermTarget.groupAverage_apply, Pi.smul_apply, Finset.sum_apply]
    have hadd : ∀ (s : Finset c.G) (f : c.G → ι → singularCochain c.source ℂ (2 * d + 1)),
        crossSum e (∑ γ ∈ s, f γ) = ∑ γ ∈ s, crossSum (X := X) e (f γ) := fun s f =>
      map_sum (AddMonoidHom.mk' (crossSum (X := X) e) (crossSum_add e)) f s
    rw [hvb, crossSum_smul, hadd]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul] at hsum
    exact hsum
  -- descend the coefficients
  have hdesc : ∀ i, ∃ w : singularCochain P ℂ (2 * d + 1), IsClosedNear K w ∧
      IsNullNear L (singularCochainTransport ℂ c.map (2 * d + 1) w - vbar i) := fun i => by
    refine exists_isClosedNear_pullback (π := c.map) (A := c.G) c.map_smul
      (fun y y' h => (c.map_eq_iff y y').1 h) c.isOpenMap_map (fun z => (hP z).isAcyclicAt)
      (fun z => (isLocallyContractibleAt_source c z).isAcyclicAt) hK
      (hKb.trans (chartBall_subset_range hr)) (hvbar i)
      fun γ => GermTarget.transport_groupAverage c.G γ _ _
  choose w hw hwn using hdesc
  refine ⟨w, hw, isNullNear_of_chart_prod hP hX hS hr hK hKb
    (hu.sub (isClosedNear_crossSum e hw fun y hy => hy.2)) ?_⟩
  rw [map_sub, transport_crossSum, ← hu']
  have hdiff : IsNullNear (S' ∩ Prod.fst ⁻¹' L) (crossSum e fun i =>
      singularCochainTransport ℂ c.map (2 * d + 1) (w i) - vbar i) :=
    isNullNear_crossSum e hwn fun y hy => hy.2
  have := hnull.sub hdiff
  rw [show (fun i => singularCochainTransport ℂ c.map (2 * d + 1) (w i) - vbar i) =
      (fun i => singularCochainTransport ℂ c.map (2 * d + 1) (w i)) - vbar from rfl,
    crossSum_sub, sub_sub_sub_cancel_right] at this
  exact this

/-- **Over hyperplanes.**  Over the part of a ball covered by finitely many hyperplanes of the
domain the classes of degree at least `2 d + 3` are null. -/
theorem isNullNear_over_hyperplanes (hP : ∀ p : P, IsLocallyContractibleAt p)
    (hX : ∀ x : X, IsLocallyContractibleAt x) (hfib : FibreBound S T 3) (hS : IsClosed S)
    (hr : IsSmallRadius c r) (hK : IsCompact K) (hKr : K ⊆ chartBall c r) (hKT : K ⊆ T)
    {κ : Type*} [Finite κ] {ℓ : κ → Module.Dual ℂ (Fin (d + 1) → ℂ)} (hℓ : ∀ k, ℓ k ≠ 0)
    (hcov : ∀ v ∈ c.source, c.toFun v ∈ K → ∃ k, ℓ k v = 0) (hj : 2 * d + 3 ≤ j)
    {u : singularCochain (P × X) ℂ j} (hu : IsClosedNear (S ∩ Prod.fst ⁻¹' K) u) :
    IsNullNear (S ∩ Prod.fst ⁻¹' K) u := by
  refine isNullNear_of_chart_prod hP hX hS hr hK hKr hu ?_
  obtain ⟨p, hp, hinj⟩ := exists_injOn_hyperplanes hℓ
  have hfin : ∀ a, (c.map ⁻¹' K ∩ (fun v : c.source => p v) ⁻¹' {a}).Finite := fun a => by
    have hsub : ∀ k, ((fun v : c.source => p v) ⁻¹' {a} ∩
        Subtype.val ⁻¹' {w | ℓ k w = 0}).Subsingleton := fun k v hv v' hv' =>
      Subtype.ext (hinj k hv.2 hv'.2 (hv.1.trans hv'.1.symm))
    refine (Set.finite_iUnion fun k => (hsub k).finite).subset fun v hv => ?_
    obtain ⟨k, hk⟩ := hcov v v.2 hv.1
    exact mem_iUnion.2 ⟨k, hv.2, hk⟩
  exact hfib.domain.isNullNear (by decide) (hS.preimage (map_continuous _))
    (isCompact_preimage_of_subset_chartBall hr hK hKr) (preimage_mono hKT)
    (hp.comp continuous_subtype_val).continuousOn hfin
    (fun y _ => isLocallyContractibleAt_source c y) (by omega)
    ((hu.transport (c.map.prodMap (ContinuousMap.id X))).mono fun y hy => hy)

end Top

end StableMappingClass.Recon
