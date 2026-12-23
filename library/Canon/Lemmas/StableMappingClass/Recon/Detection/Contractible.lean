/-
Locally contractible points have no local cohomology.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane
import Canon.Lemmas.StableMappingClass.Recon.Detection.PointGerm
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart

/-!
# Local contractibility

A point is locally contractible when in each of its neighbourhoods a smaller one contracts to a
point.  There is then no cohomology near the point but the constants.  The centre of an orbifold
chart is such a point, the contraction being the linear one, and the property passes to open
subspaces and finite products.

## Main definitions

* `StableMappingClass.Recon.IsLocallyContractibleAt x`.

## Main results

* `StableMappingClass.Recon.IsLocallyContractibleAt.isAcyclicAt`.
* `StableMappingClass.Recon.isLocallyContractibleAt_center`: the centre of a chart.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X]

/-- In every neighbourhood of `x` a smaller one contracts to a point. -/
def IsLocallyContractibleAt (x : X) : Prop :=
  ∀ N : Set X, IsOpen N → x ∈ N → ∃ N' : Set X, IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧
    ∃ (H : C(unitInterval × N', X)) (p : X),
      (∀ a, H a ∈ N) ∧ (∀ y, H (0, y) = (y : X)) ∧ ∀ y, H (1, y) = p

/-- A cocycle of positive degree of a point takes the value zero on the cycles. -/
theorem value_eq_zero_of_point {k : ℕ} (hk : k ≠ 0)
    {T : singularCochain (EuclideanSpace ℝ (Fin 0)) ℂ k}
    (hT : singularCoboundary ℂ (EuclideanSpace ℝ (Fin 0)) ℂ k T = 0)
    {z : singularChain (EuclideanSpace ℝ (Fin 0)) k}
    (hz : singularChainBoundary (EuclideanSpace ℝ (Fin 0)) k z = 0) :
    Finsupp.linearCombination ℤ T z = 0 := by
  have hrel := homologousRel_compl_zero_of_isOpenEmbedding (f := id) isOpen_univ
    isOpen_univ.isOpenEmbedding_subtypeVal isCompact_singleton (subset_univ {0})
    (by rw [image_id]; exact convex_singleton _) hk z
    (by rw [hz]; exact Submodule.zero_mem _)
  refine (hrel.linearCombination_eq ?_ hT).trans (map_zero _)
  intro σ hσ
  obtain ⟨t⟩ : Nonempty (stdSimplex ℝ (Fin (k + 1))) := inferInstance
  exact absurd (Subsingleton.elim _ _) (hσ t)

/-- **No local cohomology.** -/
theorem IsLocallyContractibleAt.isAcyclicAt {x : X} (hx : IsLocallyContractibleAt x) :
    IsAcyclicAt x := by
  have key : ∀ N : Set X, IsOpen N → x ∈ N → ∃ N', IsOpen N' ∧ x ∈ N' ∧ N' ⊆ N ∧ ∃ p : X, p ∈ N ∧
      ∀ (k : ℕ) (T : singularCochain X ℂ k), IsRelCocycleOn univ N T →
        ∀ z : singularChain N' k, singularChainBoundary N' k z = 0 →
          Finsupp.linearCombination ℤ T (singularChainPush k (subsetInclusion N') z) =
            Finsupp.linearCombination ℤ T (singularChainPush k (ContinuousMap.const N' p) z) := by
    intro N hN hxN
    obtain ⟨N', hN', hxN', hN'N, H, p, hH, h0, h1⟩ := hx N hN hxN
    refine ⟨N', hN', hxN', hN'N, p, h1 ⟨x, hxN'⟩ ▸ hH _, fun k T hT z hz => ?_⟩
    have h := hT.value_eq_of_homotopy H hH (A := ∅) (fun a ha => ha.elim)
      (c := z) (by rw [hz]; exact Submodule.zero_mem _)
    rw [show homotopySlice H 0 = subsetInclusion N' from ContinuousMap.ext h0,
      show homotopySlice H 1 = ContinuousMap.const N' p from ContinuousMap.ext h1] at h
    exact h.symm
  refine ⟨fun N hN hxN u hu => ?_, fun N hN hxN k u hu => ?_⟩
  · obtain ⟨N', hN', hxN', hN'N, p, -, hval⟩ := key N hN hxN
    refine ⟨N', u (SingularSimplex.vertexAt p), hN', hxN', hN'N, fun σ hσ => ?_⟩
    obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have hy : y ∈ N' := by
      have := hσ default
      rwa [toMap_vertexAt_apply] at this
    have h := hval 0 u hu (Finsupp.single (SingularSimplex.vertexAt (⟨y, hy⟩ : N')) 1) rfl
    have hv : ∀ f : C(N', X), singularSimplexMap 0 f (SingularSimplex.vertexAt ⟨y, hy⟩) =
        SingularSimplex.vertexAt (f ⟨y, hy⟩) := fun f => SingularSimplex.ext_toMap fun t => by
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_vertexAt_apply,
        toMap_vertexAt_apply]
    rw [singularChainPush_single, singularChainPush_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, hv, hv] at h
    exact sub_eq_zero.2 h
  · obtain ⟨N', hN', hxN', hN'N, p, hp, hval⟩ := key N hN hxN
    refine ⟨N', hN', hxN', hN'N, fun z hz hdz => ?_⟩
    obtain ⟨d, rfl⟩ := exists_eq_push_subset hz
    have hdd : singularChainBoundary N' (k + 1) d = 0 := by
      have h := boundary_mem_of_push (A := (∅ : Set X)) (C := N') (d := d)
        (singularChainsIn_mono (fun y hy => hy.2 (mem_univ y)) _ hdz)
      exact eq_zero_of_mem_singularChainsIn_of_disjoint (S := Subtype.val ⁻¹' (∅ : Set X))
        (disjoint_left.2 fun y hy _ => hy) h h
    rw [hval _ u hu d hdd]
    let E := EuclideanSpace ℝ (Fin 0)
    let i : C(E, X) := ContinuousMap.const E p
    let q : C(N', E) := ContinuousMap.const N' 0
    have hfac : singularCochainMap ℂ ℂ (k + 1) (ContinuousMap.const N' p) u =
        singularCochainTransport ℂ q (k + 1) (singularCochainTransport ℂ i (k + 1) u) := by
      rw [singularCochainTransport_comp]
      exact funext fun σ => congrArg u (SingularSimplex.ext_toMap fun t => by
        rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
        rfl)
    rw [← linearCombination_singularCochainMap_eq (R := ℂ), hfac,
      ← linearCombination_singularChainTransport (R := ℂ)]
    refine value_eq_zero_of_point (Nat.succ_ne_zero k) ?_
      (singularChainBoundary_transport_eq_zero q hdd)
    rw [← singularCochainTransport_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((isVanishingOn_transport i hu.2).mono fun _ _ => hp)

/-- The centre of a chart is locally contractible. -/
theorem isLocallyContractibleAt_center {d : ℕ} (c : OrbifoldChart d X) :
    IsLocallyContractibleAt (c.toFun 0) := by
  intro N hN hxN
  have hopen : IsOpen (c.source ∩ c.toFun ⁻¹' N) :=
    c.continuousOn.isOpen_inter_preimage c.isOpen_source hN
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 ⟨c.zero_mem, hxN⟩
  -- an invariant convex neighbourhood of the origin
  let U : Set (Fin d → ℂ) := ⋂ γ : c.G, c.act γ ⁻¹' Metric.ball 0 ε
  have hU : IsOpen U := isOpen_iInter_of_finite fun γ =>
    Metric.isOpen_ball.preimage (c.act γ).continuous
  have hU0 : (0 : Fin d → ℂ) ∈ U := mem_iInter.2 fun γ => by simp [hε]
  have hUs : U ⊆ c.source ∩ c.toFun ⁻¹' N := fun v hv => hball (by
    have h := mem_iInter.1 hv 1
    rwa [mem_preimage, map_one] at h)
  have hlin : ∀ (γ : c.G) (s : ℝ) (v : Fin d → ℂ), c.act γ (s • v) = s • c.act γ v :=
    fun γ s v => (c.act γ).toLinearEquiv.toLinearMap.map_smul_of_tower s v
  have hUc : ∀ v ∈ U, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s • v ∈ U := fun v hv s hs hs1 =>
    mem_iInter.2 fun γ => by
      have h := mem_iInter.1 hv γ
      simp only [mem_preimage, Metric.mem_ball, dist_zero_right] at h ⊢
      rw [hlin]
      calc ‖s • c.act γ v‖ = s * ‖c.act γ v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs]
        _ ≤ 1 * ‖c.act γ v‖ := by gcongr
        _ < ε := by rwa [one_mul]
  let N' : Set X := c.toFun '' U
  have hN' : IsOpen N' := c.isOpen_image _ (hUs.trans inter_subset_left) hU
  let q : U → N' := fun v => ⟨c.toFun v, mem_image_of_mem _ v.2⟩
  have hqc : Continuous q :=
    ((c.continuousOn.mono (hUs.trans inter_subset_left)).domRestrict).subtype_mk _
  have hqs : Function.Surjective q := by
    rintro ⟨_, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  have hqo : IsOpenMap q := fun O hO => by
    have h : IsOpen (c.toFun '' (Subtype.val '' O)) := c.isOpen_image _
      ((Subtype.coe_image_subset U O).trans (hUs.trans inter_subset_left))
      (hU.isOpenMap_subtype_val O hO)
    refine ⟨_, h, ?_⟩
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, ⟨v, hv, rfl⟩, congrArg Subtype.val h⟩
  let F : C(unitInterval × U, X) :=
    ⟨fun a => c.toFun ((1 - (a.1 : ℝ)) • (a.2 : Fin d → ℂ)),
      c.continuousOn.comp_continuous (by fun_prop) fun a =>
        (hUs (hUc _ a.2.2 _ (sub_nonneg.2 a.1.2.2) (sub_le_self _ a.1.2.1))).1⟩
  let Q : C(unitInterval × U, unitInterval × N') :=
    ⟨Prod.map id q, continuous_id.prodMap hqc⟩
  have hquot : IsQuotientMap Q :=
    (IsOpenMap.id.prodMap hqo).isQuotientMap (continuous_id.prodMap hqc)
      (Function.surjective_id.prodMap hqs)
  have hF : Function.FactorsThrough F Q := by
    rintro ⟨t, v⟩ ⟨t', w⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    obtain ⟨γ, hγ⟩ := (c.eq_iff v (hUs v.2).1 w (hUs w.2).1).1
      (congrArg (fun a => (a.2 : X)) h)
    refine (c.eq_iff _ (hUs (hUc _ v.2 _ (sub_nonneg.2 t.2.2) (sub_le_self _ t.2.1))).1 _
      (hUs (hUc _ w.2 _ (sub_nonneg.2 t.2.2) (sub_le_self _ t.2.1))).1).2 ⟨γ, ?_⟩
    show c.act γ ((1 - (t : ℝ)) • (v : Fin d → ℂ)) = (1 - (t : ℝ)) • (w : Fin d → ℂ)
    rw [hlin, hγ]
  refine ⟨N', hN', mem_image_of_mem _ hU0, ?_,
    hquot.lift F hF, c.toFun 0, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hUs hv).2
  · rintro ⟨t, y⟩
    obtain ⟨v, rfl⟩ := hqs y
    rw [show hquot.lift F hF (t, q v) = F (t, v) from
      congrFun (congrArg DFunLike.coe (hquot.lift_comp F hF)) (t, v)]
    exact (hUs (hUc _ v.2 _ (sub_nonneg.2 t.2.2) (sub_le_self _ t.2.1))).2
  · intro y
    obtain ⟨v, rfl⟩ := hqs y
    rw [show hquot.lift F hF (0, q v) = F (0, v) from
      congrFun (congrArg DFunLike.coe (hquot.lift_comp F hF)) (0, v)]
    simp [F, q]
  · intro y
    obtain ⟨v, rfl⟩ := hqs y
    rw [show hquot.lift F hF (1, q v) = F (1, v) from
      congrFun (congrArg DFunLike.coe (hquot.lift_comp F hF)) (1, v)]
    simp [F]

/-- Local contractibility passes to open subspaces. -/
theorem IsLocallyContractibleAt.subtype {U : Set X} (hU : IsOpen U) {x : U}
    (hx : IsLocallyContractibleAt (x : X)) : IsLocallyContractibleAt x := by
  intro N hN hxN
  obtain ⟨M, hM, rfl⟩ := hN
  obtain ⟨N', hN', hxN', hN'M, H, p, hH, h0, h1⟩ := hx (M ∩ U) (hM.inter hU) ⟨hxN, x.2⟩
  let j : C((Subtype.val ⁻¹' N' : Set U), N') :=
    ⟨fun y => ⟨y.1.1, y.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨Subtype.val ⁻¹' N', hN'.preimage continuous_subtype_val, hxN',
    fun y hy => (hN'M hy).1,
    ⟨fun a => ⟨H (a.1, j a.2), (hH _).2⟩, by fun_prop⟩,
    ⟨p, h1 ⟨x, hxN'⟩ ▸ (hH _).2⟩, fun a => (hH _).1, fun y => Subtype.ext (h0 _),
    fun y => Subtype.ext (h1 _)⟩

/-- Local contractibility passes to finite products. -/
theorem isLocallyContractibleAt_pi {ι : Type*} [Finite ι] {Y : ι → Type v}
    [∀ i, TopologicalSpace (Y i)] {x : ∀ i, Y i} (hx : ∀ i, IsLocallyContractibleAt (x i)) :
    IsLocallyContractibleAt x := by
  intro N hN hxN
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hN x hxN
  classical
  let w : ∀ i, Set (Y i) := fun i => if i ∈ I then u i else univ
  have hw : ∀ i, IsOpen (w i) ∧ x i ∈ w i := fun i => by
    by_cases h : i ∈ I
    · simpa [w, h] using hu i h
    · simp [w, h]
  choose V hV hxV hVw H p hH h0 h1 using fun i => hx i (w i) (hw i).1 (hw i).2
  let ev : ∀ i, C((Set.univ.pi V : Set (∀ i, Y i)), V i) := fun i =>
    ⟨fun y => ⟨y.1 i, y.2 i (mem_univ i)⟩,
      ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩
  have hwN : ∀ y : ∀ i, Y i, (∀ i, y i ∈ w i) → y ∈ N := fun y hy => hsub fun i hi => by
    simpa [w, show i ∈ I from hi] using hy i
  refine ⟨Set.univ.pi V, isOpen_set_pi finite_univ fun i _ => hV i, fun i _ => hxV i,
    fun y hy => hwN y fun i => hVw i (hy i (mem_univ i)),
    ⟨fun a i => H i (a.1, ev i a.2), by fun_prop⟩, p, fun a => hwN _ fun i => hH i _,
    fun y => funext fun i => h0 i _, fun y => funext fun i => h1 i _⟩

end StableMappingClass.Recon
