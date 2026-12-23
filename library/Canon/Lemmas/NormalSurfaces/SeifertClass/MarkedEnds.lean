/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedGen
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedPresentation
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.HandleUnion
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeClasses

/-!
# A marked presentation from the ends of the punctured bundle

The manifold without the cores of the tubes of a system is the circle bundle over the punctured
base. If its group is twisted free on generators in which the meridian of each exceptional tube
is the word of its cone, and the fibre and the meridian of the regular tube are one conjugate of
the fibre and of the word of the base, with one sign, then the tubes give a marked presentation:
the solid tori kill exactly the meridians.

## Main results

* `NormalSurfaces.SeifertClass.surjective_and_exists_monoidHom_of_tubes`: meridians alone die.
* `NormalSurfaces.SeifertClass.exists_markedPresentation_of_ends`: the marked presentation.
-/

open Set Manifold3 FundamentalGroup
open scoped Manifold

universe u v

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} {r : ℕ}
  {V : Fin (r + 1) → S.FibredTube}

/-- A point of a tube off its core lies off all cores of a disjoint family of tubes. -/
theorem toFun_mem_compl_iUnion_core
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun)) (k : Fin (r + 1))
    {a : Metric.closedBall (0 : ℂ) 1 × Circle} (ha : (a.1 : ℂ) ≠ 0) :
    (V k).toFun a ∈ (⋃ l, (V l).core)ᶜ := by
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  rintro l ⟨a', ha', he⟩
  by_cases h : l = k
  · subst h
    exact ha ((V l).isClosedEmbedding.injective he ▸ ha')
  · exact disjoint_left.1 (hV h) ⟨a', he⟩ ⟨a, rfl⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- A point of an open tube is off all cores exactly when it is off its own. -/
theorem openTube_mem_iff
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    {U : Set M} (hU : U = (⋃ l, (V l).core)ᶜ) (k : Fin (r + 1)) (a : ℂ × Circle) :
    (V k).openTube a ∈ U ↔ a.1 ≠ 0 := by
  have hmem : ∀ k (a : Metric.closedBall (0 : ℂ) 1 × Circle), (a.1 : ℂ) ≠ 0 → (V k).toFun a ∈ U :=
    fun k a ha => hU ▸ toFun_mem_compl_iUnion_core hV k ha
  refine ⟨fun h h0 => (hU.subset h) (mem_iUnion.2 ⟨k, _, ?_, rfl⟩), fun h0 =>
    hmem k _ fun h => h0 ?_⟩
  · show discMap 0 1 a.1 = 0
    rw [h0, discMap_zero]
  · exact (isOpenEmbedding_discMap 0 one_pos).injective (h.trans (discMap_zero 0 1).symm)

omit [IsManifold (𝓡 3) 1 M] in
/-- **The meridian of a tube dies** in a set with the disc it bounds. -/
theorem map_meridian_eq_one
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    {U : Set M} (hU : U = (⋃ l, (V l).core)ᶜ) {x₀ : U}
    (hA : ∀ k y, (V k).boundaryPoint y ∈ U)
    (t : ∀ k, Path (boundaryMap (V k) (hA k) (1, 1)) x₀) {A : Set M} (hUA : U ⊆ A) (k : Fin (r + 1))
    (hk : ∀ z, (V k).openTube (z, 1) ∈ A) :
    FundamentalGroup.map (ContinuousMap.inclusion hUA) x₀ (fundamentalGroupMulEquivOfPath (t k)
      (FundamentalGroup.map (boundaryMap (V k) (hA k)) _ (torusClass (1, 1) 1 0))) = 1 := by
  have hto := (V k).isTube_openTube.isOpenEmbedding
  have hoff := openTube_mem_iff hV hU k
  have hμ : RepresentsLoop (fundamentalGroupMulEquivOfPath (t k)
      (FundamentalGroup.map (boundaryMap (V k) (hA k)) _ (torusClass (1, 1) 1 0)))
      (meridianIn hto.continuous hoff) :=
    (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_meridianIn (V k)
      (fun a ha => hU ▸ toFun_mem_compl_iUnion_core hV k ha) _ hoff (1, 1))
  refine (hμ.map _).eq_one_iff_nullhomotopic.2 ?_
  let D : C(ℂ, A) := ⟨fun z => ⟨(V k).openTube (z, 1), hk z⟩,
    (hto.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  exact ((id_nullhomotopic ℂ).comp_right D).comp_left
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Circle, ℂ))

omit [IsManifold (𝓡 3) 1 M] in
/-- **The tubes kill the meridians only.**  The group without the cores maps onto the group of the
manifold, and its homomorphisms which kill the meridians extend. -/
theorem surjective_and_exists_monoidHom_of_tubes
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    {U : Set M} (hU : U = (⋃ l, (V l).core)ᶜ) [PathConnectedSpace U] {x₀ : U}
    (hA : ∀ k y, (V k).boundaryPoint y ∈ U)
    (t : ∀ k, Path (boundaryMap (V k) (hA k) (1, 1)) x₀) :
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))
      x₀) ∧ ∀ {H : Type v} [Group H] (θ : FundamentalGroup U x₀ →* H),
        (∀ k, θ (fundamentalGroupMulEquivOfPath (t k) (FundamentalGroup.map
          (boundaryMap (V k) (hA k)) _ (torusClass (1, 1) 1 0))) = 1) →
        ∃ φ : FundamentalGroup M x₀.1 →* H, ∀ y, φ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) x₀ y) = θ y := by
  have hmem : ∀ k (a : Metric.closedBall (0 : ℂ) 1 × Circle), (a.1 : ℂ) ≠ 0 → (V k).toFun a ∈ U :=
    fun k a ha => hU ▸ toFun_mem_compl_iUnion_core hV k ha
  have hcl : ∀ l, IsClosed (V l).core := fun l => (V l).isClosedEmbedding.isClosedMap _
    (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const)
  have hUo : IsOpen U := hU ▸ (isClosed_iUnion_of_finite hcl).isOpen_compl
  -- the open tubes
  have hto : ∀ k, Topology.IsOpenEmbedding (V k).openTube := fun k =>
    (V k).isTube_openTube.isOpenEmbedding
  have hoff := openTube_mem_iff hV hU
  have hdisj : Pairwise fun i j => range (V i).openTube ∩ range (V j).openTube ⊆ U := by
    rintro i j hij y ⟨⟨a, rfl⟩, b', hb⟩
    exact absurd ⟨_, hb⟩ (disjoint_left.1 (hV hij) ⟨_, rfl⟩)
  have hcov : U ∪ ⋃ k, range (V k).openTube = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ U
    · exact Or.inl hy
    · obtain ⟨k, a, ha, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hy (hU.symm.subset h))
      refine Or.inr (mem_iUnion.2 ⟨k, (0, a.2), congrArg (V k).toFun (Prod.ext (Subtype.ext ?_)
        rfl)⟩)
      exact (discMap_zero 0 1).trans ha.symm
  obtain ⟨hsurj, hext⟩ := surjective_and_exists_monoidHom_of_solidTori hUo hto hoff hdisj hcov x₀
  refine ⟨hsurj, fun {H} _ θ h0 => ?_⟩
  have hμ : ∀ k, RepresentsLoop (fundamentalGroupMulEquivOfPath (t k)
      (FundamentalGroup.map (boundaryMap (V k) (hA k)) _ (torusClass (1, 1) 1 0)))
      (meridianIn (hto k).continuous (hoff k)) :=
    fun k => (representsLoop_mulEquivOfPath_iff _).2 (representsLoop_meridianIn (V k)
      (hmem k) _ (hoff k) (1, 1))
  let μ : ∀ k, C(Circle, U) := fun k => meridianIn (hto k).continuous (hoff k)
  refine hext θ (fun k => PathConnectedSpace.somePath _ _) fun k z => ?_
  obtain ⟨N, rfl⟩ := exists_eq_circleClass_zpow z
  refine (congrArg θ ((congrArg _ (map_zpow _ _ N)).trans (map_zpow _ _ N))).trans
    ((map_zpow θ _ N).trans ?_)
  obtain ⟨v, hv⟩ := isConj_iff.1 ((hμ k).isConj ((representsLoop_mulEquivOfPath_iff
    (PathConnectedSpace.somePath (μ k 1) x₀)).2
      ((representsLoop_circleClass (ContinuousMap.id Circle)).map (μ k))))
  refine (congrArg (· ^ N) ((congrArg θ hv.symm).trans ?_)).trans (one_zpow N)
  rw [map_mul, map_mul, map_inv, h0 k, mul_one, mul_inv_cancel]

/-- **A marked presentation from the ends.** -/
theorem exists_markedPresentation_of_ends
    (hV : Pairwise fun i j => Disjoint (range (V i).toFun) (range (V j).toFun))
    (hα₀ : (V 0).α = 1) (hpos : (V 0).IsPositive o)
    {U : Set M} (hU : U = (⋃ l, (V l).core)ᶜ) [PathConnectedSpace U] {x₀ : U}
    (hA : ∀ k y, (V k).boundaryPoint y ∈ U)
    (t : ∀ k, Path (boundaryMap (V k) (hA k) (1, 1)) x₀) {ε : Bool} {g : ℕ}
    {x : Option (Gen ε g r) → FundamentalGroup U x₀} (hx : IsTwistedFree x)
    {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}
    (hcone : ∀ i : Fin r, ∃ (w : FundamentalGroup U x₀) (n : ℤˣ),
      fundamentalGroupMulEquivOfPath (t i.succ)
          (FundamentalGroup.map (boundaryMap (V i.succ) (hA i.succ)) _ (torusClass (1, 1) 1 0)) =
        w * FreeGroup.lift x (liftWord (coneWord ε g α i) * fibreGen ^ β i) ^ (n : ℤ) * w⁻¹)
    (w : FundamentalGroup U x₀) (d : ℤˣ)
    (hfibre : fundamentalGroupMulEquivOfPath (t 0)
        (FundamentalGroup.map (boundaryMap (V 0) (hA 0)) _
          (torusClass (1, 1) (V 0).p (V 0).α)) = w * x none ^ (-(d : ℤ)) * w⁻¹)
    (hmer : fundamentalGroupMulEquivOfPath (t 0)
        (FundamentalGroup.map (boundaryMap (V 0) (hA 0)) _ (torusClass (1, 1) 1 0)) =
      w * FreeGroup.lift x (liftWord (baseWord ε g r) * fibreGen ^ (-b)) ^ (-(d : ℤ)) * w⁻¹) :
    Nonempty (MarkedPresentation o S ε g α β b) := by
  obtain ⟨hsurj, hext⟩ := surjective_and_exists_monoidHom_of_tubes hV hU hA t
  let inc : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the complement of the core of the regular tube
  have hU0 : U ⊆ (V 0).coreᶜ :=
    hU ▸ compl_subset_compl.2 (subset_iUnion (fun l => (V l).core) 0)
  let ι : C(U, ↥(V 0).coreᶜ) := ContinuousMap.inclusion hU0
  let inc₀ : C(↥(V 0).coreᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let bp : ↥(V 0).coreᶜ := ι x₀
  have hA₀ : ∀ y, (V 0).boundaryPoint y ∈ (V 0).coreᶜ := fun y => hU0 (hA 0 y)
  obtain ⟨f, m, hf, hm, hfc, hmc⟩ := exists_torusLoops (V 0) hA₀ hα₀
  let T : Path bp (boundaryMap (V 0) hA₀ (1, 1)) := ((t 0).map ι.continuous).symm
  have htr : ∀ (l : Path (boundaryMap (V 0) hA₀ (1, 1)) (boundaryMap (V 0) hA₀ (1, 1))) a c,
      fromPath (Path.Homotopic.Quotient.mk l) =
        FundamentalGroup.map (boundaryMap (V 0) hA₀) _ (torusClass (1, 1) a c) →
      fromPath (Path.Homotopic.Quotient.mk ((T.trans l).trans T.symm)) =
        FundamentalGroup.map ι x₀ (fundamentalGroupMulEquivOfPath (t 0)
          (FundamentalGroup.map (boundaryMap (V 0) (hA 0)) _ (torusClass (1, 1) a c))) := by
    intro l a c hl
    rw [FundamentalGroup.mk_trans_trans_symm, hl, map_fundamentalGroupMulEquivOfPath,
      show T.symm = (t 0).map ι.continuous from Path.symm_symm _]
    exact congrArg _ (map_comp_apply ι (boundaryMap (V 0) (hA 0)) _ _)
  have hj : ∀ y, FundamentalGroup.map inc₀ bp (FundamentalGroup.map ι x₀ y) =
      FundamentalGroup.map inc x₀ y := fun y => (map_comp_apply inc₀ ι x₀ y).symm
  obtain ⟨gen, hgen0, hgconj, hgcone, hgbase, e, he⟩ := hx.exists_markedGen
    (α := α) (β := β) (b := b) (FundamentalGroup.map ι x₀) (FundamentalGroup.map inc₀ bp)
    (fun i => by
      obtain ⟨v, n, hv⟩ := hcone i
      have h : FundamentalGroup.map ι x₀ (fundamentalGroupMulEquivOfPath (t i.succ)
          (FundamentalGroup.map (boundaryMap (V i.succ) (hA i.succ)) _
            (torusClass (1, 1) 1 0))) = 1 :=
          map_meridian_eq_one hV hU hA t hU0 i.succ fun z hz => by
        obtain ⟨a, -, ha⟩ := hz
        exact disjoint_left.1 (hV (Fin.succ_ne_zero i).symm) ⟨a, ha⟩ ⟨_, rfl⟩
      rw [hv, map_mul, map_mul, map_inv, conj_eq_one_iff, map_zpow] at h
      rcases Int.units_eq_one_or n with rfl | rfl
      · rwa [Units.val_one, zpow_one] at h
      · rwa [Units.val_neg, Units.val_one, zpow_neg_one, inv_eq_one] at h)
    (f := fromPath (Path.Homotopic.Quotient.mk ((T.trans f).trans T.symm)))
    (m := fromPath (Path.Homotopic.Quotient.mk ((T.trans m).trans T.symm))) w d
    (by rw [htr f _ _ hfc, hfibre]) (by rw [htr m _ _ hmc, hmer])
    (by
      rw [htr m _ _ hmc, hj]
      have h : FundamentalGroup.map (ContinuousMap.inclusion (subset_univ U)) x₀ _ = 1 :=
        map_meridian_eq_one hV hU hA t (subset_univ U) 0 fun z => mem_univ _
      exact (map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(univ : Set M), M))
        (ContinuousMap.inclusion (subset_univ U)) x₀ _).trans ((congrArg _ h).trans (map_one _)))
    (fun y => by
      obtain ⟨a, ha⟩ := hsurj y
      exact ⟨a, (hj a).trans ha⟩)
    (fun {G} _ θ hbase hcw => by
      obtain ⟨φ, hφ⟩ := hext θ fun k => by
        induction k using Fin.cases with
        | zero =>
          rw [hmer, map_mul, map_mul, map_inv, conj_eq_one_iff, map_zpow, hbase, one_zpow]
        | succ i =>
          obtain ⟨v', n, hv'⟩ := hcone i
          rw [hv', map_mul, map_mul, map_inv, conj_eq_one_iff, map_zpow, hcw i, one_zpow]
      exact ⟨φ, fun y => (congrArg φ (hj y)).trans (hφ y)⟩)
  exact ⟨{
    tube := V 0
    α_eq := hα₀
    isPositive := hpos
    basePoint := bp
    torusPoint := boundaryMap (V 0) hA₀ (1, 1)
    torusPoint_eq := rfl
    tether := T
    torusFibre := f
    torusFibre_eq := hf
    meridian := m
    meridian_eq := hm
    gen := gen
    gen_none := hgen0
    lift_conj := hgconj
    lift_coneWord := hgcone
    lift_baseWord := hgbase
    presentation := e
    presentation_of := he }⟩

end NormalSurfaces.SeifertClass
