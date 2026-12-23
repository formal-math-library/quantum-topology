import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Independence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Node
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability
import Mathlib.Topology.Connected.Clopen

/-!
# Splittings along paths of Morse functions

Near a non-degenerate critical point each nearby member of a smooth family has exactly one
critical point, of the same index. So the genus of the splittings does not change along a path of
Morse functions, and all splitting sets along it are moved into each other by flows.

## Main results

* `exists_eventually_existsUnique_isCriticalPoint`: the critical point follows the parameter;
* `eventually_splittingGenus_eq`: nearby members have the same genus;
* `isFlowMovable_of_isSplittingSet_path`: splitting sets along a path of Morse functions.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

section Count

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : ℝ → M → ℝ} {t₀ : ℝ}

/-- In any neighbourhood of a non-degenerate critical point the members at nearby parameters have
exactly one critical point in a smaller one. -/
theorem exists_eventually_existsUnique_isCriticalPoint
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {x : M}
    (hx : IsNondegenerateCriticalPoint (𝓡 n) (F t₀) x) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ O ∈ 𝓝 x, O ⊆ W ∧ ∀ᶠ t in 𝓝 t₀, ∃! y, y ∈ O ∧ IsCriticalPoint (𝓡 n) (F t) y := by
  set E := EuclideanSpace ℝ (Fin n)
  set e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hxe : x ∈ e.source := mem_chart_source E x
  have h2 : ∀ t, ∀ y : M, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 (F t) y := fun t y =>
    (contMDiff_member hF t).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  set g : ℝ × E → ℝ := fun q => F q.1 (e.symm q.2)
  set G : ℝ × E → E →L[ℝ] ℝ := fun q => fderiv ℝ (fun w => g (q.1, w)) q.2
  have hcrit : ∀ t, ∀ y ∈ e.source, (IsCriticalPoint (𝓡 n) (F t) y ↔ G (t, e y) = 0) :=
    fun t y hy => by
    rw [isCriticalPoint_iff_fderiv_extend_eq_zero he hy BoundarylessManifold.isInteriorPoint
      (h2 t y)]
    simp [G, g, comp_def]
    rfl
  have hg : ContDiffAt ℝ ∞ g (t₀, e x) :=
    (contDiffOn_familyInChart hF he).contDiffAt ((isOpen_univ.prod e.open_target).mem_nhds
      ⟨trivial, e.map_source hxe⟩)
  have hG : ContDiffAt ℝ 1 G (t₀, e x) := by
    refine ContDiffAt.fderiv (f := fun (q : ℝ × E) w => g (q.1, w)) ?_ contDiffAt_snd
      (show (1 : WithTop ℕ∞) + 1 ≤ ∞ from WithTop.coe_le_coe.2 le_top)
    exact hg.comp ((t₀, e x), e x) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  have hinj : Injective (fderiv ℝ (fderiv ℝ fun w => g (t₀, w)) (e x)) := by
    have h := ((isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hxe
      BoundarylessManifold.isInteriorPoint (h2 t₀ x)).1 hx).2
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply,
      id_eq] at h
    exact h u fun v => DFunLike.congr_fun hu v
  have hder : fderiv ℝ G (t₀, e x) ∘L .inr ℝ ℝ E =
      fderiv ℝ (fderiv ℝ fun w => g (t₀, w)) (e x) :=
    ((hG.differentiableAt (by simp)).hasFDerivAt.comp (e x)
      ((hasFDerivAt_const t₀ (e x)).prodMk (hasFDerivAt_id (e x)))).fderiv.symm
  have hinv : (fderiv ℝ G (t₀, e x) ∘L .inr ℝ ℝ E).IsInvertible := by
    rw [hder]
    refine ⟨LinearEquiv.toContinuousLinearEquiv (LinearMap.linearEquivOfInjective
      (fderiv ℝ (fderiv ℝ fun w => g (t₀, w)) (e x)).toLinearMap hinj ?_), rfl⟩
    rw [← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap_self]
  have hG0 : G (t₀, e x) = 0 := (hcrit t₀ x hxe).1 hx.2.2.1
  set ψ := hG.implicitFunction one_ne_zero hinv
  obtain ⟨A, hA, B, hB, hAB⟩ :=
    mem_nhds_prod_iff.1 (hG.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv)
  have hiff : ∀ t ∈ A, ∀ w ∈ B, (G (t, w) = 0 ↔ ψ t = w) := fun t ht w hw => by
    have h : G (t, w) = G (t₀, e x) ↔ ψ t = w := hAB ⟨ht, hw⟩
    rwa [hG0] at h
  refine ⟨(e.source ∩ e ⁻¹' B) ∩ W, inter_mem (inter_mem (e.open_source.mem_nhds hxe)
    ((e.continuousAt hxe).preimage_mem_nhds hB)) hW, inter_subset_right, ?_⟩
  have hψ : Tendsto ψ (𝓝 t₀) (𝓝 (e x)) := by
    have := (hG.contDiffAt_implicitFunction one_ne_zero hinv).continuousAt.tendsto
    rwa [hG.implicitFunction_apply_self one_ne_zero hinv] at this
  have hW' : e.symm ⁻¹' W ∈ 𝓝 (e x) :=
    (e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds (by rwa [e.left_inv hxe])
  filter_upwards [hA, hψ hB, hψ (e.open_target.mem_nhds (e.map_source hxe)), hψ hW']
    with t ht hb htgt hw
  refine ⟨e.symm (ψ t), ⟨⟨⟨e.map_target htgt, ?_⟩, hw⟩, ?_⟩, ?_⟩
  · simpa [e.right_inv htgt] using hb
  · rw [hcrit t _ (e.map_target htgt), e.right_inv htgt]
    exact (hiff t ht _ hb).2 rfl
  · rintro y ⟨⟨⟨hy, hyB⟩, -⟩, hc⟩
    have := (hiff t ht _ hyB).1 ((hcrit t y hy).1 hc)
    rw [this, e.left_inv hy]

variable [T2Space M] [CompactSpace M]

/-- A property of critical points which nearby critical points share is had by equally many
critical points of nearby members. -/
theorem eventually_ncard_isCriticalPoint_eq
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hf : IsMorseFunction (𝓡 n) (F t₀)) (P : (M → ℝ) → M → Prop)
    (hP : ∀ x, IsCriticalPoint (𝓡 n) (F t₀) x → ∀ᶠ z in 𝓝 (t₀, x),
      IsCriticalPoint (𝓡 n) (F z.1) z.2 → (P (F z.1) z.2 ↔ P (F t₀) x)) :
    ∀ᶠ t in 𝓝 t₀, {p | IsCriticalPoint (𝓡 n) (F t) p ∧ P (F t) p}.ncard =
      {p | IsCriticalPoint (𝓡 n) (F t₀) p ∧ P (F t₀) p}.ncard := by
  set C := {p | IsCriticalPoint (𝓡 n) (F t₀) p}
  have hC : C.Finite := hf.finite_setOf_isCriticalPoint
  have : Finite C := hC.to_subtype
  obtain ⟨U, hU, hdis⟩ := hC.t2_separation
  have hloc : ∀ x : C, ∃ O ∈ 𝓝 (x : M), O ⊆ U x ∧ ∀ᶠ t in 𝓝 t₀,
      (∃! y, y ∈ O ∧ IsCriticalPoint (𝓡 n) (F t) y) ∧
      ∀ y ∈ O, IsCriticalPoint (𝓡 n) (F t) y → (P (F t) y ↔ P (F t₀) x) := fun x => by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hP x x.2)
    obtain ⟨O, hO, hOW, hev⟩ := exists_eventually_existsUnique_isCriticalPoint hF (hf.2 x x.2)
      (inter_mem hB ((hU x).2.mem_nhds (hU x).1))
    exact ⟨O, hO, fun y hy => (hOW hy).2, hev.and
      (eventually_of_mem hA fun t ht y hy hc => hAB (mk_mem_prod ht (hOW hy).1) hc)⟩
  choose O hO hOU hev using hloc
  have hK : IsClosed (⋃ x, interior (O x))ᶜ :=
    (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
  have hout : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ (⋃ x, interior (O x))ᶜ, ¬IsCriticalPoint (𝓡 n) (F t) y :=
    hK.isCompact.eventually_forall_of_forall_eventually
      (P := fun t y => ¬IsCriticalPoint (𝓡 n) (F t) y) fun y hy =>
      eventually_not_isCriticalPoint hF BoundarylessManifold.isInteriorPoint fun hc =>
        hy (mem_iUnion.2 ⟨⟨y, hc⟩, mem_interior_iff_mem_nhds.2 (hO ⟨y, hc⟩)⟩)
  filter_upwards [hout, eventually_all.2 hev] with t ht hall
  choose y hy huniq using fun x => (hall x).1
  symm
  refine ncard_congr (fun x hx => y ⟨x, hx.1⟩)
    (fun x hx => ⟨(hy ⟨x, hx.1⟩).2,
      ((hall ⟨x, hx.1⟩).2 _ (hy ⟨x, hx.1⟩).1 (hy ⟨x, hx.1⟩).2).2 hx.2⟩)
    (fun a b ha hb hab => ?_) fun p hp => ?_
  · by_contra hne
    have h1 := hOU _ (hy ⟨a, ha.1⟩).1
    rw [hab] at h1
    exact (hdis ha.1 hb.1 hne).le_bot ⟨h1, hOU _ (hy ⟨b, hb.1⟩).1⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 (not_not.1 fun h => ht p h hp.1)
    have hpO := interior_subset hx
    exact ⟨x, ⟨x.2, ((hall x).2 p hpO hp.1).1 hp.2⟩, (huniq x p ⟨hpO, hp.1⟩).symm⟩

end Count

variable {M : ClosedOrientedManifold 3} {F : ℝ → M.carrier → ℝ} {t₀ : ℝ}

/-- Near a critical point of a Morse function the critical points of nearby members have positive
second derivative exactly when it has. -/
theorem eventually_forall_pos_chartHessian_iff
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hf : IsMorseFunction (𝓡 3) (F t₀)) {x : M.carrier}
    (hx : IsCriticalPoint (𝓡 3) (F t₀) x) :
    ∀ᶠ z in 𝓝 (t₀, x), IsCriticalPoint (𝓡 3) (F z.1) z.2 →
      ((∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) (F z.1) z.2 v v) ↔
        ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) (F t₀) x v v) := by
  obtain ⟨i, -, -, -, A, hA⟩ := hf.exists_isNormalChart hx
  have hlim := (tendsto_fderiv_chart_family hF
    (BoundarylessManifold.isInteriorPoint (x := x)) t₀).2
  have hchart := eventually_exists_chartHessian_eq hF (t₀ := t₀) (x := x)
  by_cases hpos : ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) (F t₀) x v v
  · filter_upwards [hchart, hlim.eventually (eventually_forall_pos_apply
      (L := ContinuousLinearMap.id ℝ _) hpos)] with z hz hp hc
    obtain ⟨T, hT⟩ := hz hc
    refine iff_of_true (fun v hv => ?_) hpos
    rw [hT]
    exact hp (T v) (T.map_ne_zero_iff.2 hv)
  · obtain ⟨v, hv, hneg⟩ : ∃ v, v ≠ 0 ∧ chartHessian (𝓡 3) (F t₀) x v v < 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · refine absurd (fun v hv => ?_) hpos
        rw [hA]
        obtain ⟨l, hl⟩ : ∃ l, A v l ≠ 0 := by
          by_contra! e
          exact hv (A.injective ((PiLp.ext fun l => by simpa using e l).trans (map_zero A).symm))
        refine mul_pos two_pos (Finset.sum_pos' (fun j _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩)
        · simp [morseSign, sq_nonneg]
        · simp [morseSign]
          positivity
      · refine ⟨A.symm (EuclideanSpace.single 0 1), fun e => ?_, ?_⟩
        · simpa using congrArg (fun z => A z 0) e
        · rw [hA]
          simp [morseForm, morseSign, hi]
    have hc : Continuous fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => B v v := by fun_prop
    filter_upwards [hchart, hlim.eventually ((hc.tendsto _).eventually (eventually_lt_nhds hneg))]
      with z hz hn hcz
    obtain ⟨T, hT⟩ := hz hcz
    refine iff_of_false (fun hall => ?_) hpos
    have := hall (T.symm v) (T.symm.map_ne_zero_iff.2 hv)
    rw [hT, T.apply_symm_apply] at this
    exact this.asymm hn

/-- Nearby members of a smooth family have the genus of a Morse member. -/
theorem eventually_splittingGenus_eq
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hf : IsMorseFunction (𝓡 3) (F t₀)) :
    ∀ᶠ t in 𝓝 t₀, splittingGenus (F t) = splittingGenus (F t₀) := by
  have hset : ∀ f : M.carrier → ℝ, {p | IsLowCritical f p} =
      {p | IsCriticalPoint (𝓡 3) f p ∧ IsLowCritical f p} := fun f =>
    Set.ext fun p => ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
  filter_upwards [eventually_ncard_isCriticalPoint_eq hF hf IsLowCritical
      fun x hx => eventually_isLowCritical_iff hF hf hx,
    eventually_ncard_isCriticalPoint_eq hF hf
      (fun g p => ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) g p v v)
      fun x hx => eventually_forall_pos_chartHessian_iff hF hf hx] with t h₁ h₂
  rw [splittingGenus, splittingGenus, hset, hset, h₁, h₂]

/-- Along a path of Morse functions the genus is constant and all splitting sets are moved into
each other by flows. -/
theorem isFlowMovable_of_isSplittingSet_path {s : Set ℝ} (hs : IsPreconnected s)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hm : ∀ t ∈ s, IsMorseFunction (𝓡 3) (F t)) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    {U V : Set M.carrier} (hU : IsSplittingSet (F a) U) (hV : IsSplittingSet (F b) V) :
    IsFlowMovable 3 U V ∧ splittingGenus (F a) = splittingGenus (F b) := by
  let P : ℝ → ℝ → Prop := fun a b => splittingGenus (F a) = splittingGenus (F b) ∧
    ∀ U V, IsSplittingSet (F a) U → IsSplittingSet (F b) V → IsFlowMovable 3 U V
  suffices hP : P a b from ⟨hP.2 U V hU hV, hP.1⟩
  refine hs.induction₂' P (fun x hx => ?_) (fun x y z _ hy _ hxy hyz => ?_) ha hb
  · obtain ⟨W, hW⟩ := (hm x hx).exists_isSplittingSet
    filter_upwards [((eventually_splittingGenus_eq hF (hm x hx)).and
      (hW.eventually_of_contMDiff hF (hm x hx))).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hys
    have hx' := fun (U : Set M.carrier) (hU : IsSplittingSet (F x) U) =>
      (hm x hx).isFlowMovable_of_isSplittingSet hU hW
    have hy' := fun (V : Set M.carrier) (hV : IsSplittingSet (F y) V) =>
      (hm y hys).isFlowMovable_of_isSplittingSet hy.2 hV
    exact ⟨⟨hy.1.symm, fun U V hU hV => (hx' U hU).trans (hy' V hV)⟩,
      hy.1, fun U V hU hV => IsFlowMovable.symm ((hx' V hV).trans (hy' U hU))⟩
  · obtain ⟨W, hW⟩ := (hm y hy).exists_isSplittingSet
    exact ⟨hxy.1.trans hyz.1, fun U V hU hV => (hxy.2 U W hU hW).trans (hyz.2 W V hW hV)⟩

end Canon

end
