/-
New parameters of topological graphs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Paths
import Canon.Lemmas.Links5.Proofs.StringNet.Frozen
import Canon.Lemmas.Links5.Proofs.StringNet.PLGraph

/-!
# New parameters

A topological graph whose edges are piecewise linear up to their parameters is isotopic to a
piecewise-linear graph: the parameters of the edges are changed along convex combinations.

## Main results

* `Links5.StringNet.exists_timeChange`: a path that is piecewise linear on finitely many intervals,
  up to its parameter, is piecewise linear after one change of the parameter.
* `Links5.StringNet.exists_isIsotopicRel_topGraph`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsPLPath GraphData ColouredGraph)
open BordismPresentation.StringNets (continuousOn_invFunOn_of_isCompact isPLMap_union
  isPLMap_comp_affine isPLMap_congr)

universe s v u

/-- An increasing change of the time in `[0, 1]`. -/
structure IsTimeChange (φ : ℝ → ℝ) : Prop where
  strictMonoOn : StrictMonoOn φ (Icc 0 1)
  continuousOn : ContinuousOn φ (Icc 0 1)
  zero : φ 0 = 0
  one : φ 1 = 1

namespace IsTimeChange

variable {φ : ℝ → ℝ} (h : IsTimeChange φ)
include h

theorem mapsTo : MapsTo φ (Icc 0 1) (Icc 0 1) := fun _ ht =>
  ⟨h.zero ▸ h.strictMonoOn.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
    h.one ▸ h.strictMonoOn.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩

theorem mapsTo_Ioo : MapsTo φ (Ioo 0 1) (Ioo 0 1) := fun _ ht =>
  ⟨h.zero ▸ h.strictMonoOn (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1,
    h.one ▸ h.strictMonoOn (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2⟩

/-- The inverse change. -/
theorem exists_inverse : ∃ χ, IsTimeChange χ ∧ ∀ t ∈ Icc (0 : ℝ) 1, φ (χ t) = t := by
  have hsub : Icc 0 1 ⊆ φ '' Icc 0 1 := by
    simpa [h.zero, h.one] using intermediate_value_Icc zero_le_one h.continuousOn
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, Function.invFunOn φ (Icc 0 1) t ∈ Icc (0 : ℝ) 1 ∧
      φ (Function.invFunOn φ (Icc 0 1) t) = t := fun t ht =>
    ⟨Function.invFunOn_mem (hsub ht), Function.invFunOn_eq (hsub ht)⟩
  have h0 := hm 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hm 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨_, ⟨fun x hx y hy hxy => (h.strictMonoOn.lt_iff_lt (hm x hx).1 (hm y hy).1).1 (by
      rwa [(hm x hx).2, (hm y hy).2]),
    (continuousOn_invFunOn_of_isCompact isCompact_Icc h.continuousOn h.strictMonoOn.injOn).mono
      hsub, h.strictMonoOn.injOn h0.1 (left_mem_Icc.2 zero_le_one) (h0.2.trans h.zero.symm),
    h.strictMonoOn.injOn h1.1 (right_mem_Icc.2 zero_le_one) (h1.2.trans h.one.symm)⟩,
    fun t ht => (hm t ht).2⟩

/-- Convex combinations with the constant change. -/
theorem convex {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTimeChange fun s => (1 - t) * s + t * φ s where
  strictMonoOn x hx y hy hxy := by
    have h1 := h.strictMonoOn hx hy hxy
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa using hxy
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 ht.2))
        (mul_lt_mul_of_pos_left h1 h0)
  continuousOn :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul h.continuousOn)
  zero := by simp [h.zero]
  one := by simp [h.one]

end IsTimeChange

/-- Every time is in a window. -/
theorem exists_window {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i < N, t ∈ Icc ((i : ℝ) / N) ((i + 1) / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h0 : 0 ≤ t * N := mul_nonneg ht.1 hN'.le
  rcases ht.2.eq_or_lt with rfl | h1
  · refine ⟨N - 1, by omega, ?_⟩
    rw [Nat.cast_sub hN, Nat.cast_one, sub_add_cancel, div_self hN'.ne', mem_Icc,
      div_le_one hN']
    exact ⟨by linarith, le_rfl⟩
  · refine ⟨⌊t * N⌋₊, (Nat.floor_lt h0).2 (by nlinarith), ?_, ?_⟩
    · exact (div_le_iff₀ hN').2 (Nat.floor_le h0)
    · exact (le_div_iff₀ hN').2 (Nat.lt_floor_add_one _).le

/-- The windows of a fine division lie in single sets of an open cover of a path. -/
theorem eventually_mapsTo_window {S : Type s} [TopologicalSpace S] {γ : ℝ → S}
    (hγ : ContinuousOn γ (Icc 0 1)) {ι : Type*} {W : ι → Set S} (hW : ∀ j, IsOpen (W j))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ j, γ t ∈ W j) :
    ∀ᶠ N : ℕ in atTop, ∀ i < N, ∃ j, MapsTo γ (Icc ((i : ℝ) / N) ((i + 1) / N)) (W j) := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := Icc (0 : ℝ) 1))
    (c := fun j => (Icc 0 1).domRestrict γ ⁻¹' W j) (fun j => (hW j).preimage hγ.domRestrict)
    fun t _ => mem_iUnion.2 (h t t.2)
  obtain ⟨n, hn⟩ := exists_nat_gt δ⁻¹
  filter_upwards [eventually_ge_atTop n] with N hN i hi
  have hN' : δ⁻¹ < N := hn.trans_le (Nat.cast_le.2 hN)
  have hN0 : (0 : ℝ) < N := (inv_pos.2 hδ).trans hN'
  have hlt : 1 / (N : ℝ) < δ := by
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hδ hN'
  have hI : Icc ((i : ℝ) / N) ((i + 1) / N) ⊆ Icc 0 1 := Icc_subset_Icc (by positivity)
    ((div_le_one hN0).2 (by exact_mod_cast hi))
  have h0 : (i : ℝ) / N ∈ Icc ((i : ℝ) / N) ((i + 1) / N) := ⟨le_rfl, by gcongr; linarith⟩
  obtain ⟨j, hj⟩ := hball ⟨i / N, hI h0⟩ trivial
  refine ⟨j, fun t ht => @hj ⟨t, hI ht⟩ ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
  have := ht.2
  rw [add_div] at this
  linarith

section Paths

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- A path that is piecewise linear between two times, with a parameter in any interval. -/
theorem IsPLBetween.rescale {γ : ℝ → S} {a b : ℝ} (h : IsPLBetween γ a b) {p q : ℝ} (hpq : p < q) :
    ∃ φ : ℝ → ℝ, φ p = a ∧ φ q = b ∧ StrictMonoOn φ (Icc p q) ∧ ContinuousOn φ (Icc p q) ∧
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc p q).domRestrict (γ ∘ φ)) := by
  obtain ⟨φ, h0, h1, hm, hc, hpl⟩ := h
  let A : ℝ →ᵃ[ℝ] ℝ := (q - p)⁻¹ • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ p)
  have hA : ∀ t, A t = (q - p)⁻¹ * (t - p) := fun t => rfl
  have hq : 0 < q - p := sub_pos.2 hpq
  have hI : MapsTo A (Icc p q) (Icc 0 1) := fun t ht => by
    rw [hA]
    exact ⟨mul_nonneg (inv_nonneg.2 hq.le) (sub_nonneg.2 ht.1), by
      rw [inv_mul_le_one₀ hq]
      linarith [ht.2]⟩
  refine ⟨φ ∘ A, ?_, ?_, fun x hx y hy hxy => hm (hI hx) (hI hy) ?_,
    hc.comp A.continuous_of_finiteDimensional.continuousOn hI, isPLMap_comp_affine hpl A hI⟩
  · rw [Function.comp_apply, hA, sub_self, mul_zero, h0]
  · rw [Function.comp_apply, hA, inv_mul_cancel₀ hq.ne', h1]
  · rw [hA, hA]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hxy p) (inv_pos.2 hq)

/-- **One change of the parameter** for finitely many intervals, which changes nothing where the
path is piecewise linear with its parameter. -/
theorem exists_timeChange {γ : ℝ → S} {N : ℕ} (hN : 0 < N)
    (h : ∀ i < N, IsPLBetween γ ((i : ℝ) / N) ((i + 1 : ℝ) / N)) :
    ∃ φ : ℝ → ℝ, IsTimeChange φ ∧ (∀ i ≤ N, φ ((i : ℝ) / N) = (i : ℝ) / N) ∧ IsPLPath (γ ∘ φ) ∧
      ∀ i < N, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N)).domRestrict γ) →
        EqOn φ id (Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hlt : ∀ i : ℕ, (i : ℝ) / N < ((i + 1 : ℕ) : ℝ) / N := fun i =>
    div_lt_div_of_pos_right (by exact_mod_cast i.lt_succ_self) hN'
  -- one interval
  have hone : ∀ i < N, ∃ ψ : ℝ → ℝ, ψ ((i : ℝ) / N) = i / N ∧
      ψ (((i + 1 : ℕ) : ℝ) / N) = ((i + 1 : ℕ) : ℝ) / N ∧
      StrictMonoOn ψ (Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)) ∧
      ContinuousOn ψ (Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)) ∧
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)).domRestrict (γ ∘ ψ)) ∧
      (PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N)).domRestrict γ) →
        EqOn ψ id (Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N))) := fun i hi => by
    by_cases hpl : PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N)).domRestrict γ)
    · exact ⟨id, rfl, rfl, strictMonoOn_id, continuousOn_id, by rwa [Nat.cast_succ],
        fun _ => eqOn_refl _ _⟩
    · obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := (h i hi).rescale (hlt i)
      exact ⟨ψ, h1, by exact_mod_cast h2, h3, h4, h5, fun h => absurd h hpl⟩
  have key : ∀ n, n ≤ N → ∃ φ : ℝ → ℝ, (∀ i ≤ n, φ ((i : ℝ) / N) = (i : ℝ) / N) ∧
      StrictMonoOn φ (Icc 0 ((n : ℝ) / N)) ∧ ContinuousOn φ (Icc 0 ((n : ℝ) / N)) ∧
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc 0 ((n : ℝ) / N)).domRestrict (γ ∘ φ)) ∧
      ∀ i < n, PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N)).domRestrict γ) →
        EqOn φ id (Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N)) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨ψ, h1, -, h3, h4, h5, -⟩ := hone 0 hN
      have hsub : Icc (0 : ℝ) (((0 : ℕ) : ℝ) / N) ⊆
          Icc (((0 : ℕ) : ℝ) / N) (((0 + 1 : ℕ) : ℝ) / N) := Icc_subset_Icc (by simp) (hlt 0).le
      exact ⟨ψ, fun i hi => by obtain rfl : i = 0 := by omega
                               exact h1, h3.mono hsub, h4.mono hsub,
        isPLMap_comp_affine (g := γ ∘ ψ) h5 (AffineMap.id ℝ ℝ) hsub,
        fun i hi => absurd hi (by omega)⟩
    | succ n ih =>
      intro hnN
      obtain ⟨φ, hφ, hm, hc, hp, hid⟩ := ih (by omega)
      obtain ⟨ψ, h2, h3, hm', hc', hp', hid'⟩ := hone n (by omega)
      obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = fun t => if t ≤ (n : ℝ) / N then φ t else ψ t := ⟨_, rfl⟩
      have e1 : EqOn χ φ (Icc 0 ((n : ℝ) / N)) := fun t ht => by
        rw [hχ]
        exact if_pos ht.2
      have e2 : EqOn χ ψ (Icc ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N)) := fun t ht => by
        rw [hχ]
        rcases ht.1.eq_or_lt with rfl | h4
        · exact (if_pos le_rfl).trans ((hφ n le_rfl).trans h2.symm)
        · exact if_neg h4.not_ge
      have h0 : (0 : ℝ) ≤ (n : ℝ) / N := by positivity
      have hI : Icc 0 (((n + 1 : ℕ) : ℝ) / N) =
          Icc 0 ((n : ℝ) / N) ∪ Icc ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) :=
        (Icc_union_Icc_eq_Icc h0 (hlt n).le).symm
      refine ⟨χ, fun i hi => ?_, ?_, ?_, ?_, fun i hi hpl => ?_⟩
      · rcases hi.eq_or_lt with rfl | hi
        · rw [e2 ⟨(hlt n).le, le_rfl⟩, h3]
        · rw [e1 ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ hi)
            hN'.le⟩, hφ i (Nat.le_of_lt_succ hi)]
      · rw [hI]
        exact (hm.congr e1.symm).union (hm'.congr e2.symm) (isGreatest_Icc h0)
          (isLeast_Icc (hlt n).le)
      · rw [hI]
        exact (hc.congr e1).union_of_isClosed (hc'.congr e2) isClosed_Icc isClosed_Icc
      · rw [hI]
        exact isPLMap_union isClosed_Icc isClosed_Icc (isPLMap_congr hp fun t ht =>
          congrArg γ (e1 ht)) (isPLMap_congr hp' fun t ht => congrArg γ (e2 ht))
      · rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
        · exact (e2.mono (by push_cast; exact subset_rfl)).trans (hid' hpl)
        · refine (e1.mono (Icc_subset_Icc (by positivity) ?_)).trans (hid i hi hpl)
          gcongr
          exact_mod_cast hi
  obtain ⟨φ, hφ, hm, hc, hp, hid⟩ := key N le_rfl
  rw [div_self hN'.ne'] at hm hc hp
  exact ⟨φ, ⟨hm, hc, by simpa using hφ 0 (Nat.zero_le _), by
    simpa [div_self hN'.ne'] using hφ N le_rfl⟩, hφ, hp, hid⟩

end Paths

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S]

/-- A topological graph with new parameters on its edges. -/
theorem exists_graph_comp {o : Canon.SurfaceOrientation S} {U : Set S}
    {B : Canon.StringNet.BoundaryValue S C} (G : Canon.StringNet.ColouredGraph o U B)
    {φ : Fin G.numEdges → ℝ → ℝ} (hφ : ∀ e, IsTimeChange (φ e)) :
    ∃ H : Canon.StringNet.ColouredGraph o U B,
      H.toGraphData = { G.toGraphData with edge := fun e => G.edge e ∘ φ e } := by
  choose χ hχ hχφ using fun e => (hφ e).exists_inverse
  have hrun : ∀ {h : ℂ → S} {s : Canon.StringNet.SlicedNet.Segment C} {e : Fin G.numEdges}
      {ψ : ℝ → ℝ}, G.RunsAlong h s e ψ → Canon.StringNet.GraphData.RunsAlong
        { G.toGraphData with edge := fun e => G.edge e ∘ φ e } h s e (χ e ∘ ψ) :=
    fun {h s e ψ} ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, (hχ e).strictMonoOn.comp h2 h4,
      (hχ e).continuousOn.comp h3 h4, (hχ e).mapsTo.comp h4, fun t ht =>
        (congrArg (G.edge e) (hχφ e _ (h4 ht))).trans (h5 t ht)⟩
  exact ⟨{
    toGraphData := { G.toGraphData with edge := fun e => G.edge e ∘ φ e }
    vertex_injective := G.vertex_injective
    continuousOn_edge := fun e => (G.continuousOn_edge e).comp (hφ e).continuousOn (hφ e).mapsTo
    edge_zero := fun e => (congrArg (G.edge e) (hφ e).zero).trans (G.edge_zero e)
    edge_one := fun e => (congrArg (G.edge e) (hφ e).one).trans (G.edge_one e)
    edge_injOn := fun e => (G.edge_injOn e).comp
      ((hφ e).strictMonoOn.injOn.mono Ioo_subset_Icc_self) (hφ e).mapsTo_Ioo
    edge_mem := fun e t ht => G.edge_mem e _ ((hφ e).mapsTo_Ioo ht)
    edge_disjoint := fun e e' he t ht t' ht' =>
      G.edge_disjoint e e' he _ ((hφ e).mapsTo_Ioo ht) _ ((hφ e').mapsTo_Ioo ht')
    existsUnique_leg := G.existsUnique_leg
    leg_colour := G.leg_colour
    nodup_halfEdges := G.nodup_halfEdges
    mem_halfEdges := G.mem_halfEdges
    star := fun v => by
      obtain ⟨h, hh, hv, hp⟩ := G.star v
      refine ⟨h, hh, hv, fun s hs => ?_, fun e t ht => hp.edge_mem e _ ((hφ e).mapsTo ht),
        fun w hw => ?_, hp.vertex_mem⟩
      · obtain ⟨e, ψ, hψ⟩ := hp.segment s hs
        exact ⟨e, _, hrun hψ⟩
      · obtain ⟨v', h1, he, h2, h3⟩ := hp.vertex w hw
        refine ⟨v', h1, he, h2, fun i => ?_⟩
        obtain ⟨a, ψ, h4, h5, h6⟩ := h3 i
        refine ⟨a, _, h4, hrun h5, ?_⟩
        obtain ⟨e, b⟩ := a
        cases b with
        | true => exact (congrArg (χ e) h6).trans (hχ e).zero
        | false => exact (congrArg (χ e) h6).trans (hχ e).one }, rfl⟩

omit [TopologicalSpace S] in
/-- A star keeps its shape when the edges have new parameters. -/
theorem isStar_comp {D : GraphData C S} {φ : Fin D.numEdges → ℝ → ℝ}
    (hφ : ∀ e, IsTimeChange (φ e)) {h : ℂ → S} {Q : Set ℂ} {v : Fin D.numVertices} {m : ℂ}
    {q : List ℂ} (hs : D.IsStar h Q v m q) :
    GraphData.IsStar { D with edge := fun e => D.edge e ∘ φ e } h Q v m q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  refine ⟨h1, h2, h3, h4, fun i a z ha hz => ?_, h6, fun e t ht => h7 e _ ((hφ e).mapsTo ht)⟩
  obtain ⟨ψ, hψ0, hψ, hψc, hψI, hψg⟩ := h5 i a z ha hz
  obtain ⟨e, b⟩ := a
  obtain ⟨χ, hχ, hχφ⟩ := (hφ e).exists_inverse
  cases b with
  | true =>
    exact ⟨χ ∘ ψ, (congrArg χ hψ0).trans hχ.zero, hχ.strictMonoOn.comp hψ hψI,
      hχ.continuousOn.comp hψc hψI, hχ.mapsTo.comp hψI, fun t ht =>
        (congrArg (D.edge e) (hχφ _ (hψI ht))).trans (hψg t ht)⟩
  | false =>
    have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨fun t => 1 - χ (1 - ψ t), by simp [hψ0, hχ.one], fun x hx y hy hxy => ?_,
      continuousOn_const.sub (hχ.continuousOn.comp (continuousOn_const.sub hψc) fun t ht =>
        hr (hψI ht)), fun t ht => hr (hχ.mapsTo (hr (hψI ht))), fun t ht => ?_⟩
    · exact sub_lt_sub_left (hχ.strictMonoOn (hr (hψI hy)) (hr (hψI hx))
        (sub_lt_sub_left (hψ hx hy hxy) 1)) 1
    · refine Eq.trans ?_ (hψg t ht)
      show D.edge e (φ e (1 - (1 - χ (1 - ψ t)))) = D.edge e (1 - ψ t)
      rw [sub_sub_cancel, hχφ _ (hr (hψI ht))]

variable [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {U : Set S}

/-- **A topological graph that is piecewise linear up to its parameters is isotopic to a
piecewise-linear graph**, by changes of the parameters that fix given times and everything in a set
where the parameters are piecewise linear already. -/
theorem exists_isIsotopicRel_topGraph
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    {D : GraphData C S} (hD : G.toGraphData = topData D) {N : ℕ} (hN : 0 < N)
    (hpl : ∀ e, ∀ i < N, IsPLBetween (D.edge e) ((i : ℝ) / N) ((i + 1 : ℝ) / N))
    (hstar : ∀ v, HasPLStar σ U D v) {F : Set S}
    (hF : ∀ e, ∀ i < N, (∃ t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N), D.edge e t ∈ F) →
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N)).domRestrict (D.edge e))) :
    ∃ (Γ : ColouredGraph C σ U) (φ : Fin D.numEdges → ℝ → ℝ),
      Γ.toGraphData = { D with edge := fun e => D.edge e ∘ φ e } ∧
      (∀ e, StrictMonoOn (φ e) (Icc 0 1) ∧ ContinuousOn (φ e) (Icc 0 1) ∧
        ∀ i ≤ N, φ e ((i : ℝ) / N) = (i : ℝ) / N) ∧
      IsIsotopicRel F G (topGraph Γ) := by
  choose φ hφ hφN hφp hφid using fun e => exists_timeChange hN (hpl e)
  -- in the set nothing changes
  have hfix : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      D.edge e s ∈ F ∨ D.edge e ((1 - t) * s + t * φ e s) ∈ F → (1 - t) * s + t * φ e s = s := by
    intro e s hs t ht h
    obtain ⟨i, hi, hsi⟩ := exists_window hN hs
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hI : ∀ j ≤ N, (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun j hj =>
      ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hj)⟩
    have h1 := (hφ e).strictMonoOn.monotoneOn (hI i hi.le) hs hsi.1
    have h2 := (hφ e).strictMonoOn.monotoneOn hs (hI (i + 1) hi) (by exact_mod_cast hsi.2)
    rw [hφN e i hi.le] at h1
    rw [hφN e (i + 1) hi, Nat.cast_succ] at h2
    have hid := hφid e i hi (hF e i hi (h.elim (fun h => ⟨s, hsi, h⟩) fun h => ⟨_,
      convex_Icc _ _ hsi ⟨h1, h2⟩ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t), h⟩)) hsi
    rw [hid, id]
    ring
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := G
  subst hD
  let Γ : ColouredGraph C σ U :=
    { toGraphData := { D with edge := fun e => D.edge e ∘ φ e }
      vertex_injective := h1
      vertex_mem := fun v => by
        obtain ⟨h, hh, hs⟩ := hstar v
        rw [show D.vertex v = h _ from hs.2.2.2.1]
        exact hh.mapsTo (interior_subset hs.1)
      isPLPath := hφp
      edge_zero := fun e => (congrArg (D.edge e) (hφ e).zero).trans (h3 e)
      edge_one := fun e => (congrArg (D.edge e) (hφ e).one).trans (h4 e)
      edge_injOn := fun e => (h5 e).comp
        ((hφ e).strictMonoOn.injOn.mono Ioo_subset_Icc_self) (hφ e).mapsTo_Ioo
      edge_mem := fun e t ht =>
        have h := h6 e _ ((hφ e).mapsTo_Ioo ht)
        ⟨h.1.1, fun h' => h.2 (Or.inl h')⟩
      edge_disjoint := fun e e' he t ht t' ht' =>
        h7 e e' he _ ((hφ e).mapsTo_Ioo ht) _ ((hφ e').mapsTo_Ioo ht')
      nodup_halfEdges := h10
      mem_halfEdges := fun v a => by
        refine (h11 v a).trans ?_
        obtain ⟨e, _ | _⟩ := a
        · exact Sum.inl_injective.eq_iff
        · exact Iff.rfl
      star := fun v =>
        let ⟨h, hh, hs⟩ := hstar v
        ⟨h, hh, isStar_comp hφ hs⟩ }
  refine ⟨Γ, φ, rfl, fun e => ⟨(hφ e).strictMonoOn, (hφ e).continuousOn, hφN e⟩,
    fun _ => D.vertex, fun t e s => D.edge e ((1 - t) * s + t * φ e s),
    fun _ => continuousOn_const, fun e => ?_, ⟨rfl, ?_⟩, fun t ht => ?_, ?_⟩
  · refine (h2 e).comp (((continuousOn_const.sub continuousOn_fst).mul continuousOn_snd).add
      (continuousOn_fst.mul ((hφ e).continuousOn.comp continuousOn_snd fun x hx => hx.2)))
      fun x hx => ((hφ e).convex hx.1).mapsTo hx.2
  · funext e s
    show D.edge e ((1 - 0) * s + 0 * φ e s) = D.edge e s
    rw [sub_zero, one_mul, zero_mul, add_zero]
  · exact ⟨⟨fun _ _ => rfl, fun e s hs h => congrArg (D.edge e) (hfix e s hs t ht h)⟩,
      exists_graph_comp ⟨topData D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        fun e => (hφ e).convex ht⟩
  · refine congrArg (fun E : Fin D.numEdges → ℝ → S =>
      ({ topData D with edge := E } : Canon.StringNet.GraphData ∅)) ?_
    funext e s
    show D.edge e (φ e s) = D.edge e ((1 - 1) * s + 1 * φ e s)
    rw [sub_self, zero_mul, zero_add, one_mul]

end Graphs

end Links5.StringNet
