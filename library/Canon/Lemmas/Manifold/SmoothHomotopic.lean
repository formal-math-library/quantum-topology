/-
Maps from closed manifolds to the interior of a manifold made smooth by a homotopy.
-/
import Canon.Lemmas.Manifold.HomotopyChain
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.TopologicalFour.Immersion.ChartPush
import Mathlib.Topology.Homotopy.Basic

/-!
# Smoothing within the interior

A map from a closed manifold to the interior of a manifold, which need not be compact, is made
smooth chart by chart.

## Main results

* `RefinedNotions.exists_homotopic_contMDiff`: the map is homotopic to a smooth one.
-/

open Set Filter Function Metric Module TopologicalFour
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A push in a chart is smooth at a point where the map and the displacement are smooth. -/
theorem contMDiffAt_chartPush {n : ℕ∞ω} {e : OpenPartialHomeomorph M V}
    (heo : ContMDiffOn I 𝓘(ℝ, V) n e e.source) (hei : ContMDiff 𝓘(ℝ, V) I n e.symm) {f : A → M}
    {h : A → V} {x : A} (hf : ContMDiffAt IA I n f x) (hh : ContMDiffAt IA 𝓘(ℝ, V) n h x)
    (h0 : f x ∉ e.source → ∀ᶠ y in 𝓝 x, h y = 0) :
    ContMDiffAt IA I n (chartPush e f h) x := by
  by_cases hx : f x ∈ e.source
  · refine ContMDiffAt.congr_of_eventuallyEq ?_
      ((hf.continuousAt.eventually_mem (e.open_source.mem_nhds hx)).mono
        fun y hy => chartPush_of_mem e h hy)
    have h1 : ContMDiffAt IA 𝓘(ℝ, V) n (fun y => e (f y)) x :=
      (heo.contMDiffAt (e.open_source.mem_nhds hx)).comp x hf
    exact hei.contMDiffAt.comp x
      ((contDiff_add (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x (h1.prodMk_space hh))
  · exact hf.congr_of_eventuallyEq ((h0 hx).mono fun y hy => chartPush_of_eq_zero e f hy)

variable [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [CompactSpace A] [T2Space A]

/-- **Smoothing in a chart**: a map to the interior moves a little to a map which is smooth on a
given closed set, if that is sent to one chart, and wherever the map was smooth before. -/
theorem exists_homotopic_contMDiffAt_chart {e : OpenPartialHomeomorph M V} (he : e.target = univ)
    (heo : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source) (hei : ContMDiff 𝓘(ℝ, V) I ∞ e.symm)
    (hint : e.source ⊆ I.interior M) (g : C(A, I.interior M)) {C K : Set A} (hC : IsClosed C)
    (hK : IsClosed K) (hKC : K ⊆ interior C) (hge : ∀ x ∈ C, (g x : M) ∈ e.source)
    {O : Set (A × M)} (hO : IsOpen O) (hgO : ∀ x, (x, (g x : M)) ∈ O) :
    ∃ g' : C(A, I.interior M), g.Homotopic g' ∧ (∀ x, (x, (g' x : M)) ∈ O) ∧
      ∀ x, (x ∈ K ∨ ContMDiffAt IA I ∞ (fun y => (g y : M)) x) →
        ContMDiffAt IA I ∞ (fun y => (g' y : M)) x := by
  have hgc : Continuous fun x => (g x : M) := continuous_subtype_val.comp g.continuous
  have hec : ∀ x ∈ C, ContinuousAt (fun x => e (g x)) x := fun x hx =>
    (e.continuousAt (hge x hx)).comp (f := fun x => (g x : M)) hgc.continuousAt
  -- small displacements keep the graph in the open set
  have hev : ∀ᶠ v in 𝓝 (0 : V), ∀ x ∈ C, (x, e.symm (e (g x) + v)) ∈ O := by
    refine hC.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    have h1 : ContinuousAt (fun q : V × A => e (g q.2) + q.1) (0, x) :=
      (ContinuousAt.comp (g := fun x => e (g x)) (f := fun q : V × A => q.2) (hec x hx)
        continuousAt_snd).add continuousAt_fst
    have h2 : ContinuousAt (fun q : V × A => (q.2, e.symm (e (g q.2) + q.1))) (0, x) :=
      continuousAt_snd.prodMk (hei.continuous.continuousAt.comp h1)
    refine h2.eventually_mem (hO.mem_nhds ?_)
    simpa only [add_zero, e.left_inv (hge x hx)] using hgO x
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨s, hs, hsd⟩ := Manifold.exists_contMDiff_forall_norm_sub_lt_of_continuousOn IA hC
    (f := fun x => e (g x)) (fun x hx => (hec x hx).continuousWithinAt) hδ
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) IA
    isOpen_interior.isClosed_compl hK (disjoint_left.2 fun x hx hx' => hx (hKC hx'))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  have hχC : ∀ x ∉ C, χ x = 0 := fun x hx => (hχ0 x fun h => hx (interior_subset h)).self_of_nhds
  let D : A → V := fun x => χ x • (s x - e (g x))
  have hD0 : ∀ x ∉ interior C, ∀ᶠ y in 𝓝 x, D y = 0 := fun x hx =>
    (hχ0 x hx).mono fun y hy => by simp only [D, hy, zero_smul]
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ interior C
    · exact χ.contMDiff.continuous.continuousAt.smul
        (hs.continuous.continuousAt.sub (hec x (interior_subset hx)))
    · exact continuousAt_const.congr ((hD0 x hx).mono fun y hy => hy.symm)
  have hg0 : ∀ x, (g x : M) ∉ e.source → ∀ᶠ y in 𝓝 x, D y = 0 := fun x hx =>
    hD0 x fun h => hx (hge x (interior_subset h))
  have hDO : ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ x, (x, chartPush e (fun x => (g x : M))
      (fun x => t • D x) x) ∈ O := fun t ht x => by
    by_cases hx : x ∈ C
    · rw [chartPush_of_mem (f := fun x => (g x : M)) e _ (hge x hx)]
      refine hδO _ (mem_ball_zero_iff.2 ?_) x hx
      rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg ht.1 (hχI x).1)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ ht.2 (hχI x).1 (hχI x).2)).trans_lt (hsd x hx)
    · rw [chartPush_of_eq_zero e _ (by simp [D, hχC x hx])]
      exact hgO x
  have hmem : ∀ (t : ℝ) (x : A), chartPush e (fun x => (g x : M)) (fun x => t • D x) x ∈
      I.interior M := fun t x => by
    by_cases hx : (g x : M) ∈ e.source
    · exact hint (chart_chartPush (f := fun x => (g x : M)) he _ hx).1
    · rw [chartPush_of_eq_zero e _ (by rw [(hg0 x hx).self_of_nhds, smul_zero])]
      exact (g x).2
  have hF : Continuous fun q : ℝ × A =>
      chartPush e (fun q : ℝ × A => (g q.2 : M)) (fun q => q.1 • D q.2) q := by
    rw [← contMDiff_zero_iff (I := 𝓘(ℝ, ℝ).prod IA) (I' := I)]
    refine fun q => contMDiffAt_chartPush (heo.of_le (by simp)) (hei.of_le (by simp))
      (contMDiff_zero_iff.2 (hgc.comp continuous_snd) q)
      (contMDiff_zero_iff.2 (continuous_fst.smul (hDc.comp continuous_snd)) q) fun hq => ?_
    exact (continuousAt_snd.eventually (hg0 q.2 hq)).mono fun y hy => by rw [hy, smul_zero]
  let F : C(unitInterval × A, I.interior M) :=
    ⟨fun q => ⟨_, hmem q.1 q.2⟩, (hF.comp (f := fun q : unitInterval × A => ((q.1 : ℝ), q.2))
      (by fun_prop)).subtype_mk _⟩
  refine ⟨⟨fun x => F (1, x), F.continuous.comp (by fun_prop)⟩, ⟨⟨F, fun x => Subtype.ext ?_,
    fun x => rfl⟩⟩, fun x => ?_, fun x hx => ?_⟩
  · exact chartPush_of_eq_zero e (fun q : ℝ × A => (g q.2 : M)) (h := fun q => q.1 • D q.2)
      (x := (0, x)) (zero_smul ℝ (D x))
  · exact hDO 1 ⟨zero_le_one, le_rfl⟩ x
  show ContMDiffAt IA I ∞ (chartPush e (fun x => (g x : M)) fun x => (1 : ℝ) • D x) x
  rcases hx with hx | hx
  · refine (hei.contMDiffAt.comp x hs.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hχ1 x hx, isOpen_interior.mem_nhds (hKC hx)] with y hy hyC
    rw [chartPush_of_mem (f := fun x => (g x : M)) e _ (hge y (interior_subset hyC))]
    simp only [D, hy, one_smul, add_sub_cancel, comp_apply]
  · simp only [one_smul]
    refine contMDiffAt_chartPush heo hei hx ?_ (hg0 x)
    by_cases hxC : x ∈ interior C
    · have hxe := hge x (interior_subset hxC)
      exact χ.contMDiff.contMDiffAt.smul (hs.contMDiffAt.sub
        ((heo.contMDiffAt (e.open_source.mem_nhds hxe)).comp x hx))
    · exact (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq (hD0 x hxC)

/-- **Smoothing**: a map from a closed manifold to the interior of a manifold is homotopic to a
smooth one, within the interior. -/
theorem exists_homotopic_contMDiff [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (f : C(A, I.interior M)) :
    ∃ g : C(A, I.interior M), f.Homotopic g ∧ ContMDiff IA I ∞ fun x => (g x : M) := by
  have hfc : Continuous fun x => (f x : M) := continuous_subtype_val.comp f.continuous
  let b : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  choose e hfe he1 he2 he heo hei hint using fun a =>
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint b (f a).2 univ_mem
  choose C hCa hC hCe using fun a => exists_mem_nhds_isClosed_subset
    (hfc.continuousAt.eventually_mem ((e a).open_source.mem_nhds (hfe a)))
  choose K hKa hK hKC using fun a => exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 (hCa a))
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover K fun a _ => hKa a
  -- the maps that send every piece to its chart
  let O : Set (A × M) := ⋂ a ∈ T, {q | q.1 ∈ C a → q.2 ∈ (e a).source}
  have hO : IsOpen O := isOpen_biInter_finset fun a _ => by
    have h : {q : A × M | q.1 ∈ C a → q.2 ∈ (e a).source} =
        Prod.fst ⁻¹' (C a)ᶜ ∪ Prod.snd ⁻¹' (e a).source := by
      ext q
      exact imp_iff_not_or
    rw [h]
    exact ((hC a).isOpen_compl.preimage continuous_fst).union
      ((e a).open_source.preimage continuous_snd)
  have key : ∀ S ⊆ T, ∃ g : C(A, I.interior M), f.Homotopic g ∧ (∀ x, (x, (g x : M)) ∈ O) ∧
      ∀ a ∈ S, ∀ x ∈ K a, ContMDiffAt IA I ∞ (fun y => (g y : M)) x := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨f, .refl f, fun x => mem_iInter₂.2 fun a _ hx => hCe a hx, by simp⟩
    | insert a S _ ih =>
      intro hS
      obtain ⟨g, hfg, hgO, hg⟩ := ih ((Finset.subset_insert a S).trans hS)
      obtain ⟨g', hgg', hg'O, hg'⟩ := exists_homotopic_contMDiffAt_chart (IA := IA) (he a) (heo a)
        (hei a) (hint a) g (hC a) (hK a) (hKC a)
        (fun x hx => mem_iInter₂.1 (hgO x) a (hS (Finset.mem_insert_self a S)) hx) hO hgO
      refine ⟨g', hfg.trans hgg', hg'O, fun i hi x hx => hg' x ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [Or.inl hx, Or.inr (hg i hi x hx)]
  obtain ⟨g, hfg, -, hg⟩ := key T subset_rfl
  refine ⟨g, hfg, fun x => ?_⟩
  obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 (hT (mem_univ x))
  exact hg a ha x hx

end RefinedNotions
