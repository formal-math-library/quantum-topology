/-
Corner coordinates on the compactified configurations of a closed manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.NodeScale

/-!
# Corner coordinates on compactified configurations

When points of a manifold collide, the sets of points that come together form a tree.  In charts
that the points of each node share, the tree coordinates of the configurations, in which the scales
of the nodes are relative to those of the larger ones, extend to vanishing scales: points that share
no node stay at different places, and points that share one stay different relative to the scale of
the smallest.  These coordinates form a corner, and forms on the space of the compactified
configurations are smooth up to its faces.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterTree.cornerCoords`: the corner.
* `QuantisationTheory.BVBFV.ClusterTree.cornerReading`: a form on configurations in the coordinates.

## Main results

* `QuantisationTheory.BVBFV.ClusterTree.exists_cornerExtension`: forms on the blow-up space are
  smooth up to the faces.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m d D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)}

/-- The derivative of an immersion in a chart is injective. -/
theorem injective_fderiv_chartImmersion [IsManifold (𝓡 n) ∞ N]
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y)) (c : N)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ (extChartAt (𝓡 n) c).target) :
    Injective (fderiv ℝ (chartImmersion ε c) u) := by
  have hs : (extChartAt (𝓡 n) c).symm u ∈ (extChartAt (𝓡 n) c).source :=
    (extChartAt (𝓡 n) c).map_target hu
  have hy := mem_extChartAt_source (I := 𝓡 n) ((extChartAt (𝓡 n) c).symm u)
  intro v w h
  have h' := h₃ _ ((fderiv_comp_extChartAt_symm h₁ c hu v).symm.trans
    (h.trans (fderiv_comp_extChartAt_symm h₁ c hu w)))
  have hback : ∀ v, tangentCoordChange (𝓡 n) ((extChartAt (𝓡 n) c).symm u) c
      ((extChartAt (𝓡 n) c).symm u) (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm u)
        ((extChartAt (𝓡 n) c).symm u) v) = v := fun v =>
    (tangentCoordChange_comp ⟨⟨hs, hy⟩, hs⟩).trans (tangentCoordChange_self hs)
  exact (hback v).symm.trans ((congrArg _ h').trans (hback w))

namespace ClusterTree

variable (T : ClusterTree n m) (c : Fin m → N)

/-- **The corner coordinates of a tree** in the charts of a manifold at `c`: no scale is negative,
points that share no node are at different places, and points that share one differ relative to the
scale of the smallest. -/
def cornerCoords : Set (PowerVector n m) :=
  {q | (∀ S : T.Node, 0 ≤ T.relScale q S) ∧
    (∀ i, T.position q i ∈ (extChartAt (𝓡 n) (c i)).target) ∧
    (∀ i j, i ≠ j → (∀ U : T.Node, i ∈ U.1 → j ∉ U.1) →
      (extChartAt (𝓡 n) (c i)).symm (T.position q i) ≠
        (extChartAt (𝓡 n) (c j)).symm (T.position q j)) ∧
    ∀ (U : T.Node) (i j : Fin m), i ≠ j → i ∈ U.1 → j ∈ U.1 →
      (∀ V : T.Node, V.1 ⊂ U.1 → i ∈ V.1 → j ∉ V.1) → T.offset q U i ≠ T.offset q U j}


variable [IsManifold (𝓡 n) ∞ N]

/-- A form on configurations read in the coordinates of the tree. -/
def cornerReading (κ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (q : PowerVector n m) :
    PowerVector n m [⋀^Fin d]→L[ℝ] ℝ :=
  (kernelReading κ c (T.position q)).compContinuousLinearMap (fderiv ℝ T.position q)

variable {T c}

/-- **Relative positions at a corner.** Near corner coordinates the positions of the points of a
cluster are a common point plus a factor, positive for positive scales, times relative positions two
of which differ. -/
theorem exists_relative (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (hc : ∀ S : T.Node, ∀ i ∈ S.1, c i = c (T.lead S)) {q₀ : PowerVector n m}
    (hq₀ : q₀ ∈ T.cornerCoords c) (S : Finset (Fin m)) :
    ∃ (a : PowerVector n m → EuclideanSpace ℝ (Fin D)) (M : PowerVector n m → ℝ)
      (u : PowerVector n m → Fin m → EuclideanSpace ℝ (Fin D)) (V : Set (PowerVector n m)),
      IsOpen V ∧ q₀ ∈ V ∧ ContDiff ℝ ∞ M ∧ ContDiffOn ℝ ∞ u V ∧ (∀ q ∈ T.posCoords, 0 < M q) ∧
        (∀ q ∈ V, ∀ i ∈ S, chartImmersion ε (c i) (T.position q i) = a q + M q • u q i) ∧
        (2 ≤ S.card → ∀ q ∈ V, ∃ i ∈ S, ∃ j ∈ S, u q i ≠ u q j) := by
  classical
  have hT : ∀ i, IsOpen (extChartAt (𝓡 n) (c i)).target := fun i => isOpen_extChartAt_target (c i)
  set V₀ : Set (PowerVector n m) := {q | ∀ i, T.position q i ∈ (extChartAt (𝓡 n) (c i)).target}
  have hpos : ∀ i, ContDiff ℝ ∞ fun q => T.position q i := fun i =>
    contDiff_pi.1 T.contDiff_position i
  have hV₀ : IsOpen V₀ := by
    simp only [V₀, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (hT i).preimage (hpos i).continuous
  set x : PowerVector n m → Fin m → EuclideanSpace ℝ (Fin D) := fun q i =>
    chartImmersion ε (c i) (T.position q i)
  have hx : ContDiffOn ℝ ∞ x V₀ := contDiffOn_pi.2 fun i =>
    (contDiffOn_chartImmersion h₁ (c i)).comp (hpos i).contDiffOn fun q hq => hq i
  -- the positions themselves, if two of them differ
  have plain : (2 ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, x q₀ i ≠ x q₀ j) → ∃ (a : PowerVector n m →
      EuclideanSpace ℝ (Fin D)) (M : PowerVector n m → ℝ)
      (u : PowerVector n m → Fin m → EuclideanSpace ℝ (Fin D)) (V : Set (PowerVector n m)),
      IsOpen V ∧ q₀ ∈ V ∧ ContDiff ℝ ∞ M ∧ ContDiffOn ℝ ∞ u V ∧ (∀ q ∈ T.posCoords, 0 < M q) ∧
        (∀ q ∈ V, ∀ i ∈ S, chartImmersion ε (c i) (T.position q i) = a q + M q • u q i) ∧
        (2 ≤ S.card → ∀ q ∈ V, ∃ i ∈ S, ∃ j ∈ S, u q i ≠ u q j) := by
    intro h
    by_cases hS : 2 ≤ S.card
    · obtain ⟨i, hi, j, hj, hij⟩ := h hS
      refine ⟨0, 1, x, V₀ ∩ (fun q => x q i - x q j) ⁻¹' {0}ᶜ, ?_, ⟨hq₀.2.1, sub_ne_zero.2 hij⟩,
        contDiff_const, hx.mono inter_subset_left, fun _ _ => one_pos, fun q _ i _ => by simp [x],
        fun _ q hq => ⟨i, hi, j, hj, sub_ne_zero.1 hq.2⟩⟩
      exact ((contDiffOn_pi.1 hx i).continuousOn.sub
        (contDiffOn_pi.1 hx j).continuousOn).isOpen_inter_preimage hV₀ isOpen_compl_singleton
    · exact ⟨0, 1, x, V₀, hV₀, hq₀.2.1, contDiff_const, hx, fun _ _ => one_pos,
        fun q _ i _ => by simp [x], fun h => absurd h hS⟩
  by_cases hS : 2 ≤ S.card
  swap
  · exact plain fun h => absurd h hS
  by_cases hU : (Finset.univ.filter fun U : T.Node => S ⊆ U.1).Nonempty
  swap
  · refine plain fun _ => ?_
    by_contra! hall
    obtain ⟨U, -, hSU⟩ := T.exists_superset hS (p := fun _ => True) fun i hi j hj hij => by
      by_contra! hno
      exact hq₀.2.2.1 i j hij (fun U hiU hjU => hno U trivial hiU hjU) (h₂ (hall i hi j hj))
    exact hU ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, hSU⟩⟩
  obtain ⟨U, hSU, hmin⟩ := Finset.exists_min_image _ (fun U => U.1.card) hU
  replace hSU := (Finset.mem_filter.1 hSU).2
  -- two points of the cluster share no smaller node
  obtain ⟨i, hi, j, hj, hij, hno⟩ : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
      ∀ V : T.Node, V.1 ⊂ U.1 → i ∈ V.1 → j ∉ V.1 := by
    by_contra! hall
    obtain ⟨V, hVU, hSV⟩ := T.exists_superset hS (p := fun V => V.1 ⊂ U.1)
      fun i hi j hj hij => hall i hi j hj hij
    exact (Finset.card_lt_card hVU).not_ge
      (hmin V (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSV⟩))
  have hoff := hq₀.2.2.2 U i j hij (hSU hi) (hSU hj) hno
  have hsplit : ∀ q, ∀ k ∈ U.1, T.position q k =
      T.position q (T.lead U) + T.scale q U • T.offset q U k := fun q k hk =>
    T.position_eq_add_offset q U hk
  by_cases h0 : T.scale q₀ U = 0
  swap
  · refine plain fun _ => ⟨i, hi, j, hj, fun h => hoff ?_⟩
    have h' := h₂ h
    rw [hc U i (hSU hi), hc U j (hSU hj)] at h'
    have h'' := (extChartAt (𝓡 n) (c (T.lead U))).symm.injOn
      (show _ ∈ (extChartAt (𝓡 n) (c (T.lead U))).target from hc U i (hSU hi) ▸ hq₀.2.1 i)
      (show _ ∈ (extChartAt (𝓡 n) (c (T.lead U))).target from hc U j (hSU hj) ▸ hq₀.2.1 j) h'
    rw [hsplit q₀ i (hSU hi), hsplit q₀ j (hSU hj)] at h''
    exact smul_right_injective _ h0 (add_left_cancel h'')
  set l := T.lead U
  obtain ⟨H, W, hH, hW, hlW, hH1, hH2⟩ := exists_relativePosition (g := chartImmersion ε (c l))
    (a := T.position q₀ l) (eventually_of_mem ((hT l).mem_nhds (hq₀.2.1 l)) fun u hu =>
      (contDiffOn_chartImmersion h₁ (c l)).contDiffAt ((hT l).mem_nhds hu))
  set u : PowerVector n m → Fin m → EuclideanSpace ℝ (Fin D) := fun q k =>
    H (T.position q l, T.scale q U, T.offset q U k)
  have hu : ContDiff ℝ ∞ u := contDiff_pi.2 fun k =>
    hH.comp ((hpos l).prodMk ((T.contDiff_scale U).prodMk (T.contDiff_offset U k)))
  refine ⟨fun q => chartImmersion ε (c l) (T.position q l), fun q => T.scale q U, u,
    (⋂ k : {k // k ∈ U.1}, (fun q => T.position q k.1) ⁻¹' W) ∩ (fun q => u q i - u q j) ⁻¹' {0}ᶜ,
    (isOpen_iInter_of_finite fun k : {k // k ∈ U.1} => hW.preimage (hpos k.1).continuous).inter
      (isOpen_compl_singleton.preimage ((continuous_apply i).comp hu.continuous |>.sub
        ((continuous_apply j).comp hu.continuous))), ⟨mem_iInter.2 fun k => ?_, ?_⟩,
    T.contDiff_scale U, hu.contDiffOn, fun q hq => ClusterTree.scale_pos hq U,
    fun q hq k hk => ?_, fun _ q hq => ⟨i, hi, j, hj, sub_ne_zero.1 hq.2⟩⟩
  · rw [mem_preimage, hsplit q₀ k.1 k.2, h0, zero_smul, add_zero]
    exact hlW
  · refine sub_ne_zero.2 fun h => hoff (injective_fderiv_chartImmersion h₁ h₃ (c l) (hq₀.2.1 l) ?_)
    simp only [u, h0, hH2 _ _ hlW] at h
    exact h
  · have hk' := mem_iInter.1 hq.1 ⟨k, hSU hk⟩
    rw [hc U k (hSU hk), hsplit q k (hSU hk)]
    refine hH1 _ _ _ (mem_iInter.1 hq.1 ⟨l, T.lead_mem U⟩) ?_
    rw [← hsplit q k (hSU hk)]
    exact hk'
/-- **A smooth form on the blow-up space extends to the corners.** -/
theorem exists_extension_nhds (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (hc : ∀ S : T.Node, ∀ i ∈ S.1, c i = c (T.lead S)) {q₀ : PowerVector n m}
    (hq₀ : q₀ ∈ T.cornerCoords c) {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ (V : Set (PowerVector n m)) (φ : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ),
      IsOpen V ∧ q₀ ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧ ∀ q ∈ V, q ∈ T.posCoords →
        T.position q ∈ distinctCoordinates c ∧ T.cornerReading c (blowupPull ε Θ) q = φ q := by
  classical
  choose a M u V hV hqV hM hu hpos heq hne using exists_relative h₁ h₂ h₃ hc hq₀
  have hposition : ∀ i, ContDiff ℝ ∞ fun q => T.position q i := fun i =>
    contDiff_pi.1 T.contDiff_position i
  set V' : Set (PowerVector n m) :=
    (⋂ i, (fun q => T.position q i) ⁻¹' (extChartAt (𝓡 n) (c i)).target) ∩ ⋂ S, V S
  have hV' : IsOpen V' := (isOpen_iInter_of_finite fun i =>
    (isOpen_extChartAt_target (c i)).preimage (hposition i).continuous).inter
      (isOpen_iInter_of_finite hV)
  have hsub : ∀ S, V' ⊆ V S := fun S q hq => mem_iInter.1 hq.2 S
  have htarget : ∀ q ∈ V', ∀ i, T.position q i ∈ (extChartAt (𝓡 n) (c i)).target := fun q hq i =>
    mem_iInter.1 hq.1 i
  obtain ⟨φ, hφ, he⟩ := exists_blowup_pullback_extension hV' Subset.rfl a M u
    (x := fun q i => chartImmersion ε (c i) (T.position q i))
    (contDiffOn_pi.2 fun i => (contDiffOn_chartImmersion h₁ (c i)).comp (hposition i).contDiffOn
      fun q hq => htarget q hq i) (fun S => (hu S).mono (hsub S)) (fun S => (hM S).contDiffOn)
    (fun S _ q hq => heq S q (hsub S hq)) (fun S hS q hq => hne S hS q (hsub S hq)) hΘ
  refine ⟨V', φ, hV', ⟨mem_iInter.2 hq₀.2.1, mem_iInter.2 hqV⟩, hφ, fun q hq hp => ⟨⟨htarget q hq,
    fun i j hij => by_contra fun hne' => ?_⟩, ?_⟩⟩
  · obtain ⟨k, hk, l, hl, hkl⟩ := hne {i, j} (Finset.card_pair hne').ge q (hsub _ hq)
    refine hkl (smul_right_injective _ (hpos {i, j} q hp).ne'
      (add_left_cancel (a := a {i, j} q) ?_))
    simp only [← heq _ q (hsub _ hq) k hk, ← heq _ q (hsub _ hq) l hl]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
    have hij' := congrArg ε hij
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
    exacts [rfl, hij', hij'.symm, rfl]
  · rw [he q (hV'.interior_eq.symm ▸ hq) fun S _ => hpos S q hp,
      show fderiv ℝ (fun q i => chartImmersion ε (c i) (T.position q i)) q = _ from
        ((hasFDerivAt_chartImmersion_centre h₁ (htarget q hq)).comp q
          (T.contDiff_position.differentiable (by simp) q).hasFDerivAt).fderiv]
    rfl

omit [IsManifold (𝓡 n) ∞ N] in
/-- Coordinates without negative scales are limits of coordinates with positive ones. -/
theorem mem_closure_posCoords {q : PowerVector n m} (hq : ∀ S, 0 ≤ T.relScale q S) :
    q ∈ closure T.posCoords := by
  have hlim : Tendsto (fun t : ℝ => q + t • ∑ S, T.axisVector S) (𝓝[>] 0) (𝓝 q) := by
    have h : Continuous fun t : ℝ => q + t • ∑ S, T.axisVector S := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht S
  have h : T.scaleFunctional S (q + t • ∑ S, T.axisVector S) = T.relScale q S + t := by
    simp [scaleFunctional_axisVector, show T.scaleFunctional S q = T.relScale q S from rfl]
  exact (add_pos_of_nonneg_of_pos (hq S) ht).trans_eq h.symm

/-- **A smooth form on the blow-up space in corner coordinates.** -/
theorem exists_cornerExtension (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (hc : ∀ S : T.Node, ∀ i ∈ S.1, c i = c (T.lead S))
    {Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ} (hΘ : ContDiff ℝ ∞ Θ) :
    ∃ φ : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ φ (T.cornerCoords c) ∧ ∀ q ∈ T.cornerCoords c, q ∈ T.posCoords →
        T.position q ∈ distinctCoordinates c ∧ T.cornerReading c (blowupPull ε Θ) q = φ q := by
  set f := T.cornerReading c (blowupPull ε Θ)
  have key : ∀ q₀ ∈ T.cornerCoords c, ∃ (V : Set (PowerVector n m))
      (φ : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ), IsOpen V ∧ q₀ ∈ V ∧
        ContDiffOn ℝ ∞ φ V ∧ (∀ q ∈ V, q ∈ T.posCoords → T.position q ∈ distinctCoordinates c ∧
          f q = φ q) ∧ ∀ q ∈ V, q ∈ T.cornerCoords c → extendFrom T.posCoords f q = φ q := by
    intro q₀ hq₀
    obtain ⟨V, φ, hV, hqV, hφ, he⟩ := exists_extension_nhds h₁ h₂ h₃ hc hq₀ hΘ
    refine ⟨V, φ, hV, hqV, hφ, he, fun q hq hqc => extendFrom_eq (mem_closure_posCoords hqc.1)
      (((hφ.continuousOn.continuousAt (hV.mem_nhds hq)).mono_left nhdsWithin_le_nhds).congr' ?_)⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hV.mem_nhds hq)] with q' hp hq'
    exact (he q' hq' hp).2.symm
  refine ⟨extendFrom T.posCoords f, fun q₀ hq₀ => ?_, fun q hq hp => ?_⟩
  · obtain ⟨V, φ, hV, hqV, hφ, -, he⟩ := key q₀ hq₀
    refine ((hφ.contDiffAt (hV.mem_nhds hqV)).contDiffWithinAt).congr_of_eventuallyEq ?_
      (he q₀ hqV hq₀)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hV.mem_nhds hqV)] with q hq hq'
    exact he q hq' hq
  · obtain ⟨V, φ, -, hqV, -, he, he'⟩ := key q hq
    exact ⟨(he q hqV hp).1, (he q hqV hp).2.trans (he' q hqV hq).symm⟩

omit [IsManifold (𝓡 n) ∞ N] in
/-- Near corner coordinates all coordinates without negative scales are corner coordinates. -/
theorem eventually_mem_cornerCoords [T2Space N] {q₀ : PowerVector n m}
    (hq₀ : q₀ ∈ T.cornerCoords c) :
    ∀ᶠ q in 𝓝 q₀, (∀ S, 0 ≤ T.relScale q S) → q ∈ T.cornerCoords c := by
  have hposition : ∀ i, Continuous fun q => T.position q i := fun i =>
    (contDiff_pi.1 T.contDiff_position i).continuous
  have h1 : ∀ i, ∀ᶠ q in 𝓝 q₀, T.position q i ∈ (extChartAt (𝓡 n) (c i)).target := fun i =>
    (hposition i).continuousAt.eventually ((isOpen_extChartAt_target (c i)).mem_nhds (hq₀.2.1 i))
  have h2 : ∀ i j, ∀ᶠ q in 𝓝 q₀, i ≠ j → (∀ U : T.Node, i ∈ U.1 → j ∉ U.1) →
      (extChartAt (𝓡 n) (c i)).symm (T.position q i) ≠
        (extChartAt (𝓡 n) (c j)).symm (T.position q j) := fun i j => by
    by_cases h : i ≠ j ∧ ∀ U : T.Node, i ∈ U.1 → j ∉ U.1
    · have hcont : ∀ i, ContinuousAt (fun q => (extChartAt (𝓡 n) (c i)).symm (T.position q i)) q₀ :=
        fun i => ContinuousAt.comp (g := (extChartAt (𝓡 n) (c i)).symm)
          (continuousAt_extChartAt_symm'' (hq₀.2.1 i)) (hposition i).continuousAt
      exact (((hcont i).ne_iff_eventually_ne (hcont j)).1 (hq₀.2.2.1 i j h.1 h.2)).mono
        fun q hq _ _ => hq
    · exact Eventually.of_forall fun q h1 h2 => absurd ⟨h1, h2⟩ h
  have h3 : ∀ (U : T.Node) (i j : Fin m), ∀ᶠ q in 𝓝 q₀, i ≠ j → i ∈ U.1 → j ∈ U.1 →
      (∀ V : T.Node, V.1 ⊂ U.1 → i ∈ V.1 → j ∉ V.1) → T.offset q U i ≠ T.offset q U j :=
    fun U i j => by
    by_cases h : i ≠ j ∧ i ∈ U.1 ∧ j ∈ U.1 ∧ ∀ V : T.Node, V.1 ⊂ U.1 → i ∈ V.1 → j ∉ V.1
    · exact (((T.contDiff_offset U i).continuous.continuousAt.ne_iff_eventually_ne
        (T.contDiff_offset U j).continuous.continuousAt).1
          (hq₀.2.2.2 U i j h.1 h.2.1 h.2.2.1 h.2.2.2)).mono fun q hq _ _ _ _ => hq
    · exact Eventually.of_forall fun q h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h
  filter_upwards [eventually_all.2 h1, eventually_all.2 fun i => eventually_all.2 (h2 i),
    eventually_all.2 fun U => eventually_all.2 fun i => eventually_all.2 (h3 U i)]
    with q h1 h2 h3 h0
  exact ⟨h0, h1, h2, h3⟩

end ClusterTree

end QuantisationTheory.BVBFV

end
