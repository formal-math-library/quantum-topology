/-
Classes of disks without outer multiplicity join generators of one structure.
-/
import Canon.Lemmas.Sutured.CountedSpinc.Frame
import Canon.Lemmas.Sutured.CountedSpinc.GeneratorPhases
import Canon.Lemmas.Sutured.CountedSpinc.Homotopy
import Canon.Lemmas.Sutured.CountedSpinc.PhaseFamily
import Canon.Lemmas.Sutured.CountedSpinc.Setup
import Canon.Sutured.Floer

/-!
# A class without outer multiplicity keeps the structure

If corners from `x` to `y` and back bound a domain of compact support, as they do for a class of
disks with multiplicity zero in the regions that reach the boundary, then the fields of `x` and
`y` are homologous.  Off small balls about the saddles the phases of
the domain rotate the one into the other: before the time zero they are trivial off the lower
circles, afterwards off the upper ones, and for all times off a compact set.

## Main results

* `Sutured.BalancedDiagram.exists_isGeneratorSpinc_of_jumps`,
  `Sutured.BalancedDiagram.exists_isGeneratorSpinc_of_class`: the common structure.
* `Sutured.BalancedDiagram.IsCounted.isGeneratorSpinc_iff`: a counted class keeps the structure.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Topology Metric

noncomputable section

namespace Sutured.BalancedDiagram

open CountedSpinc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- **A domain without outer part joins generators of one structure.**  It is enough that a
function on the regions of compact support has the jumps of corners from `x` to `y` and back. -/
theorem exists_isGeneratorSpinc_of_jumps {x y : D.Generator} {n : D.Surface → ℤ}
    (hn : ∀ u ∈ ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ,
      ∀ w ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ u, n w = n u)
    {K₀ : Set D.Surface} (hK₀ : IsCompact K₀)
    (hnK : ∀ u ∈ ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ, u ∉ K₀ → n u = 0)
    {a₀ a₁ b₀ b₁ : Fin D.size → ℝ}
    (hax : SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (a₀ k))) = (x : D.SymProduct))
    (hay : SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (a₁ k))) = (y : D.SymProduct))
    (hby : SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (b₀ k))) = (y : D.SymProduct))
    (hbx : SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (b₁ k))) = (x : D.SymProduct))
    (hjA : ∀ k θ, (∀ j, D.lower k (Circle.exp θ) ∉ range (D.upper j)) →
      FloerAnalysis.HasJump n (D.lower k) θ (FloerAnalysis.crossCount θ (a₀ k) (a₁ k)))
    (hjB : ∀ k θ, (∀ j, D.upper k (Circle.exp θ) ∉ range (D.lower j)) →
      FloerAnalysis.HasJump n (D.upper k) θ (FloerAnalysis.crossCount θ (b₀ k) (b₁ k))) :
    ∃ S, D.IsGeneratorSpinc x S ∧ D.IsGeneratorSpinc y S := by
  classical
  have := D.t2Space_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨v, Θ, s, h⟩ := exists_isDiagramFlow D
  have hc : Continuous (flowMap D Θ) := h.continuous_flowMap
  obtain ⟨p, q, hx, hy, hlow, hfam⟩ :=
    exists_phaseFamily_of_jumps hn hK₀ hnK hax hay hby hbx hjA hjB
  -- the crossings
  obtain ⟨_, σ, -, hσ, hpi⟩ := D.exists_perm_mem_circles hx
  obtain ⟨_, τ, -, hτ, hqi⟩ := D.exists_perm_mem_circles hy
  have hpq : ∀ k l, p k = q l → k = l := fun k l e => by_contra fun hkl =>
    disjoint_left.1 (D.lower_pairwise_disjoint hkl) (hlow k).1 (e ▸ (hlow l).2)
  -- balls about the trajectories, and about the saddles
  obtain ⟨BX, hBXi, hBXc, hBXd, -⟩ := D.exists_balls_of_generator hx
    (c := fun k t => flowMap D Θ (t, p k))
    (fun k => h.isMIntegralCurve_flowMap (hlow k).1 (hσ k))
    (fun k => by simp [flowMap, h.flow.map_zero])
    (N := fun _ => univ) (fun _ => isOpen_univ) fun _ => subset_univ _
  obtain ⟨BY, hBYi, hBYc, hBYd, -⟩ := D.exists_balls_of_generator hy
    (c := fun k t => flowMap D Θ (t, q k))
    (fun k => h.isMIntegralCurve_flowMap (hlow k).2 (hτ k))
    (fun k => by simp [flowMap, h.flow.map_zero])
    (N := fun _ => univ) (fun _ => isOpen_univ) fun _ => subset_univ _
  set N : Fin D.size ⊕ Fin D.size → Set M := Sum.elim (fun k => interior (BX k) ∩ interior (BY k))
    fun j => interior (BX (σ.symm j)) ∩ interior (BY (τ.symm j))
  obtain ⟨Φ, r, hS, hrN⟩ := exists_isSaddleBalls h (N := N) (by
    rintro (k | j)
    · exact (isOpen_interior.inter isOpen_interior).mem_nhds
        ⟨(hBXc k).2 (h.saddle_mem_closure (hlow k).1 (hσ k)).1,
          (hBYc k).2 (h.saddle_mem_closure (hlow k).2 (hτ k)).1⟩
    · have h1 := (h.saddle_mem_closure (hlow (σ.symm j)).1 (hσ (σ.symm j))).2
      have h2 := (h.saddle_mem_closure (hlow (τ.symm j)).2 (hτ (τ.symm j))).2
      rw [σ.apply_symm_apply] at h1
      rw [τ.apply_symm_apply] at h2
      exact (isOpen_interior.inter isOpen_interior).mem_nhds ⟨(hBXc _).2 h1, (hBYc _).2 h2⟩)
  have hcore : ∀ i, IsOpen (saddleCore D Φ r i) ∧ saddleCore D Φ r i ∈ 𝓝 (saddle D i) := fun i => by
    have ho : IsOpen (saddleCore D Φ r i) :=
      (Φ i).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall
          (by linarith [hS.pos i]))).trans (hS.subset_target i))
    exact ⟨ho, ho.mem_nhds
      ⟨_, mem_ball_self (by linarith [hS.pos i]), (Φ i).left_inv' (hS.mem_source i)⟩⟩
  -- the time after which the circles are in the cores
  obtain ⟨a, ha⟩ := eventually_atBot.1 (eventually_all.2 fun k =>
    h.eventually_flowMap_lower_mem k (hcore (Sum.inl k)).2)
  obtain ⟨a', ha'⟩ := eventually_atTop.1 (eventually_all.2 fun j =>
    h.eventually_flowMap_upper_mem j (hcore (Sum.inr j)).2)
  set T := max 1 (max (-a) a')
  have hT : 1 ≤ T := le_max_left _ _
  have hTa : -a ≤ T ∧ a' ≤ T :=
    ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hearly : ∀ k, ∀ w ∈ range (D.lower k), ∀ t ≤ -T,
      flowMap D Θ (t, w) ∈ saddleCore D Φ r (Sum.inl k) := by
    rintro k _ ⟨z, rfl⟩ t ht; exact ha t (by linarith [hTa.1]) k z
  have hlate : ∀ k, ∀ w ∈ range (D.upper k), ∀ t, T ≤ t →
      flowMap D Θ (t, w) ∈ saddleCore D Φ r (Sum.inr k) := by
    rintro k _ ⟨z, rfl⟩ t ht; exact ha' t (by linarith [hTa.2]) k z
  -- neighbourhoods of the circles
  set band : Set M := {q' | |D.height q'| < s}
  have hband : IsOpen band :=
    D.isGradientLike.2.1.continuous.abs.isOpen_preimage _ isOpen_Iio
  set CL : Set M := ⋃ k, saddleCore D Φ r (Sum.inl k)
  set CU : Set M := ⋃ j, saddleCore D Φ r (Sum.inr j)
  have hlc : IsCompact (⋃ k, range (D.lower k)) :=
    isCompact_iUnion fun k => isCompact_range (D.isCurveFamily_lower.continuous k)
  have huc : IsCompact (⋃ k, range (D.upper k)) :=
    isCompact_iUnion fun k => isCompact_range (D.isCurveFamily_upper.continuous k)
  obtain ⟨V₁, hV₁, hlV₁, hV₁s⟩ := exists_isOpen_flowMap_subset D hc
    (isCompact_Icc (a := -T) (b := 0)) hlc hband fun t ht w hw => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      exact h.abs_height_lower_lt k hk ht.2
  obtain ⟨V₂, hV₂, hlV₂, hV₂s⟩ := exists_isOpen_flowMap_subset D hc (isCompact_singleton (x := -T))
    hlc (isOpen_iUnion fun k => (hcore (Sum.inl k)).1) fun t ht w hw => by
      obtain rfl : t = -T := ht
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨k, hearly k w hk _ le_rfl⟩
  obtain ⟨V₃, hV₃, huV₃, hV₃s⟩ := exists_isOpen_flowMap_subset D hc
    (isCompact_Icc (a := 0) (b := T)) huc hband fun t ht w hw => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      exact h.abs_height_upper_lt k hk ht.1
  obtain ⟨V₄, hV₄, huV₄, hV₄s⟩ := exists_isOpen_flowMap_subset D hc (isCompact_singleton (x := T))
    huc (isOpen_iUnion fun j => (hcore (Sum.inr j)).1) fun t ht w hw => by
      obtain rfl : t = T := ht
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨k, hlate k w hk _ le_rfl⟩
  obtain ⟨LA, hLA, hlLA, hLAV⟩ :=
    exists_compact_between hlc (hV₁.inter hV₂) (subset_inter hlV₁ hlV₂)
  obtain ⟨LB, hLB, huLB, hLBV⟩ :=
    exists_compact_between huc (hV₃.inter hV₄) (subset_inter huV₃ huV₄)
  obtain ⟨K, hK, hA⟩ := hfam (interior LA) (interior LB) isOpen_interior isOpen_interior
    (fun k => (subset_iUnion (fun k => range (D.lower k)) k).trans hlLA)
    (fun k => (subset_iUnion (fun k => range (D.upper k)) k).trans huLB)
  -- a short time in which `K` stays between the levels
  obtain ⟨ε, hε, hε1, hεK⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧
      ∀ t ∈ Icc (-ε) ε, ∀ w ∈ K, flowMap D Θ (t, w) ∈ band := by
    obtain ⟨I, V, hI, -, h0I, hKV, hIV⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      hK (hband.preimage hc) fun ⟨t, w⟩ ⟨ht, _⟩ => by
        obtain rfl : t = 0 := ht
        show |D.height (flowMap D Θ (0, w))| < s
        simp only [flowMap, h.flow.map_zero, (IsDiagramFlow.inclusion_mem w).2, abs_zero]
        exact h.pos
    obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 hI 0 (h0I rfl)
    refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), min_le_left _ _, fun t ht w hw =>
      hIV (mk_mem_prod (hδI ?_) (hKV hw))⟩
    rw [mem_ball, Real.dist_eq, sub_zero]
    linarith [abs_le.2 ⟨ht.1, ht.2⟩, min_le_right 1 (δ / 2)]
  obtain ⟨A, hAc, hA0, hA1, hAl, hAu, -, -, hAd⟩ := hA ε hε
  -- the frame
  set Z : Set D.Surface := range p ∪ range q with hZ
  have hZf : Z.Finite := (finite_range p).union (finite_range q)
  obtain ⟨W, ξ, hW, hKW, hξ0, hξz⟩ := exists_continuousOn_field D.not_isCompact_connectedComponent
    (((hK.union hLA).union hLB).union hZf.isCompact)
  have hξ : ContinuousOn (fun w => (⟨w, ξ w⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W := by
    simpa only [one_mul] using hξz 1
  -- the discs
  obtain ⟨sep, hsep, hsepd⟩ := hZf.t2_separation
  choose NX hNXo hNXp hNXb hNXe hNXl using fun k => exists_isOpen_tube h (hlow k).1 (hσ k)
    (hBXc k).2 (hcore (Sum.inl k)).1 (hcore (Sum.inr (σ k))).1
    (fun t ht => hearly k _ (hlow k).1 t ht.2) fun t ht => hlate _ _ (hσ k) t ht.1
  choose NY hNYo hNYp hNYb hNYe hNYl using fun k => exists_isOpen_tube h (hlow k).2 (hτ k)
    (hBYc k).2 (hcore (Sum.inl k)).1 (hcore (Sum.inr (τ k))).1
    (fun t ht => hearly k _ (hlow k).2 t ht.2) fun t ht => hlate _ _ (hτ k) t ht.1
  set U : D.Surface → Set D.Surface := fun z => ((sep z ∩ (chartAt ℂ z).source) ∩ W) ∩
    ((⋂ (k) (_ : p k = z), NX k) ∩ ⋂ (k) (_ : q k = z), NY k) with hU
  have hb : ∀ z, ∃ b, z ∈ Z → IsDisc z (U z) b := fun z => by
    by_cases hz : z ∈ Z
    · have hzU : z ∈ U z := ⟨⟨⟨(hsep z).1, mem_chart_source ℂ z⟩, hKW (Or.inr hz)⟩,
        mem_iInter₂.2 fun k hk => hk ▸ hNXp k, mem_iInter₂.2 fun k hk => hk ▸ hNYp k⟩
      obtain ⟨b, hb⟩ := exists_isDisc (((((hsep z).2).inter (chartAt ℂ z).open_source).inter hW).inter
        ((isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => hNXo k).inter
          (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => hNYo k))) hzU
        fun w hw => hw.1.1.2
      exact ⟨b, fun _ => hb⟩
    · exact ⟨fun _ => 0, fun h => absurd h hz⟩
  choose b hb using hb
  have hUd : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ w, w ∈ U z → w ∈ U z' → z = z' := fun z hz z' hz' w h1 h2 =>
    by_contra fun hne => disjoint_left.1 (hsepd hz hz' hne) h1.1.1.1 h2.1.1.1
  have hUX : ∀ k, U (p k) ⊆ W ∩ NX k := fun k w hw => ⟨hw.1.2, mem_iInter₂.1 hw.2.1 k rfl⟩
  have hUY : ∀ k, U (q k) ⊆ W ∩ NY k := fun k w hw => ⟨hw.1.2, mem_iInter₂.1 hw.2.2 k rfl⟩
  -- the two generators' fields
  obtain ⟨aX, aY, ⟨haXc, haX0, haXd⟩, ⟨haYc, haY0, haYd⟩, hphase⟩ :=
    exists_generatorPhases hpi hqi hpq hb hUd (T := T) (by linarith) hAc hA0 hAd
  have hdX : ∀ k, IsDisc (p k) (U (p k)) (b (p k)) := fun k => hb _ (Or.inl ⟨k, rfl⟩)
  have hdY : ∀ k, IsDisc (q k) (U (q k)) (b (q k)) := fun k => hb _ (Or.inr ⟨k, rfl⟩)
  obtain ⟨uX, huX, hsX, heX⟩ := exists_isGeneratorSpinc_of_discs h hξ hξ0 hW hS hT hx
    (fun k => (hlow k).1) σ hσ hBXi hBXd (fun k => (hBXc k).2)
    (fun k => (hrN (Sum.inl k)).trans fun w hw => interior_subset hw.1)
    (fun k => (hrN (Sum.inr (σ k))).trans fun w hw => by
      have := interior_subset hw.1
      rwa [σ.symm_apply_apply] at this)
    hdX (fun k l hkl => disjoint_left.2 fun w h1 h2 =>
      hkl (hpi (hUd _ (Or.inl ⟨k, rfl⟩) _ (Or.inl ⟨l, rfl⟩) w h1 h2)))
    (fun k t ht w hw => ⟨⟨(hUX k hw).1, (hNXb k t ht w (hUX k hw).2).1⟩,
      (hNXb k t ht w (hUX k hw).2).2⟩)
    (fun k t ht w hw => hNXe k t ht w (hUX k hw).2) (fun k t ht w hw => hNXl k t ht w (hUX k hw).2)
    haXc haX0 haXd
  obtain ⟨uY, huY, hsY, heY⟩ := exists_isGeneratorSpinc_of_discs h hξ hξ0 hW hS hT hy
    (fun k => (hlow k).2) τ hτ hBYi hBYd (fun k => (hBYc k).2)
    (fun k => (hrN (Sum.inl k)).trans fun w hw => interior_subset hw.2)
    (fun k => (hrN (Sum.inr (τ k))).trans fun w hw => by
      have := interior_subset hw.2
      rwa [τ.symm_apply_apply] at this)
    hdY (fun k l hkl => disjoint_left.2 fun w h1 h2 =>
      hkl (hqi (hUd _ (Or.inr ⟨k, rfl⟩) _ (Or.inr ⟨l, rfl⟩) w h1 h2)))
    (fun k t ht w hw => ⟨⟨(hUY k hw).1, (hNYb k t ht w (hUY k hw).2).1⟩,
      (hNYb k t ht w (hUY k hw).2).2⟩)
    (fun k t ht w hw => hNYe k t ht w (hUY k hw).2) (fun k t ht w hw => hNYl k t ht w (hUY k hw).2)
    haYc haY0 haYd
  refine ⟨_, ?_, hsY⟩
  have hom : γ.AreHomologousFields uY uX := by
    set O := coordDomain D Θ W s with hO
    set balls := ⋃ i, interior (saddleBall D Φ r i) with hballs
    set R : Set (ℝ × D.Surface) := O ∩ flowMap D Θ ⁻¹' ballsᶜ with hR
    have hnc : ∀ {t : ℝ} {w : D.Surface} {i}, (t, w) ∈ R →
        flowMap D Θ (t, w) ∉ saddleCore D Φ r i := fun {t w i} hy hc =>
      hy.2 (mem_iUnion.2 ⟨i, hS.saddleCore_subset_interior i hc⟩)
    have hTA : ∀ {t : ℝ} {w : D.Surface}, (t, w) ∈ R → |t| = T → A (t, w) = 1 ∧
        discSum b p w = 0 ∧ discSum b q w = 0 := fun {t w} hy ht => by
      have hout : ∀ k, w ∉ U (p k) ∧ w ∉ U (q k) := fun k => by
        rcases (abs_eq (by linarith)).1 ht with e | e
        · exact ⟨fun hw => hnc hy (hNXl k t ⟨e.ge, by linarith⟩ w (hUX k hw).2),
            fun hw => hnc hy (hNYl k t ⟨e.ge, by linarith⟩ w (hUY k hw).2)⟩
        · exact ⟨fun hw => hnc hy (hNXe k t ⟨by linarith, e.le⟩ w (hUX k hw).2),
            fun hw => hnc hy (hNYe k t ⟨by linarith, e.le⟩ w (hUY k hw).2)⟩
      refine ⟨?_, Finset.sum_eq_zero fun k _ => image_eq_zero_of_notMem_tsupport fun hk =>
        (hout k).1 ((hdX k).tsupport_subset hk), Finset.sum_eq_zero fun k _ =>
        image_eq_zero_of_notMem_tsupport fun hk => (hout k).2 ((hdY k).tsupport_subset hk)⟩
      rcases (abs_eq (by linarith)).1 ht with rfl | rfl
      · refine hAu T w (by linarith) fun hw => ?_
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hV₄s T rfl w (hLBV (interior_subset hw)).2)
        exact hnc hy hj
      · refine hAl _ w (by linarith) fun hw => ?_
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hV₂s _ rfl w (hLAV (interior_subset hw)).2)
        exact hnc hy hj
    have houtside : ∀ {t : ℝ} {w : D.Surface}, (t, w) ∈ R → T < |t| →
        bubbleField (window T t) (aX (t, w)) (discSum b p w) = (1, 0) ∧
        bubbleField (window T t) (aY (t, w)) (discSum b q w) = (1, 0) := fun {t w} hy ht => by
      rcases le_or_gt (T + 2) |t| with h2 | h2
      · simp [bubbleField, window_of_le_abs h2]
      have hout : ∀ k, w ∉ U (p k) ∧ w ∉ U (q k) := fun k => by
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0] at ht h2
          exact ⟨fun hw => hnc hy (hNXl k t ⟨ht.le, h2.le⟩ w (hUX k hw).2),
            fun hw => hnc hy (hNYl k t ⟨ht.le, h2.le⟩ w (hUY k hw).2)⟩
        · rw [abs_of_neg h0] at ht h2
          exact ⟨fun hw => hnc hy (hNXe k t ⟨by linarith, by linarith⟩ w (hUX k hw).2),
            fun hw => hnc hy (hNYe k t ⟨by linarith, by linarith⟩ w (hUY k hw).2)⟩
      have h1 : discSum b p w = 0 := Finset.sum_eq_zero fun k _ =>
        image_eq_zero_of_notMem_tsupport fun hk => (hout k).1 ((hdX k).tsupport_subset hk)
      have h2' : discSum b q w = 0 := Finset.sum_eq_zero fun k _ =>
        image_eq_zero_of_notMem_tsupport fun hk => (hout k).2 ((hdY k).tsupport_subset hk)
      rw [h1, h2', bubbleField_of_zero, bubbleField_of_zero]
      exact ⟨rfl, rfl⟩
    set α : ℝ × D.Surface → ℂ := fun z => if |z.1| ≤ T then conj (A z) else 1 with hα
    set β : ℝ × D.Surface → ℝ := fun z =>
      if |z.1| ≤ T then discSum b q z.2 - discSum b p z.2 else 0 with hβ
    set g : ℝ × D.Surface → ℝ × ℂ := fun z => bubbleField (window T z.1) (aX z) (discSum b p z.2)
      with hg
    have hfr : ∀ z, z ∈ R ∩ frontier {z : ℝ × D.Surface | |z.1| ≤ T} → |z.1| = T := fun z hz =>
      frontier_le_subset_eq (continuous_fst.abs) continuous_const hz.2
    have hsumc : ∀ {p' : Fin D.size → D.Surface}, (∀ k, IsDisc (p' k) (U (p' k)) (b (p' k))) →
        Continuous fun z : ℝ × D.Surface => discSum b p' z.2 := fun hd =>
      (continuous_finsetSum _ fun k _ => (hd k).continuous).comp continuous_snd
    -- the rotated field
    refine areHomologousFields_of_turn h hξ hξ0 hW hS (α := α) (β := β) (g := g) rfl ?_ ?_ ?_
      (C := Icc (-T - 2) (T + 2) ×ˢ ((⋃ k, tsupport (b (p k))) ∪ ⋃ k, tsupport (b (q k))) ∪
        (Icc (-ε) ε ×ˢ K ∪ (Icc (-T) 0 ×ˢ LA ∪ Icc 0 T ×ˢ LB)))
      ?_ ?_ ?_ ?_ ?_ ?_ huX huY heX heY
    · refine ContinuousOn.if (fun z hz => ?_)
        (Complex.continuous_conj.comp hAc).continuousOn continuousOn_const
      rw [(hTA hz.1 (hfr z hz)).1, map_one]
    · refine ContinuousOn.if (fun z hz => ?_)
        ((hsumc hdY).sub (hsumc hdX)).continuousOn continuousOn_const
      obtain ⟨-, h1, h2⟩ := hTA hz.1 (hfr z hz)
      rw [h1, h2, sub_zero]
    · intro z hz
      by_cases hU' : ∃ k, z.2 ∈ U (p k)
      · obtain ⟨k, hk⟩ := hU'
        refine ((continuousOn_bubbleField (A := univ ×ˢ U (p k))
          ((continuous_window T).comp continuous_fst).continuousOn (haXc k)
          (hsumc hdX).continuousOn fun y hy => ?_).continuousAt
          ((isOpen_univ.prod (hdX k).isOpen).mem_nhds ⟨mem_univ _, hk⟩)).continuousWithinAt
        by_cases ha : aX y = 0
        · right
          rw [discSum_of_mem hdX (fun k l hkl => disjoint_left.2 fun w h1 h2 =>
            hkl (hpi (hUd _ (Or.inl ⟨k, rfl⟩) _ (Or.inl ⟨l, rfl⟩) w h1 h2))) hy.2,
            haX0 k y.1 y.2 hy.2 ha, (hdX k).eventually_one.self_of_nhds]
          exact one_ne_zero
        · exact Or.inl ha
      · refine ((continuousAt_const (y := ((1 : ℝ), (0 : ℂ)))).congr ?_).continuousWithinAt
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          ((isClosed_iUnion_of_finite fun k => isClosed_tsupport (b (p k))).isOpen_compl.mem_nhds
            fun hm => hU' ((mem_iUnion.1 hm).imp fun k hk => (hdX k).tsupport_subset hk))]
          with y hy
        rw [mem_preimage, mem_compl_iff, mem_iUnion, not_exists] at hy
        simp only [hg, discSum, Finset.sum_eq_zero fun k _ => image_eq_zero_of_notMem_tsupport (hy k),
          bubbleField_of_zero]
    · exact ((isCompact_Icc.prod ((isCompact_iUnion fun k => (hdX k).hasCompactSupport).union
        (isCompact_iUnion fun k => (hdY k).hasCompactSupport))).union
        ((isCompact_Icc.prod hK).union
          ((isCompact_Icc.prod hLA).union (isCompact_Icc.prod hLB))))
    · rintro ⟨t, w⟩ (⟨ht, hw | hw⟩ | ⟨ht, hw⟩ | ⟨ht, hw⟩ | ⟨ht, hw⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hw
        have hk' := hUX k ((hdX k).tsupport_subset hk)
        exact ⟨hk'.1, (hNXb k t ht w hk'.2).1⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hw
        have hk' := hUY k ((hdY k).tsupport_subset hk)
        exact ⟨hk'.1, (hNYb k t ht w hk'.2).1⟩
      · exact ⟨hKW (Or.inl (Or.inl (Or.inl hw))), hεK t ht w hw⟩
      · exact ⟨hKW (Or.inl (Or.inl (Or.inr hw))), hV₁s t ht w (hLAV hw).1⟩
      · exact ⟨hKW (Or.inl (Or.inr hw)), hV₃s t ht w (hLBV hw).1⟩
    · rintro ⟨t, w⟩ hy hyC
      simp only [mem_union, mem_prod, not_or, not_and] at hyC
      obtain ⟨h1, h2, h3, h4⟩ := hyC
      simp only [hα, hβ, hg]
      by_cases ht : |t| ≤ T
      · have ht' := abs_le.1 ht
        obtain ⟨hwp, hwq⟩ := h1 ⟨by linarith, by linarith⟩
        have hp0 : discSum b p w = 0 := Finset.sum_eq_zero fun k _ =>
          image_eq_zero_of_notMem_tsupport fun hk => hwp (mem_iUnion.2 ⟨k, hk⟩)
        have hq0 : discSum b q w = 0 := Finset.sum_eq_zero fun k _ =>
          image_eq_zero_of_notMem_tsupport fun hk => hwq (mem_iUnion.2 ⟨k, hk⟩)
        have hA' : A (t, w) = 1 := by
          rcases le_or_gt t (-ε) with hl | hl
          · exact hAl t w hl fun hw => h3 ⟨ht'.1, by linarith⟩ (interior_subset hw)
          rcases le_or_gt ε t with hu | hu
          · exact hAu t w hu fun hw => h4 ⟨by linarith, ht'.2⟩ (interior_subset hw)
          · exact hA1 t w (h2 ⟨hl.le, hu.le⟩)
        rw [if_pos ht, if_pos ht, hA', hp0, hq0, map_one, sub_zero, bubbleField_of_zero]
        exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg ht, if_neg ht]
        exact ⟨rfl, rfl, (houtside hy (not_le.1 ht)).1⟩
    · rintro ⟨t, w⟩ -
      simp only [hα, hβ]
      by_cases ht : |t| ≤ T
      · rw [if_pos ht, if_pos ht]; exact (hphase t w ht).1
      · rw [if_neg ht]; exact Or.inl one_ne_zero
    · rintro ⟨t, w⟩ hy h0
      obtain ⟨hb0, ha0, hw0⟩ := bubbleField_eq_zero_iff.1 h0
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb0
      have hkU := (hdX k).tsupport_subset (subset_tsupport _ hk)
      have e := haX0 k t w hkU ha0
      subst e
      rcases (abs_eq (by linarith)).1 (window_eq_half hw0) with e | e
      · exact hnc hy (hNXl k t ⟨by linarith, by linarith⟩ _ (hNXp k))
      · exact hnc hy (hNXe k t ⟨by linarith, by linarith⟩ _ (hNXp k))
    · rintro ⟨t, w⟩ hy
      simp only [hα, hβ, hg]
      by_cases ht : |t| ≤ T
      · rw [if_pos ht, if_pos ht]; exact (hphase t w ht).2
      · rw [if_neg ht, if_neg ht, Complex.ofReal_zero, turn_one]
        exact ((houtside hy (not_le.1 ht)).1).trans ((houtside hy (not_le.1 ht)).2).symm
  have e : SuturedManifold.Spinc.mk γ uY huY = SuturedManifold.Spinc.mk γ uX huX :=
    (SuturedManifold.Spinc.mk_eq_mk_iff huY huX).2 hom
  exact e ▸ hsX

/-- **A class without outer multiplicity joins generators of one structure.** -/
theorem exists_isGeneratorSpinc_of_class {x y : D.Generator}
    (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) (x : D.SymProduct) y)
    (hφ : ∀ u ∈ D.outerRegions, ∀ n : ℤ, HeegaardFloer.HasClassMultiplicity
      SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) u φ n ↔ n = 0) :
    ∃ S, D.IsGeneratorSpinc x S ∧ D.IsGeneratorSpinc y S := by
  obtain ⟨n, hn⟩ := FloerAnalysis.exists_isDomain φ
  obtain ⟨a₀, a₁, b₀, b₁, hax, hay, hby, hbx, hjA, hjB⟩ :=
    FloerAnalysis.exists_boundary_jumps D.isCurveFamily_lower D.isCurveFamily_upper hn
  obtain ⟨K₀, hK₀, hK₀n⟩ := D.exists_isCompact_of_nonOuter
  refine exists_isGeneratorSpinc_of_jumps (n := n) (fun u hu w hw =>
      hn.eq_of_mem_connectedComponentIn
        (fun k => (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed)
        (fun k => (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed) hu hw)
    hK₀ (fun u hu huK => ?_) hax hay hby hbx hjA hjB
  have hout : u ∈ D.outerRegions := by_contra fun h => huK (hK₀n u hu h)
  exact (hφ u hout (n u)).1 ((hn u hu (n u)).2 rfl)

/-- A counted class of disks joins generators with the same structure. -/
theorem IsCounted.isGeneratorSpinc_iff {x y : D.Generator}
    {φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
      (HeegaardFloer.torus (Set.range ∘ D.upper)) (x : D.SymProduct) y}
    (h : D.IsCounted x y φ) (S : γ.Spinc) :
    D.IsGeneratorSpinc x S ↔ D.IsGeneratorSpinc y S := by
  obtain ⟨S₀, h1, h2⟩ := exists_isGeneratorSpinc_of_class φ h.2
  exact ⟨fun hS => (D.existsUnique_isGeneratorSpinc x).unique hS h1 ▸ h2,
    fun hS => (D.existsUnique_isGeneratorSpinc y).unique hS h2 ▸ h1⟩

end Sutured.BalancedDiagram
