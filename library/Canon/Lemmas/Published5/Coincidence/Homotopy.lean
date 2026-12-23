/-
Homotopy invariance of the signed number of coincidences.
-/
import Canon.Lemmas.Published5.Coincidence.Step
import Canon.Lemmas.Manifold.BallChart
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Homotopy invariance of the signed number of coincidences

A homotopy is cut into finitely many steps, each supported in a parametrised ball.  Over such a ball
a step stays in a chart of the target, where the signed number of coincidences is kept, or it meets
no coincidences.

## Main results

* `Published5.finsum_coincidenceSign_eq_of_homotopy`: homotopy invariance.
-/

open scoped Manifold ContDiff Topology
open Module Function Filter Set Metric Manifold

noncomputable section

namespace Published5

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [IN.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oX : Manifold.Orientation IX X} {oN : Manifold.Orientation IN N}
  {F : ℝ × X → N} {g : X → N} {L : Set X}

/-- Every point of a manifold without boundary is the centre of a chart onto the whole model
vector space. -/
theorem exists_centredChart (x₀ : N) :
    ∃ χ : EN → N, IsLocalDiffeomorph 𝓘(ℝ, EN) IN ∞ χ ∧ Injective χ ∧ χ 0 = x₀ := by
  let L : EN ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ EN)) := toEuclidean
  let e := extChartAt IN x₀
  have hopen : IsOpen (L.symm ⁻¹' e.target) :=
    (isOpen_extChartAt_target x₀).preimage L.symm.continuous
  have hmem : L (e x₀) ∈ L.symm ⁻¹' e.target := by
    rw [mem_preimage, L.symm_apply_apply]
    exact mem_extChartAt_target x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ hmem
  let φ := OpenPartialHomeomorph.univBall (L (e x₀)) r
  have hφt : ∀ x, L.symm (φ x) ∈ e.target := fun x => by
    have := φ.map_source (x := x) (by simp [φ])
    rw [OpenPartialHomeomorph.univBall_target _ hr] at this
    exact hball this
  refine ⟨fun x => e.symm (L.symm (φ (L x))), fun x => ?_, fun x y hxy => ?_, ?_⟩
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EN))) ∞ L x :=
      L.toDiffeomorph.isLocalDiffeomorph x
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EN)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EN))) ∞ φ (L x) :=
      (partialDiffeomorphUnivBall (L (e x₀)) hr).isLocalDiffeomorphAt _ _ ∞
        (by simp [partialDiffeomorphUnivBall])
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EN))) 𝓘(ℝ, EN) ∞ L.symm
        (φ (L x)) := L.symm.toDiffeomorph.isLocalDiffeomorph _
    have h4 : IsLocalDiffeomorphAt 𝓘(ℝ, EN) IN ∞ e.symm (L.symm (φ (L x))) :=
      isLocalDiffeomorphAt_extChartAt_symm x₀
        ((isOpen_extChartAt_target (I := IN) x₀).interior_eq.symm ▸ hφt _)
    exact ((h1.comp _ _ h2).comp _ _ h3).comp _ _ h4
  · exact L.injective (φ.injOn (by simp [φ]) (by simp [φ])
      (L.symm.injective (e.symm.injOn (hφt _) (hφt _) hxy)))
  · simp only [φ, map_zero, OpenPartialHomeomorph.univBall_apply_zero, L.symm_apply_apply]
    exact e.left_inv (mem_extChartAt_source x₀)

omit [FiniteDimensional ℝ EX] [IsManifold IX ∞ X] in
/-- **A ball for short stretches of a homotopy**: about an interior point of `L` there are a
parametrised ball, sent by `g` into a ball of a chart, and a length such that each stretch of the
homotopy of this length stays in the chart over the ball, or misses the ball of the chart. -/
theorem exists_ball_dichotomy [IX.Boundaryless] [T2Space N] (hF : Continuous F) (hg : Continuous g)
    {a : X} (ha : a ∈ interior L) :
    ∃ χ : EN → N, IsLocalDiffeomorph 𝓘(ℝ, EN) IN ∞ χ ∧ Injective χ ∧ ∃ r > (0 : ℝ),
      closedBall (extChartAt IX a a) r ⊆ (extChartAt IX a).target ∧
      MapsTo (extChartAt IX a).symm (closedBall (extChartAt IX a a) r) L ∧
      MapsTo (fun z => g ((extChartAt IX a).symm z)) (closedBall (extChartAt IX a a) r)
        (χ '' ball 0 1) ∧
      ∃ η > (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ u', dist u' u ≤ η → ∀ z ∈ closedBall (extChartAt IX a a) r,
          F (u', (extChartAt IX a).symm z) ∈ range χ) ∨
        ∀ u', dist u' u ≤ η → ∀ z ∈ closedBall (extChartAt IX a a) r,
          F (u', (extChartAt IX a).symm z) ∉ χ '' ball 0 1 := by
  classical
  set x₀ := extChartAt IX a a
  have hψ : ContinuousOn (extChartAt IX a).symm (extChartAt IX a).target :=
    continuousOn_extChartAt_symm a
  have hV : IsOpen (extChartAt IX a).target := isOpen_extChartAt_target a
  have hx₀ : x₀ ∈ (extChartAt IX a).target := mem_extChartAt_target a
  have hψx₀ : (extChartAt IX a).symm x₀ = a := (extChartAt IX a).left_inv (mem_extChartAt_source a)
  obtain ⟨χ, hχ, hχi, hχ0⟩ := exists_centredChart (IN := IN) (g a)
  have hball : IsOpen (χ '' ball 0 1) := hχ.isOpenMap _ isOpen_ball
  have hclosed : IsClosed (χ '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hχ.contMDiff.continuous).isClosed
  let O : ℝ → Set N := fun u => if F (u, a) ∈ range χ then range χ else (χ '' closedBall 0 1)ᶜ
  have hO : ∀ u, IsOpen (O u) := fun u => by
    by_cases h : F (u, a) ∈ range χ
    · simp only [O, if_pos h]
      exact hχ.isOpen_range
    · simp only [O, if_neg h]
      exact hclosed.isOpen_compl
  have hOa : ∀ u, F (u, a) ∈ O u := fun u => by
    by_cases h : F (u, a) ∈ range χ
    · simp only [O, if_pos h, h]
    · simp only [O, if_neg h]
      exact fun h' => h (image_subset_range _ _ h')
  have hwin : ∀ u : ℝ, ∃ ε > (0 : ℝ), ∀ u', dist u' u < ε → ∀ x, dist x x₀ < ε →
      F (u', (extChartAt IX a).symm x) ∈ O u := by
    intro u
    have hc : ContinuousOn (fun z : ℝ × EX => F (z.1, (extChartAt IX a).symm z.2))
        ((univ : Set ℝ) ×ˢ (extChartAt IX a).target) :=
      hF.comp_continuousOn (continuousOn_fst.prodMk (hψ.comp continuousOn_snd fun z hz => hz.2))
    have hop := hc.isOpen_inter_preimage (isOpen_univ.prod hV) (hO u)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop (u, x₀) ⟨⟨trivial, hx₀⟩, by
      rw [mem_preimage, hψx₀]
      exact hOa u⟩
    refine ⟨ε, hε, fun u' hu' x hx => (hsub (show (u', x) ∈ ball (u, x₀) ε by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hu', hx⟩)).2⟩
  choose ε hε hεO using hwin
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun u => ball u (ε u / 2)) fun u _ => ball_mem_nhds u (by linarith [hε u])
  obtain ⟨ρ, hρ, hρt⟩ : ∃ ρ > (0 : ℝ), ∀ u ∈ t, ρ ≤ ε u / 4 := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    · exact ⟨t.inf' hne fun u => ε u / 4, (Finset.lt_inf'_iff hne).2 fun u _ => by linarith [hε u],
        fun u hu => Finset.inf'_le _ hu⟩
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ (extChartAt IX a).target ∧ (extChartAt IX a).symm x ∈ L ∧
      g ((extChartAt IX a).symm x) ∈ χ '' ball 0 1 := by
    have hψc : ContinuousAt (extChartAt IX a).symm x₀ := hψ.continuousAt (hV.mem_nhds hx₀)
    refine (hV.eventually_mem hx₀).and ((hψc.eventually_mem ?_).and
      ((hg.continuousAt.comp hψc).eventually_mem ?_))
    · rw [hψx₀]
      exact mem_interior_iff_mem_nhds.1 ha
    · rw [comp_apply, hψx₀]
      exact hball.mem_nhds ⟨0, mem_ball_self one_pos, hχ0⟩
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  have hsub : closedBall x₀ (min r₀ ρ) ⊆ closedBall x₀ r₀ :=
    closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨χ, hχ, hχi, min r₀ ρ, lt_min hr₀ hρ, fun x hx => (hr₀V (hsub hx)).1,
    fun x hx => (hr₀V (hsub hx)).2.1, fun x hx => (hr₀V (hsub hx)).2.2, ρ, hρ, fun u hu => ?_⟩
  obtain ⟨w, hw, huw⟩ := mem_iUnion₂.1 (ht hu)
  have hin : ∀ u', dist u' u ≤ ρ → ∀ z ∈ closedBall x₀ (min r₀ ρ),
      F (u', (extChartAt IX a).symm z) ∈ O w := fun u' hu' x hx => by
    refine hεO w u' ?_ x ?_
    · linarith [dist_triangle u' u w, mem_ball.1 huw, hρt w hw, hε w]
    · linarith [mem_closedBall.1 hx, min_le_right r₀ ρ, hρt w hw, hε w]
  by_cases h : F (w, a) ∈ range χ
  · refine Or.inl fun u' hu' z hz => ?_
    have := hin u' hu' z hz
    simp only [O, if_pos h] at this
    exact this
  · refine Or.inr fun u' hu' z hz hz' => ?_
    have := hin u' hu' z hz
    simp only [O, if_neg h] at this
    exact this (image_mono ball_subset_closedBall hz')

/-- **Homotopy invariance of the signed number of coincidences**: for a homotopy `F` whose
coincidences with `g` in a compact set `L` are interior points of `L`, and have signs at the two
ends, the two ends have the same signed number of coincidences with `g` in `L`. -/
theorem finsum_coincidenceSign_eq_of_homotopy [IX.Boundaryless] [T2Space X] [T2Space N]
    (hdim : finrank ℝ EX = finrank ℝ EN) (hF : ContMDiff (𝓘(ℝ, ℝ).prod IX) IN ∞ F)
    (hg : ContMDiff IX IN ∞ g) (hL : IsCompact L)
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, F (t, x) = g x → x ∈ interior L)
    (h₀ : ∀ x ∈ L, F (0, x) = g x → coincidenceSign oX oN (fun x => F (0, x)) g x ≠ 0)
    (h₁ : ∀ x ∈ L, F (1, x) = g x → coincidenceSign oX oN (fun x => F (1, x)) g x ≠ 0) :
    ∑ᶠ x ∈ L, coincidenceSign oX oN (fun x => F (0, x)) g x =
      ∑ᶠ x ∈ L, coincidenceSign oX oN (fun x => F (1, x)) g x := by
  classical
  -- the points at which the homotopy meets `g`
  let C : Set X := {x ∈ L | ∃ t ∈ Icc (0 : ℝ) 1, F (t, x) = g x}
  have hC : IsCompact C := by
    have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hL).inter_right
      (isClosed_eq hF.continuous (hg.continuous.comp continuous_snd))
    convert h.image continuous_snd
    ext x
    constructor
    · rintro ⟨hx, t, ht, h⟩
      exact ⟨(t, x), ⟨⟨ht, hx⟩, h⟩, rfl⟩
    · rintro ⟨⟨t, y⟩, ⟨⟨ht, hx⟩, h⟩, rfl⟩
      exact ⟨hx, t, ht, h⟩
  have hCL : C ⊆ interior L := fun x ⟨hx, t, ht, h⟩ => hint t ht x hx h
  choose χ hχ hχi r hr hrV hrL hrg η hη hdich using fun a : C =>
    exists_ball_dichotomy (IX := IX) (IN := IN) hF.continuous hg.continuous (hCL a.2)
  -- finitely many balls with bump functions
  have hbump : ∀ a : C, ∃ φ : SmoothBumpFunction IX (a : X), tsupport φ ⊆
      (extChartAt IX (a : X)).source ∩
        extChartAt IX (a : X) ⁻¹' ball (extChartAt IX (a : X) a) (r a) := fun a => by
    have h : (extChartAt IX (a : X)).source ∩
        extChartAt IX (a : X) ⁻¹' ball (extChartAt IX (a : X) a) (r a) ∈ 𝓝 (a : X) :=
      inter_mem (extChartAt_source_mem_nhds _)
        ((continuousAt_extChartAt _).preimage_mem_nhds (ball_mem_nhds _ (hr a)))
    obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IX) (a : X)).mem_iff.1 h
    exact ⟨φ, hφ⟩
  choose φ hφ using hbump
  let U : C → Set X := fun a => {y | ∀ᶠ z in 𝓝 y, φ a z = 1}
  obtain ⟨t, ht⟩ := hC.elim_nhds_subcover' (fun a ha => U ⟨a, ha⟩) fun a ha =>
    eventually_eventually_nhds.2 (φ ⟨a, ha⟩).eventuallyEq_one
  let W : Set X := ⋃ a ∈ t, U a
  have hW : IsOpen W := isOpen_biUnion fun a _ => isOpen_setOfPred_eventually_nhds
  have hCW : C ⊆ W := ht
  let c : Fin t.card → C := fun j => (t.equivFin.symm j : C)
  let ψ : Fin t.card → EX → X := fun j => (extChartAt IX (c j : X)).symm
  let B : Fin t.card → Set EX := fun j => closedBall (extChartAt IX (c j : X) (c j)) (r (c j))
  obtain ⟨n, hn, hnη⟩ : ∃ n : ℕ, 0 < n ∧ ∀ j : Fin t.card, 1 / (n : ℝ) ≤ η (c j) := by
    have h : ∀ᶠ n : ℕ in atTop, ∀ j : Fin t.card, 1 / (n : ℝ) ≤ η (c j) := eventually_all.2
      fun j => (tendsto_one_div_atTop_nhds_zero_nat.eventually (ge_mem_nhds (hη _)))
    obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and h).exists
    exact ⟨n, hn, hn'⟩
  -- the steps
  let p : ℕ → X → ℝ := fun j x =>
    ∏ l ∈ Finset.univ.filter (fun l : Fin t.card => l.1 < j), (1 - φ (c l) x)
  let τ : ℕ → ℕ → X → ℝ := fun k j x => ((k : ℝ) + 1 - p j x) / n
  let Φ : ℕ → ℕ → X → N := fun k j x => F (τ k j x, x)
  have hφ01 : ∀ a y, 0 ≤ 1 - φ a y ∧ 1 - φ a y ≤ 1 := fun a y =>
    ⟨by linarith [(φ a).le_one (x := y)], by linarith [(φ a).nonneg (x := y)]⟩
  have hp01 : ∀ j x, 0 ≤ p j x ∧ p j x ≤ 1 := fun j x =>
    ⟨Finset.prod_nonneg fun l _ => (hφ01 _ _).1,
      Finset.prod_le_one (fun l _ => (hφ01 _ _).1) fun l _ => (hφ01 _ _).2⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hτI : ∀ k < n, ∀ j x, τ k j x ∈ Icc (0 : ℝ) 1 ∧ dist (τ k j x) ((k : ℝ) / n) ≤ 1 / n := by
    intro k hk j x
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    obtain ⟨h0, h1⟩ := hp01 j x
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    refine ⟨⟨div_nonneg (by linarith) hn0.le, (div_le_one hn0).2 (by linarith)⟩, ?_⟩
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn0]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hn0.le
  have hp : ∀ j, ContMDiff IX 𝓘(ℝ, ℝ) ∞ (p j) := fun j =>
    contMDiff_finsetProd fun l _ => contMDiff_const.sub (φ (c l)).contMDiff
  have hΦ : ∀ k j, ContMDiff IX IN ∞ (Φ k j) := fun k j =>
    hF.comp ((((contMDiff_const.sub (hp j)).div_const (n : ℝ))).prodMk contMDiff_id)
  have hstart : ∀ k, Φ k 0 = fun x => F ((k : ℝ) / n, x) := fun k => by
    funext x
    simp [Φ, τ, p]
  have hbetween : ∀ k < n, (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg k.cast_nonneg hn0.le, (div_le_one hn0).2 (Nat.cast_le.2 hk.le)⟩
  -- the stable conditions on the map `g`
  let P : (X → N) → Prop := fun q => (∀ j, MapsTo q (ψ j '' B j) (χ (c j) '' ball 0 1)) ∧
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (L \ W), F z ≠ q z.2
  have hBc : ∀ j, IsCompact (ψ j '' B j) := fun j =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm _).mono (hrV (c j)))
  have hP : ∀ q, P q → ∀ Q : EN → X → N, ContMDiff (𝓘(ℝ, EN).prod IX) IN ∞ (uncurry Q) →
      Q 0 = q → ∀ᶠ v in 𝓝 0, P (Q v) := by
    rintro _ ⟨hq1, hq2⟩ Q hQ rfl
    have hQc : Continuous fun z : EN × X => Q z.1 z.2 := hQ.continuous
    refine (eventually_all.2 fun j => ?_).and ?_
    · exact (hBc j).eventually_forall_of_forall_eventually fun x hx =>
        (((hχ (c j)).isOpenMap _ isOpen_ball).preimage hQc).mem_nhds (hq1 j hx)
    · refine (isCompact_Icc.prod (hL.diff hW)).eventually_forall_of_forall_eventually fun z hz => ?_
      exact (isOpen_ne_fun (hF.continuous.comp continuous_snd)
        (hQc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mem_nhds (hq2 z hz)
  let Inv : ℕ → ℕ → (X → N) → Prop := fun k j q => ContMDiff IX IN ∞ q ∧ P q ∧
    (∀ x ∈ L, Φ k j x = q x → x ∈ interior L ∧ coincidenceSign oX oN (Φ k j) q x ≠ 0) ∧
    ∑ᶠ x ∈ L, coincidenceSign oX oN (Φ k j) q x =
      ∑ᶠ x ∈ L, coincidenceSign oX oN (fun x => F (0, x)) g x ∧
    (∀ x ∈ L, F (1, x) = q x →
      x ∈ interior L ∧ coincidenceSign oX oN (fun x => F (1, x)) q x ≠ 0) ∧
    ∑ᶠ x ∈ L, coincidenceSign oX oN (fun x => F (1, x)) q x =
      ∑ᶠ x ∈ L, coincidenceSign oX oN (fun x => F (1, x)) g x
  -- a change which touches no coincidence
  have hsame : ∀ k j k' j' q, Inv k j q → (∀ x ∈ L, Φ k' j' =ᶠ[𝓝 x] Φ k j ∨
      Φ k j x ≠ q x ∧ Φ k' j' x ≠ q x) → Inv k' j' q := by
    rintro k j k' j' q ⟨hq, hPq, h1, h2, h3⟩ hx
    refine ⟨hq, hPq, fun x hxL he => ?_, (finsum_mem_congr rfl fun x hxL => ?_).trans h2, h3⟩
    · rcases hx x hxL with h | h
      · rw [coincidenceSign_congr h EventuallyEq.rfl]
        exact h1 x hxL (h.eq_of_nhds.symm.trans he)
      · exact absurd he h.2
    · rcases hx x hxL with h | h
      · exact coincidenceSign_congr h EventuallyEq.rfl
      · rw [coincidenceSign_of_ne h.1, coincidenceSign_of_ne h.2]
  -- one step
  have hstep : ∀ k < n, ∀ j : Fin t.card, ∀ q, Inv k j q → ∃ q', Inv k (j + 1) q' := by
    intro k hk j q hI
    obtain ⟨hq, hPq, h1, h2, h3, h4⟩ := id hI
    let K : Set EX := extChartAt IX (c j : X) '' tsupport (φ (c j))
    have hK : IsCompact K := (φ (c j)).hasCompactSupport.image_of_continuousOn
      ((continuousOn_extChartAt _).mono fun y hy => (hφ (c j) hy).1)
    have hKB : K ⊆ ball (extChartAt IX (c j : X) (c j)) (r (c j)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hφ (c j) hy).2
    have hψK : ψ j '' K = tsupport (φ (c j)) := by
      rw [image_image]
      exact (image_congr fun y hy => (extChartAt IX (c j : X)).left_inv (hφ (c j) hy).1).trans
        (image_id _)
    have hfil : Finset.univ.filter (fun l : Fin t.card => l.1 < j.1 + 1) =
        insert j (Finset.univ.filter fun l : Fin t.card => l.1 < j.1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have heq : ∀ x ∉ ψ j '' K, Φ k (j + 1) x = Φ k j x := fun x hx => by
      rw [hψK] at hx
      simp only [Φ, τ, p, hfil]
      rw [Finset.prod_insert (by simp), image_eq_zero_of_notMem_tsupport hx, sub_zero, one_mul]
    have hnear : ∀ i, ∀ z, τ k i (ψ j z) ∈ Icc (0 : ℝ) 1 ∧
        dist (τ k i (ψ j z)) ((k : ℝ) / n) ≤ η (c j) := fun i z =>
      ⟨(hτI k hk i _).1, (hτI k hk i _).2.trans (hnη j)⟩
    rcases hdich (c j) _ (hbetween k hk) with hd | hd
    · obtain ⟨q', hq', hPq', h1', h2', h3', h4'⟩ := exists_coincidence_step
        (ContinuousLinearEquiv.ofFinrankEq hdim.symm) (hΦ k j) (hΦ k (j + 1))
        (hF.comp (contMDiff_const.prodMk contMDiff_id)) hq hL (hr (c j))
        (fun z hz => isLocalDiffeomorphAt_extChartAt_symm _ (by
          rw [(isOpen_extChartAt_target (I := IX) (c j : X)).interior_eq]
          exact hrV (c j) hz))
        ((extChartAt IX (c j : X)).symm.injOn.mono (hrV (c j))) (hrL (c j)) hK hKB heq (hχ (c j))
        (hχi (c j)) (fun z hz => hd _ (hnear j z).2 z hz)
        (fun z hz => hd _ (hnear (j + 1) z).2 z hz)
        (fun z hz => hPq.1 j (mem_image_of_mem _ hz)) h1 h3 (hP q hPq)
      exact ⟨q', hq', hPq', h1', h2'.trans h2, h3', h4'.trans h4⟩
    · refine ⟨q, hsame k j k (j + 1) q hI fun x hx => ?_⟩
      by_cases hxB : x ∈ ψ j '' K
      · obtain ⟨z, hz, rfl⟩ := hxB
        have hz' : z ∈ B j := ball_subset_closedBall (hKB hz)
        have hqz := hPq.1 j (mem_image_of_mem (ψ j) hz')
        have hne : ∀ i, Φ k i (ψ j z) ≠ q (ψ j z) := fun i h => hd _ (hnear i z).2 z hz' (by
          rw [← h] at hqz
          exact hqz)
        exact Or.inr ⟨hne j, hne (j + 1)⟩
      · exact Or.inl (Filter.eventuallyEq_of_mem
          ((hψK ▸ isClosed_tsupport (φ (c j))).isOpen_compl.mem_nhds hxB) heq)
  -- from one row to the next
  have hrow : ∀ k < n, ∀ q, Inv k t.card q → Inv (k + 1) 0 q := by
    intro k hk q hI
    refine hsame k t.card (k + 1) 0 q hI fun x hx => ?_
    by_cases hxW : x ∈ W
    · obtain ⟨i, hi, hix⟩ := mem_iUnion₂.1 hxW
      refine Or.inl ?_
      filter_upwards [hix] with y hy
      have h0 : p t.card y = 0 := Finset.prod_eq_zero (i := t.equivFin ⟨i, hi⟩) (by simp) (by
        have hci : c (t.equivFin ⟨i, hi⟩) = i := by simp [c]
        rw [hci, hy, sub_self])
      rw [hstart]
      simp [Φ, τ, h0]
    · refine Or.inr ⟨hI.2.1.2 (τ k t.card x, x) ⟨(hτI k hk _ x).1, hx, hxW⟩, ?_⟩
      rw [hstart]
      exact hI.2.1.2 (((k + 1 : ℕ) : ℝ) / n, x) ⟨⟨by positivity, (div_le_one hn0).2
        (Nat.cast_le.2 hk)⟩, hx, hxW⟩
  have hrow' : ∀ k < n, ∀ j ≤ t.card, ∀ q, Inv k 0 q → ∃ q', Inv k j q' := by
    intro k hk j hj q hI
    induction j with
    | zero => exact ⟨q, hI⟩
    | succ j ih =>
      obtain ⟨q', hq'⟩ := ih (Nat.le_of_succ_le hj)
      exact hstep k hk ⟨j, hj⟩ q' hq'
  have hall : ∀ k ≤ n, ∃ q, Inv k 0 q := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨g, hg, ⟨fun j => ?_, fun z hz he => hz.2.2 (hCW ⟨hz.2.1, z.1, hz.1, he⟩)⟩, ?_, ?_,
        fun x hx he => ⟨hint 1 (right_mem_Icc.2 zero_le_one) x hx he, h₁ x hx he⟩, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact hrg (c j) hz
      · rw [hstart, Nat.cast_zero, zero_div]
        exact fun x hx he => ⟨hint 0 (left_mem_Icc.2 zero_le_one) x hx he, h₀ x hx he⟩
      · rw [hstart, Nat.cast_zero, zero_div]
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨q', hq'⟩ := hrow' k hk t.card le_rfl q hq
      exact ⟨q', hrow k hk q' hq'⟩
  obtain ⟨q, -, -, -, h1, -, h2⟩ := hall n le_rfl
  rw [hstart, div_self hn0.ne'] at h1
  exact h1.symm.trans h2

end Published5
