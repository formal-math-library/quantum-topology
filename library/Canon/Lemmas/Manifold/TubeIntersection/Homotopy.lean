/-
The intersection number with a pushoff in a tube is invariant under homotopy.
-/
import Canon.Lemmas.Manifold.TubeIntersection.Stable
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Homotopy invariance of intersections with a tube

Let `G : B × EA → N` be a local diffeomorphism and `H : ℝ × A → N` a homotopy which is constant
off a compact set.  It is cut into finitely many steps, each supported in a ball sent into an open
set with sheets of `G`; a parameter which is regular for all steps gives all of them the same
intersection number, and near a transverse parameter that number does not change.

## Main results

* `Manifold.intersectionNumber_pushoff_eq_of_homotopy`: homotopy invariance.
-/

open Set Filter Module Metric Function MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {G : B × EA → N} {H : ℝ × A → N}

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [IsManifold IB ∞ B] [FiniteDimensional ℝ EB]
  [FiniteDimensional ℝ EN] [IsManifold IN ∞ N] in
/-- A parametrised ball about a point, small enough that short stretches of the homotopy send it
into open sets with sheets of the tube over a compact set. -/
theorem exists_ball_sheets [IA.Boundaryless] [T2Space B] [T2Space N]
    (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G) (hH : Continuous H) {T : Set (B × EA)}
    (hT : IsCompact T) (a : A) :
    ∃ r > (0 : ℝ), closedBall (extChartAt IA a a) r ⊆ (extChartAt IA a).target ∧ ∃ η > (0 : ℝ),
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ (O : Set N) (P : Finset (B × EA)) (s : B × EA → N → B × EA),
        IsOpen O ∧ (∀ q ∈ P, ContMDiffOn IN (IB.prod 𝓘(ℝ, EA)) ∞ (s q) O) ∧
          (∀ q ∈ P, ∀ z ∈ O, G (s q z) = z) ∧
          (∀ z ∈ O, ∀ q ∈ P, ∀ q' ∈ P, s q z = s q' z → q = q') ∧
          (∀ z ∈ T, G z ∈ O → ∃ q ∈ P, s q (G z) = z) ∧
          ∀ u' ∈ Icc (0 : ℝ) 1, dist u' u ≤ η → ∀ x ∈ closedBall (extChartAt IA a a) r,
            H (u', (extChartAt IA a).symm x) ∈ O := by
  set x₀ := extChartAt IA a a
  have hψ : ContinuousOn (extChartAt IA a).symm (extChartAt IA a).target :=
    continuousOn_extChartAt_symm a
  have hV : IsOpen (extChartAt IA a).target := isOpen_extChartAt_target a
  have hx₀ : x₀ ∈ (extChartAt IA a).target := mem_extChartAt_target a
  choose O P s hO hyO hs hGs hinj hcov using
    fun u : ℝ => hG.exists_sections hT (H (u, a))
  have hwin : ∀ u : ℝ, ∃ ε > (0 : ℝ), ∀ u', dist u' u < ε → ∀ x, dist x x₀ < ε →
      x ∈ (extChartAt IA a).target ∧ H (u', (extChartAt IA a).symm x) ∈ O u := by
    intro u
    have hc : ContinuousOn (fun z : ℝ × EA => H (z.1, (extChartAt IA a).symm z.2))
        ((univ : Set ℝ) ×ˢ (extChartAt IA a).target) :=
      hH.comp_continuousOn (continuousOn_fst.prodMk (hψ.comp continuousOn_snd fun z hz => hz.2))
    have hop := hc.isOpen_inter_preimage (isOpen_univ.prod hV) (hO u)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop (u, x₀) ⟨⟨trivial, hx₀⟩, by
      rw [mem_preimage, (extChartAt IA a).left_inv (mem_extChartAt_source a)]
      exact hyO u⟩
    refine ⟨ε, hε, fun u' hu' x hx => ?_⟩
    have h := hsub (show (u', x) ∈ ball (u, x₀) ε by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hu', hx⟩)
    exact ⟨h.1.2, h.2⟩
  choose ε hε hεO using hwin
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun u => ball u (ε u / 2)) fun u _ => ball_mem_nhds u (by linarith [hε u])
  obtain ⟨ρ, hρ, hρt⟩ : ∃ ρ > (0 : ℝ), ∀ u ∈ t, ρ ≤ ε u / 4 := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    · exact ⟨t.inf' hne fun u => ε u / 4, (Finset.lt_inf'_iff hne).2 fun u _ => by linarith [hε u],
        fun u hu => Finset.inf'_le _ hu⟩
  obtain ⟨r₀, hr₀, hr₀V⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hx₀)
  refine ⟨min r₀ ρ, lt_min hr₀ hρ, (closedBall_subset_closedBall (min_le_left _ _)).trans hr₀V,
    ρ, hρ, fun u hu => ?_⟩
  obtain ⟨w, hw, huw⟩ := mem_iUnion₂.1 (ht hu)
  refine ⟨O w, P w, s w, hO w, hs w, hGs w, hinj w, hcov w,
    fun u' _ hu' x hx => (hεO w u' ?_ x ?_).2⟩
  · linarith [dist_triangle u' u w, mem_ball.1 huw, hρt w hw, hε w]
  · linarith [mem_closedBall.1 hx, min_le_right r₀ ρ, hρt w hw, hε w]

/-- **Homotopy invariance of the intersection number with a pushoff**: for a homotopy constant
off a compact set whose pairs with the tube stay inside compact sets, the intersection numbers of
its two ends with a pushoff transverse to both agree. -/
theorem intersectionNumber_pushoff_eq_of_homotopy [IA.Boundaryless] [IB.Boundaryless]
    [Nontrivial EA] [T2Space A] [T2Space B] [T2Space N]
    (hG : IsLocalDiffeomorph (IB.prod 𝓘(ℝ, EA)) IN ∞ G)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H) {K : Set A} (hK : IsCompact K)
    (hHK : ∀ t, ∀ a ∉ K, H (t, a) = H (0, a)) {LA : Set A} {LB : Set B} (hLA : IsCompact LA)
    (hLB : IsCompact LB) {v₀ : EA}
    (hL : ∀ᶠ v in 𝓝 v₀, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, H (t, a) = G (b, v) →
      a ∈ interior LA ∧ b ∈ interior LB)
    (htr₀ : Transverse IA IB IN (fun a => H (0, a)) fun b => G (b, v₀))
    (htr₁ : Transverse IA IB IN (fun a => H (1, a)) fun b => G (b, v₀)) :
    intersectionNumber oA oB oN (fun a => H (0, a)) (fun b => G (b, v₀)) =
      intersectionNumber oA oB oN (fun a => H (1, a)) fun b => G (b, v₀) := by
  classical
  let : MeasurableSpace EA := borel EA
  have : BorelSpace EA := ⟨rfl⟩
  let μ : Measure EA := Measure.addHaar
  set δ : ℝ := ‖v₀‖ + 1
  have hv₀ : ‖v₀‖ < δ := lt_add_one _
  have hT : IsCompact (LB ×ˢ closedBall (0 : EA) δ) := hLB.prod (isCompact_closedBall 0 δ)
  choose r hr hrV η hη hsheets using fun a : A =>
    exists_ball_sheets (IA := IA) hG hH.continuous hT a
  -- finitely many balls with bump functions
  have hbump : ∀ a : A, ∃ φ : SmoothBumpFunction IA a, tsupport φ ⊆
      (extChartAt IA a).source ∩ extChartAt IA a ⁻¹' ball (extChartAt IA a a) (r a) := fun a => by
    have h : (extChartAt IA a).source ∩ extChartAt IA a ⁻¹' ball (extChartAt IA a a) (r a) ∈ 𝓝 a :=
      inter_mem (extChartAt_source_mem_nhds a)
        ((continuousAt_extChartAt a).preimage_mem_nhds (ball_mem_nhds _ (hr a)))
    obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IA) a).mem_iff.1 h
    exact ⟨φ, hφ⟩
  choose φ hφ using hbump
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun a => {y | φ a y = 1})
    fun a _ => (φ a).eventuallyEq_one
  let c : Fin t.card → A := fun j => (t.equivFin.symm j : A)
  obtain ⟨n, hn, hnη⟩ : ∃ n : ℕ, 0 < n ∧ ∀ j : Fin t.card, 1 / (n : ℝ) ≤ η (c j) := by
    have h : ∀ᶠ n : ℕ in atTop, ∀ j : Fin t.card, 1 / (n : ℝ) ≤ η (c j) := eventually_all.2
      fun j => (tendsto_one_div_atTop_nhds_zero_nat.eventually (ge_mem_nhds (hη _)))
    obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and h).exists
    exact ⟨n, hn, hn'⟩
  -- the steps
  let p : ℕ → A → ℝ := fun j a =>
    ∏ l ∈ Finset.univ.filter (fun l : Fin t.card => l.1 < j), (1 - φ (c l) a)
  let τ : ℕ → ℕ → A → ℝ := fun k j a => ((k : ℝ) + 1 - p j a) / n
  let g : ℕ → ℕ → A → N := fun k j a => H (τ k j a, a)
  have hφ01 : ∀ a y, 0 ≤ 1 - φ a y ∧ 1 - φ a y ≤ 1 := fun a y =>
    ⟨by linarith [(φ a).le_one (x := y)], by linarith [(φ a).nonneg (x := y)]⟩
  have hp01 : ∀ j a, 0 ≤ p j a ∧ p j a ≤ 1 := fun j a =>
    ⟨Finset.prod_nonneg fun l _ => (hφ01 _ _).1,
      Finset.prod_le_one (fun l _ => (hφ01 _ _).1) fun l _ => (hφ01 _ _).2⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hτI : ∀ k < n, ∀ j a, τ k j a ∈ Icc (0 : ℝ) 1 ∧ dist (τ k j a) ((k : ℝ) / n) ≤ 1 / n := by
    intro k hk j a
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    obtain ⟨h0, h1⟩ := hp01 j a
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    refine ⟨⟨div_nonneg (by linarith) hn0.le, (div_le_one hn0).2 (by linarith)⟩, ?_⟩
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn0]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hn0.le
  have hp : ∀ j, ContMDiff IA 𝓘(ℝ, ℝ) ∞ (p j) := fun j =>
    contMDiff_finsetProd fun l _ => contMDiff_const.sub (φ (c l)).contMDiff
  have hg : ∀ k j, ContMDiff IA IN ∞ (g k j) := fun k j =>
    hH.comp ((((contMDiff_const.sub (hp j)).div_const (n : ℝ))).prodMk contMDiff_id)
  have hgL : ∀ v, (∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, H (t, a) = G (b, v) →
      a ∈ interior LA ∧ b ∈ interior LB) → ∀ k < n, ∀ j a b, g k j a = G (b, v) → a ∈ LA ∧ b ∈ LB :=
    fun v hv k hk j a b h =>
      (hv _ (hτI k hk j a).1 a b h).imp (fun h => interior_subset h) fun h => interior_subset h
  have hstart : ∀ k, g k 0 = fun a => H ((k : ℝ) / n, a) := fun k => by
    funext a
    simp [g, τ, p]
  have hend : ∀ k, g k t.card = g (k + 1) 0 := fun k => by
    rw [hstart]
    funext a
    by_cases ha : a ∈ K
    · obtain ⟨i, hi, hia⟩ := mem_iUnion₂.1 (ht ha)
      have h0 : p t.card a = 0 := Finset.prod_eq_zero (i := t.equivFin ⟨i, hi⟩) (by simp) (by
        have hci : c (t.equivFin ⟨i, hi⟩) = i := by simp [c]
        rw [hci, show φ i a = 1 from hia, sub_self])
      simp [g, τ, h0]
    · exact (hHK _ a ha).trans (hHK _ a ha).symm
  -- the parameters to avoid
  choose Z hZ htrZ using fun kj : ℕ × ℕ =>
    exists_null_forall_transverse μ oB oN hG (hg kj.1 kj.2) hLA hLB δ
  let S : ℕ × Fin t.card → Set EA := fun kj => {v | ‖v‖ ≤ δ ∧
    ∃ x ∈ (extChartAt IA (c kj.2)).target, ∃ b ∈ LB,
      g kj.1 kj.2 ((extChartAt IA (c kj.2)).symm x) = G (b, v) ∧
        (x ∈ sphere (extChartAt IA (c kj.2) (c kj.2)) (r (c kj.2)) ∨ ¬ Surjective
          (sumDeriv 𝓘(ℝ, EA) IB IN (fun z => g kj.1 kj.2 ((extChartAt IA (c kj.2)).symm z))
            (fun b => G (b, v)) x b))}
  have hS : ∀ kj, μ (S kj) = 0 := fun kj => measure_setOf_singular_pushoff_eq_zero μ oB oN hG
    (isOpen_extChartAt_target _) ((hg _ _).comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
    (Measure.addHaar_sphere μ _ _) hLB δ
  -- a parameter near `v₀` avoiding them
  have hnear : ∀ u ∈ Icc (0 : ℝ) 1, Transverse IA IB IN (fun a => H (u, a)) (fun b => G (b, v₀)) →
      ∀ᶠ v in 𝓝 v₀, intersectionNumber oA oB oN (fun a => H (u, a)) (fun b => G (b, v)) =
        intersectionNumber oA oB oN (fun a => H (u, a)) fun b => G (b, v₀) := fun u hu htr =>
    (eventually_intersectionNumber_pushoff_eq (oA := oA) (oB := oB) (oN := oN) hG
      (hH.comp (contMDiff_const.prodMk contMDiff_id)) hLA hLB
      (by
        filter_upwards [hL] with v hv a b h
        exact (hv u hu a b h).imp (fun h => interior_subset h) fun h => interior_subset h)
      (fun a b h => hL.self_of_nhds u hu a b h) htr).mono fun v hv => hv.2
  have h01 := (hnear 0 (left_mem_Icc.2 zero_le_one) htr₀).and
    (hnear 1 (right_mem_Icc.2 zero_le_one) htr₁)
  obtain ⟨ε, hε, hεv⟩ := Metric.eventually_nhds_iff_ball.1
    (h01.and (((isOpen_lt continuous_norm continuous_const).eventually_mem
      (show v₀ ∈ {v : EA | ‖v‖ < δ} from hv₀)).and hL))
  obtain ⟨v, hvb, hvZ⟩ : ∃ v ∈ ball v₀ ε, v ∉ (⋃ kj, Z kj) ∪ ⋃ kj, S kj := by
    by_contra hall
    push Not at hall
    exact (measure_ball_pos μ v₀ hε).ne' (measure_mono_null hall
      (measure_union_null (measure_iUnion_null hZ) (measure_iUnion_null hS)))
  obtain ⟨⟨hv0, hv1⟩, hvδ, hvL⟩ := hεv v hvb
  have hvδ' : ‖v‖ ≤ δ := le_of_lt hvδ
  have htr : ∀ k < n, ∀ j, Transverse IA IB IN (g k j) fun b => G (b, v) := fun k hk j =>
    htrZ (k, j) v hvδ' (fun h => hvZ (Or.inl (mem_iUnion.2 ⟨_, h⟩)))
      (hgL v hvL k hk j)
  -- one step
  have hstep : ∀ k < n, ∀ j : Fin t.card,
      intersectionNumber oA oB oN (g k j) (fun b => G (b, v)) =
        intersectionNumber oA oB oN (g k (j + 1)) fun b => G (b, v) := by
    intro k hk j
    have hkI : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg k.cast_nonneg hn0.le, (div_le_one hn0).2 (Nat.cast_le.2 hk.le)⟩
    obtain ⟨O, P, s, hO, hs, hGs, hinj, hcov, hmaps⟩ := hsheets (c j) _ hkI
    have hin : ∀ i, MapsTo (fun x => g k i ((extChartAt IA (c j)).symm x))
        (closedBall (extChartAt IA (c j) (c j)) (r (c j))) O := fun i x hx =>
      hmaps _ (hτI k hk i _).1 ((hτI k hk i _).2.trans (hnη j)) x hx
    have hsupp : IsCompact (extChartAt IA (c j) '' tsupport (φ (c j))) :=
      (φ (c j)).hasCompactSupport.image_of_continuousOn
        ((continuousOn_extChartAt (c j)).mono fun y hy => (hφ (c j) hy).1)
    refine intersectionNumber_pushoff_eq_of_eqOn_compl (P := P) (s := s) (v := v) hG (hg k j)
      (hg k (j + 1)) hLA hLB (hgL v hvL k hk j)
      (hgL v hvL k hk _) (isOpen_extChartAt_target (c j)) (hrV (c j))
      (contMDiffOn_extChartAt_symm (c j)) (extChartAt IA (c j)).symm.injOn
      (fun x hx => bijective_mfderiv_extChartAt_symm (c j) hx) hsupp
      (by rintro _ ⟨y, hy, rfl⟩; exact (hφ (c j) hy).2) (fun a ha => ?_) hO (hin j) (hin (j + 1))
      hs hGs hinj
      (fun b hb hbO => hcov (b, v) ⟨hb, mem_closedBall_zero_iff.2 hvδ'⟩ hbO)
      (fun x hx b h => hvZ (Or.inr (mem_iUnion.2 ⟨(k, j), hvδ', x,
        hrV (c j) (sphere_subset_closedBall hx), b, (hgL v hvL k hk j _ b h).2, h, Or.inl hx⟩)))
      (htr k hk j) (htr k hk (j + 1))
    have ha' : φ (c j) a = 0 := image_eq_zero_of_notMem_tsupport fun h => ha
      ⟨_, mem_image_of_mem _ h, (extChartAt IA (c j)).left_inv (hφ (c j) h).1⟩
    have hfil : Finset.univ.filter (fun l : Fin t.card => l.1 < j.1 + 1) =
        insert j (Finset.univ.filter fun l : Fin t.card => l.1 < j.1) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    simp only [g, τ, p, hfil]
    rw [Finset.prod_insert (by simp), ha', sub_zero, one_mul]
  have hrow : ∀ k < n, intersectionNumber oA oB oN (g k 0) (fun b => G (b, v)) =
      intersectionNumber oA oB oN (g (k + 1) 0) fun b => G (b, v) := by
    intro k hk
    have h : ∀ j ≤ t.card, intersectionNumber oA oB oN (g k 0) (fun b => G (b, v)) =
        intersectionNumber oA oB oN (g k j) fun b => G (b, v) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hstep k hk ⟨j, hj⟩)
    rw [h t.card le_rfl, hend]
  have hall : ∀ k ≤ n, intersectionNumber oA oB oN (g 0 0) (fun b => G (b, v)) =
      intersectionNumber oA oB oN (g k 0) fun b => G (b, v) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (hrow k hk)
  have h := hall n le_rfl
  rw [hstart, hstart, Nat.cast_zero, zero_div, div_self hn0.ne', hv0, hv1] at h
  exact h

end Manifold
