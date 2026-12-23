/-
Families of functions through given functions and with given jets near a parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Functions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathFamilies
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Jets
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Frame

/-!
# Functions with given jets near a parameter

Near a time of a smooth path every function with poles at the points is a member of a family of
such functions with expansions smooth in time.  Such families with the jets of degrees `0` and
`1` at two points, and zero otherwise up to degree `1`, exist with bounds uniform in time.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.exists_markedFamilies`: extension.
* `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_jetFunctions`: the jets.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- A system of linear equations with smooth coefficients, the identity at one parameter, has
solutions depending linearly on the right side and smoothly on the nearby parameters. -/
theorem exists_smooth_solution_near {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {J : Set P} (hJ : IsOpen J) {p₀ : P} (hp₀ : p₀ ∈ J)
    {A : P → Matrix κ κ ℂ} (hA : ∀ y z, ContDiffOn ℝ ∞ (fun p => A p y z) J) (h₀ : A p₀ = 1) :
    ∃ (J' : Set P) (sol : P → (κ → ℂ) →ₗ[ℂ] κ → ℂ), IsOpen J' ∧ p₀ ∈ J' ∧ J' ⊆ J ∧
      (∀ b : P → κ → ℂ, (∀ y, ContDiffOn ℝ ∞ (fun p => b p y) J') →
        ∀ z, ContDiffOn ℝ ∞ (fun p => sol p (b p) z) J') ∧
      ∀ p ∈ J', ∀ b y, ∑ z, sol p b z * A p y z = b y := by
  have hd : ContinuousOn (fun p => (A p).det) J := by
    simp only [Matrix.det_apply']
    exact (ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => hA _ _)).continuousOn
  obtain ⟨J', hJs, hJo, hJm⟩ := _root_.mem_nhds_iff.1 (inter_mem (hJ.mem_nhds hp₀)
    ((hd.continuousAt (hJ.mem_nhds hp₀)).eventually_ne
      (by rw [h₀, Matrix.det_one]; exact one_ne_zero)))
  obtain ⟨sol, hsol, hsolve⟩ := exists_smooth_solution (J := J') (A := A)
    (fun y z => (hA y z).mono fun p hp => (hJs hp).1) fun p hp =>
      Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hJs hp).2))
  exact ⟨J', sol, hJo, hJm, fun p hp => (hJs hp).1, hsol, hsolve⟩

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}

/-- **Families through functions**: near a time every function with poles at the points of orders
at most `N ≥ d` is the member of a family of such functions with smooth expansions. -/
theorem IsSmoothPath.exists_markedFamilies (hc : IsSmoothPath c) (s₀ : ℝ) :
    ∃ (d : ℕ) (U : Set ℝ), IsOpen U ∧ s₀ ∈ U ∧
      ∀ (f : markedFunctions (c s₀).insertion) (N : PointIndex S m → ℕ), (∀ i, d ≤ N i) →
        (∀ i, ∀ j < -(N i : ℤ), (expansionHom (c s₀).insertion f i).coeff j = 0) →
        ∃ (F : ℝ → S.surface.carrier → ℂ) (e : ℝ → PointIndex S m → LaurentSeries ℂ),
          IsFunctionFamily c U N F ∧
          (∀ i j, ContDiffOn ℝ ∞ (fun s => (e s i).coeff j) U) ∧
          EqOn (F s₀) f.1 (range (c s₀).point)ᶜ ∧ e s₀ = expansionHom (c s₀).insertion f ∧
          ∀ s ∈ U, (∀ i, ∀ j < -(N i : ℤ), (e s i).coeff j = 0) ∧
            ∃ fm : markedFunctions (c s).insertion,
              fm.1 = F s ∧ expansionHom (c s).insertion fm = e s := by
  obtain ⟨d, U, hU, hsU, hext⟩ :=
    (isSmoothFamily_iff_isSmoothPath.2 hc).exists_functionFamily_eq s₀
  refine ⟨d, U, hU, hsU, fun f N hd hN => ?_⟩
  let P := (c s₀).insertion
  have hexp := isExpansionAtZero_expansionHom P f
  obtain ⟨F, hF, hFeq⟩ := hext N hd f.1 f.2.1 fun i => by
    refine exists_analyticAt_div_pow (hexp i).meromorphicAt ?_
    by_cases h0 : expansionHom P f i = 0
    · rw [(h0 ▸ hexp i : (0 : LaurentSeries ℂ).IsExpansionAtZero _).meromorphicOrderAt_eq_top]
      exact le_top
    · rw [(hexp i).meromorphicOrderAt_eq h0, WithTop.coe_le_coe]
      exact not_lt.1 fun h => HahnSeries.coeff_order_eq_zero.not.2 h0 (hN i _ h)
  obtain ⟨e, hes, he⟩ := hF.exists_markedFunctions hU
  refine ⟨F, e, hF, hes, hFeq, ?_, he⟩
  obtain ⟨-, fm, hfm, hfe⟩ := he s₀ hsU
  rw [← hfe]
  refine funext fun i => (isExpansionAtZero_expansionHom _ fm i).eq_series
    ((hexp i).of_eventuallyEq ?_)
  filter_upwards [(tendsto_symm_nhdsNE (P.coord i) (zero_mem_coord_target P i)).eventually
    (eventually_notMem_of_finite (finite_range (c s₀).point) _)] with s hs
  show f.1 _ = fm.1 _
  rw [hfm]
  exact (hFeq hs).symm

/-- **Jets near a time**: functions which are `ξ ^ d` at one of two points, `d ≤ 1`, and zero at
the other, both up to degree `1`, with poles of bounded order at the others, are bounded on a
compact set free of points uniformly in time. -/
theorem eventually_exists_jetFunctions (hc : IsSmoothPath c) {p q : S.points} (hpq : p ≠ q)
    (hp : ∀ x, ∃ k, (c 0).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (hpt : ∀ s, (c s).point = (c 0).point) (s₀ : ℝ) {K : Set S.surface.carrier}
    (hK : IsCompact K) (hKp : ∀ i, (c s₀).point i ∉ K) :
    ∃ (n : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ᶠ s in 𝓝 s₀, ∀ (β : Bool) (k : ℕ), k ≤ 1 →
      ∃ F : markedFunctions (c s).insertion,
        (∀ b', ∀ j ≤ (1 : ℤ), (expansionHom (c s).insertion F (Sum.inl (cond b' q p))).coeff j =
          if b' = β ∧ j = (k : ℤ) then 1 else 0) ∧
        (∀ i, ∀ j < -(n : ℤ), (expansionHom (c s).insertion F i).coeff j = 0) ∧
        ∀ y ∈ K, ‖F.1 y‖ ≤ B := by
  classical
  obtain ⟨d, U, hU, hsU, hfam⟩ := hc.exists_markedFamilies s₀
  let P := (c s₀).insertion
  let br : Bool → PointIndex S m := fun b => Sum.inl (cond b q p)
  let a : Bool × Fin (d + 2) → ℤ := fun z => (z.2 : ℤ) - d
  -- functions with the jets at the time
  have hjet : ∀ z : Bool × Fin (d + 2), ∃ f : markedFunctions P, ∀ b, ∀ j ≤ (1 : ℤ),
      (expansionHom P f (br b)).coeff j = if b = z.1 ∧ j = a z then 1 else 0 := by
    intro z
    have hk : ∀ r : S.points, ∃ y : PointIndex S m, y ≠ Sum.inl p ∧ y ≠ Sum.inl q ∧
        P.point y ∈ connectedComponent (P.point (Sum.inl r)) := fun r => by
      obtain ⟨k, hk⟩ := hp ((c s₀).point (Sum.inl r))
      rw [← hpt s₀] at hk
      exact ⟨Sum.inr k, Sum.inr_ne_inl, Sum.inr_ne_inl, hk⟩
    obtain ⟨e, he, hep, heq⟩ := exists_expansions_jets P
      (fun h => hpq (Sum.inl_injective h)) (hk p) (hk q)
      (if z.1 = false then HahnSeries.single (a z) 1 else 0)
      (if z.1 = true then HahnSeries.single (a z) 1 else 0) 2
    obtain ⟨f, rfl⟩ := (mem_expansions_iff_expansionHom (P := P)).1 he
    refine ⟨f, fun b j hj => ?_⟩
    have hcoef : ∀ (r : LaurentSeries ℂ) i, Propagation.VanishesBelow 2 (expansionHom P f i - r) →
        (expansionHom P f i).coeff j = r.coeff j := fun r i h =>
      sub_eq_zero.1 (by rw [← HahnSeries.coeff_sub]; exact h j (by omega))
    cases b
    · rw [hcoef _ (br false) hep]
      rcases z with ⟨_ | _, k⟩ <;> simp [HahnSeries.coeff_single]
    · rw [hcoef _ (br true) heq]
      rcases z with ⟨_ | _, k⟩ <;> simp [HahnSeries.coeff_single]
  choose f hf using hjet
  let n₀ : PointIndex S m → ℕ := fun i => if i = br false ∨ i = br true then d
    else d + ∑ z, (-(expansionHom P (f z) i).order).toNat
  have hd : ∀ i, d ≤ n₀ i := fun i => by
    simp only [n₀]
    split_ifs <;> omega
  choose F e hF he hF₀ he₀ hmem using fun z => hfam (f z) n₀ hd fun i j hj => by
    by_cases hi : i = br false ∨ i = br true
    · simp only [n₀, if_pos hi] at hj
      rcases hi with rfl | rfl
      · rw [hf z false j (by omega), if_neg fun h => by simp only [a] at h; omega]
      · rw [hf z true j (by omega), if_neg fun h => by simp only [a] at h; omega]
    · simp only [n₀, if_neg hi] at hj
      refine HahnSeries.coeff_eq_zero_of_lt_order ?_
      have : (-(expansionHom P (f z) i).order).toNat ≤
          ∑ z, (-(expansionHom P (f z) i).order).toNat :=
        Finset.single_le_sum (f := fun z => (-(expansionHom P (f z) i).order).toNat)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
      show j < (expansionHom P (f z) i).order
      omega
  -- the matrix of the jets
  obtain ⟨J, sol, hJ, hsJ, hJU, hsol, hsolve⟩ := exists_smooth_solution_near hU hsU
    (A := fun s => Matrix.of fun y z => (e z s (br y.1)).coeff (a y)) (fun y z => he z _ _) (by
      ext y z
      show (e z s₀ (br y.1)).coeff (a y) = _
      rw [congrFun (he₀ z) (br y.1), hf z y.1 (a y) (by simp only [a]; omega), Matrix.one_apply]
      refine if_congr ⟨fun h => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩ rfl rfl
      exact Prod.ext h.1 (Fin.ext (by have h2 := h.2; simp only [a] at h2; omega)))
  choose B hB hFB using fun z =>
    (hF z).eventually_norm_le (isSmoothFamily_iff_isSmoothPath.2 hc) hU hsU hK hKp
  let δ : Bool × Fin 2 → Bool × Fin (d + 2) → ℂ := fun t y =>
    if y = (t.1, ⟨d + t.2, by omega⟩) then 1 else 0
  have hδ : ∀ t z, ContinuousOn (fun s => sol s (δ t) z) J := fun t z =>
    (hsol (fun _ => δ t) (fun _ => contDiffOn_const) z).continuousOn
  refine ⟨Finset.univ.sup n₀, ∑ t : Bool × Fin 2, ∑ z, (‖sol s₀ (δ t) z‖ + 1) * B z,
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (by positivity) (hB z), ?_⟩
  filter_upwards [hJ.eventually_mem hsJ, eventually_all.2 hFB,
    eventually_all.2 fun t => eventually_all.2 fun z =>
      ((hδ t z).continuousAt (hJ.mem_nhds hsJ)).norm.eventually_le_const
        (lt_add_one ‖sol s₀ (δ t) z‖)] with s hs hFs hbd β k hk
  choose fm hfm hfe using fun z => ((hmem z s (hJU hs)).2)
  set t : Bool × Fin 2 := (β, ⟨k, by omega⟩)
  have hexp : ∀ i j, (expansionHom (c s).insertion (∑ z, sol s (δ t) z • fm z) i).coeff j =
      ∑ z, sol s (δ t) z * (e z s i).coeff j := fun i j => by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul, hfe]
  refine ⟨∑ z, sol s (δ t) z • fm z, fun b' j hj => ?_, fun i j hj => ?_, fun y hy => ?_⟩
  · rw [hexp]
    rcases lt_or_ge j (-(d : ℤ)) with h | h
    · rw [if_neg fun h' => by omega]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [(hmem z s (hJU hs)).1 _ j (by
        simp only [n₀]
        rw [if_pos (by cases b' <;> simp [br])]
        exact h), mul_zero]
    · have h2 := hsolve s hs (δ t) (b', ⟨(j + d).toNat, by omega⟩)
      simp only [Matrix.of_apply, a] at h2
      rw [show (((j + d).toNat : ℕ) : ℤ) - d = j by omega] at h2
      rw [h2]
      simp only [δ, t, Prod.mk.injEq, Fin.mk.injEq]
      exact if_congr ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩ rfl rfl
  · rw [hexp]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(hmem z s (hJU hs)).1 i j (lt_of_lt_of_le hj
      (by have := Finset.le_sup (f := n₀) (Finset.mem_univ i); omega)), mul_zero]
  · refine le_trans ?_ (Finset.single_le_sum (fun t' _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (by positivity) (hB z)) (Finset.mem_univ t))
    rw [Submodule.coe_sum]
    erw [Finset.sum_apply]
    refine norm_sum_le_of_le _ fun z _ => ?_
    show ‖sol s (δ t) z * (fm z).1 y‖ ≤ _
    rw [norm_mul, hfm]
    exact mul_le_mul (hbd t z) (hFs z y hy) (norm_nonneg _) (by positivity)

end PointedCurve

end FarTopology.ConformalBlocks

end
