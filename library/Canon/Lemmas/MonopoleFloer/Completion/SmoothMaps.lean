/-
Smooth maps of Banach spaces and their derivatives on a dense subspace.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Extension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Smooth maps of completions

Let `ι` be a linear map with dense range from a vector space to a Banach space.  A map on the vector
space with derivatives of all orders along lines extends to a smooth map on the Banach space exactly
when these derivatives are bounded at each point and take Cauchy sequences to Cauchy sequences in
operator norm.  The same holds for maps to a space of operators which are known on the image of a
second map with dense range.

## Main results

* `MonopoleFloer.exists_continuous_extension_iff`: continuous maps.
* `MonopoleFloer.exists_contDiff_extension_iff`: smooth maps.
* `MonopoleFloer.exists_contDiff_operator_iff`: smooth maps to spaces of operators.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace MonopoleFloer

open FurtherProofs.MonopoleKnot

variable {V U X H Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A path of operators with continuous derivatives at a dense set of vectors has a derivative in
operator norm. -/
theorem hasDerivAt_of_denseRange {κ : U →ₗ[ℝ] H} (hκ : DenseRange κ) {φ ψ : ℝ → H →L[ℝ] Z}
    (h : ∀ s u, HasDerivAt (fun s => φ s (κ u)) (ψ s (κ u)) s) (hψ : ContinuousAt ψ 0) :
    HasDerivAt φ (ψ 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hψ ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine hκ.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => φ t (κ u) - t • ψ 0 (κ u)) (f' := fun t => ψ t (κ u) - (1 : ℝ) • ψ 0 (κ u))
    (C := ε * ‖κ u‖) (s := Metric.ball (0 : ℝ) δ) (x := 0) (y := s)
    (fun t _ => ((h t u).sub ((hasDerivAt_id t).smul_const _)).hasDerivWithinAt)
    (fun t ht => by
      rw [one_smul, ← sub_apply]
      exact (ψ t - ψ 0).le_of_opNorm_le ((dist_eq_norm (ψ t) (ψ 0)).symm.trans_le (hb ht).le) _)
    (convex_ball 0 δ) (Metric.mem_ball_self hδ) hs
  rw [sub_zero] at h1
  refine (le_of_eq ?_).trans (h1.trans_eq (by ring))
  simp [sub_right_comm]

/-- The derivatives of a smooth map at points of a dense subspace are its derivatives along
lines. -/
theorem iteratedFDeriv_eq_of_lines {ι : V →ₗ[ℝ] X} {d : ∀ n, V → (Fin n → V) → Z}
    (hd : ∀ n (a b : V) (m : Fin n → V),
      HasDerivAt (fun s : ℝ => d n (a + s • b) m) (d (n + 1) a (Fin.cons b m)) 0)
    {g : X → Z} (hg : ContDiff ℝ ∞ g) (h0 : ∀ a m, g (ι a) = d 0 a m) (n : ℕ) (a : V)
    (m : Fin n → V) : iteratedFDeriv ℝ n g (ι a) (fun i => ι (m i)) = d n a m := by
  induction n generalizing a with
  | zero => rw [iteratedFDeriv_zero_apply, h0 a m]
  | succ n ih =>
    have h1 : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n g (ι (a + s • m 0))
        fun i => ι (Fin.tail m i)) (iteratedFDeriv ℝ (n + 1) g (ι a) fun i => ι (m i)) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => ι (a + s • m 0)) (ι (m 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ι (m 0))).const_add (ι a)
      have h3 := ((hg.differentiable_iteratedFDeriv (m := n)
        (by exact_mod_cast WithTop.coe_lt_top n) (ι a)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
          h2 (by simp)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => X) Z
        fun i => ι (Fin.tail m i)).hasFDerivAt.comp_hasDerivAt 0 h3
    simp only [ih] at h1
    refine h1.unique ?_
    have h4 := hd n a (m 0) (Fin.tail m)
    rwa [Fin.cons_self_tail] at h4

/-- The derivatives of a smooth map are close at late members of a Cauchy sequence. -/
private theorem eventually_norm_iteratedFDeriv_sub_le [CompleteSpace X] {g : X → Z}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) {x : ℕ → X} (hx : CauchySeq x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop, ‖iteratedFDeriv ℝ n g (x p.1) - iteratedFDeriv ℝ n g (x p.2)‖ ≤ ε := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hx
  have h1 := (((hg.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).tendsto y).comp
    hy).cauchySeq
  have h2 := cauchySeq_iff_tendsto_dist_atTop_0.1 h1
  filter_upwards [h2.eventually_lt_const hε] with p hp
  exact (dist_eq_norm _ _).symm.trans_le hp.le

/-- **Smooth maps of completions.**  A map with derivatives of all orders along lines extends to a
smooth map exactly when these are bounded and take Cauchy sequences to Cauchy sequences. -/
theorem exists_contDiff_extension_iff [CompleteSpace X] [CompleteSpace Z] {ι : V →ₗ[ℝ] X}
    (hι : DenseRange ι) {d : ∀ n, V → MultilinearMap ℝ (fun _ : Fin n => V) Z}
    (hd : ∀ n (a b : V) (m : Fin n → V),
      HasDerivAt (fun s : ℝ => d n (a + s • b) m) (d (n + 1) a (Fin.cons b m)) 0) :
    (∀ n, (∀ a, ∃ C : ℝ, ∀ m, ‖d n a m‖ ≤ C * ∏ i, ‖ι (m i)‖) ∧
      ∀ a : ℕ → V, CauchySeq (fun k => ι (a k)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop,
        ∀ m, ‖d n (a p.1) m - d n (a p.2) m‖ ≤ ε * ∏ i, ‖ι (m i)‖) ↔
      ∃ g : X → Z, ContDiff ℝ ∞ g ∧ ∀ a, g (ι a) = d 0 a Fin.elim0 := by
  refine ⟨fun h => ?_, fun ⟨g, hg, h0⟩ n => ?_⟩
  · obtain ⟨g, hg, h0, -⟩ := exists_contDiff_extension_of_cauchy ι hι (fun a => d 0 a Fin.elim0) d
      (fun a m => by rw [Subsingleton.elim m Fin.elim0]) hd (fun n => (h (n + 1)).1)
      fun n => (h (n + 1)).2
    exact ⟨g, hg, h0⟩
  have hit := iteratedFDeriv_eq_of_lines (d := fun n a m => d n a m) hd hg
    (fun a m => by rw [h0, Subsingleton.elim m Fin.elim0]) n
  refine ⟨fun a => ⟨‖iteratedFDeriv ℝ n g (ι a)‖, fun m => ?_⟩, fun a ha ε hε => ?_⟩
  · rw [← hit]
    exact ContinuousMultilinearMap.le_opNorm _ _
  · filter_upwards [eventually_norm_iteratedFDeriv_sub_le hg n ha hε] with p hp m
    rw [← hit, ← hit, ← sub_apply]
    exact ContinuousMultilinearMap.le_of_opNorm_le hp _

/-- **Smooth maps to operators.**  A map to operators with derivatives of all orders along lines
extends to a smooth map exactly when these are bounded and take Cauchy sequences to Cauchy
sequences in operator norm. -/
theorem exists_contDiff_operator_iff [CompleteSpace X] [CompleteSpace Z] {ι : V →ₗ[ℝ] X}
    (hι : DenseRange ι) {κ : U →ₗ[ℝ] H} (hκ : DenseRange κ)
    {D : ∀ n, V → MultilinearMap ℝ (fun _ : Fin n => V) (U →ₗ[ℝ] Z)}
    (hD : ∀ n (a b : V) (m : Fin n → V) u,
      HasDerivAt (fun s : ℝ => D n (a + s • b) m u) (D (n + 1) a (Fin.cons b m) u) 0) :
    (∀ n, (∀ a, ∃ C : ℝ, ∀ u m, ‖D n a m u‖ ≤ C * (‖κ u‖ * ∏ i, ‖ι (m i)‖)) ∧
      ∀ a : ℕ → V, CauchySeq (fun k => ι (a k)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop,
        ∀ u m, ‖D n (a p.1) m u - D n (a p.2) m u‖ ≤ ε * (‖κ u‖ * ∏ i, ‖ι (m i)‖)) ↔
      ∃ T : X → H →L[ℝ] Z, ContDiff ℝ ∞ T ∧ ∀ a u, T (ι a) (κ u) = D 0 a Fin.elim0 u := by
  refine ⟨fun h => ?_, fun ⟨T, hT, h0⟩ n => ?_⟩
  · have hb : ∀ n a m, ∃ C : ℝ, ∀ u, ‖D n a m u‖ ≤ C * ‖κ u‖ := fun n a m => by
      obtain ⟨C, hC⟩ := (h n).1 a
      exact ⟨C * ∏ i, ‖ι (m i)‖, fun u => (hC u m).trans_eq (by ring)⟩
    have hE : ∀ n a m u, (D n a m).extendOfNorm κ (κ u) = D n a m u := fun n a m u =>
      LinearMap.extendOfNorm_eq hκ (hb n a m) u
    have hext : ∀ {S T : H →L[ℝ] Z}, (∀ u, S (κ u) = T (κ u)) → S = T := fun {S T} hST =>
      DFunLike.coe_injective (hκ.equalizer S.continuous T.continuous (funext hST))
    let P : ∀ n, V → MultilinearMap ℝ (fun _ : Fin n => V) (H →L[ℝ] Z) := fun n a =>
      { toFun := fun m => (D n a m).extendOfNorm κ
        map_update_add' := fun m i x y => hext fun u => by
          rw [hE, MultilinearMap.map_update_add, LinearMap.add_apply, add_apply, hE, hE]
        map_update_smul' := fun m i c x => hext fun u => by
          rw [hE, MultilinearMap.map_update_smul, LinearMap.smul_apply, smul_apply, hE] }
    have hP : ∀ n a m u, P n a m (κ u) = D n a m u := hE
    have hle : ∀ {S : H →L[ℝ] Z} {C : ℝ}, 0 ≤ C → (∀ u, ‖S (κ u)‖ ≤ C * ‖κ u‖) → ‖S‖ ≤ C :=
      fun {S C} hC hS => S.opNorm_le_bound hC fun x => hκ.induction_on x
        (isClosed_le (by fun_prop) (by fun_prop)) hS
    have hprod : ∀ {n} (m : Fin n → V), 0 ≤ ∏ i, ‖ι (m i)‖ := fun m =>
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hPc : ∀ n (a : ℕ → V), CauchySeq (fun k => ι (a k)) → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ p : ℕ × ℕ in atTop, ∀ m, ‖P n (a p.1) m - P n (a p.2) m‖ ≤ ε * ∏ i, ‖ι (m i)‖ :=
      fun n a ha ε hε => by
        filter_upwards [(h n).2 a ha ε hε] with p hp m
        refine hle (mul_nonneg hε.le (hprod m)) fun u => ?_
        rw [sub_apply, hP, hP]
        exact (hp u m).trans_eq (by ring)
    obtain ⟨T, hT, h0, -⟩ := exists_contDiff_extension_of_cauchy ι hι (fun a => P 0 a Fin.elim0) P
      (fun a m => by rw [Subsingleton.elim m Fin.elim0])
      (fun n a b m => by
        have h1 := hasDerivAt_of_denseRange hκ (φ := fun s : ℝ => P n (a + s • b) m)
          (ψ := fun s => P (n + 1) (a + s • b) (Fin.cons b m)) (fun s u => by
            simp only [hP]
            exact hasDerivAt_add_smul (φ := fun a => D n a m u)
              (φ' := fun a => D (n + 1) a (Fin.cons b m) u) (fun a' => hD n a' b m u) s) ?_
        · simpa using h1
        · refine Metric.continuousAt_iff.2 fun ε hε => ?_
          set B : Fin (n + 1) → V := Fin.cons b m
          have hB := hprod B
          obtain ⟨δ, hδ, hb⟩ := exists_forall_norm_sub_le ι (hPc (n + 1)) (ι a)
            (ε := ε / (∏ i, ‖ι (B i)‖ + 1)) (by positivity)
          have h2 : Tendsto (fun s : ℝ => ‖ι (a + s • b) - ι a‖) (𝓝 0) (𝓝 0) := by
            have : Continuous fun s : ℝ => ‖ι (a + s • b) - ι a‖ := by
              simp only [map_add, map_smul]; fun_prop
            simpa using this.tendsto 0
          obtain ⟨δ', hδ', h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually_lt_const hδ)
          refine ⟨δ', hδ', fun {s} hs => ?_⟩
          rw [dist_eq_norm]
          refine (hb _ _ (h3 hs) (by simpa using hδ) B).trans_lt ?_
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          exact mul_lt_mul_of_pos_left (lt_add_one _) hε)
      (fun n a => by
        obtain ⟨C, hC⟩ := (h (n + 1)).1 a
        refine ⟨max C 0, fun m => hle (mul_nonneg (le_max_right _ _) (hprod m)) fun u => ?_⟩
        rw [hP]
        refine (hC u m).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0)
          (mul_nonneg (norm_nonneg _) (hprod m))).trans_eq (by ring)))
      fun n => hPc (n + 1)
    exact ⟨T, hT, fun a u => by rw [h0, hP]⟩
  have hit : ∀ a m u, iteratedFDeriv ℝ n T (ι a) (fun i => ι (m i)) (κ u) = D n a m u :=
    fun a m u => by
      have h1 : ContDiff ℝ ∞ fun x => T x (κ u) := hT.clm_apply contDiff_const
      rw [← iteratedFDeriv_eq_of_lines (d := fun n a m => D n a m u)
        (fun n a b m => hD n a b m u) h1 (fun a m => by rw [h0, Subsingleton.elim m Fin.elim0]) n]
      have h2 := (ContinuousLinearMap.apply ℝ Z (κ u)).iteratedFDeriv_comp_left (f := T)
        (x := ι a) (n := ∞) hT.contDiffAt (i := n) (by exact_mod_cast le_top)
      exact (DFunLike.congr_fun h2 _).symm
  refine ⟨fun a => ⟨‖iteratedFDeriv ℝ n T (ι a)‖, fun u m => ?_⟩, fun a ha ε hε => ?_⟩
  · rw [← hit]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _)
  · filter_upwards [eventually_norm_iteratedFDeriv_sub_le hT n ha hε] with p hp u m
    rw [← hit, ← hit, ← sub_apply, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_of_opNorm_le hp _)
      (norm_nonneg _)

/-- **Continuous maps of completions.**  A map extends continuously exactly when it takes Cauchy
sequences to Cauchy sequences. -/
theorem exists_continuous_extension_iff [CompleteSpace X] [CompleteSpace Z] {ι : V →ₗ[ℝ] X}
    (hι : DenseRange ι) {f : V → Z} :
    (∀ a : ℕ → V, CauchySeq (fun k => ι (a k)) → CauchySeq fun k => f (a k)) ↔
      ∃ g : X → Z, Continuous g ∧ ∀ a, g (ι a) = f a := by
  refine ⟨fun h => ?_, fun ⟨g, hg, hgf⟩ a ha => ?_⟩
  · have hc : ∀ (x : X) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ a b : V, ‖ι a - x‖ < δ → ‖ι b - x‖ < δ →
        ‖f a - f b‖ ≤ ε := fun x ε hε => by
      obtain ⟨δ, hδ, h1⟩ := exists_forall_norm_sub_le ι
        (d := fun a => MultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => V) (f a))
        (fun a ha ε hε => by
          filter_upwards [(cauchySeq_iff_tendsto_dist_atTop_0.1 (h a ha)).eventually_lt_const hε]
            with p hp m
          simpa [dist_eq_norm] using hp.le) x hε
      exact ⟨δ, hδ, fun a b ha hb => by simpa using h1 a b ha hb Fin.elim0⟩
    let _ : TopologicalSpace V := .induced ι inferInstance
    have di : IsDenseInducing ι := ⟨⟨rfl⟩, hι⟩
    have hlim : ∀ x : X, ∃ c, Tendsto f (comap ι (𝓝 x)) (𝓝 c) := fun x => by
      have : (comap ι (𝓝 x)).NeBot := di.comap_nhds_neBot x
      refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
      obtain ⟨δ, hδ, h1⟩ := hc x (ε / 2) (half_pos hε)
      refine ⟨_, image_mem_map (preimage_mem_comap (Metric.ball_mem_nhds x hδ)), ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [dist_eq_norm]
      exact (h1 a b (mem_ball_iff_norm.1 ha) (mem_ball_iff_norm.1 hb)).trans_lt (half_lt_self hε)
    refine ⟨di.extend f, di.continuous_extend hlim, fun a => di.extend_eq_at ?_⟩
    obtain ⟨c, hc⟩ := hlim (ι a)
    rw [← di.nhds_eq_comap] at hc
    exact continuousAt_of_tendsto_nhds hc
  · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ha
    simpa only [Function.comp_def, hgf] using ((hg.tendsto x).comp hx).cauchySeq

/-- **Continuously differentiable maps of completions.**  A map with a derivative along lines
extends to a map of class `C¹` exactly when it takes Cauchy sequences to Cauchy sequences and its
derivative is bounded and takes them to Cauchy sequences in operator norm. -/
theorem exists_contDiff_one_extension_iff [CompleteSpace X] [CompleteSpace Z] {ι : V →ₗ[ℝ] X}
    (hι : DenseRange ι) {f : V → Z} {f' : V → V →ₗ[ℝ] Z}
    (hf : ∀ a b : V, HasDerivAt (fun s : ℝ => f (a + s • b)) (f' a b) 0) :
    ((∀ a : ℕ → V, CauchySeq (fun k => ι (a k)) → CauchySeq fun k => f (a k)) ∧
      (∀ a, ∃ C : ℝ, ∀ b, ‖f' a b‖ ≤ C * ‖ι b‖) ∧
      ∀ a : ℕ → V, CauchySeq (fun k => ι (a k)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ × ℕ in atTop,
        ∀ b, ‖f' (a p.1) b - f' (a p.2) b‖ ≤ ε * ‖ι b‖) ↔
      ∃ g : X → Z, ContDiff ℝ 1 g ∧ ∀ a, g (ι a) = f a := by
  refine ⟨fun ⟨h0, h1, h2⟩ => ?_, fun ⟨g, hg, hgf⟩ => ?_⟩
  · obtain ⟨g, hg, hgf⟩ := (exists_continuous_extension_iff hι).1 h0
    have hE : ∀ a b, (f' a).extendOfNorm ι (ι b) = f' a b := fun a b =>
      LinearMap.extendOfNorm_eq hι (h1 a) b
    obtain ⟨G, hG, hGf⟩ := (exists_continuous_extension_iff hι
      (f := fun a => (f' a).extendOfNorm ι)).1 fun a ha => by
        refine cauchySeq_iff_tendsto_dist_atTop_0.2 (tendsto_order.2
          ⟨fun b hb => Eventually.of_forall fun p => hb.trans_le dist_nonneg, fun ε hε => ?_⟩)
        filter_upwards [h2 a ha (ε / 2) (half_pos hε)] with p hp
        rw [dist_eq_norm]
        refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => hι.induction_on x
          (isClosed_le (by fun_prop) (by fun_prop)) fun b => ?_).trans_lt (half_lt_self hε)
        rw [sub_apply, hE, hE]
        exact hp b
    refine ⟨g, contDiff_one_iff_hasFDerivAt.2 ⟨G, hG, fun x => ?_⟩, hgf⟩
    refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.1 hG x ε hε
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    have hcl : IsClosed {p : X × X | ‖g p.2 - g p.1 - G x (p.2 - p.1)‖ ≤ ε * ‖p.2 - p.1‖} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hd := (hι.prodMap hι).open_subset_closure_inter
      (Metric.isOpen_ball.prod (Metric.isOpen_ball (x := x) (ε := δ)) : IsOpen
        (Metric.ball x δ ×ˢ Metric.ball x δ))
    refine closure_minimal (t := {p : X × X | _}) ?_ hcl
      (hd (mk_mem_prod (Metric.mem_ball_self hδ) hy))
    rintro _ ⟨⟨ha, hb'⟩, ⟨a, b⟩, rfl⟩
    have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun s : ℝ => f (a + s • (b - a)) - s • G x (ι (b - a))) (C := ε * ‖ι (b - a)‖)
      (fun s _ => ((hasDerivAt_add_smul (φ := f) (φ' := fun c => f' c (b - a))
        (fun c => hf c (b - a)) s).sub ((hasDerivAt_id s).smul_const _)).hasDerivWithinAt)
      fun s hs => by
        rw [one_smul, ← hE, ← hGf, ← sub_apply]
        refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
        rw [← dist_eq_norm]
        refine (hb _ ?_).le
        have h4 := (convex_ball x δ).add_smul_sub_mem ha hb' (Ico_subset_Icc_self hs)
        simpa using h4
    simpa [hgf, sub_right_comm] using h3
  · have hd : ∀ a b, fderiv ℝ g (ι a) (ι b) = f' a b := fun a b => by
      have h1 : HasDerivAt (fun s : ℝ => ι (a + s • b)) (ι b) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ι b)).const_add (ι a)
      have h2 := ((hg.differentiable (by simp) (ι a)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) h1
        (by simp)
      simp only [Function.comp_def, hgf] at h2
      exact h2.unique (hf a b)
    refine ⟨(exists_continuous_extension_iff hι).2 ⟨g, hg.continuous, hgf⟩, fun a =>
      ⟨‖fderiv ℝ g (ι a)‖, fun b => ?_⟩, fun a ha ε hε => ?_⟩
    · rw [← hd]
      exact ContinuousLinearMap.le_opNorm _ _
    · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ha
      have h1 := (((hg.continuous_fderiv (by simp)).tendsto x).comp hx).cauchySeq
      filter_upwards [(cauchySeq_iff_tendsto_dist_atTop_0.1 h1).eventually_lt_const hε] with p hp b
      rw [← hd, ← hd, ← sub_apply]
      exact ContinuousLinearMap.le_of_opNorm_le _ ((dist_eq_norm _ _).symm.trans_le hp.le) _

end MonopoleFloer
