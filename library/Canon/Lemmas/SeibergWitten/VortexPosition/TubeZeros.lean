/-
The zeros of trajectories near orbits with multiplicities.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentKernel
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentTube
import Canon.Lemmas.SeibergWitten.VortexPosition.EndChart
import Canon.Lemmas.SeibergWitten.VortexPosition.RigidTube
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetLipschitz
import Canon.Lemmas.SeibergWitten.VortexPosition.TubePoints
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeSheets

/-!
# Zeros near orbits with multiplicities

Let the zeros of trajectories converge to a rigid current, and let them be within `o(δ n)` of it
where it is simple, on compact sets. Then this is true also near the closed orbits that have
multiplicities in the current or at its ends.

## Main results

* `SeibergWitten.VortexPosition.eventually_exists_currentWeight_raise_ne_zero`: the current near
  its ends.
* `SeibergWitten.VortexPosition.exists_forall_dist_le_of_tube`: the zeros near an orbit.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold Metric Set
open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (IsFlatPath leftMul orbitSpinor)

/-- The zeros of the coordinate of `α` in a flat tube. -/
theorem lineCoordinate_flatBox_eq_zero_iff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e}
    (hT : T.IsAdapted he u v b) (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ∀ y, v y ⬝ᵥ v y = 1) {z : ℝ → MonopoleFloer.Field Y} {ν s : ℝ} {c x : ℂ}
    (hx : ‖x‖ < T.radius) :
    lineCoordinate he u v z (T.flatBox ν) (fun _ => orbitSpinor 1) (c + s, x) = 0 ↔
      alphaPath he u v z ((T.flatBox ν (c, x)).1 + s) (T.flatBox ν (c, x)).2 = 0 := by
  rw [← norm_eq_zero, norm_lineCoordinate_flatBox hn hv hT z hx, norm_eq_zero, flatBox_add_ofReal]
  rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}
  (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α)
  (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hJ : IsRegularStructure α J)
  (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card)

include hα hn hP hL hJ

/-- **Far out** a rigid current has points near each orbit at its ends. -/
theorem eventually_exists_currentWeight_raise_ne_zero {σ : ℤˣ} {i : ι}
    (hi : (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (T i).orbit ≠ 0) {t : ℕ → ℝ}
    (ht : Tendsto (fun n => ((σ : ℤ) : ℝ) * t n) atTop atTop) {y : Y} (hy : y ∈ (T i).orbit)
    {U : Set (ℝ × Y)} (hU : U ∈ 𝓝 (0, y)) :
    ∀ᶠ n in atTop, ∃ q ∈ U, currentWeight (R.current k).toCurrent (raise (t n) q) ≠ 0 := by
  by_cases h1 : (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (T i).orbit = 1
  · obtain ⟨Ψ, Ψ', h2, K, J₁, J', h3, h4, h5⟩ :=
      exists_tendstoAxisChart_simplePart hα hP hL R k h1 ht (p := (0, y)) hy
    have h6 := h5 0 (mem_ball_self two_pos)
    rw [h2] at h6
    filter_upwards [h4, h6.eventually_mem hU] with n hn hnU
    refine ⟨Ψ n 0, hnU, ?_⟩
    rw [show currentWeight _ _ = 1 from (hn.mem_iff 0 (mem_ball_self two_pos)).2 rfl]
    exact one_ne_zero
  by_cases h2 : (R.current k).rest (T i).orbit = 0
  swap
  · refine .of_forall fun n => ⟨(0, y), mem_of_mem_nhds hU, ?_⟩
    exact ((R.current k).currentWeight_eq_rest hP.isReebFrame.isContactForm
      (Finsupp.mem_support_iff.2 h2) hy).trans_ne h2
  have h3 : 1 < (if σ = 1 then (R.upper k).1.1 else (R.lower k).1.1) (T i).orbit := by omega
  obtain ⟨ν, S, q, q', as, as', hν, hs, hq, hq', hZ⟩ := exists_isStableTube hα hn hP hL hJ R k
    (i := i) (by
      split_ifs at h3
      exacts [.inl h3, .inr h3])
  obtain ⟨⟨θ, w⟩, hw, rfl⟩ := hy
  obtain rfl : w = 0 := hw
  have hρ := (T i).radius_pos
  have key {m : ℕ} {b : Fin m → ℂ → ℂ} {φ : ℝ} (hb : VortexEnd.IsSheets (T i).period φ S b)
      (j : Fin m) {c : ℕ → ℂ} (hc : Tendsto (fun n => (c n).re) atTop atTop)
      (h5 : ∀ x : ℂ, ∀ n, S < (c n).re → ‖x‖ < (T i).radius / 2 → x = b j (c n) →
        (T i).flatBox ν (⟨t n, θ⟩, x) ∈ (R.current k).graphCurve.image) :
      ∀ᶠ n in atTop, ∃ q ∈ U, currentWeight (R.current k).toCurrent (raise (t n) q) ≠ 0 := by
    have h6 : Tendsto (fun n => b j (c n)) atTop (𝓝 0) :=
      (hb.tendsto j).comp (tendsto_comap_iff.2 hc)
    have h7 : Tendsto (fun n => ((0 : ℝ), T i (θ, exp (ν * θ * I) * b j (c n)))) atTop
        (𝓝 (0, T i (θ, 0))) := by
      have h8 := (LinearTube.contMDiffAt (T := T i) (p := (θ, 0)) (by simpa using hρ)).continuousAt
      refine tendsto_const_nhds.prodMk_nhds (h8.tendsto.comp (tendsto_const_nhds.prodMk_nhds ?_))
      simpa using h6.const_mul (exp (ν * θ * I))
    filter_upwards [h7.eventually_mem hU, hc.eventually_gt_atTop S,
      h6.norm.eventually_lt_const (by simpa using hρ : ‖(0 : ℂ)‖ < (T i).radius / 2)] with n h8 h9
        h10
    refine ⟨_, h8, ((R.current k).currentWeight_eq_one ?_).trans_ne one_ne_zero⟩
    convert h5 _ n h9 h10 rfl using 1
    simp [raise, LinearTube.flatBox]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [if_pos rfl, hq, h2, zero_add] at h3
    refine key hs.isSheets ⟨0, by omega⟩ (c := fun n => ⟨t n, θ⟩) (by simpa using ht)
      fun x n h5 h6 h7 => (hZ _ x h5 h6).1.2 ⟨_, h7⟩
  · rw [if_neg (by decide), hq', h2, zero_add] at h3
    refine key hs.isSheets_neg ⟨0, by omega⟩ (c := fun n => -⟨t n, θ⟩) (by simpa using ht)
      fun x n h5 h6 h7 => ?_
    have h8 := (hZ _ x h5 h6).2.2 ⟨_, h7⟩
    rwa [neg_neg] at h8

variable [MeasurableSpace Y] [BorelSpace Y] {E : ℝ} {r a : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (h : HasThickLimit (P.isLocalFrameOn 0) (P.datum 0).field v 0 α' E r a z (R.upper k).1.1
    (R.lower k).1.1 (R.current k).toCurrent)
  {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))

include h hκ

/-- **The zeros near orbits with multiplicity** are near the current. -/
theorem exists_forall_dist_le_of_tube {i : ι}
    (hi : 1 < (R.upper k).1.1 (T i).orbit ∨ 1 < (R.lower k).1.1 (T i).orbit) {δ : ℕ → ℝ} {E' : ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n) (hδr : ∀ n, 1 ≤ E' * δ n * √(r n))
    (hQ : ∀ Q, IsCompact Q → (∀ w ∈ Q, currentWeight (R.current k).toCurrent w ≤ 1) → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ w ∈ Q,
        alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (w.1 + a n) w.2 = 0 →
          ∃ q ∈ simplePart (R.current k).toCurrent, dist (w.1, κ w.2) (q.1, κ q.2) ≤ ε * δ n) :
    ∃ S, ∃ U ∈ 𝓝ˢ (T i).orbit, ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ × Y, p.2 ∈ U →
      (S < |p.1| ∨ (R.current k).rest (T i).orbit ≠ 0) →
        alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n) (p.1 + a n) p.2 = 0 →
          ∃ q, currentWeight (R.current k).toCurrent q ≠ 0 ∧
            dist (p.1, κ p.2) (q.1, κ q.2) ≤ ε * δ n := by
  have he := P.isLocalFrameOn 0
  have hR := hP.isReebFrame
  have hX := isTamedStructure_leftMul hR
  have hdisj := hP.isFlatBelow.disjoint
  obtain ⟨ν, S, q, q', as, as', hν, hs, hq, hq', hZ⟩ := exists_isStableTube hα hn hP hL hJ R k hi
  obtain ⟨S', d', d₀, C, hS, hd₀, hdd, hd, h1⟩ :=
    exists_tube_hasRootsNear hα hP hL R k h hν hs hZ
  have hρ := (T i).radius_pos
  have hρ' : (T i).radius / 2 < (T i).radius := half_lt_self hρ
  let 𝒞 := (R.current k).toCurrent
  let D (n : ℕ) : Set (ℝ × Y) := {p | alphaPath (P.isLocalFrameOn 0) (P.datum 0).field v (z n)
    (p.1 + a n) p.2 = 0}
  have hone {b x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < (T i).radius) :
      currentWeight 𝒞 ((T i).flatBox ν (b, x)) ≤ 1 := by
    rw [currentWeight_flatBox hα hP hL R k ν b hx, if_neg hx0]
    split_ifs <;> omega
  have hgraph {b x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < (T i).radius)
      (h' : (T i).flatBox ν (b, x) ∈ simplePart 𝒞) :
      (T i).flatBox ν (b, x) ∈ (R.current k).graphCurve.image := by
    by_contra h2
    have h3 := currentWeight_flatBox hα hP hL R k ν b hx
    rw [if_neg h2, if_neg hx0] at h3
    exact zero_ne_one (h3.symm.trans h')
  have hw (n : ℕ) {b x : ℂ} (hx : ‖x‖ < (T i).radius) :
      lineCoordinate (P.isLocalFrameOn 0) (P.datum 0).field v (z n) ((T i).flatBox ν)
        (fun _ => orbitSpinor 1) (b + a n, x) = 0 ↔ (T i).flatBox ν (b, x) ∈ D n := by
    exact lineCoordinate_flatBox_eq_zero_iff (hP.isAdapted i) (fun y =>
      dotProduct_direction_self _ _ ((P.datum 0).field_ne_zero y)) hR.dotProduct_self hx
  -- the sheets where the ends begin
  obtain ⟨S₁, hS₁, hS₁'⟩ := exists_between hS
  have strip {σ : ℝ} (hσ : |σ| = 1) {m : ℕ} {b : Fin m → ℂ → ℂ} {φ : ℝ}
      (hb : VortexEnd.IsSheets (T i).period φ S b) (hbZ : ∀ c x : ℂ, S < c.re →
        ‖x‖ < (T i).radius / 2 → (T i).flatBox ν (σ * c, x) ∈ (R.current k).graphCurve.image →
          ∃ j, x = b j c) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ c x : ℂ,
      c.re ∈ Ioo S' (S' + 3) → ‖x‖ < d' → (T i).flatBox ν (σ * c, x) ∈ D n →
        ‖x‖ ≤ d₀ ∨ ∃ j, ‖x - b j c‖ ≤ ε * δ n := by
    obtain ⟨M, hM⟩ := (exists_norm_sub_le_of_isSheets hs.pos hb).1 S₁ hS₁
    refine eventually_forall_norm_sub_sheet_le hκ (P.isLocalFrameOn 0) (T i) hρ' hd hd₀ hS₁' hσ hM
      (W := simplePart 𝒞) (fun c x hc hx0 hx hxW => hbZ c x (hS₁.trans_le hc) hx
        (hgraph hx0 (hx.trans hρ') hxW)) hδ (fun x hx => hx.1.le) (fun ε hε => ?_) hε
    have h2 (S₁ S₂ : ℝ) := hQ _ ((T i).isCompact_setOf_flatBox ν S₁ S₂ d₀ (hd.trans hρ')) (by
      rintro _ ⟨c, x, -, hx, rfl⟩
      exact hone (norm_pos_iff.1 (hd₀.trans_le hx.1)) (hx.2.trans_lt (hd.trans hρ'))) ε hε
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
    · filter_upwards [h2 S' (S' + 3)] with n hn c x hc hx p hxD
      exact hn _ ⟨_, x, by simpa using ⟨hc.1.le, hc.2.le⟩, hx, rfl⟩ hxD
    · filter_upwards [h2 (-(S' + 3)) (-S')] with n hn c x hc hx p hxD
      exact hn _ ⟨_, x, by simpa using ⟨by linarith [hc.2], hc.1.le⟩, hx, rfl⟩ hxD
  obtain ⟨C', hC'⟩ := (T i).exists_forall_dist_flatBox_le hκ.1 ν hρ'
  have hr {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, 1 / r n ≤ ε * δ n := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp h.tendsto_atTop).eventually_ge_atTop (E' / ε),
      h.tendsto_atTop.eventually_gt_atTop 0] with n hn hr0
    have h2 : E' ≤ √(r n) * ε := (div_le_iff₀ hε).1 hn
    rw [div_le_iff₀ hr0]
    have h3 := Real.sqrt_nonneg (r n)
    have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (hδ0 n).le h3)
    calc 1 ≤ E' * δ n * √(r n) := hδr n
      _ ≤ ε * δ n * (√(r n) * √(r n)) := by linarith
      _ = ε * δ n * r n := by rw [Real.mul_self_sqrt hr0.le]
  refine ⟨S', (T i).image d₀, ((T i).isOpen_image (P.isLocalFrameOn 0)
    (hdd.trans (hd.trans hρ')).le).mem_nhdsSet.2 ?_, fun ε hε => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, by simpa [show p.2 = 0 from hp] using hd₀, rfl⟩
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, (|C'| + 1) * ((|C| + 1) * η) = ε :=
    ⟨ε / ((|C'| + 1) * (|C| + 1)), by positivity, by field_simp⟩
  have hη' : ∀ᶠ n in atTop, (|C| + 1) * η * δ n < (T i).radius / 2 - d' := by
    have h2 := hδ.const_mul ((|C| + 1) * η)
    rw [mul_zero] at h2
    exact h2.eventually_lt_const (sub_pos.2 hd)
  filter_upwards [h1, strip (σ := 1) (by simp) hs.isSheets (fun c x hc hx hxZ =>
    (hZ c x hc hx).1.1 (by simpa using hxZ)) hη, strip (σ := -1) (by simp) hs.isSheets_neg
    (fun c x hc hx hxZ => (hZ c x hc hx).2.1 (by simpa using hxZ)) hη, hr hη, hη'] with n h1 h2 h3
    h4 h5 p hp hpS hpD
  -- points near roots are near the current
  have near {c x y : ℂ} (hx : ‖x‖ < d') (hxy : ‖x - y‖ ≤ |C| * (η * δ n) + 1 / r n)
      (hy : ‖y‖ < (T i).radius / 2 → currentWeight 𝒞 ((T i).flatBox ν (c, y)) ≠ 0) :
      ∃ q, currentWeight 𝒞 q ≠ 0 ∧ dist (((T i).flatBox ν (c, x)).1, κ ((T i).flatBox ν (c, x)).2)
        (q.1, κ q.2) ≤ ε * δ n := by
    have h6 : ‖x - y‖ ≤ (|C| + 1) * η * δ n := by linarith
    have h7 : ‖y‖ < (T i).radius / 2 := by linarith [norm_le_norm_add_norm_sub x y]
    refine ⟨_, hy h7, (hC' c x y (hx.trans hd).le h7.le).trans ?_⟩
    have h8 : C' * ‖x - y‖ ≤ (|C'| + 1) * ((|C| + 1) * η * δ n) :=
      mul_le_mul ((le_abs_self C').trans (by linarith)) h6 (norm_nonneg _) (by positivity)
    exact h8.trans_eq (by rw [← hηε]; ring)
  have hcore (hk : (R.current k).rest (T i).orbit ≠ 0) (c : ℂ) :
      currentWeight 𝒞 ((T i).flatBox ν (c, 0)) ≠ 0 := by
    rw [currentWeight_flatBox hα hP hL R k ν c (by simpa using hρ), if_pos rfl]
    omega
  have roots {c x c' : ℂ} {m : ℕ} {b : Fin m → ℂ → ℂ} (hx : ‖x‖ < d')
      (hb : ∀ j, ‖b j c'‖ < (T i).radius / 2 →
        (T i).flatBox ν (c, b j c') ∈ (R.current k).graphCurve.image)
      (h' : ∃ j, ‖x - Fin.append (0 : Fin ((R.current k).rest (T i).orbit) → ℂ) (b · c') j‖ ≤
        C * (η * δ n) + 1 / r n) :
      ∃ q, currentWeight 𝒞 q ≠ 0 ∧ dist (((T i).flatBox ν (c, x)).1, κ ((T i).flatBox ν (c, x)).2)
        (q.1, κ q.2) ≤ ε * δ n := by
    obtain ⟨j, hj⟩ := h'
    refine near hx (hj.trans (add_le_add_left (mul_le_mul_of_nonneg_right (le_abs_self C)
      (mul_pos hη (hδ0 n)).le) _)) fun hy => ?_
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact hcore (j.pos.ne') c
    | right j =>
      rw [Fin.append_right] at hy ⊢
      exact ((R.current k).currentWeight_eq_one (hb j hy)).trans_ne one_ne_zero
  obtain ⟨c, x, hx, rfl⟩ : ∃ c x : ℂ, ‖x‖ < d₀ ∧ (T i).flatBox ν (c, x) = p := by
    obtain ⟨⟨t, w⟩, hw, hpw⟩ := hp
    have h6 : exp (ν * t * I) * (exp (-(ν * t * I)) * w) = w := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    refine ⟨⟨p.1, t⟩, exp (-(ν * t * I)) * w, ?_, Prod.ext rfl ?_⟩
    · have h7 := LinearTube.norm_exp_mul_snd ν (⟨p.1, t⟩, exp (-(ν * t * I)) * w)
      refine h7.symm.trans_lt ?_
      exact (congrArg norm h6).trans_lt hw
    · exact (congrArg (fun w => T i (t, w)) h6).trans hpw
  have hx' := hx.trans hdd
  have hxT := hx'.trans (hd.trans hρ')
  obtain ⟨h6, h7⟩ := h1 (η * δ n) (mul_pos hη (hδ0 n)).le fun b y hb hb' hy => by
    have hyT := hy.trans (hd.trans hρ')
    exact ⟨fun h0 => h2 b y ⟨hb, hb'⟩ hy (by simpa using (hw n hyT).1 h0),
      fun h0 => h3 b y ⟨hb, hb'⟩ hy (by simpa using (hw n hyT).1 h0)⟩
  have hx0 := (hw n hxT).2 hpD
  have hxb := mem_ball_zero_iff.2 hx'
  by_cases hc : S' < |c.re|
  · rcases lt_abs.1 hc with hc | hc
    · exact roots hx' (fun j hj => (hZ c _ (hS.trans hc) hj).1.2 ⟨j, rfl⟩) ((h6 c hc).1.1 x hxb hx0)
    · have hc' : S' < (-c).re := hc
      refine roots (c' := -c) hx' (fun j hj => ?_) ((h6 (-c) hc').2.1 x hxb (by rwa [neg_neg]))
      have h8 := (hZ (-c) _ (hS.trans hc') hj).2.2 ⟨j, rfl⟩
      rwa [neg_neg] at h8
  · have hk := hpS.resolve_left hc
    obtain ⟨j, hj⟩ := (h7 hk c (by linarith)).1 x (mem_ball_zero_iff.2 hx) hx0
    exact near hx' (hj.trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg C)
      (mul_pos hη (hδ0 n)).le))) fun _ => hcore hk c

end SeibergWitten.VortexPosition
