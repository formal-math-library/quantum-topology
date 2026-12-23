/-
Trajectories near the ends of a holomorphic current in a flat tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StableCore
import Canon.Lemmas.SeibergWitten.VortexPosition.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetRoots

/-!
# The ends of a current in a flat tube

Near an elliptic orbit the ends of a holomorphic current are sheets, and there may be a cylinder
with a multiplicity. Trajectories whose zeros converge to the current are nearly holomorphic there,
and where the ends begin their zeros are near the sheets.

## Main results

* `SeibergWitten.VortexPosition.HasThickLimit.eventually_hasRootsNear_append`: the zeros.
* `SeibergWitten.VortexPosition.HasThickLimit.exists_isFlatSection_end`,
  `SeibergWitten.VortexPosition.HasThickLimit.exists_isFlatSection_core`: the sections. These are
  only for manifolds in the lowest universe, `Y : Type`, as is `HasThickLimit.exists_isFlatSection`.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexEnd
open SeibergWitten.VortexSurface (IsReebFrame orbitSpinor)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {ν : ℝ}
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {E : ℝ}
  {r a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}
  (h : HasThickLimit he u v b α E r a z p m 𝒞)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hα : IsReebFrame o he α v)
  (hT : T.IsAdapted he u v b)
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {k q : ℕ} {S φ : ℝ} {as : Fin q → ℂ → ℂ}
  (ha : IsSheets T.period φ S as) (h0 : ∀ c : ℂ, S < c.re → ∀ i, as i c ≠ 0) {R R' σ : ℝ}
  (hσ : σ = 1 ∨ σ = -1)

open Classical in
include h hdir hn hα hT hν ha h0 hσ in
/-- **The zeros near an end** where it begins. -/
theorem HasThickLimit.eventually_hasRootsNear_append (hR : R < T.radius) (hR0 : 0 ≤ R')
    (hR' : R' < R)
    (hm : ∀ c x : ℂ, S < c.re → ‖x‖ ≤ R → currentWeight 𝒞 (T.flatBox ν (σ * c, x)) =
      ({i | Fin.append (0 : Fin k → ℂ) (as · c) i = x} : Finset (Fin (k + q))).card) {s t : ℝ}
    (hs : S < s) (hst : s ≤ t) (haR : ∀ c : ℂ, s ≤ c.re → ∀ i, ‖as i c‖ ≤ R') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc s t → HasRootsNear (fun x => lineCoordinate he u v (z n)
      (T.flatBox ν) (fun _ => orbitSpinor 1) (σ * c + a n, x)) R ε
        (Fin.append (0 : Fin k → ℂ) (as · c)) := by
  have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 (c : ℂ) : (σ : ℂ) * (σ * c) = c := by
    rw [← mul_assoc, ← ofReal_mul, hσ1, ofReal_one, one_mul]
  have hσ3 (c : ℂ) : c.re ∈ Icc (min (σ * s) (σ * t)) (max (σ * s) (σ * t)) ↔
      (σ * c : ℂ).re ∈ Icc s t := by
    rw [re_ofReal_mul]
    rcases hσ with rfl | rfl
    · simp [hst]
    · simp [hst, and_comm, neg_le, le_neg]
  let B (i : Fin (k + q)) (c : ℂ) : ℂ := Fin.append (0 : Fin k → ℂ) (as · (σ * c)) i
  obtain ⟨κ, hκ, h1⟩ := ha.exists_le_of_ne_zero T.period_pos h0 (S' := (S + s) / 2) (by linarith)
    (t + 1)
  have h1' (c : ℂ) (hc : c.re ∈ Icc s t) := h1 c (by linarith [hc.1]) (by linarith [hc.2])
  have h2 := h.eventually_hasRootsNear hdir hn hα hT hν (B := B) (R := R) (R' := R') (κ := κ)
    (s := min (σ * s) (σ * t)) (t := max (σ * s) (σ * t)) (Ω := {c : ℂ | S < (σ * c : ℂ).re})
    (isOpen_lt continuous_const (by fun_prop)) (fun c hc => hs.trans_le ((hσ3 c).1 hc).1) min_le_max
    (fun i => ?_) (hR0.trans_lt hR') hR hR' (fun i c hc => ?_) (fun c hc x hx => ?_) hκ
    (fun i j => ?_) hε
  · filter_upwards [h2] with n hn c hc
    have h3 := hn (σ * c) ((hσ3 _).2 (by rwa [hσ2]))
    simp only [B, hσ2] at h3
    exact h3
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [B]
    · simp only [B, Fin.append_right]
      exact (ha.differentiableOn j).comp (by fun_prop) fun c hc => hc
  · have hc' := (hσ3 c).1 hc
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa [B] using hR0
    · simpa [B] using haR _ hc'.1 j
  · have h3 := hm (σ * c) x hc hx
    rwa [hσ2] at h3
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact .inl fun c _ => by simp [B]
    · refine .inr fun c hc => ?_
      simpa [B] using (h1' _ ((hσ3 c).1 hc)).1 j
    · refine .inr fun c hc => ?_
      simpa [B] using (h1' _ ((hσ3 c).1 hc)).1 i
    · by_cases hij : i = j
      · exact .inl fun c _ => by rw [hij]
      · refine .inr fun c hc => ?_
        simpa [B] using (h1' _ ((hσ3 c).1 hc)).2 i j hij

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {ν : ℝ}
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {E : ℝ}
  {r a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}
  (h : HasThickLimit he u v b α E r a z p m 𝒞)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hα : IsReebFrame o he α v)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hT : T.IsAdapted he u v b)
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {k q : ℕ} {S φ : ℝ} {as : Fin q → ℂ → ℂ}
  (ha : IsSheets T.period φ S as) (h0 : ∀ c : ℂ, S < c.re → ∀ i, as i c ≠ 0) {σ : ℝ}
  (hσ : σ = 1 ∨ σ = -1)

open Classical in
include h hdir hn hα hb hT hν ha h0 hσ in
/-- **Trajectories near an end** are nearly holomorphic. -/
theorem HasThickLimit.exists_isFlatSection_end {d : ℝ} (hd : 0 < d) (hdT : d + d / 8 < T.radius)
    (hm : ∀ c x : ℂ, S < c.re → ‖x‖ ≤ d + d / 8 → currentWeight 𝒞 (T.flatBox ν (σ * c, x)) =
      ({i | Fin.append (0 : Fin k → ℂ) (as · c) i = x} : Finset (Fin (k + q))).card)
    (hp : ∀ x : ℝ × ℂ, x.2 ≠ 0 → ‖x.2‖ < T.radius →
      cylinderWeight p (0, T x) = 0 ∧ cylinderWeight m (0, T x) = 0) {S' : ℝ} (hS : S < S' - d / 8)
    (had : ∀ c : ℂ, S' - d / 8 ≤ c.re → ∀ i, ‖as i c‖ ≤ d / 8) :
    ∃ K, 0 < K ∧ ∀ᶠ n in atTop, IsFlatSection K (r n) (Real.exp (-(√(r n) / K))) d (k + q)
      {c | S' < (σ * c : ℂ).re}
      (lineCoordinate he u v (fun t => z n (t + a n)) (T.flatBox ν) fun _ => orbitSpinor 1)
      (lineConnection he u (fun t => (z n (t + a n)).1) (T.flatBox ν) fun _ => orbitSpinor 1) := by
  have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 (c : ℂ) : (σ : ℂ) * (σ * c) = c := by
    rw [← mul_assoc, ← ofReal_mul, hσ1, ofReal_one, one_mul]
  have had' (c : ℂ) (hc : S' - d / 8 ≤ c.re) (i : Fin (k + q)) :
      ‖Fin.append (0 : Fin k → ℂ) (as · c) i‖ ≤ d / 8 := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using (div_pos hd (by norm_num : (0 : ℝ) < 8)).le
    · simpa using had c hc j
  obtain ⟨K, hK, h1⟩ := h.exists_isFlatSection hdir hn hα hb hT hν (d := d) (ε := d / 8)
    (by positivity) (by linarith) hdT
  have h2 := h1 {x | S' < σ * x} {x | S' - d / 8 ≤ σ * x} (k + q) ?_ (fun x hx y hy => ?_) ?_ ?_
  · refine ⟨K, hK, h2.mono fun n hn => ?_⟩
    convert hn using 2
    simp
  · exact convex_halfSpace_gt (IsLinearMap.isLinearMap_smul σ) S'
  · have h3 := abs_lt.1 (mem_ball_iff_norm.1 hy)
    rw [mem_ofPred_eq] at hx ⊢
    rcases hσ with rfl | rfl <;> linarith
  · refine h.eventually_forall_notMem hα.isContactForm (isClosed_le continuous_const (by fun_prop))
      hdT (fun c x hc hx hxR => ?_) fun x hx hxR => ?_
    · have h3 := hm (σ * c) x (hS.trans_le (by simpa using hc)) hxR
      rw [hσ2] at h3
      rw [h3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      have h4 := had' (σ * c) (by simpa using hc) i
      rw [hi] at h4
      linarith
    · refine hp x (fun h4 => ?_) (hxR.trans_lt hdT)
      rw [h4, norm_zero] at hx
      linarith
  · have h3 := h.eventually_hasRootsNear_append hdir hn hα hT hν ha h0 hσ (k := k)
      (R := d + d / 8) (R' := d / 8) hdT (by positivity) (by linarith) hm (s := S' + 1)
      (t := S' + 1) (by linarith) le_rfl (fun c hc => had c (by linarith)) (ε := d / 8)
      (by positivity)
    filter_upwards [h3] with n hn
    refine ⟨σ * (S' + 1 : ℝ), ?_, ?_⟩
    · rw [← ofReal_mul, ofReal_re, ← mul_assoc, hσ1]
      linarith
    · have h4 (i : Fin (k + q)) := had' (S' + 1 : ℝ) (by simp; linarith) i
      have h5 := (hn (S' + 1 : ℝ) (by simp)).2 0 (3 / 4 * d) (by positivity)
        (closedBall_subset_ball (by linarith)) fun i => by
          rw [sub_zero]
          refine lt_abs.2 (.inr ?_)
          linarith [h4 i]
      have h6 : ({i | Fin.append (0 : Fin k → ℂ) (as · (S' + 1 : ℝ)) i ∈ ball 0 (3 / 4 * d)} :
          Finset (Fin (k + q))).card = k + q := by
        rw [Finset.filter_true_of_mem fun i _ => mem_ball_zero_iff.2 (by linarith [h4 i])]
        simp
      rw [h6] at h5
      simpa using h5

open Classical in
include h hdir hn hα hb hT hν in
/-- **Trajectories near a cylinder** with a multiplicity are nearly holomorphic. -/
theorem HasThickLimit.exists_isFlatSection_core {d M : ℝ} (hd : 0 < d) (hdT : d + d / 8 < T.radius)
    (hM : 0 < M) (hm : ∀ c x : ℂ, |c.re| ≤ M + d / 8 → ‖x‖ ≤ d + d / 8 →
      currentWeight 𝒞 (T.flatBox ν (c, x)) = ({i | (0 : Fin k → ℂ) i = x} : Finset (Fin k)).card)
    (hp : ∀ x : ℝ × ℂ, x.2 ≠ 0 → ‖x.2‖ < T.radius →
      cylinderWeight p (0, T x) = 0 ∧ cylinderWeight m (0, T x) = 0) :
    ∃ K, 0 < K ∧ ∀ᶠ n in atTop, IsFlatSection K (r n) (Real.exp (-(√(r n) / K))) d k
      {c | |c.re| < M}
      (lineCoordinate he u v (fun t => z n (t + a n)) (T.flatBox ν) fun _ => orbitSpinor 1)
      (lineConnection he u (fun t => (z n (t + a n)).1) (T.flatBox ν) fun _ => orbitSpinor 1) := by
  obtain ⟨K, hK, h1⟩ := h.exists_isFlatSection hdir hn hα hb hT hν (d := d) (ε := d / 8)
    (by positivity) (by linarith) hdT
  have h2 := h1 {x | |x| < M} {x | |x| ≤ M + d / 8} k ?_ (fun x hx y hy => ?_) ?_ ?_
  · exact ⟨K, hK, h2⟩
  · have h3 : {x : ℝ | |x| < M} = ball 0 M := by
      ext x
      simp
    rw [h3]
    exact convex_ball 0 M
  · have h3 := mem_ball_iff_norm.1 hy
    have h4 := norm_le_norm_add_norm_sub' y x
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h4
    rw [mem_ofPred_eq] at hx ⊢
    linarith
  · refine h.eventually_forall_notMem hα.isContactForm (isClosed_le (by fun_prop) continuous_const)
      hdT (fun c x hc hx hxR => ?_) fun x hx hxR => ?_
    · rw [hm c x hc hxR, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      rw [← hi, Pi.zero_apply, norm_zero] at hx
      linarith
    · refine hp x (fun h4 => ?_) (hxR.trans_lt hdT)
      rw [h4, norm_zero] at hx
      linarith
  · have h3 := h.eventually_hasRootsNear hdir hn hα hT hν (Ω := {c : ℂ | |c.re| < M})
      (isOpen_lt (by fun_prop) continuous_const) (s := 0) (t := 0) (fun c hc => ?_) le_rfl
      (B := fun (_ : Fin k) _ => 0) (fun i => differentiableOn_const 0) (R := d + d / 8)
      (R' := d / 8) (κ := 1) (by positivity) hdT (by linarith) (fun i c hc => by simp; positivity)
      (fun c hc x hx => hm c x (hc.le.trans (by linarith)) hx) one_pos
      (fun i j => .inl fun _ _ => rfl) (ε := d / 8) (by positivity)
    · filter_upwards [h3] with n hn
      refine ⟨0, by simpa using hM, ?_⟩
      have h5 := (hn 0 (by simp)).2 0 (3 / 4 * d) (by positivity)
        (closedBall_subset_ball (by linarith)) fun i => by
          rw [sub_zero, norm_zero]
          refine lt_abs.2 (.inr ?_)
          linarith
      have h6 : ({i | (0 : ℂ) ∈ ball 0 (3 / 4 * d)} : Finset (Fin k)).card = k := by
        rw [Finset.filter_true_of_mem fun i _ => mem_ball_self (by positivity)]
        simp
      rw [h6] at h5
      simpa using h5
    · have h4 : c.re = 0 := by simpa using hc
      simpa [h4] using hM

end SeibergWitten.VortexPosition
