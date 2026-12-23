/-
The planes along the sheets of a curve as functions on a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetPlanes

/-!
# Planes along the sheets on a three-manifold

The planes along the sheets of a holomorphic curve are given in the coordinates of a tube about a
closed orbit. They do not depend on the choice of the coordinates, so they are functions on the
three-manifold. Where the sheets begin they are close to the planes of a normal section.

## Main definition

* `SeibergWitten.VortexEnd.HasEndPlanes`: these functions.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_endPlane`: **the planes at an end**.
-/

open Complex SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The planes along the sheets are periodic. -/
private theorem IsSheets.tubePlane_add {τ ν ς S ρ s : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets τ (ς * ν * τ) S a) (hς : ς = 1 ∨ ς = -1) (hs : S < ς * s) (t : ℝ) (z : ℂ) :
    tubePlane ρ (fun i b => a i (ς * b)) ν s (t + τ, z) =
      tubePlane ρ (fun i b => a i (ς * b)) ν s (t, z) := by
  have h0 : exp (ν * (t + τ : ℝ) * I) = exp (ν * t * I) * exp (ν * τ * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  have h1 : exp (-(ν * (t + τ : ℝ) * I)) = exp (-(ν * τ * I)) * exp (-(ν * t * I)) := by
    rw [exp_neg, h0, mul_inv, ← exp_neg, ← exp_neg, mul_comm]
  have h2 : exp (ν * τ * I) * exp (-(ν * τ * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  simp only [tubePlane, sheetSlope_comp_mul, h0, h1, mul_assoc (exp (-(ν * τ * I)))]
  congr 1
  rcases hς with rfl | rfl
  · have h3 := (ha.sheetSlope_add ρ (b := ⟨s, t⟩) (by simpa using hs) (exp (-(ν * t * I)) * z)).1
    have h4 : (⟨s, t⟩ : ℂ) + τ * I = ⟨s, t + τ⟩ := by apply Complex.ext <;> simp
    rw [h4] at h3
    simp only [ofReal_one, one_mul, ofReal_mul] at h3 ⊢
    rw [h3]
    linear_combination exp (ν * t * I) * sheetSlope ρ a ⟨s, t⟩ (exp (-(ν * t * I)) * z) * h2
  · have h3 := (ha.sheetSlope_add ρ (b := (-1 : ℝ) * ⟨s, t + τ⟩) (by simpa using hs)
      (exp (-(ν * τ * I)) * (exp (-(ν * t * I)) * z))).1
    have h4 : ((-1 : ℝ) : ℂ) * ⟨s, t + τ⟩ + τ * I = (-1 : ℝ) * ⟨s, t⟩ := by
      apply Complex.ext <;> simp
    have h5 : exp (-(((-1 : ℝ) * ν * τ : ℝ) * I)) = exp (ν * τ * I) := by
      congr 1
      push_cast
      ring
    rw [h4, h5, ← mul_assoc, h2, one_mul] at h3
    rw [h3]
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The planes along the sheets `a` in the tube `T` are functions on the three-manifold. They are
close to those of the cylinder at late times and, if `Q` holds, near the core. Where the sheets
begin, they are close to the planes `n` of the section `σ`. -/
def HasEndPlanes (T : LinearTube e) {m : ℕ} (a : Fin m → ℂ → ℂ) (ν ς S r : ℝ) (Q : Prop)
    (σ : ℝ → Y → ℍ[ℝ]) (n : ℝ → Y → Fin 3 → ℝ) : Prop :=
  ∃ K μ : ℝ, 0 < μ ∧ ∀ ρ, 1 ≤ ρ → ∃ N : ℝ → Y → Fin 3 → ℝ, (∀ t y, N t y ⬝ᵥ N t y ≤ 1) ∧
    ∀ s p, S < ς * s → ‖p.2‖ < T.radius →
      N s (T p) = tubePlane ρ (fun i b => a i (ς * b)) ν s p ∧
      ContinuousAt (fun q : ℝ × Y => N q.1 q.2) (s, T p) ∧
      ‖N s (T p) - ![-1, 0, 0]‖ ≤ K * Real.exp (-(μ * (ς * s))) ∧
      (Q → ‖N s (T p) - ![-1, 0, 0]‖ ≤ K * (‖p.2‖ + ρ⁻¹)) ∧
      (S + 1 / 5 ≤ ς * s → ς * s ≤ S + 7 / 2 → (Q → r ≤ ‖p.2‖) → 4 * ‖p.2‖ ≤ 3 * T.radius →
        ‖N s (T p) - n s (T p)‖ ≤ K * (‖σ s (T p)‖ + ρ⁻¹))

/-- The section matters in the tube only. -/
theorem HasEndPlanes.congr {T : LinearTube e} {m : ℕ} {a : Fin m → ℂ → ℂ} {ν ς S r : ℝ} {Q : Prop}
    {σ σ' : ℝ → Y → ℍ[ℝ]} {n : ℝ → Y → Fin 3 → ℝ} (h : HasEndPlanes T a ν ς S r Q σ n)
    (hσ : ∀ s p, 4 * ‖p.2‖ ≤ 3 * T.radius → σ s (T p) = σ' s (T p)) :
    HasEndPlanes T a ν ς S r Q σ' n := by
  obtain ⟨K, μ, hμ, h⟩ := h
  refine ⟨K, μ, hμ, fun ρ hρ => (h ρ hρ).imp fun N hN => ⟨hN.1, fun s p hs hp => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN.2 s p hs hp
  exact ⟨h1, h2, h3, h4, fun h6 h7 h8 h9 => hσ s p h9 ▸ h5 h6 h7 h8 h9⟩

variable [IsManifold (𝓡 3) ∞ Y] {T : LinearTube e} {ν ς S₀ : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
  (hς : ς = 1 ∨ ς = -1) (ha : IsSheets T.period (ς * ν * T.period) S₀ a)

include hς ha

/-- The planes along the sheets as functions on the three-manifold. -/
private theorem IsSheets.exists_plane
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n : ℝ → Y → Fin 3 → ℝ, (∀ s y, n s y ⬝ᵥ n s y ≤ 1) ∧ ∀ s p, S₀ < ς * s → ‖p.2‖ < T.radius →
      n s (T p) = tubePlane ρ (fun i b => a i (ς * b)) ν s p ∧
        ContinuousAt (fun q : ℝ × Y => n q.1 q.2) (s, T p) := by
  have h1 {s : ℝ} {p : ℝ × ℂ} (hs : S₀ < ς * s) (hp : ‖p.2‖ < T.radius) :=
    T.extend_apply (f := tubePlane ρ (fun i b => a i (ς * b)) ν s) (ha.tubePlane_add hς hs) hp
  set n : ℝ → Y → Fin 3 → ℝ := fun s => T.extend (tubePlane ρ (fun i b => a i (ς * b)) ν s)
  refine ⟨n, fun s y => ?_, fun s p hs hp => ⟨h1 hs hp, continuousAt_path (F := n) he hp ?_⟩⟩
  · simp only [n, LinearTube.extend]
    split_ifs with h
    · exact (dotProduct_slopePlane_self _).le
    · simp
  · refine (ha.continuousAt_tube (ν := ν) (p := p) hρ hs).1.congr ?_
    have h2 : ContinuousAt (fun q : ℝ × ℝ × ℂ => ς * q.1) (s, p) := by fun_prop
    filter_upwards [h2.eventually_const_lt hs, continuousAt_snd.eventually (T.eventually_lt hp)]
      with q hq hq' using (h1 hq hq').symm

variable [CompactSpace Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hu hu0 hv hv1 hT hν

/-- The planes of a section where the sheets begin: between two times they differ from those
along the sheets at most by a multiple of the distance from the sheets. -/
private theorem IsSheets.exists_norm_sub_tubePlane_le_of_zeros : ∃ S₁, S₀ ≤ S₁ ∧
    ∀ {S S' r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {n : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}, S₁ ≤ S →
      IsNormalSection he u (fun _ => v) Ω σ P B →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => n p.1 p.2) →
      (∀ t y, n t y ⬝ᵥ n t y ≤ 1) → 0 < d → (∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
        imQ (v y) * w = w * imQ (direction he u y) →
          ‖normalVector e σ t y w * imQ (n t y) - imQ (v y) * normalVector e σ t y w‖ ≤
            C * ‖σ t y‖ * ‖w‖) →
      (∀ s p, S < ς * s → ς * s < S' → r < ‖p.2‖ → 2 * ‖p.2‖ < T.radius → (s, T p) ∈ Ω) →
      (∀ s p, S < ς * s → 2 * ‖p.2‖ < T.radius → (s, T p) ∈ Ω →
        (σ s (T p) = 0 ↔ ∃ j, exp (-(ν * p.1 * I)) * p.2 = a j (ς * ⟨s, p.1⟩))) →
      (∀ s p, S < ς * s → ς * s < S' → (‖p.2‖ = r ∨ T.radius ≤ 2 * ‖p.2‖ ∧
        4 * ‖p.2‖ ≤ 3 * T.radius) → σ s (T p) ≠ 0) → ∀ t t', S < t → t' < S' →
      ∃ K, ∀ ρ, 1 ≤ ρ → ∀ s p, t ≤ ς * s → ς * s ≤ t' → r ≤ ‖p.2‖ → 4 * ‖p.2‖ ≤ 3 * T.radius →
        ‖n s (T p) - tubePlane ρ (fun i b => a i (ς * b)) ν s p‖ ≤ K * (‖σ s (T p)‖ + ρ⁻¹) := by
  obtain ⟨S₁, hS₁, h1⟩ := ha.exists_norm_sub_tubePlane_le hu hu0 hv hv1 hT hν
  refine ⟨S₁, hS₁, fun {S S' r d σ P B n Ω} hS hσ hn hn1 hd hm hΩ h0 h2 t t' ht ht' => ?_⟩
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  have hr := T.radius_pos
  set E : Set (ℝ × ℝ × ℂ) := (Set.Icc (-(|t| + |t'|)) (|t| + |t'|) ×ˢ Set.Icc 0 T.period ×ˢ
    Metric.closedBall 0 T.radius) ∩ {q | t ≤ ς * q.1 ∧ ς * q.1 ≤ t' ∧ r ≤ ‖q.2.2‖ ∧
      4 * ‖q.2.2‖ ≤ 3 * T.radius} with hE
  have hEc : IsCompact E := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).inter_right
      (.and (isClosed_le ?_ ?_) (.and (isClosed_le ?_ ?_) (.and (isClosed_le ?_ ?_)
        (isClosed_le ?_ ?_)))) <;> fun_prop
  have hE' (q : ℝ × ℝ × ℂ) (hq : q ∈ E) : S₁ < ς * q.1 ∧ ‖q.2.2‖ < T.radius ∧
      (σ q.1 (T q.2) = 0 → ∀ᶠ x in 𝓝 q, (x.1, T x.2) ∈ Ω ∧ (σ x.1 (T x.2) = 0 ↔
        ∃ j, exp (-(ν * x.2.1 * I)) * x.2.2 = a j (ς * ⟨x.1, x.2.1⟩))) := by
    obtain ⟨-, h3, h4, h5, h6⟩ := hq
    refine ⟨by linarith, by linarith, fun h7 => ?_⟩
    have h8 (h : ‖q.2.2‖ = r ∨ T.radius ≤ 2 * ‖q.2.2‖ ∧ 4 * ‖q.2.2‖ ≤ 3 * T.radius) :=
      h2 q.1 q.2 (by linarith) (by linarith) h h7
    have h9 : r < ‖q.2.2‖ := lt_of_le_of_ne h5 fun h => h8 (.inl h.symm)
    have h10 : 2 * ‖q.2.2‖ < T.radius := lt_of_not_ge fun h => h8 (.inr ⟨h, h6⟩)
    have h11 : ContinuousAt (fun x : ℝ × ℝ × ℂ => ς * x.1) q := by fun_prop
    have h12 : ContinuousAt (fun x : ℝ × ℝ × ℂ => ‖x.2.2‖) q := by fun_prop
    filter_upwards [h11.eventually_const_lt (by linarith : S < ς * q.1),
      h11.eventually_lt_const (by linarith : ς * q.1 < S'), h12.eventually_const_lt h9,
      h12.eventually_lt_const (by linarith : ‖q.2.2‖ < T.radius / 2)] with x h13 h14 h15 h16
    have h17 := hΩ x.1 x.2 h13 h14 h15 (by linarith)
    exact ⟨h17, h0 x.1 x.2 h13 (by linarith) h17⟩
  obtain ⟨K, hK⟩ := h1 hσ hn hn1 hd hm hEc hE'
  refine ⟨K, fun ρ hρ s p h3 h4 h5 h6 => ?_⟩
  have hp : ‖p.2‖ < T.radius := by linarith
  -- the same point of the three-manifold with a coordinate in a compact set
  have h7 : Function.Periodic (fun x => (T (x, p.2),
      tubePlane ρ (fun i b => a i (ς * b)) ν s (x, p.2))) T.period := fun x =>
    Prod.ext ((T.eq_iff (x + T.period, p.2) (x, p.2) hp hp).2 ⟨rfl, -1, by simp⟩)
      (ha.tubePlane_add hς (by linarith) x p.2)
  obtain ⟨x, hx, h8⟩ := h7.exists_mem_Ico₀ T.period_pos p.1
  obtain ⟨h8, h9⟩ := Prod.ext_iff.1 h8
  have h10 : |s| ≤ |t| + |t'| := by
    have h10 : |s| = |ς * s| := by rw [abs_mul, hς1, one_mul]
    rw [h10]
    exact abs_le.2 ⟨by linarith [neg_abs_le t, abs_nonneg t'],
      by linarith [le_abs_self t', abs_nonneg t]⟩
  have h11 := hK ρ hρ (s, x, p.2) ⟨⟨abs_le.1 h10, Set.Ico_subset_Icc_self hx,
    by simpa using hp.le⟩, h3, h4, h5, h6⟩
  dsimp only at h8 h9 h11
  rwa [← h8, ← h9] at h11

/-- **The planes at an end.** They are close to those of the cylinder at late times and near a sheet
that is zero, and to those of a section where the sheets begin. -/
theorem IsSheets.exists_endPlane (Q : Prop) : ∃ S₁, S₀ ≤ S₁ ∧
    ∀ {S r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {n : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}, S₁ ≤ S →
      IsNormalSection he u (fun _ => v) Ω σ P B →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => n p.1 p.2) →
      (∀ t y, n t y ⬝ᵥ n t y ≤ 1) → 0 < d → (∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
        imQ (v y) * w = w * imQ (direction he u y) →
          ‖normalVector e σ t y w * imQ (n t y) - imQ (v y) * normalVector e σ t y w‖ ≤
            C * ‖σ t y‖ * ‖w‖) → (Q → ∃ j, ∀ b : ℂ, S < b.re → a j b = 0) →
      (∀ s p, S < ς * s → ς * s < S + 4 → (Q → r < ‖p.2‖) → 2 * ‖p.2‖ < T.radius →
        (s, T p) ∈ Ω) →
      (∀ s p, S < ς * s → 2 * ‖p.2‖ < T.radius → (s, T p) ∈ Ω →
        (σ s (T p) = 0 ↔ ∃ j, exp (-(ν * p.1 * I)) * p.2 = a j (ς * ⟨s, p.1⟩))) →
      (∀ s p, S < ς * s → ς * s < S + 4 → (Q ∧ ‖p.2‖ = r ∨ T.radius ≤ 2 * ‖p.2‖ ∧
        4 * ‖p.2‖ ≤ 3 * T.radius) → σ s (T p) ≠ 0) →
      HasEndPlanes T a ν ς S r Q σ n := by
  classical
  have hς1 : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
  obtain ⟨S₁, hS₁, h1⟩ := ha.exists_norm_sub_tubePlane_le_of_zeros hς hu hu0 hv hv1 hT hν
  obtain ⟨C₂, S₂, hS₂, hC₂, h2⟩ := ha.exists_norm_tubePlane_sub_le T.period_pos hς1
  obtain ⟨μ, C₃, S₃, hS₃, hμ, hC₃, h3⟩ := ha.exists_norm_tubePlane_sub_le_exp T.period_pos hς1
  refine ⟨max S₁ (max S₂ S₃), hS₁.trans (le_max_left _ _),
    fun {S r d σ P B n Ω} hS hσ hn hn1 hd hm h0 hΩ hσ0 hσ1 => ?_⟩
  obtain ⟨hS1, hS23⟩ := max_le_iff.1 hS
  obtain ⟨hS2, hS3⟩ := max_le_iff.1 hS23
  have h4 (p : ℝ × ℂ) (h : ‖p.2‖ = if Q then r else -1) : Q ∧ ‖p.2‖ = r := by
    split_ifs at h with hQ
    · exact ⟨hQ, h⟩
    · linarith [norm_nonneg p.2]
  obtain ⟨K, hK⟩ := h1 (r := if Q then r else -1) (S' := S + 4) hS1 hσ hn hn1 hd hm
    (fun s p hs hs' hp hp' => hΩ s p hs hs' (fun hQ => by rwa [if_pos hQ] at hp) hp') hσ0
    (fun s p hs hs' h => hσ1 s p hs hs' (h.imp_left (h4 p))) (S + 1 / 5) (S + 7 / 2)
    (by linarith) (by linarith)
  refine ⟨|K| + C₂ + C₃, μ, hμ, fun ρ hρ => ?_⟩
  obtain ⟨N, hN1, hN⟩ := ha.exists_plane hς he (zero_lt_one.trans_le hρ)
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  refine ⟨N, hN1, fun s p hs hp => ?_⟩
  obtain ⟨h5, h6⟩ := hN s p (hS₁.trans_lt (hS1.trans_lt hs)) hp
  refine ⟨h5, h6, ?_, fun hQ => ?_, fun hs1 hs2 hr hp' => ?_⟩ <;> rw [h5]
  · exact (h3 (hS3.trans_lt hs)).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg K]) (Real.exp_pos _).le)
  · obtain ⟨j, hj⟩ := h0 hQ
    -- the sheet is zero from the beginning
    have h7 : Set.EqOn (a j) 0 {b | S₀ < b.re} := by
      refine ((ha.differentiableOn j).analyticOnNhd
        (isOpen_lt continuous_const continuous_re)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_halfSpace_re_gt S₀).isPreconnected (z₀ := (S + 1 : ℝ)) ?_ ?_
      · simpa using (hS₁.trans hS1).trans_lt (lt_add_one S)
      · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
          (show S < ((S + 1 : ℝ) : ℂ).re by simp)] with b hb using hj b hb
    exact (h2 hρ (by linarith) fun b hb => h7 (hS₂.trans_lt hb)).trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg K]) (by positivity))
  · rw [norm_sub_rev]
    refine (hK ρ hρ s p hs1 hs2 ?_ hp').trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self K]) (by positivity))
    split_ifs with hQ
    · exact hr hQ
    · linarith [norm_nonneg p.2]

end SeibergWitten.VortexEnd
