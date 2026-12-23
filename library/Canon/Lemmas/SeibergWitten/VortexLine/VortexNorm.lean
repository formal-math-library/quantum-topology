/-
The length of the spinors of pairs near vortices.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Lemmas.SeibergWitten.VortexLine.Framed
import Canon.Lemmas.SeibergWitten.VortexLine.VortexModel
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# The length of spinors near vortices

## Main results

* `SeibergWitten.VortexLine.IsNear.norm_alphaPath_sub_le`: the part `α` of the spinor.
* `SeibergWitten.VortexLine.exists_hasVortexNorm`: it has the length of the vortices.
* `SeibergWitten.VortexLine.exists_eq_of_hasVortexNorm`: this length determines the degrees.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open Filter
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten

/-- The part `α` of a spinor near one with `v ψ = ψ n`. -/
theorem LargeField.norm_alphaPart_sub_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {φ ψ : ℍ[ℝ]} (h : imQ v * ψ = ψ * imQ n) : ‖alphaPart v n φ - ψ‖ ≤ ‖φ - ψ‖ := by
  have h1 : alphaPart v n φ - ψ = (1 / 2 : ℝ) • ((φ - ψ) - imQ v * (φ - ψ) * imQ n) := by
    have h2 : imQ v * ψ * imQ n = -ψ := by
      rw [h, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg, mul_one]
    rw [alphaPart, mul_sub, sub_mul, h2]
    module
  rw [h1, norm_smul]
  have h3 : ‖imQ v * (φ - ψ) * imQ n‖ = ‖φ - ψ‖ := by
    rw [norm_mul, norm_mul, norm_imQ hv, norm_imQ hn, one_mul, mul_one]
  have h4 := norm_sub_le (φ - ψ) (imQ v * (φ - ψ) * imQ n)
  rw [h3] at h4
  rw [Real.norm_of_nonneg (by norm_num)]
  linarith

namespace VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e}

/-- A point of a tube at distance at least `s` from the orbit is in no smaller tube. -/
theorem notMem_image (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius)
    ((T j).image (T j).radius)) {i : ι} {p : ℝ × ℂ} (hp : ‖p.2‖ < (T i).radius) {s : ι → ℝ}
    (hs : ∀ j, s j ≤ (T j).radius) (hi : s i ≤ ‖p.2‖) (j : ι) : T i p ∉ (T j).image (s j) := by
  rintro ⟨p', hp', h⟩
  obtain rfl | hij := eq_or_ne i j
  · have h1 := ((T i).eq_iff p' p (lt_of_lt_of_le hp' (hs i)) hp).1 h
    rw [← h1.1] at hi
    exact (lt_of_lt_of_le hp' hi).false
  · exact Set.disjoint_left.1 (hd hij) ⟨p, hp, rfl⟩ ⟨p', lt_of_lt_of_le hp' (hs j), h⟩

/-- Points off the smaller tubes are on no orbit. -/
theorem notMem_iUnion_orbit [IsManifold (𝓡 3) ∞ Y] {y : Y}
    (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) : y ∉ ⋃ i, (T i).orbit := fun h => by
  obtain ⟨i, p, hp, rfl⟩ := Set.mem_iUnion.1 h
  refine hy i ⟨p, ?_, rfl⟩
  have := (T i).radius_pos
  rw [Set.mem_ofPred_eq, (hp : p.2 = 0), norm_zero]
  positivity

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ δ : ℝ} {g : ℕ → ℂ → ℝ}
  {x : MonopoleFloer.Field Y} [Finite ι]

omit [Finite ι] in
/-- **The part `α` of pairs near vortices** is near that of the vortices. -/
theorem IsNear.norm_alphaPath_sub_le {q α : ι → ℂ → ℂ} {ρ : ℝ} {w : MonopoleFloer.Field Y}
    (hw : IsNear T κ q α x δ ρ w) (hκ : 0 < κ) (hρ : 0 < ρ) (hu : ∀ y, u y ≠ 0)
    (hv : ∀ y, v y ⬝ᵥ v y = 1) (hT : ∀ i, (T i).IsAdapted he u v b) :
    (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 3 →
      ‖((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) (T i p) -
        orbitSpinor (α i (ρ * p.2))‖ ≤ δ / √(2 * κ)) ∧
    ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) →
      imQ (v y) * x.2 y = x.2 y * imQ (direction he u y) →
      ‖((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) y - x.2 y‖ ≤ δ / √(2 * κ) := by
  have h2κ : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  have hs : √(2 * κ * ρ ^ 2) = ρ * √(2 * κ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ.le, mul_comm]
  have hs0 : 0 < ρ * √(2 * κ) := by positivity
  -- dividing by the size of the spinors
  have key {y : Y} {ψ : ℍ[ℝ]} (h1 : imQ (v y) * ψ = ψ * imQ (direction he u y))
      (h2 : ‖w.2 y - (ρ * √(2 * κ)) • ψ‖ ≤ δ * ρ) :
      ‖((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) y - ψ‖ ≤ δ / √(2 * κ) := by
    have h3 := norm_alphaPart_sub_le (hv y) (dotProduct_direction_self he u (hu y)) (φ := w.2 y)
      (ψ := (ρ * √(2 * κ)) • ψ) (by rw [mul_smul_comm, smul_mul_assoc, h1])
    have h4 : ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) y - ψ =
        (ρ * √(2 * κ))⁻¹ •
          (alphaPart (v y) (direction he u y) (w.2 y) - (ρ * √(2 * κ)) • ψ) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, hs]
      rfl
    rw [h4, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_iff₀ hs0]
    refine (h3.trans h2).trans_eq ?_
    field_simp
  refine ⟨fun i p hp => key ?_ ?_, fun y hy h => key h (hw.norm_vacuum_le y hy).2⟩
  · have hp' : ‖p.2‖ < (T i).radius := by
      linarith [(T i).radius_pos]
    rw [(hT i).field_eq p hp', (hT i).direction_eq p hp', imQ_mul_orbitSpinor]
  · refine le_trans (le_of_eq (congrArg norm ?_))
      ((WithLp.norm_snd_le _ _).trans (hw.norm_sub_le i p hp))
    refine congrArg (w.2 (T i p) - ·) ?_
    rw [smul_orbitSpinor, ofReal_mul]
    rfl

/-- **The length of the spinors of pairs near vortices** is that of the vortices. -/
theorem exists_hasVortexNorm (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d)) (m : ι → ℕ)
    (hu : ∀ y, u y ≠ 0) (hv : ∀ y, v y ⬝ᵥ v y = 1) (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hx : IsVacuum he u v (⋃ i, (T i).orbit) x) (hδ : 0 < δ) : ∃ δ' ρ₀ : ℝ, 0 < δ' ∧ ∀ ρ, ρ₀ ≤ ρ →
      ∀ w, IsNear T κ (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) x δ' ρ w →
      HasVortexNorm T g m δ ρ ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) ∧
      ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) →
        1 - δ ≤ ‖((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) y‖ := by
  have h2κ : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  choose C hC using fun i =>
    (isFramed_pow hκ (hg (m i)).contDiff (hg (m i)).isVortex).exists_norm_mul_le
  obtain ⟨K, hK⟩ := (Set.finite_range fun i => C i / ((T i).radius / 3)).bddAbove
  refine ⟨δ / 2 * √(2 * κ), max 1 (2 * K / δ), by positivity, fun ρ hρ w hw => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hwα := hw.norm_alphaPath_sub_le hκ hρ0 hu hv hT
  rw [mul_div_cancel_right₀ _ h2κ.ne'] at hwα
  have hoff {y : Y} (hy : ∀ i, y ∉ (T i).image ((T i).radius / 4)) :
      |‖((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) y‖ - 1| ≤ δ / 2 := by
    have h1 := notMem_iUnion_orbit hy
    have h2 := (abs_norm_sub_norm_le _ _).trans (hwα.2 y hy (hx.imQ_mul y h1))
    rwa [hx.norm_eq_one y h1] at h2
  refine ⟨fun i p hp => ?_, fun y hy => by linarith [(abs_le.1 (hoff hy)).1]⟩
  have hprof : ‖(ρ * p.2) ^ m i * (Real.exp (g (m i) (ρ * p.2)) : ℂ)‖ =
      (ρ * ‖p.2‖) ^ m i * Real.exp (g (m i) (ρ * p.2)) := by
    rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← hprof]
  obtain h3 | h3 := lt_or_ge ‖p.2‖ ((T i).radius / 3)
  · have h5 := (abs_norm_sub_norm_le _ _).trans (hwα.1 i p h3)
    rw [norm_orbitSpinor] at h5
    linarith
  · have h4 := hoff (notMem_image hd hp (s := fun j => (T j).radius / 4)
      (fun j => by have := (T j).radius_pos; linarith)
      (by have := (T i).radius_pos; linarith))
    have h5 : |1 - ‖(ρ * p.2) ^ m i * (Real.exp (g (m i) (ρ * p.2)) : ℂ)‖| ≤ δ / 2 := by
      have h6 := (hg (m i)).isVortex.norm_le_one (ρ * p.2)
      have h7 := (hC i (ρ * p.2)).2.2
      rw [abs_of_nonneg (sub_nonneg.2 h6)]
      have h8 := hK ⟨i, rfl⟩
      have h9 := (T i).radius_pos
      rw [div_le_iff₀ (by positivity)] at h8
      have h10 : K ≤ δ / 2 * ρ := by
        have := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hρ)
        linarith
      rw [norm_mul (ρ : ℂ), norm_real, Real.norm_of_nonneg hρ0.le] at h7
      refine le_of_mul_le_mul_right ?_ (show 0 < ρ * ((T i).radius / 3) by positivity)
      calc _ ≤ (1 - ‖(ρ * p.2) ^ m i * (Real.exp (g (m i) (ρ * p.2)) : ℂ)‖) * (ρ * ‖p.2‖) :=
            mul_le_mul_of_nonneg_left (by gcongr) (sub_nonneg.2 h6)
        _ ≤ K * ((T i).radius / 3) := h7.trans h8
        _ ≤ δ / 2 * ρ * ((T i).radius / 3) := by gcongr
        _ = _ := by ring
    have := abs_add_le (‖((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) (T i p)‖ - 1)
      (1 - ‖(ρ * p.2) ^ m i * (Real.exp (g (m i) (ρ * p.2)) : ℂ)‖)
    rw [sub_add_sub_cancel] at this
    linarith

omit [IsManifold (𝓡 3) ∞ Y] [Finite ι] in
/-- Radial vortices of different degrees have different lengths. -/
theorem exists_profile_ne (hg : ∀ d, IsRadialVortex κ d (g d)) {d d' : ℕ} (h : d < d') :
    ∃ s : ℝ, 0 < s ∧ s ^ d * Real.exp (g d s) ≠ s ^ d' * Real.exp (g d' s) := by
  by_contra! h1
  have h2 : Tendsto (fun s : ℝ => s ^ (d' - d) * Real.exp (g d' s - g d s)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun s : ℝ => s ^ (d' - d) * Real.exp (g d' s - g d s) :=
      (continuous_pow _).mul (Real.continuous_exp.comp
        (((hg d').contDiff.continuous.comp continuous_ofReal).sub
          ((hg d).contDiff.continuous.comp continuous_ofReal)))
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [zero_pow (Nat.sub_ne_zero_of_lt h), zero_mul] at h4
  refine one_ne_zero (tendsto_nhds_unique (f := fun _ : ℝ => (1 : ℝ)) (l := 𝓝[>] 0)
    tendsto_const_nhds (h2.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h3 := h1 s hs
  have h4 : s ^ d' = s ^ d * s ^ (d' - d) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
  rw [h4, mul_assoc] at h3
  have h5 := mul_left_cancel₀ (pow_ne_zero d (ne_of_gt hs)) h3
  rw [Real.exp_sub, mul_div_assoc', ← h5, div_self (Real.exp_ne_zero _)]

omit [IsManifold (𝓡 3) ∞ Y] in
variable (T) in
/-- **The degrees are determined** by the length of the spinors. -/
theorem exists_eq_of_hasVortexNorm (hg : ∀ d, IsRadialVortex κ d (g d)) (N : ℕ) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ (α : Y → ℍ[ℝ]) (d d' : ι → ℕ),
      (∀ i, d i ≤ N ∧ d' i ≤ N) → HasVortexNorm T g d δ ρ α → HasVortexNorm T g d' δ ρ α →
        d = d' := by
  have h1 (a : Fin (N + 1) × Fin (N + 1)) : ∃ s δ : ℝ, 0 < s ∧ 0 < δ ∧ (a.1 ≠ a.2 →
      2 * δ < |s ^ (a.1 : ℕ) * Real.exp (g a.1 s) - s ^ (a.2 : ℕ) * Real.exp (g a.2 s)|) := by
    have h2 {d d' : ℕ} (h : d < d') : ∃ s δ : ℝ, 0 < s ∧ 0 < δ ∧
        2 * δ < |s ^ d * Real.exp (g d s) - s ^ d' * Real.exp (g d' s)| := by
      obtain ⟨s, hs, h⟩ := exists_profile_ne hg h
      have h3 := abs_pos.2 (sub_ne_zero.2 h)
      exact ⟨s, _, hs, div_pos h3 four_pos, by linarith⟩
    obtain h3 | h3 | h3 := lt_trichotomy (a.1 : ℕ) a.2
    · obtain ⟨s, δ, hs, hδ, h⟩ := h2 h3
      exact ⟨s, δ, hs, hδ, fun _ => h⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h => absurd (Fin.ext h3) h⟩
    · obtain ⟨s, δ, hs, hδ, h⟩ := h2 h3
      exact ⟨s, δ, hs, hδ, fun _ => by rwa [abs_sub_comm]⟩
  choose s δ hs hδ h using h1
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min δ
  obtain ⟨R, hR⟩ := (Set.finite_range fun a : ι × Fin (N + 1) × Fin (N + 1) =>
    s a.2 / (T a.1).radius).bddAbove
  refine ⟨δ a₀, max 1 (R + 1), hδ a₀, fun ρ hρ α d d' hN hd hd' => funext fun i => ?_⟩
  by_contra hne
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_left _ _).trans hρ)
  set a : Fin (N + 1) × Fin (N + 1) :=
    (⟨d i, by have := hN i; omega⟩, ⟨d' i, by have := hN i; omega⟩) with ha
  have h2 := h a fun h => hne (congrArg Fin.val h)
  have h3 : s a / (T i).radius < ρ :=
    (hR ⟨(i, a), rfl⟩).trans_lt (by linarith [(le_max_right 1 (R + 1)).trans hρ])
  have h4 : ‖((0 : ℝ), ((s a / ρ : ℝ) : ℂ)).2‖ < (T i).radius := by
    rw [norm_real, Real.norm_of_nonneg (div_pos (hs a) hρ0).le, div_lt_iff₀ hρ0]
    rwa [div_lt_iff₀ (T i).radius_pos, mul_comm] at h3
  have h5 := hd i _ h4
  have h6 := hd' i _ h4
  have h7 : ρ * (s a / ρ) = s a := mul_div_cancel₀ _ hρ0.ne'
  rw [norm_real, Real.norm_of_nonneg (div_pos (hs a) hρ0).le, h7, ← ofReal_mul, h7] at h5 h6
  have h8 := ha₀ a
  have h9 := abs_sub_le (s a ^ d i * Real.exp (g (d i) (s a))) ‖α (T i (0, ((s a / ρ : ℝ) : ℂ)))‖
    (s a ^ d' i * Real.exp (g (d' i) (s a)))
  rw [abs_sub_comm] at h5
  linarith

end VortexLine

end SeibergWitten
