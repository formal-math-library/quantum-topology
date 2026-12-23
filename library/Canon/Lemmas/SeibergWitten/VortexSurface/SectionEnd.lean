/-
Sections of the spinor line bundle at the ends of a current.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionQuotient

/-!
# Sections at the ends

At an end where a current is given by polynomials in the tubes about closed orbits, a section with
zeros on these orbits extends to one with zeros on the current.

## Main results

* `SeibergWitten.VortexSurface.exists_eq_tube`: functions with given values in the tubes.
* `SeibergWitten.VortexSurface.IsMovingSectionAt.of_phase`: sections in a tube, up to a phase.
* `SeibergWitten.VortexSurface.exists_isSectionAt_end`: the section at the end.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*}
  {T : ι → LinearTube e}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A function with given values in disjoint tubes. -/
theorem exists_eq_tube {W : Type*} [Zero W]
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {r : ι → ℝ} (hr : ∀ i, r i ≤ (T i).radius) {f : ι → ℝ × ℂ → W}
    (hf : ∀ i t z, f i (t + (T i).period, z) = f i (t, z)) (g : Y → W) :
    ∃ F : Y → W, (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < r i → F (T i p) = f i p) ∧
      ∀ y, (∀ i, y ∉ (T i).image (r i)) → F y = g y := by
  classical
  refine ⟨fun y => if h : ∃ i, y ∈ (T i).image (r i) then (T h.choose).extend (f h.choose) y
    else g y, fun i p hp => ?_, fun y hy => dif_neg (not_exists.2 hy)⟩
  have h : ∃ j, T i p ∈ (T j).image (r j) := ⟨i, p, hp, rfl⟩
  have h1 : h.choose = i := by
    by_contra h2
    exact disjoint_left.1 (hd h2) (image_mono (fun q hq => lt_of_lt_of_le hq (hr _)) h.choose_spec)
      ⟨p, hp.trans_le (hr i), rfl⟩
  refine (dif_pos h).trans ?_
  rw [h1, (T i).extend_apply (hf i) (hp.trans_le (hr i))]

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {σ τ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
  {k : ι → ℕ} {C : Set (ℝ × Y)}

/-- The conditions on sections are local. -/
theorem IsMovingSectionAt.congr {v : ℝ → Y → Fin 3 → ℝ} (h : IsMovingSectionAt he u T k C v σ p)
    (h' : ∀ᶠ q in 𝓝 p, τ q.1 q.2 = σ q.1 q.2) : IsMovingSectionAt he u T k C v τ p := by
  have h1 : ∀ᶠ q in 𝓝 p, ∀ a, pathDeriv e τ q.1 q.2 a = pathDeriv e σ q.1 q.2 a :=
    (eventually_eventually_nhds.2 h').mono fun q hq a => congrFun (pathDeriv_congr hq) a
  refine ⟨?_, ?_, ?_, ?_, fun hp => ?_, fun i t hk ht => ?_⟩
  · filter_upwards [h.eventually_contMDiffAt, eventually_eventually_nhds.2 h'] with q h2 h3
      using h2.congr_of_eventuallyEq h3
  · filter_upwards [h.eventually_imQ_mul, h'] with q h2 h3
    rwa [h3]
  · filter_upwards [h.eventually_eq_zero_iff, h'] with q h2 h3
    rwa [h3]
  · filter_upwards [h.eventually_defect, h1] with q h2 h3 h4 a
    rw [defect, h3, h3]
    exact h2 h4 a
  · obtain ⟨a, ha⟩ := h.exists_ne_zero hp
    exact ⟨a, by rwa [h1.self_of_nhds]⟩
  · obtain ⟨f, h2, h3⟩ := h.exists_eq i t hk ht
    obtain ⟨r, y⟩ := p
    obtain rfl : y = T i (t, 0) := ht
    refine ⟨f, h2, ?_⟩
    have h4 := (contMDiffAt_tube (T i) (q := (r, t, 0))
      (by simpa using (T i).radius_pos)).continuousAt
    filter_upwards [h3, h4.eventually h'] with q h5 h6 using ⟨h5.1, h6.trans h5.2⟩

/-- The conditions on sections see the field and the surface near the point only. -/
theorem IsMovingSectionAt.congr_field {v : ℝ → Y → Fin 3 → ℝ}
    (h : IsMovingSectionAt he u T k C v σ p) {v' : ℝ → Y → Fin 3 → ℝ} {C' : Set (ℝ × Y)}
    (h' : ∀ᶠ q in 𝓝 p, v' q.1 q.2 = v q.1 q.2 ∧ (q ∈ C' ↔ q ∈ C)) :
    IsMovingSectionAt he u T k C' v' σ p := by
  refine ⟨h.eventually_contMDiffAt, ?_, ?_, ?_, fun hp =>
    h.exists_ne_zero (h'.self_of_nhds.2.1 hp), h.exists_eq⟩
  · filter_upwards [h.eventually_imQ_mul, h'] with q h1 h2
    rwa [h2.1]
  · filter_upwards [h.eventually_eq_zero_iff, h'] with q h1 h2
    rwa [h2.2]
  · filter_upwards [h.eventually_defect, h'] with q h1 h2 h3 a
    rw [defect, h2.1]
    exact h1 (h2.2.1 h3) a

/-- Sections without zeros. -/
theorem isMovingSectionAt_of_ne_zero [T2Space Y] [Finite ι] {v : ℝ → Y → Fin 3 → ℝ}
    (h : ∀ᶠ q in 𝓝 p,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => σ q.1 q.2) q ∧
      imQ (v q.1 q.2) * σ q.1 q.2 = σ q.1 q.2 * imQ (direction he u q.2) ∧ q ∉ C)
    (h0 : σ p.1 p.2 ≠ 0) (hp : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) :
    IsMovingSectionAt he u T k C v σ p := by
  refine ⟨h.mono fun q hq => hq.1, h.mono fun q hq => hq.2.1, ?_, h.mono fun q hq h1 =>
    absurd h1 hq.2.2, fun h1 => absurd h1 h.self_of_nhds.2.2,
    fun i t hk ht => absurd ht (hp i t hk)⟩
  filter_upwards [h, h.self_of_nhds.1.continuousAt.eventually_ne h0, eventually_notMem_core hp]
    with q h1 h2 h3
  exact iff_of_false h2 fun h4 => h4.elim h1.2.2 fun ⟨i, t, hk, ht⟩ => h3 i t hk ht

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hn hn1

/-- **Sections in a tube**, up to a phase that turns along the orbit. -/
theorem IsMovingSectionAt.of_phase {v : ℝ → Y → Fin 3 → ℝ}
    (hT : ∀ i t p, ‖p.2‖ < (T i).radius →
      v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
    {i : ι} {P : ℝ → ℝ × ℂ → ℂ} {s : ℝ} {p : ℝ × ℂ}
    (h : IsMovingSectionAt he u T k C v (fun s => (T i).extend fun q => orbitSpinor (P s q))
      (s, T i p)) (hP : ∀ s t z, P s (t + (T i).period, z) = P s (t, z)) {r : ℝ}
    (hr : r ≤ (T i).radius) (hp : ‖p.2‖ < r) {d : ℤ} (hσ : ∀ᶠ s in 𝓝 s, ∀ p : ℝ × ℂ, ‖p.2‖ < r →
      σ s (T i p) = orbitSpinor (exp (2 * Real.pi * I * d * p.1 / (T i).period) * P s p)) :
    IsMovingSectionAt he u T k C v σ (s, T i p) := by
  have hp' := hp.trans_le hr
  set a : Y → ℂ := (T i).extend fun q => exp (2 * Real.pi * I * d * q.1 / (T i).period)
  have ha (q : ℝ × ℂ) (hq : ‖q.2‖ < (T i).radius) :
      a (T i q) = exp (2 * Real.pi * I * d * q.1 / (T i).period) :=
    (T i).extend_apply (fun t z => phase_add _ _ (T i).period_pos.ne') hq
  refine (h.spinorSMul hn hn1 hT (a := fun _ => a) ?_ ?_).congr ?_
  · filter_upwards [continuousAt_snd.eventually_mem (((T i).isOpen_image he le_rfl).mem_nhds
      ⟨p, hp', rfl⟩)] with ⟨s', y⟩ ⟨q, hq, (h : T i q = y)⟩
    subst h
    have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ a (T i q) := LinearTube.contMDiffAt_of_comp he hq
      (((contDiff_phase d (T i).period).comp contDiff_fst).contDiffAt.congr_of_eventuallyEq
        ((LinearTube.eventually_lt hq).mono ha))
    exact h1.comp (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (s', T i q) contMDiffAt_snd
  · dsimp only
    rw [ha p hp']
    exact exp_ne_zero _
  · filter_upwards [continuousAt_snd.eventually_mem (((T i).isOpen_image he hr).mem_nhds
      ⟨p, hp, rfl⟩), continuousAt_fst.eventually hσ] with ⟨s', y⟩ ⟨q, hq, (h : T i q = y)⟩ h1
    subst h
    have hq' : ‖q.2‖ < (T i).radius := lt_of_lt_of_le hq hr
    dsimp only
    rw [(T i).extend_apply (fun t z => by rw [hP]) hq', (hT i s' q hq').2, spinorSMul_orbitSpinor,
      ha q hq', h1 q hq]

variable [T2Space Y] [Finite ι]
  (hT : ∀ i p, ‖p.2‖ < (T i).radius → v (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
include hT hd

/-- **The section at an end.** At the times in `U` the current is given by the functions `P i` in
the tubes. -/
theorem exists_isSectionAt_end {U : Set ℝ} (hU : IsOpen U) {P : ι → ℝ → ℝ × ℂ → ℂ} {m : ι → ℕ}
    (hP : ∀ i s t z, P i s (t + (T i).period, z) = P i s (t, z))
    (hPm : ∀ i s, ∀ p : ℝ × ℂ, (T i).radius / 3 ≤ ‖p.2‖ → P i s p = p.2 ^ m i)
    (hC : ∀ s ∈ U, ∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) → (s, y) ∉ C)
    (hPC : ∀ s ∈ U, ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → IsSectionAt he u v T k C
      (fun s => (T i).extend fun q => orbitSpinor (P i s q)) (s, T i p))
    {x : Y → ℍ[ℝ]} {d : ι → ℤ} (hx : IsOrbitSection he u v T m x)
    (hxd : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 →
      x (T i p) = orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ m i)) :
    ∃ σ : ℝ → Y → ℍ[ℝ], (∀ s ∈ U, ∀ y, IsSectionAt he u v T k C σ (s, y)) ∧
      (∀ s y, (∀ i, y ∉ (T i).image ((T i).radius / 2)) → σ s y = x y) ∧
      ∀ s i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius / 2 → σ s (T i p) =
        orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * P i s p) := by
  have hr (i : ι) := (T i).radius_pos
  have hl (i : ι) (s t : ℝ) (z : ℂ) : orbitSpinor (P i s (t + (T i).period, z)) =
      orbitSpinor (P i s (t, z)) := by rw [hP]
  choose σ hσ hσ' using fun s => exists_eq_tube hd (r := fun i => (T i).radius / 2)
    (fun i => by linarith [hr i]) (f := fun i p =>
      orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * P i s p))
    (fun i t z => by rw [hP, phase_add _ _ (T i).period_pos.ne']) x
  refine ⟨σ, fun s hs y => ?_, hσ', hσ⟩
  by_cases hy : ∃ i, y ∈ (T i).image ((T i).radius / 2)
  · obtain ⟨i, p, hp, rfl⟩ := hy
    exact (hPC s hs i p (lt_trans hp (by linarith [hr i]))).of_phase hn hn1 (fun i _ => hT i) (hP i)
      (by linarith [hr i]) hp (.of_forall fun s => hσ s i)
  · have h0 (i : ι) : ∀ᶠ y' in 𝓝 y, y' ∉ T i '' {q | ‖q.2‖ ≤ 5 * (T i).radius / 12} :=
      ((T i).isClosed_image_le (by linarith [hr i])).isOpen_compl.mem_nhds fun ⟨q, hq, h⟩ =>
        hy ⟨i, q, lt_of_le_of_lt hq (show 5 * (T i).radius / 12 < (T i).radius / 2 by
          linarith [hr i]), h⟩
    have h1 : ∀ᶠ q : ℝ × Y in 𝓝 (s, y), q.1 ∈ U ∧
        ∀ i, q.2 ∉ T i '' {q | ‖q.2‖ ≤ 5 * (T i).radius / 12} :=
      (continuousAt_fst.eventually_mem (hU.mem_nhds hs)).and (eventually_all.2 fun i =>
        (continuous_snd.tendsto (s, y)).eventually (h0 i))
    have h2 : ∀ᶠ q : ℝ × Y in 𝓝 (s, y), σ q.1 q.2 = x q.2 ∧ q ∉ C := by
      filter_upwards [h1] with ⟨s', y'⟩ ⟨h2, h3⟩
      by_cases hy' : ∃ i, y' ∈ (T i).image ((T i).radius / 2)
      · obtain ⟨i, q, hq, rfl⟩ := hy'
        have hq' : ‖q.2‖ < (T i).radius := lt_trans hq (by linarith [hr i])
        have h4 : 5 * (T i).radius / 12 < ‖q.2‖ := not_le.1 fun h4 => h3 i ⟨q, h4, rfl⟩
        have h5 := hPm i s' q (by linarith [hr i])
        refine ⟨by rw [hσ s' i q hq, hxd i q hq, h5], fun h6 => ?_⟩
        have h7 := (hPC s' h2 i q hq').eventually_eq_zero_iff.self_of_nhds.2 (.inl h6)
        dsimp only at h7
        rw [(T i).extend_apply (hl i s') hq', ← norm_eq_zero, norm_orbitSpinor, h5, norm_pow] at h7
        exact (pow_pos (lt_trans (by linarith [hr i]) h4) _).ne' h7
      · simp only [not_exists] at hy'
        exact ⟨hσ' s' y' hy', hC s' h2 y' hy'⟩
    refine isMovingSectionAt_of_ne_zero ?_ ?_ fun i t _ ht => hy ⟨i, (t, 0), ?_, ht.symm⟩
    · filter_upwards [eventually_eventually_nhds.2 h2] with q hq
      refine ⟨(hx.contMDiff.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
        (hq.mono fun q hq => hq.1), ?_, hq.self_of_nhds.2⟩
      rw [hq.self_of_nhds.1, hx.imQ_mul]
    · rw [h2.self_of_nhds.1]
      intro h3
      obtain ⟨i, t, -, ht⟩ := hx.exists_eq y h3
      exact hy ⟨i, (t, 0), by simpa using hr i, ht.symm⟩
    · simpa using hr i

end SeibergWitten.VortexSurface
