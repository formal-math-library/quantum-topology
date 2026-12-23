/-
Sections of the spinor line bundle near closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubePull
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# Sections near closed orbits

Along the core of a tube the sections with a given multiplicity are `f z ^ k`, with smooth functions
`f` without zeros. So the quotient of two of them is continuous.

## Main results

* `SeibergWitten.VortexSurface.isComparableAt_of_tube`: these quotients.
* `SeibergWitten.VortexSurface.IsMovingSectionAt.eventually_exists_eq`: a section near a point has
  this form at all points nearby.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {p : ℝ × Y}

/-- The coordinates of a tube over the line. -/
theorem contMDiffAt_tube (T : LinearTube e) {q : ℝ × ℝ × ℂ} (hq : ‖q.2.2‖ < T.radius) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × ℝ × ℂ => (q.1, T q.2)) q :=
  contDiff_fst.contMDiff.contMDiffAt.prodMk
    ((LinearTube.contMDiffAt hq).comp q contDiff_snd.contMDiff.contMDiffAt)

/-- Points near a point that is on no core. -/
theorem eventually_notMem_core [T2Space Y] {ι : Type*} [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ}
    (hp : ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) :
    ∀ᶠ q in 𝓝 p, ∀ i t, k i ≠ 0 → q.2 ≠ T i (t, 0) := by
  refine eventually_all.2 fun i => ?_
  by_cases hk : k i = 0
  · exact .of_forall fun q t hk' => absurd hk hk'
  have h2 : p.2 ∉ T i '' {q | ‖q.2‖ ≤ 0} := by
    rintro ⟨⟨t, z⟩, hz, ht⟩
    obtain rfl : z = 0 := by simpa using hz
    exact hp i t hk ht.symm
  filter_upwards [continuousAt_snd.eventually (((T i).isClosed_image_le
    (T i).radius_pos).isOpen_compl.mem_nhds h2)] with q hq t _ ht
  exact hq ⟨(t, 0), by simp, ht.symm⟩

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ τ : ℝ → Y → ℍ[ℝ]}

variable (T : LinearTube e)

include he in
/-- The coordinates of a tube have local inverses. -/
theorem exists_localInverse {q : ℝ × ℂ} (hq : ‖q.2‖ < T.radius) : ∃ Ψ : Y → ℝ × ℂ, Ψ (T q) = q ∧
    ∀ᶠ y in 𝓝 (T q), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Ψ y ∧ T (Ψ y) = y := by
  obtain ⟨Φ, h1, h2⟩ := LinearTube.isLocalDiffeomorphAt he hq
  have h3 : T q ∈ Φ.target := h2 h1 ▸ Φ.map_source h1
  refine ⟨Φ.invFun, ?_, ?_⟩
  · rw [h2 h1]
    exact Φ.left_inv h1
  · filter_upwards [Φ.open_target.mem_nhds h3] with y hy
    exact ⟨Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy),
      (h2 (Φ.map_target hy)).trans (Φ.right_inv hy)⟩

variable {r t : ℝ} {k : ℕ} {f f' : ℝ × ℝ × ℂ → ℂ}
  (hT : ∀ q : ℝ × ℂ, ‖q.2‖ < T.radius → direction he u (T q) = ![-1, 0, 0])
  (h0' : f' (r, t, 0) ≠ 0)
  (hf : ∀ᶠ q in 𝓝 (r, t, (0 : ℂ)), ContDiffAt ℝ ∞ f q ∧
    σ q.1 (T q.2) = orbitSpinor (f q * q.2.2 ^ k))
  (hf' : ∀ᶠ q in 𝓝 (r, t, (0 : ℂ)), ContDiffAt ℝ ∞ f' q ∧
    τ q.1 (T q.2) = orbitSpinor (f' q * q.2.2 ^ k))
include hT h0' hf hf'

/-- The quotient of sections in a tube. -/
theorem exists_quotient_of_tube : ∃ g : ℝ × Y → ℂ, g (r, T (t, 0)) = f (r, t, 0) / f' (r, t, 0) ∧
    ∀ᶠ q in 𝓝 (r, T (t, 0)), ContinuousAt g q ∧
      σ q.1 q.2 = spinorSMul (direction he u q.2) (g q) (τ q.1 q.2) := by
  have h1 : ‖((t, 0) : ℝ × ℂ).2‖ < T.radius := by simpa using T.radius_pos
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_localInverse (he := he) T h1
  have h2 : ∀ᶠ q : ℝ × Y in 𝓝 (r, T (t, 0)), ContinuousAt (fun q : ℝ × Y => (q.1, Ψ q.2)) q ∧
      T (Ψ q.2) = q.2 := (continuousAt_snd.eventually hΨ').mono fun q hq =>
    ⟨continuousAt_fst.prodMk (hq.1.continuousAt.comp continuousAt_snd), hq.2⟩
  have h3 : Tendsto (fun q : ℝ × Y => (q.1, Ψ q.2)) (𝓝 (r, T (t, 0))) (𝓝 (r, t, 0)) := by
    simpa only [ContinuousAt, hΨ] using h2.self_of_nhds.1
  refine ⟨fun q => f (q.1, Ψ q.2) / f' (q.1, Ψ q.2), by simp only [hΨ], ?_⟩
  filter_upwards [h2, h3.eventually hf, h3.eventually hf',
    h3.eventually (hf'.self_of_nhds.1.continuousAt.eventually_ne h0'),
    h3.eventually ((continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt
      continuousAt_const h1)] with q h2 h4 h5 h7 h8
  refine ⟨(ContinuousAt.comp (f := fun q : ℝ × Y => (q.1, Ψ q.2)) h4.1.continuousAt h2.1).div
    (ContinuousAt.comp (f := fun q : ℝ × Y => (q.1, Ψ q.2)) h5.1.continuousAt h2.1) h7, ?_⟩
  have h9 := hT _ h8
  have h4 := h4.2
  have h5 := h5.2
  rw [h2.2] at h4 h5 h9
  rw [h4, h5, h9, spinorSMul_orbitSpinor, ← mul_assoc, div_mul_cancel₀ _ h7]

/-- Sections with zeros of the same order along the core of a tube are comparable. -/
theorem isComparableAt_of_tube (h0 : f (r, t, 0) ≠ 0) :
    IsComparableAt he u σ τ (r, T (t, 0)) := by
  obtain ⟨g, h1, h2⟩ := exists_quotient_of_tube (u := u) T hT h0' hf hf'
  refine ⟨g, ?_⟩
  filter_upwards [h2, h2.self_of_nhds.1.eventually_ne (h1 ▸ div_ne_zero h0 h0')] with q h3 h4
    using ⟨h3.1, h4, h3.2⟩

omit hT h0' hf hf'
include he in
/-- Points near a point of a tube in the coordinates of the tube. -/
theorem eventually_exists_tube {q : ℝ × ℂ} (hq : ‖q.2‖ < T.radius) {r : ℝ}
    {P : ℝ × ℝ × ℂ → Prop} (h : ∀ᶠ q' in 𝓝 (r, q), P q') :
    ∀ᶠ p in 𝓝 (r, T q), ∃ q', P (p.1, q') ∧ ‖q'.2‖ < T.radius ∧ T q' = p.2 := by
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_localInverse (he := he) T hq
  have h1 : Tendsto Ψ (𝓝 (T q)) (𝓝 q) := by
    simpa only [ContinuousAt, hΨ] using hΨ'.self_of_nhds.1.continuousAt
  have h2 : Tendsto (fun p : ℝ × Y => (p.1, Ψ p.2)) (𝓝 (r, T q)) (𝓝 (r, q)) :=
    continuousAt_fst.prodMk_nhds (h1.comp continuousAt_snd)
  filter_upwards [continuousAt_snd.eventually hΨ', h2.eventually h, continuousAt_snd.eventually
    (h1.eventually (LinearTube.eventually_lt hq))] with p h3 h4 h5 using ⟨Ψ p.2, h4, h5, h3.2⟩

/-- Near a point the section has the normal form along the cores. -/
theorem IsMovingSectionAt.eventually_exists_eq [T2Space Y] {ι : Type*} [Finite ι]
    {T : ι → LinearTube e} {k : ι → ℕ} {C : Set (ℝ × Y)} (h : IsMovingSectionAt he u T k C v σ p) :
    ∀ᶠ q in 𝓝 p, ∀ i t, k i ≠ 0 → q.2 = T i (t, 0) → ∃ f : ℝ × ℝ × ℂ → ℂ, f (q.1, t, 0) ≠ 0 ∧
      ∀ᶠ q' in 𝓝 (q.1, t, (0 : ℂ)), ContDiffAt ℝ ∞ f q' ∧
        σ q'.1 (T i q'.2) = orbitSpinor (f q' * q'.2.2 ^ k i) := by
  refine eventually_all.2 fun i => ?_
  have h1 (t : ℝ) : ‖((t, 0) : ℝ × ℂ).2‖ < (T i).radius := by simpa using (T i).radius_pos
  by_cases hk : k i = 0
  · exact .of_forall fun q t hk' => absurd hk hk'
  by_cases hp : ∃ t, p.2 = T i (t, 0)
  · obtain ⟨t, ht⟩ := hp
    obtain ⟨f, h0, hf⟩ := h.exists_eq i t hk ht
    have h2 := eventually_exists_tube (he := he) (T i) (h1 t)
      ((eventually_eventually_nhds.2 hf).and (hf.self_of_nhds.1.continuousAt.eventually_ne h0))
    rw [← ht] at h2
    filter_upwards [h2] with q ⟨q', ⟨h3, h4⟩, h5, h6⟩ t' _ ht'
    obtain ⟨h7, n, h8⟩ := ((T i).eq_iff _ _ h5 (h1 t')).1 (h6.trans ht')
    have h9 : q' = (t' - n * (T i).period, 0) := Prod.ext (eq_sub_of_add_eq h8.symm) h7
    rw [h9] at h3 h4
    have h10 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => (x.1, x.2.1 - n * (T i).period, x.2.2) := by
      fun_prop
    refine ⟨fun x => f (x.1, x.2.1 - n * (T i).period, x.2.2), h4, ?_⟩
    filter_upwards [h10.continuous.continuousAt.eventually h3, (continuous_snd.comp
      continuous_snd).norm.continuousAt.eventually_lt continuousAt_const (h1 t')] with x h11 h12
    refine ⟨h11.1.comp x h10.contDiffAt, ?_⟩
    rw [← h11.2]
    have h13 := (T i).apply_add_int_mul (p := x.2) (-n) h12
    rw [← h13]
    simp [sub_eq_add_neg]
  · have h2 : p.2 ∉ T i '' {q | ‖q.2‖ ≤ 0} := by
      rintro ⟨⟨t, z⟩, hz, ht⟩
      obtain rfl : z = 0 := by simpa using hz
      exact hp ⟨t, ht.symm⟩
    filter_upwards [continuousAt_snd.eventually (((T i).isClosed_image_le
      (T i).radius_pos).isOpen_compl.mem_nhds h2)] with q hq t _ ht
    exact absurd ⟨(t, 0), by simp, ht.symm⟩ hq

end SeibergWitten.VortexSurface
