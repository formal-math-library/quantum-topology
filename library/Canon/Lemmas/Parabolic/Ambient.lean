/-
A compact manifold inside the unit cube and extensions of functions on it to the torus.
-/
import Canon.Lemmas.Parabolic.Torus.Periodize
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# From a compact manifold to the torus

A compact manifold embeds in the open unit cube with a smooth retraction and a cut-off.  A family
of functions on it, smooth for times in an interval up to its ends, is the restriction of a
function on all times and all points of space which is smooth and periodic in space.  A symmetric
matrix is carried to a positive definite one by a smooth map fixing a given compact set of
positive definite matrices.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Parabolic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A nonempty compact manifold lies in the open cube of some dimension, with a smooth retraction
and a cut-off supported where the retraction is smooth. -/
theorem exists_cubeEmbedding [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] :
    ∃ (N : ℕ) (ι : M → Fin N → ℝ) (U : Set (Fin N → ℝ)) (r : (Fin N → ℝ) → M)
      (χ : (Fin N → ℝ) → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ ι ∧ IsOpen U ∧ U ⊆ openCube N ∧
      ContMDiffOn 𝓘(ℝ, Fin N → ℝ) (𝓡 n) ∞ r U ∧ (∀ x, ι x ∈ U) ∧ (∀ x, r (ι x) = x) ∧
      ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧ ∀ x, χ =ᶠ[𝓝 (ι x)] 1 := by
  obtain ⟨N, ι₀, U₀, r₀, hι₀, hU₀, hr₀, hmem, hinv⟩ :=
    Manifold.exists_smooth_retraction (n := n) (M := M)
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hι₀.continuous.continuousOn
  set c : ℝ := (3 * (|R| + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set φ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ :=
    fun y i => 1 / 2 + c * (EuclideanSpace.equiv (Fin N) ℝ y) i
  set ψ : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun z => (EuclideanSpace.equiv (Fin N) ℝ).symm fun i => (z i - 1 / 2) / c
  have hψφ : ∀ y, ψ (φ y) = y := fun y => by
    have : (fun i => (φ y i - 1 / 2) / c) = EuclideanSpace.equiv (Fin N) ℝ y :=
      funext fun i => by simp [φ, hc0.ne']
    simp only [ψ, this, ContinuousLinearEquiv.symm_apply_apply]
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hψ : ContDiff ℝ ∞ ψ := by fun_prop
  set ι : M → Fin N → ℝ := φ ∘ ι₀
  have hι : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ ι := hφ.contMDiff.comp hι₀
  have hcube : ∀ x, ι x ∈ openCube N := fun x i _ => by
    have h1 : |(EuclideanSpace.equiv (Fin N) ℝ (ι₀ x)) i| ≤ R :=
      (PiLp.norm_apply_le (ι₀ x) i).trans (hR x (mem_univ x))
    have h2 : |c * (EuclideanSpace.equiv (Fin N) ℝ (ι₀ x)) i| < 1 / 2 := by
      rw [abs_mul, abs_of_pos hc0, hc, inv_mul_lt_iff₀ (by positivity)]
      linarith [le_abs_self R, abs_nonneg R]
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    exact ⟨by simp only [ι, φ, Function.comp_apply]; linarith,
      by simp only [ι, φ, Function.comp_apply]; linarith⟩
  set U : Set (Fin N → ℝ) := openCube N ∩ ψ ⁻¹' U₀
  have hU : IsOpen U := isOpen_openCube.inter (hU₀.preimage hψ.continuous)
  have hιU : ∀ x, ι x ∈ U := fun x => ⟨hcube x, by simp [ι, hψφ, hmem]⟩
  have hK : IsCompact (range ι) := isCompact_range hι.continuous
  obtain ⟨L₁, hL₁, hKL₁, hL₁U⟩ := exists_compact_between hK hU (range_subset_iff.2 hιU)
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂U⟩ := exists_compact_between hL₁ hU hL₁U
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤)
    𝓘(ℝ, Fin N → ℝ) isOpen_interior hL₁.isClosed hL₁L₂
  refine ⟨N, ι, U, r₀ ∘ ψ, χ, hι, hU, inter_subset_left,
    hr₀.comp hψ.contMDiff.contMDiffOn inter_subset_right, hιU,
    fun x => by simp [ι, hψφ, hinv], hχ.contDiff, ?_, fun x => ?_⟩
  · rw [tsupport, hχs]
    exact (closure_minimal interior_subset hL₂.isClosed).trans hL₂U
  · filter_upwards [isOpen_interior.mem_nhds (hKL₁ (mem_range_self x))] with z hz
    exact (hχ1 z).1 (interior_subset hz)

variable {N : ℕ}

/-- The periodic extension in space of a function smooth in a parameter and a point. -/
theorem contDiff_periodize_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P × (Fin N → ℝ) → ℝ} {K : Set (Fin N → ℝ)} (hK : IsClosed K) (hKc : K ⊆ openCube N)
    (hF : ContDiff ℝ ∞ F) (h0 : ∀ p, ∀ z ∉ K, F (p, z) = 0) :
    ContDiff ℝ ∞ (fun q : P × (Fin N → ℝ) => periodize (fun z => F (q.1, z)) q.2) := by
  have hs : tsupport (K.indicator fun _ => (1 : ℝ)) ⊆ openCube N :=
    (closure_minimal Set.support_indicator_subset hK).trans hKc
  obtain ⟨δ, hδ, h⟩ := exists_margin hs
  have hzero : ∀ p z, (∃ i, z i < δ ∨ 1 - δ < z i) → F (p, z) = 0 := fun p z hz =>
    h0 p z fun hzK => by simpa [hzK] using h z hz
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  refine (hF.comp (contDiff_fst.prodMk ((contDiff_snd (𝕜 := ℝ) (E := P)).sub
    (contDiff_const (c := fun i => (⌊q.2 i⌋ : ℝ)))))).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds univ_mem (Metric.ball_mem_nhds q.2 hδ)] with w hw
  exact periodize_eq_translate (hzero w.1) hw.2

/-- A family of functions on the manifold, smooth on `[0, τ]` in every preferred chart, is the
restriction of a smooth function of all times and points, periodic in space. -/
theorem exists_periodic_extension [IsManifold (𝓡 n) ∞ M] {ι : M → Fin N → ℝ}
    {U : Set (Fin N → ℝ)} {r : (Fin N → ℝ) → M} {χ : (Fin N → ℝ) → ℝ} (hU : IsOpen U)
    (hUc : U ⊆ openCube N) (hr : ContMDiffOn 𝓘(ℝ, Fin N → ℝ) (𝓡 n) ∞ r U)
    (hri : ∀ x, r (ι x) = x) (hιU : ∀ x, ι x ∈ U) (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (hχ1 : ∀ x, χ (ι x) = 1) {τ : ℝ} (hτ : 0 < τ) {f : ℝ → M → ℝ}
    (hf : ∀ x : M, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      f p.1 ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm p.2))
      (Icc 0 τ ×ˢ (chartAt (EuclideanSpace ℝ (Fin n)) x).target)) :
    ∃ F : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ ∞ F ∧
      (∀ t z i, F (t, z + Pi.single i 1) = F (t, z)) ∧ ∀ t ∈ Icc 0 τ, ∀ x, F (t, ι x) = f t x := by
  have hh : ContDiffOn ℝ ∞ (fun q : (Fin N → ℝ) × ℝ => χ q.1 * f q.2 (r q.1))
      (univ ×ˢ Icc 0 τ) := by
    intro q hq
    by_cases hz : q.1 ∈ U
    · set e := chartAt (EuclideanSpace ℝ (Fin n)) (r q.1) with he
      set W : Set (Fin N → ℝ) := U ∩ r ⁻¹' e.source
      have hW : IsOpen W := hr.continuousOn.isOpen_inter_preimage hU e.open_source
      have hqW : q.1 ∈ W := ⟨hz, mem_chart_source _ _⟩
      have her : ContDiffOn ℝ ∞ (e ∘ r) W :=
        (contMDiffOn_chart.comp (hr.mono inter_subset_left) inter_subset_right).contDiffOn
      have h1 : ContDiffOn ℝ ∞ (fun q : (Fin N → ℝ) × ℝ => χ q.1 * f q.2 (r q.1))
          (W ×ˢ Icc 0 τ) := by
        refine (hχ.comp contDiff_fst).contDiffOn.mul (((hf (r q.1)).comp
          (contDiff_snd.contDiffOn.prodMk (her.comp contDiff_fst.contDiffOn fun w hw => hw.1))
          fun w hw => ⟨hw.2, e.map_source hw.1.2⟩).congr fun w hw => ?_)
        simp only [Function.comp_apply, ← he, e.left_inv hw.1.2]
      refine (h1 q ⟨hqW, hq.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨W ×ˢ univ, hW.prod isOpen_univ, ⟨hqW, mem_univ _⟩, ?_⟩)
      exact fun w hw => ⟨hw.1.1, hw.2.2⟩
    · refine contDiffWithinAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hχU h)))] with w hw
        simp [hw]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hz (hχU h)]
  obtain ⟨G, hG, hGh⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    convex_univ (by simp) isClosed_univ hτ hh
  rw [univ_prod_univ, contDiffOn_univ] at hG
  obtain ⟨L, hL, hχL, hLU⟩ := exists_compact_between
    (isCompact_cube.of_isClosed_subset (isClosed_tsupport χ)
      (hχU.trans (hUc.trans openCube_subset_cube))) hU hχU
  obtain ⟨θ, hθ, -, hθs, hθ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤)
    𝓘(ℝ, Fin N → ℝ) isOpen_interior (isClosed_tsupport χ) hχL
  set H : ℝ × (Fin N → ℝ) → ℝ := fun q => θ q.2 * G (q.2, q.1)
  have hHd : ContDiff ℝ ∞ H :=
    (hθ.contDiff.comp contDiff_snd).mul (hG.comp (contDiff_snd.prodMk contDiff_fst))
  have hH0 : ∀ t, ∀ z ∉ L, H (t, z) = 0 := fun t z hz => by
    have : θ z = 0 := Function.notMem_support.1 (by rw [hθs]; exact fun h => hz (interior_subset h))
    simp [H, this]
  refine ⟨fun q => periodize (fun z => H (q.1, z)) q.2,
    contDiff_periodize_param hL.isClosed (hLU.trans hUc) hHd hH0,
    fun t z i => isPeriodic_periodize _ z i, fun t ht x => ?_⟩
  have hmem : ι x ∈ tsupport χ := subset_tsupport χ (by simp [hχ1 x])
  simp only [periodize_of_mem_openCube (g := fun z => H (t, z)) (hUc (hιU x))]
  simp [H, (hθ1 (ι x)).1 hmem, hGh (ι x) (mem_univ _) t ht, hχ1, hri]

/-- A smooth map of matrices to symmetric positive definite matrices fixing a compact set of
symmetric positive definite matrices. -/
theorem exists_posDef_projection {L : ℕ} {K : Set (Fin L → Fin L → ℝ)} (hK : IsCompact K)
    (hKs : ∀ S ∈ K, ∀ a b, S a b = S b a)
    (hKp : ∀ S ∈ K, ∀ ξ : Fin L → ℝ, ξ ≠ 0 → 0 < ∑ a, ∑ b, S a b * ξ a * ξ b) :
    ∃ Φ : (Fin L → Fin L → ℝ) → Fin L → Fin L → ℝ, ContDiff ℝ ∞ Φ ∧
      (∀ S a b, Φ S a b = Φ S b a) ∧
      (∀ S (ξ : Fin L → ℝ), ξ ≠ 0 → 0 < ∑ a, ∑ b, Φ S a b * ξ a * ξ b) ∧
      ∀ S ∈ K, Φ S = S := by
  set q : (Fin L → Fin L → ℝ) → (Fin L → ℝ) → ℝ :=
    fun S ξ => ∑ a, ∑ b, S a b * ξ a * ξ b with hq
  have hqhom : ∀ S ξ (c : ℝ), q S (c • ξ) = c ^ 2 * q S ξ := fun S ξ c => by
    simp only [hq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  set O : Set (Fin L → Fin L → ℝ) := {S | ∀ ξ : Fin L → ℝ, ξ ≠ 0 → 0 < q S ξ}
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun S hS => ?_
    have hcont : Continuous fun p : (Fin L → Fin L → ℝ) × (Fin L → ℝ) => q p.1 p.2 := by
      simp only [hq]
      fun_prop
    filter_upwards [(isCompact_sphere (0 : Fin L → ℝ) 1).eventually_forall_of_forall_eventually
      (P := fun S ξ => 0 < q S ξ) fun ξ hξ => hcont.continuousAt.eventually_const_lt
        (hS ξ (by rintro rfl; simp at hξ))] with T hT ξ hξ
    have h1 := hT (‖ξ‖⁻¹ • ξ) (by simp [norm_smul, norm_ne_zero_iff.2 hξ])
    rw [hqhom] at h1
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  obtain ⟨L₁, hL₁, hKL₁, hL₁O⟩ := exists_compact_between hK hO fun S hS => hKp S hS
  obtain ⟨θ, hθ, hθr, hθs, hθ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤)
    𝓘(ℝ, Fin L → Fin L → ℝ) isOpen_interior hK.isClosed hKL₁
  set Φ : (Fin L → Fin L → ℝ) → Fin L → Fin L → ℝ := fun S a b =>
    θ S * ((S a b + S b a) / 2) + (1 - θ S) * (if a = b then 1 else 0)
  refine ⟨Φ, ?_, fun S a b => ?_, fun S ξ hξ => ?_, fun S hS => ?_⟩
  · refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
    have := hθ.contDiff
    fun_prop
  · simp only [Φ, eq_comm (a := a) (b := b), add_comm (S a b)]
  · have hsplit : ∑ a, ∑ b, Φ S a b * ξ a * ξ b = θ S * q S ξ + (1 - θ S) * ∑ a, ξ a ^ 2 := by
      have hsym : ∑ a, ∑ b, (S a b + S b a) / 2 * ξ a * ξ b = q S ξ := by
        have h1 : ∑ a, ∑ b, S b a * ξ a * ξ b = q S ξ := by
          rw [Finset.sum_comm, hq]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        calc ∑ a, ∑ b, (S a b + S b a) / 2 * ξ a * ξ b
            = (∑ a, ∑ b, S a b * ξ a * ξ b + ∑ a, ∑ b, S b a * ξ a * ξ b) / 2 := by
              simp only [add_div, Finset.sum_div, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          _ = _ := by rw [h1, hq]; ring
      have hdiag : ∑ a, ∑ b, (if a = b then (1 : ℝ) else 0) * ξ a * ξ b = ∑ a, ξ a ^ 2 := by
        simp [sq]
      rw [← hsym, ← hdiag]
      simp only [Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit]
    obtain ⟨h0, h1⟩ := hθr (mem_range_self S)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hξ
    have hpos : 0 < ∑ a, ξ a ^ 2 := Finset.sum_pos' (fun a _ => sq_nonneg _)
      ⟨a, Finset.mem_univ a, pow_two_pos_of_ne_zero ha⟩
    rcases h0.eq_or_lt with h | h
    · simp [← h, hpos]
    · have hSO : S ∈ O := hL₁O (interior_subset (by rw [← hθs]; exact h.ne'))
      have h3 : 0 < q S ξ := hSO ξ hξ
      nlinarith [mul_pos h h3, mul_nonneg (sub_nonneg.2 h1) hpos.le]
  · funext a b
    simp [Φ, (hθ1 S).1 hS, hKs S hS b a]

end Parabolic
