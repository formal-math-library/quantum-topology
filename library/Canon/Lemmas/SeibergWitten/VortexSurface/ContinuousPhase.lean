/-
Paths of pairs on a three-manifold near an approximate solution, up to gauge.
-/
import Mathlib.Topology.UnitInterval
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.PairPath
import Canon.Lemmas.SeibergWitten.VortexSurface.PhasePath

/-!
# Gauges that change continuously

Let each pair of a continuous path of static pairs on a three-manifold be near an approximate
solution with thin vortices over a part of the manifold, up to a phase. Then there are phases which
change continuously, and with them each pair is near the approximate solution over a smaller part.
For a phase is good at near times, too, and two phases which are good at one time are joined by good
ones.

## Main result

* `SeibergWitten.VortexSurface.exists_continuous_isNearbyOver`
-/

open Complex Filter Manifold MeasureTheory Set MonopoleFloer
open FarTopology.InstantonClosed (l4Norm l4Norm_nonneg)
open FurtherProofs.MonopoleKnot (SpinorPair exists_norm_le_fieldNorm gaugeField_one)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Chains

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {R S : ℝ → F → Prop} {x : F}

/-- There is a path from `x` to a point with `S` at the time `T`, in a space of finite dimension.
All its points have `R`, and it is constant after `T`. -/
private def HasChain (R S : ℝ → F → Prop) (x : F) (T : ℝ) : Prop :=
  ∃ (n : ℕ) (y : Fin n → F) (c : Fin n → ℝ → ℝ), (∀ i, Continuous (c i)) ∧ (∀ i, c i 0 = 0) ∧
    (∀ i, ∀ t, T ≤ t → c i t = c i T) ∧ (∀ t ∈ Icc 0 T, R t (x + ∑ i, c i t • y i)) ∧
      S T (x + ∑ i, c i T • y i)

/-- Longer chains. -/
private theorem HasChain.extend {T T' : ℝ} (h : HasChain R S x T) (hT : 0 ≤ T) (hTT' : T ≤ T')
    (hSR : ∀ t ∈ Icc T T', ∀ x, S t x → R t x)
    (h' : ∀ x, S T x → ∃ y, (∀ t ∈ Icc T T', S t (x + y)) ∧
      ∀ᶠ t in 𝓝[Icc T T'] T, ∀ w ∈ Icc (0 : ℝ) 1, R t (x + w • y)) : HasChain R S x T' := by
  obtain rfl | hlt := hTT'.eq_or_lt
  · exact h
  obtain ⟨n, y, c, hc, hc0, hcT, hR, hS⟩ := h
  obtain ⟨z, hz, hz'⟩ := h' _ hS
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hz'
  set d := min (δ / 2) (T' - T) with hd
  have hd0 : 0 < d := lt_min (half_pos hδ) (sub_pos.2 hlt)
  let k (t : ℝ) : ℝ := max 0 (min 1 ((t - T) / d))
  have hk : Continuous k := by fun_prop
  have hk0 (t : ℝ) (ht : t ≤ T) : k t = 0 :=
    max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hd0.le))
  have hk1 (t : ℝ) (ht : T + d ≤ t) : k t = 1 := by
    have : 1 ≤ (t - T) / d := (one_le_div hd0).2 (by linarith)
    simp [k, min_eq_left this]
  have hkI (t : ℝ) : k t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hdT : T + d ≤ T' := by linarith [min_le_right (δ / 2) (T' - T)]
  have hsum (t : ℝ) : x + ∑ i, (Fin.cons k c : Fin (n + 1) → ℝ → ℝ) i t •
      (Fin.cons z y : Fin (n + 1) → F) i = x + ∑ i, c i t • y i + k t • z := by
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel
  have hcc (t : ℝ) (ht : T ≤ t) : ∑ i, c i t • y i = ∑ i, c i T • y i :=
    Finset.sum_congr rfl fun i _ => by rw [hcT i t ht]
  refine ⟨n + 1, Fin.cons z y, Fin.cons k c, ?_, ?_, ?_, fun t ht => ?_, ?_⟩
  · exact Fin.forall_fin_succ.2 ⟨hk, hc⟩
  · exact Fin.forall_fin_succ.2 ⟨hk0 0 hT, hc0⟩
  · exact Fin.forall_fin_succ.2 ⟨fun t ht => (hk1 t (hdT.trans ht)).trans (hk1 T' hdT).symm,
      fun i t ht => (hcT i t (hTT'.trans ht)).trans (hcT i T' hTT').symm⟩
  · rw [hsum]
    obtain h1 | h1 := le_total t T
    · rw [hk0 t h1, zero_smul, add_zero]
      exact hR t ⟨ht.1, h1⟩
    rw [hcc t h1]
    obtain h2 | h2 := le_total (T + d) t
    · rw [hk1 t h2, one_smul]
      exact hSR t ⟨h1, ht.2⟩ _ (hz t ⟨h1, ht.2⟩)
    · refine hδ' ⟨?_, h1, ht.2⟩ _ (hkI t)
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h1)]
      linarith [min_le_left (δ / 2) (T' - T)]
  · rw [hsum, hcc T' hTT', hk1 T' hdT, one_smul]
    exact hz T' ⟨hTT', le_rfl⟩

/-- **Chains of segments.** If each point with `S` is joined by a segment of points with `R` to one
that has `S` at all near times, then there is a path of points with `R`. -/
private theorem exists_chain (hSR : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, S t x → R t x)
    (h : ∀ v ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 v, ∀ s ∈ U ∩ Icc 0 1, ∀ x, S s x → ∃ y,
      (∀ t ∈ U ∩ Icc 0 1, S t (x + y)) ∧
        ∀ᶠ t in 𝓝[Icc 0 1] s, ∀ w ∈ Icc (0 : ℝ) 1, R t (x + w • y)) (hx : S 0 x) :
    ∃ (n : ℕ) (y : Fin n → F) (c : Fin n → ℝ → ℝ), (∀ i, Continuous (c i)) ∧ (∀ i, c i 0 = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, R t (x + ∑ i, c i t • y i) := by
  choose! U hU h using h
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun v : unitInterval => (↑) ⁻¹' interior (U v))
    (fun v => isOpen_interior.preimage continuous_subtype_val)
    fun v _ => mem_iUnion.2 ⟨v, mem_interior_iff_mem_nhds.2 (hU v v.2)⟩
  have key (m : ℕ) : HasChain R S x (t m) := by
    induction m with
    | zero =>
      refine ⟨0, 0, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun s hs => ?_, ?_⟩
      · rw [ht0] at hs
        obtain rfl : s = 0 := le_antisymm hs.2 hs.1
        simpa using hSR 0 ⟨le_rfl, zero_le_one⟩ x hx
      · simpa [ht0] using hx
    | succ m ih =>
      obtain ⟨v, hv⟩ := hsub m
      have hI : Icc (t m : ℝ) (t (m + 1)) ⊆ U v ∩ Icc 0 1 := fun s hs =>
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨(t m).2.1.trans hs.1, hs.2.trans (t (m + 1)).2.2⟩
        ⟨interior_subset (hv (show (⟨s, hs1⟩ : unitInterval) ∈ Icc (t m) (t (m + 1)) from hs)), hs1⟩
      have hle : (t m : ℝ) ≤ t (m + 1) := hmono m.le_succ
      refine ih.extend (t m).2.1 hle (fun s hs => hSR s (hI hs).2) fun x hx => ?_
      obtain ⟨y, h1, h2⟩ := h v v.2 _ (hI ⟨le_rfl, hle⟩) x hx
      exact ⟨y, fun s hs => h1 s (hI hs), h2.filter_mono (nhdsWithin_mono _ fun s hs => (hI hs).2)⟩
  obtain ⟨m, y, c, hc, hc0, -, hR, -⟩ := key n
  refine ⟨m, y, c, hc, hc0, fun s hs => hR s ?_⟩
  rwa [hn n le_rfl]

/-- Families of continuous functions which are continuous for the uniform norm. -/
private theorem continuousOn_of_forall_eventually {Y E : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] {g : ℝ → Y → E} {I : Set ℝ} (hg : ∀ t ∈ I, Continuous (g t))
    (h : ∀ t ∈ I, ∀ δ > 0, ∀ᶠ s in 𝓝[I] t, ∀ y, ‖g s y - g t y‖ ≤ δ) :
    ContinuousOn (fun p : ℝ × Y => g p.1 p.2) (I ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : Tendsto Prod.fst (𝓝[I ×ˢ univ] (t, y)) (𝓝[I] t) := by
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst
  have h2 : ∀ᶠ p : ℝ × Y in 𝓝[I ×ˢ univ] (t, y), dist (g t p.2) (g t y) < ε / 2 :=
    ((continuous_snd.tendsto (t, y)).eventually (Metric.tendsto_nhds.1 ((hg t ht).tendsto y) _
      (half_pos hε))).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1.eventually (h t ht _ (half_pos hε)), h2] with p h3 h4
  have h5 := dist_triangle (g p.1 p.2) (g t p.2) (g t y)
  have h6 := h3 p.2
  rw [← dist_eq_norm] at h6
  linarith

end Chains

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Gauge transformations near a point compose by the product. -/
private theorem gaugeField_gaugeField_apply {g h k : Y → ℂ} {y : Y}
    (hn : direction he u y ⬝ᵥ direction he u y = 1) (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y)
    (hh : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ h y) (hg0 : g y ≠ 0) (hh0 : h y ≠ 0)
    (hk : k =ᶠ[𝓝 y] fun p => h p * g p) (x : MonopoleFloer.Field Y) :
    (gaugeField he u g (gaugeField he u h x)).1 y = (gaugeField he u k x).1 y ∧
      (gaugeField he u g (gaugeField he u h x)).2 y = (gaugeField he u k x).2 y := by
  have h1 (i : Fin 3) : (k y)⁻¹ * frameDeriv e i k y =
      (g y)⁻¹ * frameDeriv e i g y + (h y)⁻¹ * frameDeriv e i h y := by
    rw [frameDeriv_eq_of_eventuallyEq hk i, frameDeriv_fun_mul e i (hh.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)), hk.self_of_nhds]
    field_simp
  constructor
  · funext i
    simp only [gaugeField, h1, Complex.add_im]
    ring
  · simp only [gaugeField, hk.self_of_nhds]
    exact spinorSMul_spinorSMul (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn) _ _ _

/-- The variation from the static pair `(A, φ)` to the static pair `x`. -/
private def variation (A φ : Y → ℍ[ℝ]) (x : MonopoleFloer.Field Y) (y : Y) : SpinorPair :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • star (A y - imQ (x.1 y)), x.2 y - φ y)

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- **Tiny variations** are slowly small. -/
private theorem exists_isSlowlySmall_of_norm_le (hu : Continuous (direction he u))
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {τ ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0,
      ∀ {v m : Y → Fin 3 → ℝ}, Continuous v → (∀ y, v y ⬝ᵥ v y = 1) → Continuous m →
      (∀ y, m y ⬝ᵥ m y ≤ 1) → ∀ {V : Y → SpinorPair}, Continuous V → (∀ y, ‖V y‖ ≤ δ) →
        IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) fun _ => V := by
  obtain ⟨E, hE⟩ : ∃ E, E = l4Norm e fun _ : Y => (1 : ℝ) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := hE ▸ l4Norm_nonneg _
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c > 0, c ≤ ρ ^ (τ - 1 / 2) ∧ c ≤ ρ ^ (τ - 1) :=
    ⟨_, lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, 2 * δ * E ≤ c := by
    refine ⟨c / (2 * (E + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  have h1c : Continuous fun _ : ℝ × Y => (1 : ℝ) := continuous_const
  refine ⟨δ, hδ, fun {v m} hv hv1 hm hm1 V hV hVδ s => ?_⟩
  have hV' : Continuous fun p : ℝ × Y => V p.2 := hV.comp continuous_snd
  have key {f : ℝ → Y → SpinorPair} (hf : Continuous fun p : ℝ × Y => f p.1 p.2) {b : ℝ}
      (hb : 0 ≤ b) (h : ∀ t y, ‖f t y‖ ≤ b) : windowFour e f s ≤ b * E := by
    have h2 := windowFour_le_add he (f := fun (_ : ℝ) (_ : Y) => (1 : ℝ))
      (g := fun (_ : ℝ) (_ : Y) => (1 : ℝ)) h1c h1c hf (b := b) (c := 0) hb le_rfl
      (fun t y => by simpa using h t y) s
    rwa [windowFour_const he continuous_const, zero_mul, add_zero, ← hE] at h2
  have h2 := key (f := fun _ => V) hV' hδ.le fun _ => hVδ
  have h3 := key (continuous_fastVariation (he := he) (u := u) (v := fun _ => v) (m := fun _ => m)
    (χ := fun _ _ => 1) (V := fun _ => V) hu (hv.comp continuous_snd) (hm.comp continuous_snd) h1c
      hV') (b := 2 * δ) (by positivity) fun t y => (norm_fastVariation_le (hu1 y) (hv1 y)
        (hm1 y)).trans (mul_le_mul_of_nonneg_left (hVδ y) zero_le_two)
  have h4 : 0 ≤ δ * E := by positivity
  exact ⟨h2.trans (by linarith), h3.trans (h1.trans hc2)⟩

/-- Variations that are cut off are slowly small. -/
private theorem IsSlowlySmall.cut (hu : Continuous (direction he u)) {v m : Y → Fin 3 → ℝ}
    (hv : Continuous v) (hm : Continuous m) {τ ρ : ℝ} {V : Y → SpinorPair} (hV : Continuous V)
    {ψ : Y → ℝ} (hψ : Continuous ψ) (hψ1 : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (h : IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) fun _ => V) :
    IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) fun _ y => ψ y • V y := by
  have h1c : Continuous fun _ : ℝ × Y => (1 : ℝ) := continuous_const
  have hn (y : Y) (W : SpinorPair) : ‖ψ y • W‖ ≤ 1 * ‖W‖ + 0 * ‖W‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hψ1 y).1, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_right (hψ1 y).2 (norm_nonneg _)
  have hV' : Continuous fun p : ℝ × Y => V p.2 := hV.comp continuous_snd
  have hW' : Continuous fun p : ℝ × Y => ψ p.2 • V p.2 := (hψ.smul hV).comp continuous_snd
  have hf {W : ℝ → Y → SpinorPair} (hW : Continuous fun p : ℝ × Y => W p.1 p.2) :=
    continuous_fastVariation (he := he) (u := u) (v := fun _ => v) (m := fun _ => m)
      (χ := fun _ _ => 1) hu (hv.comp continuous_snd) (hm.comp continuous_snd) h1c hW
  refine fun s => ⟨?_, ?_⟩
  · have h2 := windowFour_le_add he (f := fun _ => V) (g := fun _ => V) (h := fun _ y => ψ y • V y)
      hV' hV' hW' zero_le_one le_rfl (fun t y => hn y _) s
    rw [one_mul, zero_mul, add_zero] at h2
    exact h2.trans (h s).1
  · have h2 := windowFour_le_add he (hf (W := fun _ => V) hV') (hf (W := fun _ => V) hV')
      (hf (W := fun _ y => ψ y • V y) hW') zero_le_one le_rfl
      (fun t y => by
        rw [show fastVariation he u (fun _ => v) (fun _ => m) (fun _ _ => 1)
          (fun _ y => ψ y • V y) t y = ψ y • fastVariation he u (fun _ => v) (fun _ => m)
            (fun _ _ => 1) (fun _ => V) t y by
          simp only [fastVariation, (isLinearMap_slowPart _ _ _).map_smul, one_smul, smul_sub]]
        exact hn y _) s
    rw [one_mul, zero_mul, add_zero] at h2
    exact h2.trans (h s).2

/-- **Pairs near a pair** near a start, in the same gauge, are near the start. -/
private theorem exists_isNearbyOver_variation
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {τ τ' ρ : ℝ} (hρ : 0 < ρ)
    (hτ : 2 ≤ ρ ^ (τ' - τ)) : ∃ δ > 0, ∀ {v m : Y → Fin 3 → ℝ}, Continuous v →
      (∀ y, v y ⬝ᵥ v y = 1) → Continuous m → (∀ y, m y ⬝ᵥ m y ≤ 1) →
      ∀ {A φ : Y → ℍ[ℝ]} {O B : Set Y} {V : Y → SpinorPair} {x w w' : MonopoleFloer.Field Y}
        {g : Y → ℂ} {ψ : Y → ℝ}, IsNearbyOver he u v m τ ρ A φ O V x →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ → (∀ y, ψ y ∈ Icc (0 : ℝ) 1) → IsSmoothField w →
      IsSmoothField w' → (∀ y ∈ tsupport ψ, y ∈ O ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1 ∧
        (gaugeField he u g w).1 y = x.1 y ∧ (gaugeField he u g w).2 y = x.2 y) →
      (∀ y, ‖w'.1 y - w.1 y‖ ≤ δ ∧ ‖w'.2 y - w.2 y‖ ≤ δ) → (∀ y ∈ B, ψ y = 1) →
      IsNearbyOver he u v m τ' ρ A φ B (fun y => ψ y • variation A φ (gaugeField he u g w') y)
        (gaugeField he u g w') := by
  obtain ⟨δ, hδ, H⟩ := exists_isSlowlySmall_of_norm_le (τ := τ) hu.continuous hu1 hρ
  refine ⟨δ / 2, half_pos hδ, fun {v m} hv hv1 hm hm1 A φ O B V x w w' g ψ h hψ hψ1 hw hw' hg hd
    hB => ?_⟩
  obtain ⟨d, hdd⟩ : ∃ d : Y → SpinorPair, d = fun y => WithLp.toLp 2
    ((1 / 2 : ℝ) • star (imQ (w.1 y - w'.1 y)), spinorSMul (direction he u y) (g y)
      (w'.2 y - w.2 y)) := ⟨_, rfl⟩
  have h1 : (fun y => ψ y • variation A φ (gaugeField he u g w') y) =
      fun y => ψ y • V y + ψ y • d y := by
    funext y
    by_cases hy : y ∈ tsupport ψ
    · obtain ⟨hyO, -, -, h2, h3⟩ := hg y hy
      rw [← smul_add]
      congr 1
      have h4 := h.form_eq y hyO
      have h5 := h.spinor_eq y hyO
      have h6 : imQ ((gaugeField he u g w').1 y) =
          A y - 2 * star (V y).fst - imQ (w.1 y - w'.1 y) := by
        rw [h4, ← h2]
        refine .trans ?_ (imQCLM.map_sub ((gaugeField he u g w).1 y) (w.1 y - w'.1 y))
        refine congrArg imQ (funext fun k => ?_)
        simp only [gaugeField, Pi.sub_apply]
        ring
      have h7 : (gaugeField he u g w').2 y = φ y + (V y).snd +
          spinorSMul (direction he u y) (g y) (w'.2 y - w.2 y) := by
        rw [h5, ← h3]
        simp only [gaugeField, spinorSMul, sub_mul]
        abel
      rw [hdd]
      refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
      · change (1 / 2 : ℝ) • star (A y - imQ ((gaugeField he u g w').1 y)) =
          (V y).fst + (1 / 2 : ℝ) • star (imQ (w.1 y - w'.1 y))
        have h8 : star (2 * star (V y).fst) = (2 : ℝ) • (V y).fst := by
          rw [two_mul, star_add, star_star, two_smul]
        rw [h6, sub_sub, sub_sub_cancel, star_add, h8]
        module
      · change (gaugeField he u g w').2 y - φ y = (V y).snd + _
        rw [h7]
        abel
    · rw [image_eq_zero_of_notMem_tsupport hy]
      simp
  have hds : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => ψ y • d y := fun y => by
    by_cases hy : y ∈ tsupport ψ
    · have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
          fun y => (1 / 2 : ℝ) • star (imQ (w.1 y - w'.1 y)) :=
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
          (contMDiff_star_quaternion (imQCLM.contMDiff.comp (hw.1.sub hw'.1)))
      have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
          (fun y => spinorSMul (direction he u y) (g y) (w'.2 y - w.2 y)) y :=
        contDiff_spinorSMul.contMDiff.contMDiffAt.comp y
          ((hu y).prodMk_space ((hg y hy).2.1.prodMk_space ((hw'.2.sub hw.2) y)))
      rw [hdd]
      exact (hψ y).smul ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ]
        ℍ[ℝ]).symm.contDiff.contMDiff.contMDiffAt.comp y ((h2 y).prodMk_space h3))
    · exact (contMDiffAt_const (c := (0 : SpinorPair))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hy).mono fun p hp => by
          simp only [hp, Pi.zero_apply, zero_smul])
  have hdn (y : Y) : ‖ψ y • d y‖ ≤ δ := by
    by_cases hy : y ∈ tsupport ψ
    · have h2 : ‖(1 / 2 : ℝ) • star (imQ (w.1 y - w'.1 y))‖ ≤ δ / 2 := by
        rw [norm_smul, norm_star, Real.norm_of_nonneg (by norm_num)]
        have h3 := VortexLine.norm_imQ_le (a := w.1 y - w'.1 y)
        have h4 := (hd y).1
        rw [norm_sub_rev] at h4
        linarith
      have h3 : ‖spinorSMul (direction he u y) (g y) (w'.2 y - w.2 y)‖ ≤ δ / 2 := by
        rw [norm_spinorSMul (by simpa [dotProduct, Fin.sum_univ_three, sq] using hu1 y)
          (hg y hy).2.2.1]
        exact (hd y).2
      rw [norm_smul, Real.norm_of_nonneg (hψ1 y).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hψ1 y).2).trans ?_
      rw [hdd, ← sq_le_sq₀ (norm_nonneg _) hδ.le, WithLp.prod_norm_sq_eq_of_L2]
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      exact (add_le_add h4 h5).trans (by nlinarith [sq_nonneg δ])
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, norm_zero]
      exact hδ.le
  have hV := h.contMDiff
  have hcont {W : Y → SpinorPair} (hW : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W) :
      Continuous fun p : ℝ × Y => W p.2 := hW.continuous.comp continuous_snd
  refine ⟨?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [h1]
    exact (hψ.smul hV).add hds
  · rw [h1]
    exact IsSlowlySmall.add (V₁ := fun _ y => ψ y • V y) (V₂ := fun _ y => ψ y • d y) hu.continuous
      (hv.comp continuous_snd) (hm.comp continuous_snd) continuous_const hρ hτ
        (hcont (hψ.smul hV)) (hcont hds)
        (h.isSlowlySmall.cut hu.continuous hv hm hV.continuous hψ.continuous hψ1)
        (H hv hv1 hm hm1 hds.continuous hdn)
  · rw [hB y hy, one_smul]
    change A y - 2 * star ((1 / 2 : ℝ) • star (A y - imQ ((gaugeField he u g w').1 y))) = _
    rw [Quaternion.star_smul, star_star, mul_smul_comm, two_mul, ← two_smul ℝ, smul_smul]
    norm_num
  · rw [hB y hy, one_smul]
    exact add_sub_cancel _ _

section Main

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (y : Y) → TangentSpace (𝓡 3) y}

variable (hu : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hu1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (K : ℝ) {B O : Set Y} (hB : IsClosed B)
  (hO : IsOpen O) (hBO : B ⊆ O)
include hu hu1 hB hO hBO

/-- **A path of pairs near a start** up to gauge is near the start in gauges that change
continuously. -/
theorem exists_continuous_isNearbyOver {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 2 * τ < τ')
    (hτ1 : τ' ≤ 1 / 4) : ∃ ρ₀ : ℝ, ∀ (ρ τ₀ : ℝ) (w v m : Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) {k : ℕ}
      (W : Fin k → ℝ → Y → SpinorPair) (A φ : Y → ℍ[ℝ]) (V₀ : Y → SpinorPair)
      (z : ℝ → MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      IsMovingStart he u (fun _ => w) (fun _ => v) (fun _ => m) K τ₀ ρ χ W (fun _ => A)
        (fun _ => φ) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsSmoothField (z s) ∧
        ∀ k, Tendsto (fun t => fieldNorm e k (z t - z s)) (𝓝[Icc 0 1] s) (𝓝 0)) →
      IsNearbyOver he u v m τ ρ A φ O V₀ (z 0) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ (g : Y → ℂ) (V : Y → SpinorPair),
        (∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1) ∧
          IsNearbyOver he u v m τ ρ A φ O V (gaugeField he u g (z s))) →
      ∃ (n : ℕ) (f : Fin n → Y → ℝ) (μ : Fin n → ℝ → ℝ) (V : ℝ → Y → SpinorPair),
        (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f j) ∧ Continuous (μ j) ∧ μ j 0 = 0) ∧
        ContinuousOn (fun p : ℝ × Y => V p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, IsNearbyOver he u v m τ' ρ A φ B (V s)
          (gaugeField he u (fun y => exp ((∑ j, μ j s * f j y : ℝ) * I)) (z s)) := by
  obtain ⟨O₁, hO₁, hBO₁, hO₁O⟩ := normal_exists_closure_subset hB hO hBO
  obtain ⟨O₂, hO₂, hBO₂, hO₂O⟩ := normal_exists_closure_subset hB hO₁ hBO₁
  obtain ⟨ψ₁, -, hψ₁, hψ₁1, hψ₁O, hψ₁I, -⟩ := exists_cutoff he isClosed_closure hO hO₁O
  obtain ⟨ψ₂, -, hψ₂, hψ₂1, hψ₂O, hψ₂I, -⟩ := exists_cutoff he hB hO₂ hBO₂
  obtain ⟨d, hd⟩ : ∃ d, d = τ' / 4 - τ / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; linarith
  obtain ⟨ρ₁, FILL⟩ := exists_forall_isNearbyOver he hu hu1 K isClosed_closure hO₁ hO₂O
    (τ := τ + d) (τ' := τ' - d) (by linarith) (by linarith) (by linarith)
  obtain ⟨ρ₂, H2⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hd0).eventually_ge_atTop 2)
  refine ⟨max 1 (max ρ₁ ρ₂), fun ρ τ₀ w v m χ k W A φ V₀ z hρ hstart hz h0 h => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h2 := H2 ρ hρ₂
  have hc : Continuous fun y : Y => ((0 : ℝ), y) := continuous_const.prodMk continuous_id
  have hv : Continuous v := hstart.contMDiff_unit.continuous.comp hc
  have hm : Continuous m := hstart.isUniformlyOnto.continuous_plane.comp hc
  have hv1 (y : Y) : v y ⬝ᵥ v y = 1 := hstart.dotProduct_unit 0 y
  have hm1 (y : Y) : m y ⬝ᵥ m y ≤ 1 := hstart.isUniformlyOnto.dotProduct_plane_le 0 y
  obtain ⟨δ₁, hδ₁, room₁⟩ := exists_isNearbyOver_variation (τ := τ) (τ' := τ + d) hu hu1 hρ0
    (by simpa using h2)
  obtain ⟨δ₂, hδ₂, room₂⟩ := exists_isNearbyOver_variation (τ := τ + d) (τ' := τ') hu hu1 hρ0
    (h2.trans (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)))
  obtain ⟨δ₃, hδ₃, room₃⟩ := exists_isNearbyOver_variation (τ := τ' - d) (τ' := τ') hu hu1 hρ0
    (by simpa using h2)
  -- times that are near each other
  obtain ⟨C, hC, hC'⟩ := exists_norm_le_fieldNorm he
  have hnear {s δ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ) : ∀ᶠ t in 𝓝[Icc 0 1] s, ∀ y,
      ‖(z t).1 y - (z s).1 y‖ ≤ δ ∧ ‖(z t).2 y - (z s).2 y‖ ≤ δ := by
    have h3 := ((hz s hs).2 2).const_mul C
    rw [mul_zero] at h3
    filter_upwards [h3.eventually_le_const hδ, self_mem_nhdsWithin] with t h4 ht y
    have h5 := hC' (z t - z s) ⟨(hz t ht).1.1.sub (hz s hs).1.1, (hz t ht).1.2.sub (hz s hs).1.2⟩ y
    exact ⟨h5.1.trans h4, h5.2.trans h4⟩
  let ph (θ : C^∞⟮𝓡 3, Y; 𝓘(ℝ, ℝ), ℝ⟯) (y : Y) : ℂ := exp (θ y * I)
  have hexp {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => exp (f y * I) :=
    (ofRealCLM.contDiff.mul contDiff_const).cexp.contMDiff.comp hf
  have hph (θ : C^∞⟮𝓡 3, Y; 𝓘(ℝ, ℝ), ℝ⟯) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (ph θ) := hexp θ.contMDiff
  have hph1 (θ : C^∞⟮𝓡 3, Y; 𝓘(ℝ, ℝ), ℝ⟯) (y : Y) : ‖ph θ y‖ = 1 := norm_exp_ofReal_mul_I _
  have hne {c : ℂ} (h : ‖c‖ = 1) : c ≠ 0 := norm_pos_iff.1 (h ▸ one_pos)
  let S (t : ℝ) (θ : C^∞⟮𝓡 3, Y; 𝓘(ℝ, ℝ), ℝ⟯) : Prop := ∃ (g : Y → ℂ) (V : Y → SpinorPair),
    (∀ y ∈ O, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y ∧ ‖g y‖ = 1) ∧ (∀ y ∈ O₂, g y = ph θ y) ∧
      IsNearbyOver he u v m (τ + d) ρ A φ O₁ V (gaugeField he u g (z t))
  let V' (t : ℝ) (θ : C^∞⟮𝓡 3, Y; 𝓘(ℝ, ℝ), ℝ⟯) (y : Y) : SpinorPair :=
    ψ₂ y • variation A φ (gaugeField he u (ph θ) (z t)) y
  let R (t : ℝ) (θ : C^∞⟮𝓡 3, Y; 𝓘(ℝ, ℝ), ℝ⟯) : Prop := IsNearbyOver he u v m τ' ρ A φ B (V' t θ)
    (gaugeField he u (ph θ) (z t))
  have hψ₂B (y : Y) (hy : y ∈ B) : ψ₂ y = 1 :=
    (eventually_nhdsSet_iff_forall.1 hψ₂1 y hy).self_of_nhds
  have hO₂₁ : O₂ ⊆ O₁ := subset_closure.trans hO₂O
  have hO₁' : O₁ ⊆ O := subset_closure.trans hO₁O
  have hSR : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, S t θ → R t θ := by
    rintro t ht θ ⟨g, V, hg, hθ, hV⟩
    refine room₂ hv hv1 hm hm1 hV hψ₂ hψ₂I (hz t ht).1 (hz t ht).1 (fun y hy => ?_)
      (fun y => by simpa using hδ₂.le) hψ₂B
    have hy2 := hψ₂O hy
    have h3 : ph θ =ᶠ[𝓝 y] g := by
      filter_upwards [hO₂.mem_nhds hy2] with p hp using (hθ p hp).symm
    refine ⟨hO₂₁ hy2, hph θ y, hph1 θ y, ?_, ?_⟩
    · funext i
      simp only [gaugeField, frameDeriv_eq_of_eventuallyEq h3 i, h3.self_of_nhds]
    · simp only [gaugeField, h3.self_of_nhds]
  have hS0 : S 0 0 := ⟨fun _ => 1, V₀, fun y _ => ⟨contMDiffAt_const, norm_one⟩,
    fun y _ => by
      change (1 : ℂ) = exp (((0 : ℝ) : ℂ) * I)
      simp, by
      rw [gaugeField_one]
      exact h0.mono hρ1 (by linarith) hO₁'⟩
  have hstep : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 s₀, ∀ s ∈ U ∩ Icc 0 1, ∀ θ, S s θ → ∃ f,
      (∀ t ∈ U ∩ Icc 0 1, S t (θ + f)) ∧
        ∀ᶠ t in 𝓝[Icc 0 1] s, ∀ l ∈ Icc (0 : ℝ) 1, R t (θ + l • f) := by
    intro s₀ hs₀
    obtain ⟨g, V, hg, hV⟩ := h s₀ hs₀
    obtain ⟨U, hU, hUd⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hnear hs₀ hδ₁)
    have hgood (t) (ht : t ∈ U ∩ Icc 0 1) := room₁ (B := O₁) hv hv1 hm hm1 hV hψ₁ hψ₁I (hz s₀ hs₀).1
      (hz t ht.2).1 (fun y hy => ⟨hψ₁O hy, (hg y (hψ₁O hy)).1, (hg y (hψ₁O hy)).2, rfl, rfl⟩)
        (hUd ht)
      fun y hy => (eventually_nhdsSet_iff_forall.1 hψ₁1 y (subset_closure hy)).self_of_nhds
    refine ⟨U, hU, fun s hs θ ⟨g₀, V₀, hg₀, hθ, hV₀⟩ => ?_⟩
    -- between the two phases
    obtain ⟨f, V₁, hf, -, hfg, -, hV₁⟩ := FILL ρ τ₀ w v m χ W A φ V₀ _ (gaugeField he u g₀ (z s))
      (gaugeField he u g (z s)) (fun y => (g₀ y)⁻¹ * g y) hρ₁ hstart hV₀ (hgood s hs) fun y hy => by
        obtain ⟨h3, h4⟩ := hg y (hO₁' hy)
        obtain ⟨h5, h6⟩ := hg₀ y (hO₁' hy)
        have h7 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => (g₀ y)⁻¹ * g y) y :=
          contDiff_mul.contMDiff.contMDiffAt.comp y
            (((contDiffAt_inv ℝ (hne h6)).contMDiffAt.comp y h5).prodMk_space h3)
        have h8 : ‖(g₀ y)⁻¹ * g y‖ = 1 := by rw [norm_mul, norm_inv, h6, h4, inv_one, one_mul]
        refine ⟨h7, h8, gaugeField_gaugeField_apply (hu1 y) h7 h5 (hne h8) (hne h6) ?_ (z s)⟩
        filter_upwards [hO₁.mem_nhds hy] with p hp
        rw [mul_inv_cancel_left₀ (hne (hg₀ p (hO₁' hp)).2)]
    let f' : C^∞⟮𝓡 3, Y; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf⟩
    refine ⟨f', fun t ht => ⟨g, _, hg, fun y hy => ?_, hgood t ht⟩, ?_⟩
    · have h3 := hfg y (subset_closure hy)
      have h4 := hθ y hy
      rw [inv_mul_eq_iff_eq_mul₀ (hne (hg₀ y (hO₁' (hO₂₁ hy))).2), h4] at h3
      rw [h3, ← exp_add, ← add_mul, ← ofReal_add]
      rfl
    filter_upwards [hnear hs.2 hδ₃, self_mem_nhdsWithin] with t ht htI l hl
    refine room₃ hv hv1 hm hm1 (hV₁ l hl) hψ₂ hψ₂I (hz s hs.2).1 (hz t htI).1 (fun y hy => ?_) ht
      hψ₂B
    have hy2 := hψ₂O hy
    have h3 : (fun y => exp (l * f y * I)) = ph (l • f') := funext fun y => by
      rw [← ofReal_mul]
      rfl
    obtain ⟨h4, h5⟩ := hg₀ y (hO₁' (hO₂₁ hy2))
    obtain ⟨h6, h7⟩ := gaugeField_gaugeField_apply (he := he) (u := u) (k := ph (θ + l • f'))
      (hu1 y) (hph (l • f') y) h4 (hne (hph1 _ y)) (hne h5) (by
        filter_upwards [hO₂.mem_nhds hy2] with p hp
        rw [hθ p hp, ← exp_add, ← add_mul, ← ofReal_add]
        rfl) (z s)
    rw [h3]
    exact ⟨subset_closure hy2, hph _ y, hph1 _ y, h6.symm, h7.symm⟩
  obtain ⟨n, f, μ, hμ, hμ0, hR⟩ := exists_chain hSR hstep hS0
  have hsum (t : ℝ) : ⇑(0 + ∑ i, μ i t • f i) = fun y => ∑ i, μ i t * f i y := by
    rw [zero_add]
    refine (map_sum ContMDiffMap.coeFnAddMonoidHom _ _).trans (funext fun y => ?_)
    rw [Finset.sum_apply]
    rfl
  refine ⟨n, fun i => f i, μ, fun t => V' t (0 + ∑ i, μ i t • f i),
    fun i => ⟨(f i).contMDiff, hμ i, hμ0 i⟩, ?_, fun t ht => ?_⟩
  · have hF : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (Fin n → ℝ) × Y => ∑ i, p.1 i * f i p.2 :=
      contMDiff_finsetSum fun i _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
        i).contMDiff.comp contMDiff_fst).mul ((f i).contMDiff.comp contMDiff_snd)
    have hμ' : Continuous fun p : ℝ × Y => ((fun i => μ i p.1 : Fin n → ℝ), p.2) :=
      (continuous_pi fun i => (hμ i).comp continuous_fst).prodMk continuous_snd
    have hF1 := hF.continuous.comp hμ'
    have hF2 (k : Fin 3) := (contMDiff_frameDeriv_family he k
      (F := fun c y => ∑ i, c i * f i y) hF).continuous.comp hμ'
    have hform (t : ℝ) : (gaugeField he u (ph (0 + ∑ i, μ i t • f i)) (z t)).1 =
        fun y k => (z t).1 y k - 2 * frameDeriv e k (fun y => ∑ i, μ i t * f i y) y := by
      rw [← hsum t]
      exact gaugeField_exp_fst (0 + ∑ i, μ i t • f i).contMDiff (z t)
    have h3 := continuousOn_of_forall_eventually (g := fun t => (z t).1)
      (fun t ht => (hz t ht).1.1.continuous) fun t ht δ hδ =>
        (hnear ht hδ).mono fun s hs y => (hs y).1
    have h4 := continuousOn_of_forall_eventually (g := fun t => (z t).2)
      (fun t ht => (hz t ht).1.2.continuous) fun t ht δ hδ =>
        (hnear ht hδ).mono fun s hs y => (hs y).2
    have h5 : ContinuousOn (fun p : ℝ × Y => imQ ((gaugeField he u (ph (0 + ∑ i, μ i p.1 • f i))
        (z p.1)).1 p.2)) (Icc 0 1 ×ˢ univ) := by
      simp only [hform]
      exact imQCLM.continuous.comp_continuousOn (continuousOn_pi.2 fun k =>
        (continuousOn_pi.1 h3 k).sub (continuous_const.mul (hF2 k)).continuousOn)
    have h6 : ContinuousOn (fun p : ℝ × Y => (gaugeField he u (ph (0 + ∑ i, μ i p.1 • f i))
        (z p.1)).2 p.2) (Icc 0 1 ×ˢ univ) := by
      simp only [gaugeField, ph, hsum]
      exact contDiff_spinorSMul.continuous.comp_continuousOn
        ((hu.continuous.comp continuous_snd).continuousOn.prodMk
          (((continuous_ofReal.comp hF1).mul continuous_const).cexp.continuousOn.prodMk h4))
    exact (hψ₂.continuous.comp continuous_snd).continuousOn.smul
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp_continuousOn
        (((hstart.contMDiff_form.continuous.continuousOn.sub h5).star.const_smul (1 / 2 : ℝ)).prodMk
          (h6.sub hstart.contMDiff_spinor.continuous.continuousOn)))
  · have h3 := hR t ht
    simp only [R, ph, hsum] at h3
    exact h3

end Main

end SeibergWitten.VortexSurface
