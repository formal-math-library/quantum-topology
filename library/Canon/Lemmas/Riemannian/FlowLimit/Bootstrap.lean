/-
Bounds on all derivatives of the Christoffel symbols of a blowing-up flow, in a chart.
-/
import Canon.Lemmas.Riemannian.FlowLimit.SmoothLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The bootstrap for the Christoffel symbols

The data of a flow in a chart enter only through their bilinear relations: a family `Γ` with
`∂Γ/∂t = B(G, A 1)`, a family `G` with space derivative `LG(Γ, G)`, and families `A m`, `m ≥ 1`,
with space derivative `J (A (m+1)) + L(Γ, A m)`. For a flow these are the Christoffel symbols,
the inverse metric and the components of the covariant derivatives of the Ricci tensor.

If `G = O(r)` and `A m = O(r^(-a))` for a positive function `r`, and `r^(1-a)` is dominated by
the time derivative of a bounded function, then every space derivative of `Γ` is bounded, those
of `G` are `O(r)` and those of `A m` are `O(r^(-a))`.
-/

open Set Filter Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace SmoothLimit

variable {E V W X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set E}

/-- The derivatives up to order `k` of a bilinear expression are bounded by the products of the
bounds for the derivatives of its arguments. -/
theorem norm_iteratedFDeriv_bilin_le (hU : IsOpen U) (B : V →L[ℝ] W →L[ℝ] X) {f : E → V}
    {g : E → W} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {y : E} (hy : y ∈ U)
    {k : ℕ} {a b : ℝ} (ha : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f y‖ ≤ a)
    (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g y‖ ≤ b) :
    ‖iteratedFDeriv ℝ k (fun z => B (f z) (g z)) y‖ ≤ ‖B‖ * 2 ^ k * (a * b) := by
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hy (n := k)
    (WithTop.coe_le_coe.2 le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hy] at h
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
  calc _ ≤ _ := h
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (a * b) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (ha i (Finset.mem_range_succ_iff.1 hi))
          (hb (k - i) (Nat.sub_le _ _)) (norm_nonneg _) ha0) (Nat.cast_nonneg _)
    _ = ‖B‖ * 2 ^ k * (a * b) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring

/-- The next derivative of a map whose derivative is a given expression. -/
theorem norm_iteratedFDeriv_succ_eq (hU : IsOpen U) {f : E → V} {h : E → E →L[ℝ] V}
    (he : EqOn (fderiv ℝ f) h U) {y : E} (hy : y ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ (k + 1) f y‖ = ‖iteratedFDeriv ℝ k h y‖ := by
  rw [← norm_iteratedFDeriv_fderiv,
    ((he.eventuallyEq_of_mem (hU.mem_nhds hy)).iteratedFDeriv ℝ k).eq_of_nhds]

variable {Z : ℕ → Type*} [∀ m, NormedAddCommGroup (Z m)] [∀ m, NormedSpace ℝ (Z m)]

/-- The bilinear relations between the Christoffel symbols, the inverse metric and the covariant
derivatives of the curvature of a flow, on a time interval `(b, T)` and an open set of a chart. -/
structure BootstrapData (U : Set E) (b T : ℝ) (Γ : ℝ → E → V) (G : ℝ → E → W)
    (A : (m : ℕ) → ℝ → E → Z m) where
  /-- The bilinear expression of the time derivative of `Γ`. -/
  B : W →L[ℝ] Z 1 →L[ℝ] V
  /-- The bilinear expression of the space derivative of `G`. -/
  LG : V →L[ℝ] W →L[ℝ] E →L[ℝ] W
  /-- The linear part of the space derivative of `A m`. -/
  J : (m : ℕ) → Z (m + 1) →L[ℝ] E →L[ℝ] Z m
  /-- The bilinear part of the space derivative of `A m`. -/
  L : (m : ℕ) → V →L[ℝ] Z m →L[ℝ] E →L[ℝ] Z m
  isOpen : IsOpen U
  smoothΓ : ContDiffOn ℝ ∞ (Function.uncurry Γ) (Ioo b T ×ˢ U)
  smoothG : ∀ t ∈ Ioo b T, ContDiffOn ℝ ∞ (G t) U
  smoothA : ∀ m, 1 ≤ m → ∀ t ∈ Ioo b T, ContDiffOn ℝ ∞ (A m t) U
  timeΓ : ∀ t ∈ Ioo b T, ∀ y ∈ U, HasDerivAt (fun s => Γ s y) (B (G t y) (A 1 t y)) t
  spaceG : ∀ t ∈ Ioo b T, EqOn (fderiv ℝ (G t)) (fun y => LG (Γ t y) (G t y)) U
  spaceA : ∀ m, 1 ≤ m → ∀ t ∈ Ioo b T,
    EqOn (fderiv ℝ (A m t)) (fun y => J m (A (m + 1) t y) + L m (Γ t y) (A m t y)) U

variable {b T : ℝ} {Γ : ℝ → E → V} {G : ℝ → E → W} {A : (m : ℕ) → ℝ → E → Z m}

namespace BootstrapData

/-- The map `Γ t` is smooth at each time. -/
theorem smoothΓ_at (D : BootstrapData U b T Γ G A) {t : ℝ} (ht : t ∈ Ioo b T) :
    ContDiffOn ℝ ∞ (Γ t) U :=
  D.smoothΓ.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩

/-- Time derivatives of the space derivatives of `Γ`. -/
theorem hasDerivAt_iteratedFDeriv (D : BootstrapData U b T Γ G A) {t : ℝ} (ht : t ∈ Ioo b T)
    {y : E} (hy : y ∈ U) (j : ℕ) :
    HasDerivAt (fun s => iteratedFDeriv ℝ j (Γ s) y)
      (iteratedFDeriv ℝ j (fun z => D.B (G t z) (A 1 t z)) y) t :=
  (SmoothLimit.hasDerivAt_iteratedFDeriv isOpen_Ioo D.isOpen D.smoothΓ
    (f' := fun t z => D.B (G t z) (A 1 t z)) D.timeΓ j).2 t ht y hy

/-- The time derivative of the `j`-th space derivative of `Γ` is `O(r^(1-a))`, given the bounds
on the derivatives of `G` and `A 1` up to that order. -/
theorem norm_time_le (D : BootstrapData U b T Γ G A) {r : ℝ → E → ℝ} {a : ℝ} {j : ℕ}
    {t : ℝ} (ht : t ∈ Ioo b T) {y : E} (hy : y ∈ U) (hr : 0 < r t y) {C : ℝ}
    (hG : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (G t) y‖ ≤ C * r t y)
    (hA : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (A 1 t) y‖ ≤ C * r t y ^ (-a)) :
    ‖iteratedFDeriv ℝ j (fun z => D.B (G t z) (A 1 t z)) y‖ ≤
      ‖D.B‖ * 2 ^ j * C ^ 2 * r t y ^ (1 - a) := by
  refine (norm_iteratedFDeriv_bilin_le D.isOpen D.B (D.smoothG t ht) (D.smoothA 1 le_rfl t ht) hy
    hG hA).trans (le_of_eq ?_)
  rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  ring

/-- Every space derivative of `Γ` is bounded up to the final time on a compact set, those of `G`
are `O(r)` and those of each `A m` are `O(r^(-a))`. -/
theorem exists_bound (D : BootstrapData U b T Γ G A) {r : ℝ → E → ℝ} {a t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo b T) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (hr : ∀ t ∈ Ico t₀ T, ∀ y ∈ K, 0 < r t y)
    (hG : ∃ C, ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ‖G t y‖ ≤ C * r t y)
    (hA : ∀ m, 1 ≤ m → ∃ C, ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ‖A m t y‖ ≤ C * r t y ^ (-a))
    {Φ Φ' : ℝ → E → ℝ} (hΦ : ∀ t ∈ Ico t₀ T, ∀ y ∈ K, HasDerivAt (fun s => Φ s y) (Φ' t y) t)
    (hrΦ : ∀ t ∈ Ico t₀ T, ∀ y ∈ K, r t y ^ (1 - a) ≤ Φ' t y)
    (hΦb : ∃ M, ∀ t ∈ Ico t₀ T, ∀ y ∈ K, Φ t y - Φ t₀ y ≤ M) (j : ℕ) :
    ∀ i ≤ j, (∃ C, ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ‖iteratedFDeriv ℝ i (Γ t) y‖ ≤ C) ∧
      (∃ C, ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ‖iteratedFDeriv ℝ i (G t) y‖ ≤ C * r t y) ∧
      ∀ m, 1 ≤ m → ∃ C, ∀ t ∈ Ico t₀ T, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ i (A m t) y‖ ≤ C * r t y ^ (-a) := by
  have hsub : ∀ t ∈ Ico t₀ T, t ∈ Ioo b T := fun t ht => ⟨ht₀.1.trans_le ht.1, ht.2⟩
  have hpow : ∀ t ∈ Ico t₀ T, ∀ y ∈ K, 0 ≤ r t y ^ (-a) := fun t ht y hy =>
    (Real.rpow_pos_of_pos (hr t ht y hy) _).le
  obtain ⟨M, hM⟩ := hΦb
  -- a bound for `Γ` follows from those for `G` and `A 1`
  have hΓ : ∀ i, ∀ C : ℝ, (∀ l ≤ i, ∀ t ∈ Ico t₀ T, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ l (G t) y‖ ≤ C * r t y) →
      (∀ l ≤ i, ∀ t ∈ Ico t₀ T, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ l (A 1 t) y‖ ≤ C * r t y ^ (-a)) →
      ∃ C', ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ‖iteratedFDeriv ℝ i (Γ t) y‖ ≤ C' := by
    intro i C hg ha
    set c := ‖D.B‖ * 2 ^ i * C ^ 2 with hc
    have hc0 : 0 ≤ c := by positivity
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn
      ((((D.smoothΓ_at ht₀).continuousOn_iteratedFDerivWithin (m := i)
        (WithTop.coe_le_coe.2 le_top) D.isOpen.uniqueDiffOn).congr fun y hy =>
          (iteratedFDerivWithin_of_isOpen i D.isOpen hy).symm).mono hKU)
    refine ⟨N + c * M, fun t ht y hy => ?_⟩
    have h := norm_sub_le_of_dominated (X := K) (T := T) (a := t₀)
      (f := fun s y => iteratedFDeriv ℝ i (Γ s) y)
      (f' := fun s y => iteratedFDeriv ℝ i (fun z => D.B (G s z) (A 1 s z)) y)
      (Φ := fun s y => c * Φ s y) (Φ' := fun s y => c * Φ' s y)
      (fun s hs y => D.hasDerivAt_iteratedFDeriv (hsub s hs) (hKU y.2) i)
      (fun s hs y => (hΦ s hs y y.2).const_mul c)
      (fun s hs y => (D.norm_time_le (hsub s hs) (hKU y.2) (hr s hs y y.2)
        (fun l hl => hg l hl s hs y y.2) (fun l hl => ha l hl s hs y y.2)).trans
          (mul_le_mul_of_nonneg_left (hrΦ s hs y y.2) hc0))
      le_rfl ht.1 ht.2 ⟨y, hy⟩
    have h' : ‖iteratedFDeriv ℝ i (Γ t) y‖ ≤
        ‖iteratedFDeriv ℝ i (Γ t₀) y‖ + c * (Φ t y - Φ t₀ y) := by
      rw [mul_sub]
      linarith [norm_le_insert' (iteratedFDeriv ℝ i (Γ t) y) (iteratedFDeriv ℝ i (Γ t₀) y)]
    exact h'.trans (add_le_add (hN y hy) (mul_le_mul_of_nonneg_left (hM t ht y hy) hc0))
  induction j with
  | zero =>
    intro i hi
    obtain rfl := Nat.le_zero.1 hi
    obtain ⟨CG, hCG⟩ := hG
    obtain ⟨CA, hCA⟩ := hA 1 le_rfl
    refine ⟨hΓ 0 (max CG CA) ?_ ?_, ⟨CG, fun t ht y hy => ?_⟩, fun m hm => ?_⟩
    · intro l hl t ht y hy
      obtain rfl := Nat.le_zero.1 hl
      simpa using (hCG t ht y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hr t ht y hy).le)
    · intro l hl t ht y hy
      obtain rfl := Nat.le_zero.1 hl
      simpa using (hCA t ht y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpow t ht y hy))
    · simpa using hCG t ht y hy
    · obtain ⟨C, hC⟩ := hA m hm
      exact ⟨C, fun t ht y hy => by simpa using hC t ht y hy⟩
  | succ j ih =>
    intro i hi
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact ih i (Nat.le_of_lt_succ h)
    obtain rfl : i = j + 1 := le_antisymm hi h
    -- uniform constants for the lower orders
    choose! cΓ hcΓ using fun i (hi : i ≤ j) => (ih i hi).1
    choose! cG hcG using fun i (hi : i ≤ j) => (ih i hi).2.1
    choose! cA hcA using fun i (hi : i ≤ j) => (ih i hi).2.2
    set S : (ℕ → ℝ) → ℝ := fun c => ∑ i ∈ Finset.range (j + 1), |c i| with hS
    have hle : ∀ (c : ℕ → ℝ), ∀ i ≤ j, c i ≤ S c := fun c i hi =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range_succ_iff.2 hi))
    have bΓ : ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ∀ i ≤ j, ‖iteratedFDeriv ℝ i (Γ t) y‖ ≤ S cΓ :=
      fun t ht y hy i hi => (hcΓ i hi t ht y hy).trans (hle _ i hi)
    have bG : ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ∀ i ≤ j,
        ‖iteratedFDeriv ℝ i (G t) y‖ ≤ S cG * r t y := fun t ht y hy i hi =>
      (hcG i hi t ht y hy).trans (mul_le_mul_of_nonneg_right (hle _ i hi) (hr t ht y hy).le)
    have bA : ∀ m, 1 ≤ m → ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ∀ i ≤ j,
        ‖iteratedFDeriv ℝ i (A m t) y‖ ≤ S (fun i => cA i m) * r t y ^ (-a) :=
      fun m hm t ht y hy i hi => (hcA i hi m hm t ht y hy).trans
        (mul_le_mul_of_nonneg_right (hle (fun i => cA i m) i hi) (hpow t ht y hy))
    have nG : ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ‖iteratedFDeriv ℝ (j + 1) (G t) y‖ ≤
        ‖D.LG‖ * 2 ^ j * (S cΓ * S cG) * r t y := by
      intro t ht y hy
      rw [norm_iteratedFDeriv_succ_eq D.isOpen (D.spaceG t (hsub t ht)) (hKU hy)]
      refine (norm_iteratedFDeriv_bilin_le D.isOpen D.LG (D.smoothΓ_at (hsub t ht))
        (D.smoothG t (hsub t ht)) (hKU hy) (bΓ t ht y hy) (bG t ht y hy)).trans (le_of_eq ?_)
      ring
    have nA : ∀ m, 1 ≤ m → ∀ t ∈ Ico t₀ T, ∀ y ∈ K, ‖iteratedFDeriv ℝ (j + 1) (A m t) y‖ ≤
        (‖D.J m‖ * S (fun i => cA i (m + 1)) +
          ‖D.L m‖ * 2 ^ j * (S cΓ * S (fun i => cA i m))) * r t y ^ (-a) := by
      intro m hm t ht y hy
      have hs := hsub t ht
      have hyU := hKU hy
      have h1 : ContDiffOn ℝ ∞ (fun z => D.J m (A (m + 1) t z)) U :=
        (D.J m).contDiff.comp_contDiffOn (D.smoothA (m + 1) (by omega) t hs)
      have h2 : ContDiffOn ℝ ∞ (fun z => D.L m (Γ t z) (A m t z)) U :=
        (D.L m).isBoundedBilinearMap.contDiff.comp₂_contDiffOn (D.smoothΓ_at hs)
          (D.smoothA m hm t hs)
      rw [norm_iteratedFDeriv_succ_eq D.isOpen (D.spaceA m hm t hs) hyU,
        ← iteratedFDerivWithin_of_isOpen j D.isOpen hyU,
        fun_iteratedFDerivWithin_add_apply
          ((h1.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt hyU)
          ((h2.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt hyU)
          D.isOpen.uniqueDiffOn hyU, iteratedFDerivWithin_of_isOpen j D.isOpen hyU,
        iteratedFDerivWithin_of_isOpen j D.isOpen hyU, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine ((D.J m).norm_iteratedFDeriv_comp_left
          ((D.smoothA (m + 1) (by omega) t hs).contDiffAt (D.isOpen.mem_nhds hyU))
          (WithTop.coe_le_coe.2 le_top)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bA (m + 1) (by omega) t ht y hy j le_rfl) (norm_nonneg _)
      · refine (norm_iteratedFDeriv_bilin_le D.isOpen (D.L m) (D.smoothΓ_at hs)
          (D.smoothA m hm t hs) hyU (bΓ t ht y hy) (bA m hm t ht y hy)).trans (le_of_eq ?_)
        ring
    refine ⟨?_, ⟨_, nG⟩, fun m hm => ⟨_, nA m hm⟩⟩
    set CG := ‖D.LG‖ * 2 ^ j * (S cΓ * S cG)
    set CA := ‖D.J 1‖ * S (fun i => cA i 2) + ‖D.L 1‖ * 2 ^ j * (S cΓ * S (fun i => cA i 1))
    set SA := S (fun i => cA i 1)
    refine hΓ (j + 1) (max (max CG (S cG)) (max CA SA)) ?_ ?_ <;> intro l hl t ht y hy
    · rcases Nat.lt_or_ge l (j + 1) with h | h
      · exact (bG t ht y hy l (Nat.le_of_lt_succ h)).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (hr t ht y hy).le)
      · obtain rfl : l = j + 1 := le_antisymm hl h
        exact (nG t ht y hy).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_left _ _)) (hr t ht y hy).le)
    · rcases Nat.lt_or_ge l (j + 1) with h | h
      · exact (bA 1 le_rfl t ht y hy l (Nat.le_of_lt_succ h)).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (hpow t ht y hy))
      · obtain rfl : l = j + 1 := le_antisymm hl h
        exact (nA 1 le_rfl t ht y hy).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (hpow t ht y hy))

end BootstrapData

end SmoothLimit
