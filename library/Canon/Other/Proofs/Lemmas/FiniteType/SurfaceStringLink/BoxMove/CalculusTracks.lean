import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.FiniteType.Box.SubBox
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle

/-!
# Carrying the tracks of one word to those of another

A word may be read at any depth profile. A smooth family of disjoint graphs in the box is the
trace of a diffeomorphism of space that is the identity outside the box, so the tracks of a word
at two profiles, and the tracks of two words for one braid, differ by such a diffeomorphism.

## Main definitions

* `Canon.SlabTangle.timedStrand`: the strand of a word at a profile;
* `Canon.SlabTangle.Carries`: a diffeomorphism supported in the box takes tracks to tracks.

## Main results

* `Canon.SlabTangle.exists_shrink`: a shrinking of the box that fixes its core;
* `Canon.SlabTangle.carries_of_ofWord_eq`: two words for one braid.
-/

noncomputable section

open scoped ContDiff Manifold Topology
open Set Filter Function
open Real (smoothTransition)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-! ### Diffeomorphisms supported in a set -/

/-- A displacement with small derivative is a diffeomorphism. -/
theorem exists_diffeomorph_add {X : V → V} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) : ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, ∀ x, D x = x + X x := by
  obtain ⟨T, U, hT, hU, hUT, hTU, hTX⟩ := exists_displacement_family hX hsmall
  exact ⟨
    { toFun := T 1
      invFun := U 1
      left_inv := hUT 1
      right_inv := hTU 1
      contMDiff_toFun := (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff },
    fun x => (hTX 1 x).trans (by simp [Real.smoothTransition.one])⟩

variable {S : Set V} {Φ Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}

/-- The inverse is supported where the map is. -/
lemma symm_eq_self (h : ∀ x ∉ S, Φ x = x) {x : V} (hx : x ∉ S) : Φ.symm x = x := by
  conv_lhs => rw [← h x hx]
  exact Φ.symm_apply_apply x

/-- A composite is supported where both maps are. -/
lemma trans_eq_self (h : ∀ x ∉ S, Φ x = x) (h' : ∀ x ∉ S, Ψ x = x) {x : V} (hx : x ∉ S) :
    Φ.trans Ψ x = x := by
  simp [h x hx, h' x hx]

/-- A map supported in a set keeps it. -/
lemma mapsTo_support (h : ∀ x ∉ S, Φ x = x) {x : V} (hx : x ∈ S) : Φ x ∈ S := by
  by_contra hn
  have e : Φ x = x := Φ.injective (h _ hn)
  exact hn (e.symm ▸ hx)

/-- A map supported in a set carries it onto itself. -/
lemma image_support (h : ∀ x ∉ S, Φ x = x) : Φ '' S = S :=
  Subset.antisymm (image_subset_iff.2 fun _ hx => mapsTo_support h hx)
    fun x hx => ⟨Φ.symm x, mapsTo_support (fun _ hy => symm_eq_self h hy) hx, Φ.apply_symm_apply x⟩

/-- The map `Φ` read in the coordinates `μ`. -/
def conjugate (μ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := μ.symm.trans (Φ.trans μ)

lemma conjugate_apply (μ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) (x : V) : conjugate μ Φ (μ x) = μ (Φ x) := by
  simp [conjugate]

lemma conjugate_eq_self (μ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) (h : ∀ x ∉ S, Φ x = x) {x : V}
    (hx : x ∉ μ '' S) : conjugate μ Φ x = x := by
  have : μ.symm x ∉ S := fun hm => hx ⟨_, hm, μ.apply_symm_apply x⟩
  simp [conjugate, h _ this]

/-! ### A shrinking of the box -/

/-- A function with small derivative that vanishes on `[a, b]` and points towards it outside. -/
theorem exists_lineShift {a b : ℝ} (hab : a ≤ b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, |deriv g t| ≤ 1 / 6) ∧ (∀ t ∈ Icc a b, g t = 0) ∧
      (∀ t, t < a → 0 < g t) ∧ ∀ t, b < t → g t < 0 := by
  have hc : HasCompactSupport (deriv smoothTransition) :=
    HasCompactSupport.intro (K := Icc (0 : ℝ) 1) isCompact_Icc fun t ht => by
      rcases not_and_or.1 ht with h | h
      · have e : smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := (eventually_lt_nhds
          (not_le.1 h)).mono fun s hs => smoothTransition.zero_of_nonpos hs.le
        rw [e.deriv_eq, deriv_const]
      · have e : smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := (eventually_gt_nhds
          (not_le.1 h)).mono fun s hs => smoothTransition.one_of_one_le hs.le
        rw [e.deriv_eq, deriv_const]
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous
    ((smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set δ : ℝ := 1 / (12 * (B + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨fun t => δ * (smoothTransition (a - t) - smoothTransition (t - b)),
    contDiff_const.mul ((smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).sub
      (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))),
    fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hd : ∀ s, HasDerivAt smoothTransition (deriv smoothTransition s) s := fun s =>
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt
    have h := (((hd (a - t)).comp t ((hasDerivAt_id' t).const_sub a)).sub
      ((hd (t - b)).comp t ((hasDerivAt_id' t).sub_const b))).const_mul δ
    simp only [Function.comp_def, Pi.sub_apply] at h
    rw [h.deriv, abs_mul, abs_of_pos hδ0]
    have h1 : |deriv smoothTransition (a - t) * -1 - deriv smoothTransition (t - b) * 1|
        ≤ 2 * B := by
      have e₁ := abs_le.1 (hB (a - t))
      have e₂ := abs_le.1 (hB (t - b))
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc δ * _ ≤ δ * (2 * B) := mul_le_mul_of_nonneg_left h1 hδ0.le
      _ ≤ δ * (2 * (B + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hδ0.le
        linarith
      _ = 1 / 6 := by rw [hδ]; field_simp; ring
  · simp [smoothTransition.zero_of_nonpos (by linarith [ht.1] : a - t ≤ 0),
      smoothTransition.zero_of_nonpos (by linarith [ht.2] : t - b ≤ 0)]
  · simp only [smoothTransition.zero_of_nonpos (by linarith : t - b ≤ 0), sub_zero]
    exact mul_pos hδ0 (smoothTransition.pos_of_pos (by linarith))
  · simp only [smoothTransition.zero_of_nonpos (by linarith : a - t ≤ 0), zero_sub, mul_neg,
      neg_lt_zero]
    exact mul_pos hδ0 (smoothTransition.pos_of_pos (by linarith))

/-- The box without its faces. -/
def openSlotBox (N : ℕ) : Set V :=
  {x | x 0 ∈ Ioo (0 : ℝ) (N + 1) ∧ x 1 ∈ Ioo (-1 : ℝ) 1 ∧ x 2 ∈ Ioo (-1 : ℝ) 2}

/-- A smooth family shrinks the box coordinate by coordinate, fixing the core, which contains
every track of every word, and brings the whole box off its faces. -/
theorem exists_shrink (N : ℕ) :
    ∃ (g : Fin 3 → ℝ → ℝ) (T U : ℝ → V → V), ContDiff ℝ ∞ (uncurry T) ∧
      ContDiff ℝ ∞ (uncurry U) ∧ (∀ τ x, U τ (T τ x) = x) ∧ (∀ τ x, T τ (U τ x) = x) ∧
      (∀ τ x i, T τ x i = x i + smoothTransition τ * g i (x i)) ∧
      (∀ t ∈ Icc (1 / 2 : ℝ) (N + 1 / 2), g 0 t = 0) ∧
      (∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), g 1 t = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, g 2 t = 0) ∧
      (∀ τ, MapsTo (T τ) (slotBox N) (slotBox N)) ∧ MapsTo (T 1) (slotBox N) (openSlotBox N) := by
  have hN : (1 / 2 : ℝ) ≤ N + 1 / 2 := by simp
  obtain ⟨g₀, h₀, d₀, z₀, l₀, r₀⟩ := exists_lineShift hN
  obtain ⟨g₁, h₁, d₁, z₁, l₁, r₁⟩ :=
    exists_lineShift (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
  obtain ⟨g₂, h₂, d₂, z₂, l₂, r₂⟩ := exists_lineShift (show (0 : ℝ) ≤ 1 by norm_num)
  set g : Fin 3 → ℝ → ℝ := ![g₀, g₁, g₂] with hg
  have hgs : ∀ i, ContDiff ℝ ∞ (g i) := fun i => by fin_cases i <;> simp [g, h₀, h₁, h₂]
  have hgd : ∀ i t, |deriv (g i) t| ≤ 1 / 6 := fun i t => by
    fin_cases i <;> simp [g] <;> [exact (by simpa using d₀ t); exact (by simpa using d₁ t);
      exact (by simpa using d₂ t)]
  set X : V → V := fun x => ∑ i, g i (x i) • EuclideanSpace.single i (1 : ℝ) with hX
  have hXi : ∀ x i, X x i = g i (x i) := fun x i => by
    simp [X, Pi.single_apply]
  have hXs : ContDiff ℝ ∞ X := contDiff_euclidean.2 fun i => by
    simp only [hXi]
    exact (hgs i).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hXd : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2 := fun x => by
    have hd : ∀ i, HasFDerivAt (fun y : V => g i (y i) • EuclideanSpace.single i (1 : ℝ))
        ((deriv (g i) (x i) • (EuclideanSpace.proj i : V →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.single i (1 : ℝ))) x := fun i =>
      ((((hgs i).differentiable (by simp) (x i)).hasDerivAt).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).smul_const _
    have hs := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun i _ => hd i
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [show fderiv ℝ X x = _ from hs.fderiv, sum_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖((deriv (g i) (x i) • (EuclideanSpace.proj i : V →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.single i (1 : ℝ))) v‖ ≤ ∑ _i : Fin 3, 1 / 6 * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp [norm_smul]
          exact mul_le_mul (by simpa using hgd i (x i)) (PiLp.norm_apply_le v i) (abs_nonneg _)
            (by norm_num)
      _ = ((1 / 2 : NNReal) : ℝ) * ‖v‖ := by simp; ring
  obtain ⟨T, U, hT, hU, hUT, hTU, hTX⟩ := exists_displacement_family hXs hXd
  have hTi : ∀ τ x i, T τ x i = x i + smoothTransition τ * g i (x i) := fun τ x i => by
    simp [hTX, hXi]
  have hmono : ∀ τ i, StrictMono fun t => t + smoothTransition τ * g i t := fun τ i => by
    refine strictMono_of_deriv_pos fun t => ?_
    have hd : HasDerivAt (fun t => t + smoothTransition τ * g i t)
        (1 + smoothTransition τ * deriv (g i) t) t :=
      (hasDerivAt_id' t).add (((hgs i).differentiable (by simp) t).hasDerivAt.const_mul _)
    rw [hd.deriv]
    nlinarith [abs_le.1 (hgd i t), smoothTransition.nonneg τ, smoothTransition.le_one τ]
  refine ⟨g, T, U, hT, hU, hUT, hTU, hTi, by simpa [g] using z₀, by simpa [g] using z₁,
    by simpa [g] using z₂, fun τ x hx => ?_, fun x hx => ?_⟩
  · have hσ := smoothTransition.nonneg τ
    obtain ⟨⟨a₀, b₀⟩, ⟨a₁, b₁⟩, a₂, b₂⟩ := hx
    have m := fun i {s t : ℝ} (h : s ≤ t) => (hmono τ i).monotone h
    simp only [slotBox, mem_ofPred_eq, mem_Icc, hTi]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · refine le_trans ?_ (m 0 a₀)
      simpa [g] using mul_nonneg hσ (l₀ 0 (by norm_num)).le
    · refine (m 0 b₀).trans ?_
      simpa [g] using mul_nonpos_of_nonneg_of_nonpos hσ
        (r₀ ((N : ℝ) + 1) (by linarith)).le
    · refine le_trans ?_ (m 1 a₁)
      simpa [g] using mul_nonneg hσ (l₁ (-1) (by norm_num)).le
    · refine (m 1 b₁).trans ?_
      simpa [g] using mul_nonpos_of_nonneg_of_nonpos hσ (r₁ 1 (by norm_num)).le
    · refine le_trans ?_ (m 2 a₂)
      simpa [g] using mul_nonneg hσ (l₂ (-1) (by norm_num)).le
    · refine (m 2 b₂).trans ?_
      simpa [g] using mul_nonpos_of_nonneg_of_nonpos hσ (r₂ 2 (by norm_num)).le
  · obtain ⟨⟨a₀, b₀⟩, ⟨a₁, b₁⟩, a₂, b₂⟩ := hx
    have m := fun i {s t : ℝ} (h : s ≤ t) => (hmono 1 i).monotone h
    simp only [openSlotBox, mem_ofPred_eq, mem_Ioo, hTi]
    refine ⟨⟨lt_of_lt_of_le ?_ (m 0 a₀), (m 0 b₀).trans_lt ?_⟩,
      ⟨lt_of_lt_of_le ?_ (m 1 a₁), (m 1 b₁).trans_lt ?_⟩,
      lt_of_lt_of_le ?_ (m 2 a₂), (m 2 b₂).trans_lt ?_⟩
    · simpa [g, smoothTransition.one] using l₀ 0 (by norm_num)
    · simpa [g, smoothTransition.one] using r₀ ((N : ℝ) + 1) (by linarith)
    · simpa [g, smoothTransition.one] using l₁ (-1) (by norm_num)
    · simpa [g, smoothTransition.one] using r₁ 1 (by norm_num)
    · simpa [g, smoothTransition.one] using l₂ (-1) (by norm_num)
    · simpa [g, smoothTransition.one] using r₂ 2 (by norm_num)

/-! ### Families of graphs -/

variable {N : ℕ}

/-- How near the point `x` is to the track `C` at the height of `x`, as a bump of radius `r`. -/
def tubeBump (C : ℝ → V) (r : ℝ) (x : V) : ℝ :=
  smoothTransition (2 - ((x 0 - C (x 2) 0) ^ 2 + (x 1 - C (x 2) 1) ^ 2) / r ^ 2)

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun x : V => x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_tubeBump {C : ℝ → V} (hC : ContDiff ℝ ∞ C) (r : ℝ) :
    ContDiff ℝ ∞ (tubeBump C r) := by
  have h : ∀ i, ContDiff ℝ ∞ fun x : V => C (x 2) i := fun i =>
    (contDiff_coord i).comp (hC.comp (contDiff_coord 2))
  exact smoothTransition.contDiff.comp (contDiff_const.sub
    (((((contDiff_coord 0).sub (h 0)).pow 2).add
      (((contDiff_coord 1).sub (h 1)).pow 2)).div_const _))

lemma tubeBump_of_far {C : ℝ → V} {r : ℝ} (hr : 0 < r) {x : V}
    (h : 2 * r ^ 2 ≤ (x 0 - C (x 2) 0) ^ 2 + (x 1 - C (x 2) 1) ^ 2) : tubeBump C r x = 0 :=
  smoothTransition.zero_of_nonpos (by
    have : 2 ≤ ((x 0 - C (x 2) 0) ^ 2 + (x 1 - C (x 2) 1) ^ 2) / r ^ 2 := by
      rw [le_div_iff₀ (pow_pos hr 2)]
      linarith
    linarith)

/-- A positive continuous function on `[0, 1]` has a positive lower bound. -/
lemma exists_pos_le {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ z ∈ Icc (0 : ℝ) 1, 0 < f z) :
    ∃ ρ > (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1, ρ ≤ f z := by
  obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hf.continuousOn
  exact ⟨f z₀, h z₀ hz₀, hmin⟩

/-- Disjoint graphs inside the box have room around them. -/
lemma exists_tubeRadius {C : Fin N → ℝ → V} (hC : ∀ p, Continuous (C p))
    (hh : ∀ p z, C p z 2 = z) (hinj : ∀ z ∈ Icc (0 : ℝ) 1, Injective fun p => C p z)
    (hin : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, C p z 0 ∈ Ioo (0 : ℝ) (N + 1) ∧ C p z 1 ∈ Ioo (-1 : ℝ) 1) :
    ∃ r > (0 : ℝ), ∀ p, ∀ z ∈ Icc (0 : ℝ) 1,
      (2 * r ≤ C p z 0 ∧ C p z 0 ≤ N + 1 - 2 * r ∧ 2 * r ≤ C p z 1 + 1 ∧ C p z 1 ≤ 1 - 2 * r) ∧
      ∀ q ≠ p, 9 * r ^ 2 ≤ (C p z 0 - C q z 0) ^ 2 + (C p z 1 - C q z 1) ^ 2 := by
  have hcoord : ∀ p i, Continuous fun z => C p z i := fun p i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hC p)
  have h₁ : ∀ p, ∃ ρ > (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1,
      ρ ≤ min (min (C p z 0) (N + 1 - C p z 0)) (min (C p z 1 + 1) (1 - C p z 1)) := fun p => by
    refine exists_pos_le (by fun_prop) fun z hz => ?_
    obtain ⟨⟨a, b⟩, c, d⟩ := hin p z hz
    simp only [lt_min_iff, sub_pos]
    exact ⟨⟨a, b⟩, by linarith, d⟩
  have h₂ : ∀ a : Fin N × Fin N, ∃ ρ > (0 : ℝ), a.2 ≠ a.1 → ∀ z ∈ Icc (0 : ℝ) 1,
      ρ ≤ (C a.1 z 0 - C a.2 z 0) ^ 2 + (C a.1 z 1 - C a.2 z 1) ^ 2 := fun ⟨p, q⟩ => by
    rcases eq_or_ne q p with e | e
    · exact ⟨1, one_pos, fun hne => absurd e hne⟩
    · obtain ⟨ρ, hρ, h⟩ := exists_pos_le
        (f := fun z => (C p z 0 - C q z 0) ^ 2 + (C p z 1 - C q z 1) ^ 2) (by fun_prop)
        fun z hz => by
          rcases (add_nonneg (sq_nonneg (C p z 0 - C q z 0))
            (sq_nonneg (C p z 1 - C q z 1))).eq_or_lt with h0 | h0
          · refine absurd (hinj z hz ?_) e
            have h' := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0.symm
            ext j
            fin_cases j
            · exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'.1)).symm
            · exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'.2)).symm
            · show C q z 2 = C p z 2
              rw [hh, hh]
          · exact h0
      exact ⟨ρ, hρ, fun _ => h⟩
  choose ρ₁ hρ₁ h₁ using h₁
  choose ρ₂ hρ₂ h₂ using h₂
  have hfin : ∀ᶠ r in 𝓝 (0 : ℝ), (∀ p, 2 * r ≤ ρ₁ p) ∧ ∀ a, 9 * r ^ 2 ≤ ρ₂ a :=
    (eventually_all.2 fun p =>
      ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually
        (eventually_le_nhds (hρ₁ p))).and (eventually_all.2 fun a =>
      ((continuous_const.mul (continuous_id.pow 2)).tendsto' 0 0 (by simp)).eventually
        (eventually_le_nhds (hρ₂ a)))
  obtain ⟨r, ⟨hr₁, hr₂⟩, hr⟩ :=
    ((hfin.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨r, hr, fun p z hz => ⟨?_, fun q hq => (hr₂ (p, q)).trans (h₂ (p, q) hq z hz)⟩⟩
  have := (hr₁ p).trans (h₁ p z hz)
  simp only [le_min_iff] at this
  exact ⟨this.1.1, by linarith [this.1.2], this.2.1, by linarith [this.2.2]⟩

/-- Near any time a family of disjoint graphs moves by diffeomorphisms supported in the box. -/
theorem eventually_exists_boxDiffeo {P : ℝ → Fin N → ℝ → V}
    (hsm : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2) (hh : ∀ s p z, P s p z 2 = z)
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = P 0 p z) {s₀ : ℝ}
    (hinj : ∀ z ∈ Icc (0 : ℝ) 1, Injective fun p => P s₀ p z)
    (hin : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1,
      P s₀ p z 0 ∈ Ioo (0 : ℝ) (N + 1) ∧ P s₀ p z 1 ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ s in 𝓝 s₀, ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ BraidWord.box N, D x = x) ∧
      ∀ p z, D (P s₀ p z) = P s p z := by
  have hC : ∀ s p, ContDiff ℝ ∞ (P s p) := fun s p =>
    (hsm p).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨r, hr, hroom⟩ :=
    exists_tubeRadius (fun p => (hC s₀ p).continuous) (hh s₀) hinj hin
  set X : ℝ × V → V := fun y => ∑ p, tubeBump (P s₀ p) r y.2 • (P y.1 p (y.2 2) - P s₀ p (y.2 2))
    with hX
  have hXs : ContDiff ℝ ∞ X := by
    refine ContDiff.sum fun p _ => ?_
    exact ((contDiff_tubeBump (hC s₀ p) r).comp contDiff_snd).smul
      (((hsm p).comp (contDiff_fst.prodMk ((contDiff_coord 2).comp contDiff_snd))).sub
        ((hC s₀ p).comp ((contDiff_coord 2).comp contDiff_snd)))
  have hzero : ∀ s, ∀ x ∉ BraidWord.box N, X (s, x) = 0 := fun s x hx => by
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hz : x 2 ∈ Icc (0 : ℝ) 1
    · rw [tubeBump_of_far hr, zero_smul]
      obtain ⟨⟨m₀, m₁, m₂, m₃⟩, -⟩ := hroom p (x 2) hz
      simp only at m₀ m₁ m₂ m₃ ⊢
      by_contra hlt
      rw [not_le] at hlt
      have h0 : |x 0 - P s₀ p (x 2) 0| ≤ 2 * r := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (x 1 - P s₀ p (x 2) 1)]) (by linarith)
      have h1 : |x 1 - P s₀ p (x 2) 1| ≤ 2 * r := abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (x 0 - P s₀ p (x 2) 0)]) (by linarith)
      rw [abs_le] at h0 h1
      exact hx ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hz⟩
    · have hz' : x 2 ∉ Ioo (0 : ℝ) 1 := fun h => hz (Ioo_subset_Icc_self h)
      simp [hout s p _ hz', hout s₀ p _ hz']
  have hDc : Continuous fun y : ℝ × V =>
      ‖(fderiv ℝ X y).comp (ContinuousLinearMap.inr ℝ ℝ V)‖ :=
    ((hXs.continuous_fderiv (by simp)).clm_comp continuous_const).norm
  have hslice : ∀ s x, fderiv ℝ (fun x => X (s, x)) x =
      (fderiv ℝ X (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ V) := fun s x =>
    (((hXs.differentiable (by simp)) (s, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).fderiv
  have hbox : IsCompact (BraidWord.box N) := BraidWord.isCompact_box N
  have h0 : ∀ x, fderiv ℝ (fun x => X (s₀, x)) x = 0 := fun x => by
    rw [show (fun x => X (s₀, x)) = fun _ => (0 : V) from funext fun x => by simp [X]]
    exact fderiv_const_apply _
  filter_upwards [hbox.eventually_forall_of_forall_eventually
    (P := fun s x => ‖fderiv ℝ (fun x => X (s, x)) x‖ < 1 / 2) fun x _ => by
      have : ‖(fderiv ℝ X (s₀, x)).comp (ContinuousLinearMap.inr ℝ ℝ V)‖ < 1 / 2 := by
        rw [← hslice, h0]
        simp
      exact ((hDc.continuousAt).eventually (eventually_lt_nhds this)).mono fun y hy => by
        rw [hslice]; exact hy] with s hs
  have hsmall : ∀ x, ‖fderiv ℝ (fun x => X (s, x)) x‖₊ ≤ 1 / 2 := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    by_cases hx : x ∈ BraidWord.box N
    · simpa using (hs x hx).le
    · have : (fun x => X (s, x)) =ᶠ[𝓝 x] fun _ => (0 : V) :=
        (hbox.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => hzero s y hy
      simp [this.fderiv_eq]
  obtain ⟨D, hD⟩ := exists_diffeomorph_add (hXs.comp (contDiff_const.prodMk contDiff_id)) hsmall
  refine ⟨D, fun x hx => by simp [hD, hzero s x hx], fun p z => ?_⟩
  rw [hD]
  show P s₀ p z + X (s, P s₀ p z) = P s p z
  by_cases hz : z ∈ Icc (0 : ℝ) 1
  · have hb : ∀ q, tubeBump (P s₀ q) r (P s₀ p z) = if q = p then 1 else 0 := fun q => by
      split_ifs with e
      · subst e
        rw [tubeBump, hh]
        simp [smoothTransition.one_of_one_le]
      · refine tubeBump_of_far hr ?_
        rw [hh]
        nlinarith [(hroom p z hz).2 q e]
    simp [X, hh, hb]
  · have hz' : z ∉ Ioo (0 : ℝ) 1 := fun h => hz (Ioo_subset_Icc_self h)
    have : X (s, P s₀ p z) = 0 := hzero _ _ fun hb => hz (by simpa [hh] using hb.2.2)
    rw [this, add_zero, hout s p z hz', hout s₀ p z hz']

/-- A family of disjoint graphs in the box is the trace of a diffeomorphism supported in it. -/
theorem exists_boxDiffeo_of_graphs {P : ℝ → Fin N → ℝ → V}
    (hsm : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2) (hh : ∀ s p z, P s p z 2 = z)
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = P 0 p z)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (0 : ℝ) 1, Injective (fun p => P s p z) ∧
      ∀ p, P s p z 0 ∈ Ioo (0 : ℝ) (N + 1) ∧ P s p z 1 ∈ Ioo (-1 : ℝ) 1) :
    ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ x ∉ BraidWord.box N, D x = x) ∧
      ∀ p z, D (P 0 p z) = P 1 p z := by
  let R : Icc (0 : ℝ) 1 → Prop := fun s => ∃ D : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V,
    (∀ x ∉ BraidWord.box N, D x = x) ∧ ∀ p z, D (P 0 p z) = P s p z
  have hR : IsLocallyConstant R := by
    refine (IsLocallyConstant.iff_eventually_eq R).mpr fun u => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_exists_boxDiffeo hsm hh hout (fun z hz => (hmem u u.2 z hz).1)
        fun p z hz => (hmem u u.2 z hz).2 p)] with v hv
    obtain ⟨D, hD, hDP⟩ := hv
    refine propext ⟨fun ⟨E, hE, hEP⟩ => ⟨E.trans D.symm,
      fun x hx => trans_eq_self hE (fun y hy => symm_eq_self hD hy) hx, fun p z => ?_⟩,
      fun ⟨E, hE, hEP⟩ => ⟨E.trans D, fun x hx => trans_eq_self hE hD hx, fun p z => ?_⟩⟩
    · simp [hEP, ← hDP]
    · simp [hEP, hDP]
  exact (hR.apply_eq_of_preconnectedSpace ⟨0, by simp⟩ ⟨1, by simp⟩).mp
    ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, fun _ _ => rfl⟩

end Canon.SlabTangle

end
