/-
The crossing change for a strand passing over or under a straight strand.
-/
import Canon.Lemmas.Skein.Homotopy.CrossingChange

/-!
# A strand passing a straight strand

Let `φ : ℝ³ → M` be a smooth injective orientation-preserving map into an oriented three-manifold.
A core system is a *flat crossing* in `φ` with sign `ε` (`Skein.Homotopy.IsFlatCrossing`) when
two arcs of it are, in `φ`, the arc `x ↦ (x, 0, ε hill x)` and the straight arc `y ↦ (0, y, 0)`,
and no other point of the curves lies in the image of the cube `|x|, |y|, |z| ≤ 4`.  Two core
systems which are flat crossings in `φ` with the signs `1` and `-1` and have the same points
outside the image of the standard ball are skein equivalent at `A = -1`: the straight strand is
pushed down, respectively up, by an isotopy, which gives the standard crossing and the standard
crossing turned by a quarter.

## Main definitions and results

* `Skein.Homotopy.injective_mfderiv_comp_chart`: a curve with nonvanishing velocity in a chart has
  injective differential.
* `Skein.Homotopy.IsFlatCrossing`: flat crossings.
* `Skein.Homotopy.IsFlatCrossing.exists_push`: the straight strand pushed away from the bent one.
* `Skein.Homotopy.IsFlatCrossing.isCrossing_push`, `isCrossing_push_quarterTurn`: the pushed
  systems are standard crossings.
* `Skein.Homotopy.IsUnframed.skeinEq_of_isFlatCrossing`: the crossing change for a strand passing a straight
  strand.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Three smooth real functions are the coordinates of a smooth map to `ℝ³`. -/
theorem contDiff_vec3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g h : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun q => (!₂[f q, g q, h q] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simpa

/-- A curve in `ℝ³` one of whose coordinates has nonzero derivative has nonzero velocity. -/
theorem deriv_ne_zero_of_coord {Γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hΓ : DifferentiableAt ℝ Γ s) (k : Fin 3) {d : ℝ} (hd : HasDerivAt (fun t => Γ t k) d s)
    (hd0 : d ≠ 0) : deriv Γ s ≠ 0 := by
  intro h0
  have h1 : HasDerivAt (fun t => Γ t k) ((EuclideanSpace.proj k :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (deriv Γ s)) s :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      hΓ.hasDerivAt
  rw [h0, map_zero] at h1
  exact hd0 (hd.unique h1)

/-- A curve `φ ∘ Γ` in a smooth orientation-preserving chart has injective differential where
the velocity of `Γ` does not vanish. -/
theorem injective_mfderiv_comp_chart {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    {Γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hΓ : DifferentiableAt ℝ Γ s)
    (hne : deriv Γ s ≠ 0) : Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => φ (Γ t)) s) := by
  have hψ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (Γ s) :=
    hφs.mdifferentiable (by simp) (Γ s)
  have hΓ' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Γ s :=
    hΓ.mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, ℝ) I (φ ∘ Γ) s =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (Γ s)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Γ s) := mfderiv_comp s hψ hΓ'
  have hinj := injective_mfderiv_of_preservesAt (hφo (Γ s))
  have hval : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t => φ (Γ t)) s t =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (Γ s) (t • deriv Γ s) := by
    intro t
    have h1 : (fun t => φ (Γ t)) = φ ∘ Γ := rfl
    rw [h1, hcomp, mfderiv_eq_fderiv, ← fderiv_eq_smul_deriv]
    rfl
  suffices hsuff : ∀ t t' : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t => φ (Γ t)) s t =
      mfderiv 𝓘(ℝ, ℝ) I (fun t => φ (Γ t)) s t' → t = t' from fun t t' htt => hsuff t t' htt
  intro t t' htt
  rw [hval, hval] at htt
  have h3 : t • deriv Γ s = t' • deriv Γ s := hinj htt
  have h4 : (t - t') • deriv Γ s = 0 := by rw [sub_smul, h3, sub_self]
  rcases smul_eq_zero.1 h4 with h5 | h5
  · exact sub_eq_zero.1 h5
  · exact absurd h5 hne

/-- The core system `c` is a **flat crossing** in the chart `φ : ℝ³ → M`, with the sign `ε`: the
curve `c i₁`, run through from the parameter `t₁` with speed `c₁`, is the arc
`x ↦ φ (x, 0, ε hill x)` for `-4 ≤ x ≤ 4`; the curve `c i₂`, from `t₂` with speed `c₂`, is the
straight arc `y ↦ φ (0, y, 0)` for `-4 ≤ y ≤ 4`; and every point of the curves in the image of
the cube `|x|, |y|, |z| ≤ 4` is a point of one of these two arcs. -/
structure IsFlatCrossing {n : ℕ} (c : Fin n → ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (i₁ i₂ : Fin n) (t₁ c₁ t₂ c₂ ε : ℝ) : Prop where
  /-- The speed on the bent strand is not zero. -/
  speed_over : c₁ ≠ 0
  /-- The speed on the straight strand is not zero. -/
  speed_under : c₂ ≠ 0
  /-- The bent strand is a piece of the curve `c i₁`. -/
  strand_over : ∀ x ∈ Icc (-4 : ℝ) 4, c i₁ (t₁ + c₁ * x) = φ !₂[x, 0, ε * hill x]
  /-- The straight strand is a piece of the curve `c i₂`. -/
  strand_under : ∀ y ∈ Icc (-4 : ℝ) 4, c i₂ (t₂ + c₂ * y) = φ !₂[0, y, 0]
  /-- The points of the curves in the image of the cube are the points of the two strands. -/
  box : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), (∀ k, |q k| ≤ 4) → c i s = φ q →
    (q 1 = 0 ∧ q 2 = ε * hill (q 0)) ∨ (q 0 = 0 ∧ q 2 = 0)

/-- **Pushing the straight strand of a flat crossing.**  Let the core system `c` be a flat
crossing with sign `ε = ±1` in the chart `φ`.  Then `c` is moved by a family of core systems to
a core system which has the same bent strand `x ↦ φ (x, 0, ε hill x)`, the strand
`y ↦ φ (0, y, -ε hill y)` in place of the straight one, no other point in the image of the cube
`|x|, |y|, |z| ≤ 4`, and agrees with `c`, parameter by parameter, outside the image of the
standard ball. -/
theorem IsFlatCrossing.exists_push [T2Space M] (o : Manifold.Orientation I M)
    {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Function.Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ ε : ℝ} (hε : |ε| = 1)
    (hst : IsFlatCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂ ε) :
    ∃ d : Fin n → ℝ → M, IsCoreSystem I d ∧
      (∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧ C 1 = d) ∧
      (∀ x ∈ Icc (-4 : ℝ) 4, d i₁ (t₁ + c₁ * x) = φ !₂[x, 0, ε * hill x]) ∧
      (∀ y ∈ Icc (-4 : ℝ) 4, d i₂ (t₂ + c₂ * y) = φ !₂[0, y, -(ε * hill y)]) ∧
      (∀ i s (q : EuclideanSpace ℝ (Fin 3)), (∀ k, |q k| ≤ 4) → d i s = φ q →
        (q 1 = 0 ∧ q 2 = ε * hill (q 0)) ∨ (q 0 = 0 ∧ q 2 = -(ε * hill (q 1)))) ∧
      ∀ i s, (d i s ∉ φ '' standardBall → c i s = d i s) ∧
        (c i s ∉ φ '' standardBall → d i s = c i s) := by
  have hball : IsOrientedBall o φ := ⟨hφs, hφo, hφi.injOn⟩
  have hc₂ := hst.speed_under
  have hc₂pos : 0 < |c₂| := abs_pos.2 hc₂
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp at hε
  have hper : ∀ j s (k : ℤ), c j (s + k) = c j s := hc.apply_add_intCast
  -- the straight strand is shorter than a period
  have h8 : 8 * |c₂| < 1 := by
    refine eight_mul_abs_lt_one (γ := c i₂) (t₀ := t₂) (hc.2.1 i₂) hc₂ fun y hy y' hy' h => ?_
    rw [hst.strand_under y hy, hst.strand_under y' hy'] at h
    exact (vec3_inj (hφi h)).2.1
  have hρ : |c₂| < 4 * |c₂| := by linarith
  have hρ2 : 4 * |c₂| < 1 / 2 := by linarith
  -- the coordinate along the straight strand
  have hy : ∀ s : ℝ, t₂ + c₂ * ((s - t₂) / c₂) = s := fun s => by
    rw [mul_div_cancel₀ _ hc₂]
    ring
  have hyabs : ∀ s : ℝ, |(s - t₂) / c₂| * |c₂| = |s - t₂| := fun s => by
    rw [← abs_mul, div_mul_cancel₀ _ hc₂]
  have hy4 : ∀ s : ℝ, |s - t₂| < 4 * |c₂| → |(s - t₂) / c₂| < 4 := fun s hs => by
    rw [← hyabs s] at hs
    exact lt_of_mul_lt_mul_right hs hc₂pos.le
  have hy1 : ∀ s : ℝ, |c₂| ≤ |s - t₂| → 1 ≤ |(s - t₂) / c₂| := fun s hs => by
    rw [← hyabs s] at hs
    exact le_of_mul_le_mul_right (by linarith) hc₂pos
  -- the family of arcs
  set Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u s =>
    !₂[0, (s - t₂) / c₂, -(ε * u * hill ((s - t₂) / c₂))] with hΓ
  have hΓs : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2 := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 - t₂) / c₂ := by fun_prop
    exact contDiff_vec3 contDiff_const h1
      ((contDiff_const.mul contDiff_fst).mul (contDiff_hill.comp h1)).neg
  have hΓu : ∀ u, ContDiff ℝ ∞ (Γ u) := fun u =>
    hΓs.comp (contDiff_const.prodMk contDiff_id)
  have hγs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry fun u s => φ (Γ u s)) :=
    hφs.comp hΓs.contMDiff
  have hstraight : ∀ s : ℝ, |s - t₂| < 4 * |c₂| → c i₂ s = φ !₂[0, (s - t₂) / c₂, 0] := by
    intro s hs
    have h1 := hst.strand_under ((s - t₂) / c₂) (abs_le.1 (hy4 s hs).le)
    rwa [hy s] at h1
  have hΓflat : ∀ u s, hill ((s - t₂) / c₂) = 0 → Γ u s = !₂[0, (s - t₂) / c₂, 0] := by
    intro u s h0
    simp only [hΓ, h0, mul_zero, neg_zero]
  have hγe : ∀ u s, |c₂| ≤ |s - t₂| → |s - t₂| < 4 * |c₂| → φ (Γ u s) = c i₂ s := by
    intro u s h1 h2
    rw [hΓflat u s (hill_of_one_le (hy1 s h1)), hstraight s h2]
  have hcube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s - t₂| < 4 * |c₂| → ∀ k, |Γ u s k| ≤ 4 := by
    intro u hu s hs
    refine abs_vec3_le (by simp) (hy4 s hs).le ?_
    rw [abs_neg, abs_mul, abs_mul, hε, one_mul, abs_of_nonneg hu.1, abs_of_nonneg (hill_nonneg _)]
    nlinarith [hill_le_one ((s - t₂) / c₂), hill_nonneg ((s - t₂) / c₂), hu.1, hu.2]
  have hfam : IsCoreFamily I fun u => splice c i₂ t₂ (4 * |c₂|) fun s => φ (Γ u s) := by
    refine isCoreFamily_splice hc i₂ hρ hρ2 hγs.contMDiffOn hγe (fun u _ s _ => ?_)
      (fun u _ s _ s' _ h => ?_) (fun u _ s _ => StripSurgery.isInteriorPoint_of_isOrientedBall
        hball _) fun u hu s hs j s' h => ?_
    · -- the arcs are immersed
      have hd : DifferentiableAt ℝ (Γ u) s := (hΓu u).differentiable (by simp) s
      refine injective_mfderiv_comp_chart hφs hφo hd (deriv_ne_zero_of_coord hd 1
        (d := 1 / c₂) ?_ (one_div_ne_zero hc₂))
      have h1 : HasDerivAt (fun t : ℝ => (t - t₂) / c₂) (1 / c₂) s :=
        ((hasDerivAt_id s).sub_const t₂).div_const c₂
      simpa [hΓ] using h1
    · -- the arcs are injective
      have h1 := (vec3_inj (hφi h)).2.1
      have h2 : s - t₂ = s' - t₂ := by
        have := congrArg (fun v => v * c₂) h1
        simpa [div_mul_cancel₀ _ hc₂] using this
      linarith
    · -- the arcs meet the cores only in the window
      rcases hst.box j s' (Γ u s) (hcube u hu s hs) h.symm with ⟨h1, h2⟩ | ⟨-, h2⟩
      · exfalso
        have h1' : (s - t₂) / c₂ = 0 := by simpa [hΓ] using h1
        have h2' : -(ε * u * hill ((s - t₂) / c₂)) = ε * hill 0 := by simpa [hΓ] using h2
        rw [h1', hill_zero] at h2'
        have h3 : ε * (1 + u) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact hε0 h4
        · linarith [hu.1]
      · have h2' : ε * u * hill ((s - t₂) / c₂) = 0 := by
          have : -(ε * u * hill ((s - t₂) / c₂)) = 0 := by simpa [hΓ] using h2
          linarith
        have h3 : Γ u s = !₂[0, (s - t₂) / c₂, 0] := by
          simp only [hΓ, h2', neg_zero]
        rw [h3, ← hstraight s hs] at h
        obtain ⟨hj, k, hk⟩ := hc.2.2.2.1 i₂ j s s' h
        refine ⟨hj.symm, -k, ?_⟩
        rw [hk]
        push_cast
        have h4 : s + k + -(k : ℝ) - t₂ = s - t₂ := by ring
        rwa [h4]
  -- the family starts at `c`
  have hzero : splice c i₂ t₂ (4 * |c₂|) (fun s => φ (Γ 0 s)) = c := by
    refine splice_eq_self hper hρ2.le fun s hs => ?_
    rw [hstraight s hs]
    simp only [hΓ, mul_zero, zero_mul, neg_zero]
  set d : Fin n → ℝ → M := splice c i₂ t₂ (4 * |c₂|) fun s => φ (Γ 1 s) with hd
  have hΓ1 : ∀ s, Γ 1 s = !₂[0, (s - t₂) / c₂, -(ε * hill ((s - t₂) / c₂))] := fun s => by
    simp only [hΓ, mul_one]
  -- the window of the straight strand, for points of the cores
  have hwin : ∀ j s (y : ℝ), |y| < 4 → c j s = φ !₂[0, y, 0] →
      j = i₂ ∧ ∃ k : ℤ, |s + k - t₂| < 4 * |c₂| ∧ (s + k - t₂) / c₂ = y := by
    intro j s y hy h
    rw [← hst.strand_under y (abs_le.1 hy.le)] at h
    obtain ⟨hj, k, hk⟩ := hc.2.2.2.1 j i₂ s (t₂ + c₂ * y) h
    refine ⟨hj, k, ?_, ?_⟩
    · have h1 : s + k - t₂ = c₂ * y := by linarith
      rw [h1, abs_mul, mul_comm]
      exact mul_lt_mul_of_pos_right hy hc₂pos
    · have h1 : s + k - t₂ = c₂ * y := by linarith
      rw [h1, mul_div_cancel_left₀ _ hc₂]
  refine ⟨d, hfam.2 1 (right_mem_Icc.2 zero_le_one), ⟨_, hfam, hzero, rfl⟩, fun x hx => ?_,
    fun y hy => ?_, fun j s q hq h => ?_, fun j s => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · -- the bent strand is not touched
    rw [hd, splice_of_not, hst.strand_over x hx]
    rintro ⟨hi, k, hk⟩
    have h1 : c i₂ (t₁ + c₁ * x + k) = φ !₂[x, 0, ε * hill x] := by
      rw [hper, ← hi, hst.strand_over x hx]
    rw [hstraight _ hk] at h1
    obtain ⟨h2, -, h3⟩ := vec3_inj (hφi h1)
    rw [← h2, hill_zero, mul_one] at h3
    exact hε0 h3.symm
  · -- the pushed strand
    by_cases hy4' : |y| < 4
    · have hs : |t₂ + c₂ * y - t₂| < 4 * |c₂| := by
        rw [add_sub_cancel_left, abs_mul, mul_comm]
        exact mul_lt_mul_of_pos_right hy4' hc₂pos
      rw [hd, splice_of_abs_lt hρ2.le hs, hΓ1, add_sub_cancel_left, mul_div_cancel_left₀ _ hc₂]
    · have hy1' : 1 ≤ |y| := by linarith [not_lt.1 hy4']
      rw [hd, splice_of_forall_le hper hρ2.le (fun s h1 h2 => hγe 1 s h1 h2) i₂,
        hst.strand_under y hy, hill_of_one_le hy1', mul_zero, neg_zero]
      intro _ k
      by_cases hk : k = 0
      · subst hk
        rw [Int.cast_zero, add_zero, add_sub_cancel_left, abs_mul]
        exact le_mul_of_one_le_right hc₂pos.le hy1'
      · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have h2 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
          exact_mod_cast h2
        have h3 : |c₂ * y| ≤ 4 * |c₂| := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_le.2 hy) hc₂pos.le
        have h4 : t₂ + c₂ * y + k - t₂ = k + c₂ * y := by ring
        have h5 := abs_sub_abs_le_abs_sub (k : ℝ) (-(c₂ * y))
        rw [sub_neg_eq_add, abs_neg] at h5
        rw [h4]
        linarith
  · -- the points in the cube
    by_cases hw : j = i₂ ∧ ∃ k : ℤ, |s + k - t₂| < 4 * |c₂|
    · obtain ⟨rfl, k, hk⟩ := hw
      rw [hd, splice_of_abs_add_lt hρ2.le hk, hΓ1] at h
      have h1 := hφi h
      refine Or.inr ⟨?_, ?_⟩
      · rw [← h1]
        simp
      · rw [← h1]
        simp
    · rw [hd, splice_of_not hw] at h
      rcases hst.box j s q hq h with h1 | ⟨h0, h2⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h0, ?_⟩
        by_cases hq1 : 1 ≤ |q 1|
        · rw [h2, hill_of_one_le hq1, mul_zero, neg_zero]
        · exfalso
          have hq' : q = !₂[0, q 1, 0] := by
            have h3 := eq_vec3 q
            rwa [h0, h2] at h3
          rw [hq'] at h
          obtain ⟨hj, k, hk, -⟩ := hwin j s (q 1) (by linarith [not_le.1 hq1]) h
          exact hw ⟨hj, k, hk⟩
  · -- the points outside the ball: from the new system to the old one
    by_cases hw : j = i₂ ∧ ∃ k : ℤ, |s + k - t₂| < 4 * |c₂|
    · obtain ⟨rfl, k, hk⟩ := hw
      rw [hd, splice_of_abs_add_lt hρ2.le hk, hΓ1] at hx ⊢
      by_cases hq1 : 1 ≤ |(s + k - t₂) / c₂|
      · rw [hill_of_one_le hq1, mul_zero, neg_zero, ← hstraight _ hk, hper]
      · exfalso
        refine hx ⟨_, abs_vec3_le (by simp) (by linarith [not_le.1 hq1]) ?_, rfl⟩
        rw [abs_neg, abs_mul, hε, one_mul, abs_of_nonneg (hill_nonneg _)]
        linarith [hill_le_one ((s + k - t₂) / c₂)]
    · rw [hd, splice_of_not hw]
  · -- the points outside the ball: from the old system to the new one
    by_cases hw : j = i₂ ∧ ∃ k : ℤ, |s + k - t₂| < 4 * |c₂|
    · obtain ⟨rfl, k, hk⟩ := hw
      have h1 : c j s = φ !₂[0, (s + k - t₂) / c₂, 0] := by
        rw [← hstraight _ hk, hper]
      by_cases hq1 : 1 ≤ |(s + k - t₂) / c₂|
      · rw [hd, splice_of_abs_add_lt hρ2.le hk, hΓ1, hill_of_one_le hq1, mul_zero, neg_zero, h1]
      · exfalso
        rw [h1] at hx
        exact hx ⟨_, abs_vec3_le (by simp) (by linarith [not_le.1 hq1]) (by simp), rfl⟩
    · rw [hd, splice_of_not hw]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A flat crossing of sign `1` with its straight strand pushed down is the standard crossing. -/
theorem IsFlatCrossing.isCrossing_push {n : ℕ} {c d : Fin n → ℝ → M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsFlatCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂ 1)
    (ha : ∀ x ∈ Icc (-4 : ℝ) 4, d i₁ (t₁ + c₁ * x) = φ !₂[x, 0, (1 : ℝ) * hill x])
    (hb : ∀ y ∈ Icc (-4 : ℝ) 4, d i₂ (t₂ + c₂ * y) = φ !₂[0, y, -((1 : ℝ) * hill y)])
    (hbox : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), (∀ k, |q k| ≤ 4) → d i s = φ q →
      (q 1 = 0 ∧ q 2 = (1 : ℝ) * hill (q 0)) ∨ (q 0 = 0 ∧ q 2 = -((1 : ℝ) * hill (q 1)))) :
    IsCrossing d φ i₁ i₂ t₁ c₁ t₂ c₂ :=
  ⟨hst.speed_over, hst.speed_under, fun x hx => by simpa using ha x hx,
    fun y hy => by simpa using hb y hy, fun i s q hq h => by simpa using hbox i s q hq h⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A flat crossing of sign `-1` with its straight strand pushed up is the standard crossing in
the chart turned by a quarter. -/
theorem IsFlatCrossing.isCrossing_push_quarterTurn {n : ℕ} {c d : Fin n → ℝ → M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (hst : IsFlatCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂ (-1))
    (ha : ∀ x ∈ Icc (-4 : ℝ) 4, d i₁ (t₁ + c₁ * x) = φ !₂[x, 0, (-1 : ℝ) * hill x])
    (hb : ∀ y ∈ Icc (-4 : ℝ) 4, d i₂ (t₂ + c₂ * y) = φ !₂[0, y, -((-1 : ℝ) * hill y)])
    (hbox : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), (∀ k, |q k| ≤ 4) → d i s = φ q →
      (q 1 = 0 ∧ q 2 = (-1 : ℝ) * hill (q 0)) ∨ (q 0 = 0 ∧ q 2 = -((-1 : ℝ) * hill (q 1)))) :
    IsCrossing d (φ ∘ quarterTurn) i₂ i₁ t₂ c₂ t₁ (-c₁) := by
  refine ⟨hst.speed_under, neg_ne_zero.2 hst.speed_over, fun x hx => ?_, fun y hy => ?_,
    fun i s q hq h => ?_⟩
  · rw [Function.comp_apply, quarterTurn_apply, hb x hx]
    congr 1
    ext k
    fin_cases k <;> simp
  · have h1 := ha (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [hill_neg] at h1
    rw [Function.comp_apply, quarterTurn_apply, show t₁ + -c₁ * y = t₁ + c₁ * -y by ring,
      h1]
    congr 1
    ext k
    fin_cases k <;> simp
  · rw [Function.comp_apply, quarterTurn_apply] at h
    have hq' : ∀ k, |(!₂[-q 1, q 0, q 2] : EuclideanSpace ℝ (Fin 3)) k| ≤ 4 :=
      abs_vec3_le (by rw [abs_neg]; exact hq 1) (hq 0) (hq 2)
    rcases hbox i s _ hq' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr ⟨by simpa using h1, ?_⟩
      have h3 : q 2 = -1 * hill (-q 1) := by simpa using h2
      rw [h3, hill_neg]
      ring
    · refine Or.inl ⟨by simpa using h1, ?_⟩
      have h3 : q 2 = -(-1 * hill (q 0)) := by simpa using h2
      rw [h3]
      ring

/-- **The crossing change for a strand passing a straight strand.**  Let `c` and `c'` be core
systems of an oriented three-manifold and `φ` a smooth injective orientation-preserving map of
`ℝ³`.  If `c` and `c'` are flat crossings in `φ` with the signs `1` and `-1`, so that a strand
passes over a straight strand in `c` and under it in `c'`, and `c` and `c'` have the same
points outside the image of the standard ball, then `c` and `c'` are skein equivalent. -/
theorem IsUnframed.skeinEq_of_isFlatCrossing [T2Space M] {o : Manifold.Orientation I M}
    {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {T : SkeinModule o R (-1) →ₗ[R] N}
    (hT : IsUnframed T) (hE : Module.finrank ℝ E = 3) {n n' : ℕ} {c : Fin n → ℝ → M}
    {c' : Fin n' → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Function.Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (hst : IsFlatCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂ 1)
    {i₁' i₂' : Fin n'} {t₁' c₁' t₂' c₂' : ℝ}
    (hst' : IsFlatCrossing c' φ i₁' i₂' t₁' c₁' t₂' c₂' (-1))
    (hout : ∀ x, x ∉ φ '' standardBall → ((∃ i s, c i s = x) ↔ ∃ i s, c' i s = x)) :
    SkeinEq T c c' := by
  obtain ⟨d, hd, ⟨C, hC, hC0, hC1⟩, ha, hb, hbox, hoff⟩ :=
    hst.exists_push o hc hφs hφi hφo abs_one
  obtain ⟨d', hd', ⟨C', hC', hC'0, hC'1⟩, ha', hb', hbox', hoff'⟩ :=
    hst'.exists_push o hc' hφs hφi hφo (by simp)
  have hcd : SkeinEq T c d := by
    have h := hT.skeinEq_of_isCoreFamily hE hC
    rwa [hC0, hC1] at h
  have hcd' : SkeinEq T c' d' := by
    have h := hT.skeinEq_of_isCoreFamily hE hC'
    rwa [hC'0, hC'1] at h
  have hstd := hst.isCrossing_push ha hb hbox
  have hstd' := hst'.isCrossing_push_quarterTurn ha' hb' hbox'
  have hout' : ∀ x, x ∉ φ '' standardBall → ((∃ i s, d i s = x) ↔ ∃ i s, d' i s = x) :=
    fun x hx => by
      constructor
      · rintro ⟨i, s, rfl⟩
        obtain ⟨i', s', h⟩ := (hout _ hx).1 ⟨i, s, (hoff i s).1 hx⟩
        exact ⟨i', s', ((hoff' i' s').2 (by rwa [h])).trans h⟩
      · rintro ⟨i, s, rfl⟩
        obtain ⟨i', s', h⟩ := (hout _ hx).2 ⟨i, s, (hoff' i s).1 hx⟩
        exact ⟨i', s', ((hoff i' s').2 (by rwa [h])).trans h⟩
  exact (hcd.trans hE hd (hT.skeinEq_of_isCrossing hE hφs hφi hφo hstd hstd' hout')).trans hE hd'
    hcd'.symm

end Skein.Homotopy
