/-
Bands on cores which are standard at a crossing, made thin flat strips over the two strands.
-/
import Canon.Lemmas.Skein.Fibred.StandardCores
import Canon.Lemmas.Skein.BandWindow
import Canon.Lemmas.Skein.GraphBand

/-!
# Thin standard bands on standard cores

Let the core system `c` be standard at a crossing in a fibre chart `φ`
(`Skein.Fibred.IsStandardCores`).  Every family of bands with cores `c` is isotopic to a family
with the same cores which along the two strands of the crossing is a pair of thin flat strips of
the chart, and which has no other point over a square about the crossing.  This is the first half
of the passage to the standard crossing of the skein relation; the second half widens the two
strips.

## Main results

* `Skein.Fibred.eight_mul_abs_lt_one`: a piece of a closed curve of period `1` on which the curve
  is injective is shorter than a period.
* `Skein.Fibred.exists_isBandFamily_strand`: window surgery (`Skein.exists_isBandFamily_window`)
  along a strand run through at constant speed, for a strip lying over the plane.
* `Skein.Fibred.IsStandardCores.over_ne_under`: the two strands are disjoint.
* `Skein.Fibred.IsStandardCores.exists_pos_forall_mem_window`: thin bands on standard cores have
  no point over the square `|x|, |y| ≤ 13/4` of the chart except along the two strands.
* `Skein.Fibred.IsStandardCores.exists_thin_band`: the thin standard band.

## Proof

The two strands are pieces of cores shorter than a period, and disjoint, so two window surgeries
replace the bands along them by the strips `φ (x, e₁ s, hill x)` and `φ (e₂ s, y, -hill y)`, made
thin; the second surgery only thins the first strip.  The cores away from the open windows
`|x| < 7/2` of the strands have their shadows off the compact square `|x|, |y| ≤ 13/4`, so by
the tube lemma this holds for all sufficiently thin bands about them; one more thinning gives
the statement.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Closed curves with an embedded piece -/

/-- A closed curve of period `1` which, run through from the parameter `t₀` at the speed
`c ≠ 0`, is injective on the parameters `-4 ≤ x ≤ 4`, has `8 |c| < 1`: the piece is shorter than
a period. -/
theorem eight_mul_abs_lt_one {X : Type*} {γ : ℝ → X} (hper : ∀ s, γ (s + 1) = γ s) {t₀ c : ℝ}
    (hc : c ≠ 0) (hinj : ∀ x ∈ Icc (-4 : ℝ) 4, ∀ x' ∈ Icc (-4 : ℝ) 4,
      γ (t₀ + c * x) = γ (t₀ + c * x') → x = x') : 8 * |c| < 1 := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : |1 / c| ≤ 8 := by
    rw [abs_div, abs_one, div_le_iff₀ (abs_pos.2 hc)]
    linarith
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have h2 := hinj ((1 / c) / 2) ⟨by linarith, by linarith⟩ (-(1 / c) / 2)
    ⟨by linarith, by linarith⟩ (by
      have h3 : t₀ + c * ((1 / c) / 2) = t₀ + c * (-(1 / c) / 2) + 1 := by
        field_simp
        ring
      rw [h3, hper])
  have h4 : 1 / c = 0 := by linarith
  exact one_div_ne_zero hc h4

/-! ### One window surgery along a strand -/

/-- **Window surgery along a strand read in a chart.**  Let `b` be a family of bands sweeping
out the framed link `L`, `ψ : ℝ³ → M` an injective local diffeomorphism, and `G : ℝ × ℝ → ℝ³` a
smooth strip lying over the plane, `P (G (x, s)) = (x, e s)` for a linear map `P` and a number
`e ≠ 0`, such that `ψ ∘ G` has the core `x ↦ b i₀ (t₀ + c₀ x, 0)` for `-4 ≤ x ≤ 4`: a piece of
the core of `b i₀`, shorter than a period.  Then `L` is isotopic to a framed link swept out by
bands `b'` with the same cores such that, for some width `0 < ε ≤ 1`, the band `b' i₀` is the
thinned strip `(x, t) ↦ ψ (G (x, ε t))` for `-7/2 ≤ x ≤ 7/2`, and the bands `b'` are the thinned
bands `(τ, t) ↦ b i (τ, ε t)` away from the piece. -/
theorem exists_isBandFamily_strand [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i₀ : Fin n) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ) (hinj : Function.Injective ψ)
    {t₀ c₀ : ℝ} (hc₀ : c₀ ≠ 0) (hlt : 8 * |c₀| < 1) {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G) (hcore : ∀ x ∈ Icc (-4 : ℝ) 4, ψ (G (x, 0)) = b i₀ (t₀ + c₀ * x, 0))
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ) {e : ℝ} (he : e ≠ 0)
    (hP : ∀ x s, P (G (x, s)) = (x, e * s)) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (ε : ℝ) (L' : FramedLink I M), 0 < ε ∧ ε ≤ 1 ∧
      IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧
      (∀ i τ, b' i (τ, 0) = b i (τ, 0)) ∧
      (∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
        b' i₀ (t₀ + c₀ * x, t) = ψ (G (x, ε * t))) ∧
      ∀ i τ, (i ≠ i₀ ∨ ∀ k : ℤ, ∀ x ∈ Ioo (-4 : ℝ) 4, τ + k ≠ t₀ + c₀ * x) →
        ∀ t, b' i (τ, t) = b i (τ, ε * t) := by
  have hc : 0 < |c₀| := abs_pos.2 hc₀
  have hmul : ∀ τ : ℝ, c₀ * ((τ - t₀) / c₀) = τ - t₀ := fun τ => mul_div_cancel₀ _ hc₀
  have hS : ContDiff ℝ ∞ fun z : ℝ × ℝ => G ((z.1 - t₀) / c₀, z.2) :=
    hG.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((z.1 - t₀) / c₀, z.2))
  have hSinj : ∀ z : ℝ × ℝ,
      Function.Injective (fderiv ℝ (fun z : ℝ × ℝ => G ((z.1 - t₀) / c₀, z.2)) z) := by
    intro z
    refine injective_fderiv_of_comp_eq (P := fun v => P v + (t₀ / c₀, 0))
      (L := (c₀⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (hS.differentiable (by simp) z) (P.differentiableAt.add_const _) (fun v w hvw => ?_)
      fun y => ?_
    · have h5 : c₀⁻¹ * v.1 = c₀⁻¹ * w.1 ∧ e * v.2 = e * w.2 := by
        simpa [Prod.ext_iff] using hvw
      exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hc₀) h5.1) (mul_left_cancel₀ he h5.2)
    · rw [hP]
      simp only [Prod.mk_add_mk, add_zero, ContinuousLinearMap.prod_apply, _root_.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk.injEq,
        and_true]
      field_simp
      ring
  have hmem : ∀ τ ∈ Icc (t₀ - 4 * |c₀|) (t₀ + 4 * |c₀|), (τ - t₀) / c₀ ∈ Icc (-4 : ℝ) 4 := by
    intro τ hτ
    have h1 : |(τ - t₀) / c₀| ≤ 4 := by
      rw [abs_div, div_le_iff₀ hc]
      exact abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact ⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩
  obtain ⟨b', ε, L', hε, hε1, hb', hL', hiso, hcore', hwin, hoff⟩ :=
    exists_isBandFamily_window hb i₀ hψ hinj (a := t₀ - 4 * |c₀|) (a' := t₀ - 7 / 2 * |c₀|)
      (b₁' := t₀ + 7 / 2 * |c₀|) (b₁ := t₀ + 4 * |c₀|) (by linarith) (by linarith) (by linarith)
      (by linarith) hS
      (fun τ hτ => by
        have h1 := hcore _ (hmem τ hτ)
        rw [hmul τ, add_sub_cancel] at h1
        exact h1)
      (fun τ _ => hSinj _) hL
  refine ⟨b', ε, L', hε, hε1, hb', hL', hiso, hcore', fun x hx t ht => ?_, fun i τ h t => ?_⟩
  · have h1 : |c₀ * x| ≤ 7 / 2 * |c₀| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨hx.1, hx.2⟩) hc.le
    have h2 := hwin (t₀ + c₀ * x)
      ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩ t ht
    rw [h2]
    simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hc₀]
  · refine hoff i τ ?_ t
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr fun k hk => ?_
      have h1 : |(τ + k - t₀) / c₀| < 4 := by
        rw [abs_div, div_lt_iff₀ hc]
        exact abs_lt.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
      refine h k ((τ + k - t₀) / c₀) ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩ ?_
      rw [hmul]
      ring

/-! ### The strands of standard cores -/

section Standard

variable {o : Manifold.Orientation I M} {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- The upper and the lower strand of cores which are standard at a crossing have no common
point. -/
theorem IsStandardCores.over_ne_under (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    (x y : ℝ) : φ !₂[x, 0, hill x] ≠ φ !₂[0, y, -hill y] := by
  intro h
  have h' := hst.chart.injective h
  have h0 : x = 0 := by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h'
  have h1 : 0 = y := by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h'
  have h2 : hill x = -hill y := by
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h'
  rw [h0, ← h1, hill_zero] at h2
  linarith

/-- A point of cores which are standard at a crossing, whose shadow lies over the square
`|x| ≤ 13/4`, `|y| ≤ 13/4` of the chart, has its parameter in one of the open windows
`|x| < 7/2` of the two strands, up to an integer. -/
theorem IsStandardCores.mem_window_of_core (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hcinj : ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k) {i : Fin n} {s : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ 13 / 4) (h1 : |q 1| ≤ 13 / 4)
    (h : p (c i s) = p (φ q)) :
    (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
      (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m) := by
  obtain ⟨h0a, h0b⟩ := abs_le.1 h0
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  rcases hst.column i s q (by linarith) (by linarith) h with ⟨-, hc⟩ | ⟨-, hc⟩
  · rw [← hst.strand_over (q 0) ⟨by linarith, by linarith⟩] at hc
    obtain ⟨hi, k, hk⟩ := hcinj _ _ _ _ hc
    refine Or.inl ⟨hi, q 0, ⟨by linarith, by linarith⟩, -k, ?_⟩
    push_cast
    linarith
  · rw [← hst.strand_under (q 1) ⟨by linarith, by linarith⟩] at hc
    obtain ⟨hi, k, hk⟩ := hcinj _ _ _ _ hc
    refine Or.inr ⟨hi, q 1, ⟨by linarith, by linarith⟩, -k, ?_⟩
    push_cast
    linarith

/-- **Thin bands on standard cores stay off the square, away from the two strands.**  For a
family of bands `b` on cores which are standard at a crossing there is a width `w > 0` such that
every point `b i (s, r)` with `|r| ≤ w` whose shadow lies over the square `|x| ≤ 13/4`,
`|y| ≤ 13/4` of the chart has its parameter `s` in one of the open windows `|x| < 7/2` of the two
strands, up to an integer. -/
theorem IsStandardCores.exists_pos_forall_mem_window [T2Space F] (hp : IsFibred o p)
    (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂) {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s) :
    ∃ w : ℝ, 0 < w ∧ ∀ i s r, |r| ≤ w → ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 13 / 4 →
      |q 1| ≤ 13 / 4 → p (b i (s, r)) = p (φ q) →
      (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
        (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m) := by
  have hchart := hst.chart
  have hcinj : ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' h
    rw [← hbc, ← hbc] at h
    obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp) h
    exact ⟨hij, hk⟩
  -- the shadow of the square
  set Q : Set F := (fun z : ℝ × ℝ => e.symm !₂[z.1, z.2]) ''
    (Icc (-(13 / 4) : ℝ) (13 / 4) ×ˢ Icc (-(13 / 4) : ℝ) (13 / 4)) with hQ
  have hQc : IsCompact Q := by
    refine (isCompact_Icc.prod isCompact_Icc).image (hchart.continuous_symm.comp ?_)
    have h1 : Continuous fun z : ℝ × ℝ => (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2)) := by
      have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (!₂[z.1, z.2] : EuclideanSpace ℝ (Fin 2)) := by
        rw [contDiff_euclidean]
        intro k
        fin_cases k
        · simpa using contDiff_fst
        · simpa using contDiff_snd
      exact h2.continuous
    exact h1
  have hQcl : IsClosed Q := hQc.isClosed
  have hmemQ : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 13 / 4 → |q 1| ≤ 13 / 4 →
      p (φ q) ∈ Q := by
    intro q h0 h1
    rw [hchart.proj q]
    exact ⟨(q 0, q 1), ⟨⟨(abs_le.1 h0).1, (abs_le.1 h0).2⟩, ⟨(abs_le.1 h1).1, (abs_le.1 h1).2⟩⟩,
      rfl⟩
  -- the parameters of the two open windows
  set W : Fin n → Set ℝ := fun i => {s |
    (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
      (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m)} with hW
  have hopen : ∀ {t₀ c₀ : ℝ}, c₀ ≠ 0 → ∀ (m : ℤ) (x : ℝ), x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2) →
      ∀ᶠ s' in 𝓝 (t₀ + c₀ * x + m), ∃ x' ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), s' = t₀ + c₀ * x' + m := by
    intro t₀ c₀ hc₀ m x hx
    have hcont : Continuous fun s' : ℝ => (s' - t₀ - m) / c₀ := by fun_prop
    have hmem : (fun s' : ℝ => (s' - t₀ - m) / c₀) ⁻¹' Ioo (-(7 / 2) : ℝ) (7 / 2) ∈
        𝓝 (t₀ + c₀ * x + m) := by
      refine (isOpen_Ioo.preimage hcont).mem_nhds ?_
      have h1 : (t₀ + c₀ * x + m - t₀ - m) / c₀ = x := by
        field_simp
        ring
      rw [mem_preimage, h1]
      exact hx
    filter_upwards [hmem] with s' hs'
    refine ⟨_, hs', ?_⟩
    field_simp
    ring
  have hWopen : ∀ i, IsOpen (W i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    rintro s (⟨hi, x, hx, m, rfl⟩ | ⟨hi, y, hy, m, rfl⟩)
    · filter_upwards [hopen hst.speed_over m x hx] with s' hs'
      obtain ⟨x', hx', hs'⟩ := hs'
      exact Or.inl ⟨hi, x', hx', m, hs'⟩
    · filter_upwards [hopen hst.speed_under m y hy] with s' hs'
      obtain ⟨y', hy', hs'⟩ := hs'
      exact Or.inr ⟨hi, y', hy', m, hs'⟩
  have hWper : ∀ i s (k : ℤ), s ∈ W i → s + k ∈ W i := by
    rintro i s k (⟨hi, x, hx, m, rfl⟩ | ⟨hi, y, hy, m, rfl⟩)
    · exact Or.inl ⟨hi, x, hx, m + k, by push_cast; ring⟩
    · exact Or.inr ⟨hi, y, hy, m + k, by push_cast; ring⟩
  have hcoreW : ∀ i s, p (c i s) ∈ Q → s ∈ W i := by
    rintro i s ⟨z, hz, h⟩
    have h1 : p (c i s) = p (φ !₂[z.1, z.2, 0]) := by
      rw [hchart.proj, ← h]
      simp
    exact hst.mem_window_of_core hcinj (q := !₂[z.1, z.2, 0])
      (by simpa using abs_le.2 ⟨hz.1.1, hz.1.2⟩) (by simpa using abs_le.2 ⟨hz.2.1, hz.2.2⟩) h1
  -- a width for each band
  have key : ∀ i, ∃ w : ℝ, 0 < w ∧ ∀ s r, |r| ≤ w → p (b i (s, r)) ∈ Q → s ∈ W i := by
    intro i
    have hP : IsCompact (Icc (0 : ℝ) 1 \ W i) := isCompact_Icc.diff (hWopen i)
    set U : Set (ℝ × ℝ) := {z | |z.2| < 1} with hU
    have hUo : IsOpen U := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hcontOn : ContinuousOn (fun z : ℝ × ℝ => p (b i z)) U :=
      hp.continuousOn.comp (hb.1 i).continuous.continuousOn
        fun z hz => hb.2.2.2.2 i z.1 z.2 (le_of_lt hz)
    have hN : IsOpen (U ∩ (fun z : ℝ × ℝ => p (b i z)) ⁻¹' Qᶜ) :=
      hcontOn.isOpen_inter_preimage hUo hQcl.isOpen_compl
    have hsub : (Icc (0 : ℝ) 1 \ W i) ×ˢ ({0} : Set ℝ) ⊆
        U ∩ (fun z : ℝ × ℝ => p (b i z)) ⁻¹' Qᶜ := by
      rintro ⟨s, r⟩ ⟨hs, hr⟩
      have hr0 : r = 0 := hr
      subst hr0
      refine ⟨by simp [hU], fun hq => hs.2 (hcoreW i s ?_)⟩
      rw [← hbc]
      exact hq
    obtain ⟨u, v, -, hv, hPu, h0v, huv⟩ :=
      generalized_tube_lemma hP isCompact_singleton hN hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    refine ⟨δ / 2, by positivity, fun s r hr hq => ?_⟩
    by_contra hsW
    have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 \ W i := by
      refine ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun h => hsW ?_⟩
      have h1 := hWper i (Int.fract s) ⌊s⌋ h
      rwa [Int.fract_add_floor] at h1
    have hr' : r ∈ v := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith)
    have h2 := (huv (Set.mk_mem_prod (hPu hfr) hr')).2
    apply h2
    show p (b i (Int.fract s, r)) ∈ Q
    have h3 := apply_add_int_of_periodic (hb.2.1 i) ⌊s⌋ (Int.fract s) r
    rw [Int.fract_add_floor] at h3
    rw [← h3]
    exact hq
  choose w hw hwW using key
  refine ⟨Finset.univ.inf' ⟨i₁, Finset.mem_univ _⟩ w,
    (Finset.lt_inf'_iff _).2 fun i _ => hw i, fun i s r hr q h0 h1 hq => ?_⟩
  refine hwW i s r (hr.trans (Finset.inf'_le _ (Finset.mem_univ i))) ?_
  rw [hq]
  exact hmemQ q h0 h1

/-- **Every band on standard cores is isotopic to a thin standard band.**  Let the core
system `c` be standard at a crossing in the fibre chart `φ`.  For every family of bands `b` with
cores `c` and all signs `e₁`, `e₂` there is a family of bands `b'` with the same cores, sweeping
out an isotopic framed link, which over the windows `|x| ≤ 7/2`, `|y| ≤ 7/2` of the two strands
is given by the flat strips `φ (x, e₁ κ₁ t, hill x)` and `φ (e₂ κ₂ t, y, -hill y)`, `|t| ≤ 2`, of
half-widths `κ₁, κ₂ ≤ 1/4`, and whose points with shadow over the square `|x| ≤ 13/4`,
`|y| ≤ 13/4` of the chart all lie on these two strips. -/
theorem IsStandardCores.exists_thin_band [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {e₁ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M) (κ₁ κ₂ : ℝ), IsBandFamily I b' ∧
      (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧ (∀ i s, b' i (s, 0) = c i s) ∧
      0 < κ₁ ∧ κ₁ ≤ 1 / 4 ∧ 0 < κ₂ ∧ κ₂ ≤ 1 / 4 ∧
      (∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
        b' i₁ (t₁ + c₁ * x, t) = φ !₂[x, e₁ * κ₁ * t, hill x]) ∧
      (∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
        b' i₂ (t₂ + c₂ * y, t) = φ !₂[e₂ * κ₂ * t, y, -hill y]) ∧
      ∀ i s t, |t| ≤ 1 → ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 13 / 4 → |q 1| ≤ 13 / 4 →
        p (b' i (s, t)) = p (φ q) →
        (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
          (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m) := by
  have hchart := hst.chart
  have hloc := hchart.isLocalDiffeomorph
  have hcper : ∀ i s (k : ℤ), c i (s + k) = c i s := by
    intro i s k
    rw [← hbc, ← hbc]
    exact apply_add_int_of_periodic (hb.2.1 i) k s 0
  have he₁0 : e₁ ≠ 0 := by
    rintro rfl
    simp at he₁
  have he₂0 : e₂ ≠ 0 := by
    rintro rfl
    simp at he₂
  -- the two pieces are shorter than a period
  have hlt₁ : 8 * |c₁| < 1 := by
    refine eight_mul_abs_lt_one (γ := c i₁) (t₀ := t₁) (fun s => by simpa using hcper i₁ s 1)
      hst.speed_over fun x hx x' hx' h => ?_
    rw [hst.strand_over x hx, hst.strand_over x' hx'] at h
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) (hchart.injective h)
  have hlt₂ : 8 * |c₂| < 1 := by
    refine eight_mul_abs_lt_one (γ := c i₂) (t₀ := t₂) (fun s => by simpa using hcper i₂ s 1)
      hst.speed_under fun y hy y' hy' h => ?_
    rw [hst.strand_under y hy, hst.strand_under y' hy'] at h
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) (hchart.injective h)
  -- the two flat strips
  set G₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[z.1, e₁ * z.2, hill z.1] with hG₁
  set G₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[e₂ * z.2, z.1, -hill z.1] with hG₂
  have hhill : ContDiff ℝ ∞ fun z : ℝ × ℝ => hill z.1 := contDiff_hill.comp contDiff_fst
  have hG₁s : ContDiff ℝ ∞ G₁ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [hG₁] using contDiff_fst
    · simpa [hG₁] using contDiff_const.mul contDiff_snd
    · simpa [hG₁] using hhill
  have hG₂s : ContDiff ℝ ∞ G₂ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [hG₂] using contDiff_const.mul contDiff_snd
    · simpa [hG₂] using contDiff_fst
    · simpa [hG₂] using hhill.neg
  -- the surgery along the upper strand, then along the lower strand
  obtain ⟨b1, ε₁, L1, hε₁, hε₁1, hb1, hL1, hiso1, hcore1, hwin1, -⟩ :=
    exists_isBandFamily_strand hb i₁ hloc hchart.injective hst.speed_over hlt₁ hG₁s
      (fun x hx => by
        rw [hbc, hst.strand_over x hx]
        simp [hG₁])
      ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))) he₁0
      (fun x s => by simp [hG₁]) hL
  obtain ⟨b2, ε₂, L2, hε₂, hε₂1, hb2, hL2, hiso2, hcore2, hwin2, hoff2⟩ :=
    exists_isBandFamily_strand hb1 i₂ hloc hchart.injective hst.speed_under hlt₂ hG₂s
      (fun y hy => by
        rw [hcore1, hbc, hst.strand_under y hy]
        simp [hG₂])
      ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (0 : Fin 3))) he₂0
      (fun x s => by simp [hG₂]) hL1
  have hbc2 : ∀ i s, b2 i (s, 0) = c i s := fun i s => by rw [hcore2, hcore1, hbc]
  -- the upper strip survives the second surgery
  have hform1 : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t, ε₂ * t ∈ Icc (-1 : ℝ) 1 →
      b2 i₁ (t₁ + c₁ * x, t) = φ (G₁ (x, ε₁ * (ε₂ * t))) := by
    intro x hx t ht
    rw [hoff2 i₁ (t₁ + c₁ * x) ?_ t, hwin1 x hx _ ht]
    by_cases hi : i₁ = i₂
    · refine Or.inr fun k y hy hk => ?_
      have h1 : c i₁ (t₁ + c₁ * x) = c i₂ (t₂ + c₂ * y) := by
        rw [← hk, hcper, hi]
      rw [hst.strand_over x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        hst.strand_under y ⟨hy.1.le, hy.2.le⟩] at h1
      exact hst.over_ne_under x y h1
    · exact Or.inl hi
  -- thinner bands stay off the square away from the strands
  obtain ⟨w₀, hw₀, htube⟩ := hst.exists_pos_forall_mem_window hp hb2 hbc2
  set w : ℝ := min w₀ (1 / 4) with hw
  have hwpos : 0 < w := lt_min hw₀ (by norm_num)
  have hw4 : w ≤ 1 / 4 := min_le_right _ _
  have hww₀ : w ≤ w₀ := min_le_left _ _
  have hb3 : IsBandFamily I (thinBand w b2) := hb2.thinBand hwpos (by linarith)
  have hiso3 : L2.BandIsotopic ⟨bandSet (thinBand w b2), n, _, hb3, rfl⟩ :=
    FramedLink.bandIsotopic_thinBand hb2 hwpos (by linarith) hL2 rfl
  have hwt : ∀ t ∈ Icc (-2 : ℝ) 2, w * t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have h1 : |w * t| ≤ 1 / 4 * 2 := by
      rw [abs_mul, abs_of_pos hwpos]
      exact mul_le_mul hw4 (abs_le.2 ⟨ht.1, ht.2⟩) (abs_nonneg _) (by norm_num)
    exact ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
  have hε₂wt : ∀ t ∈ Icc (-2 : ℝ) 2, ε₂ * (w * t) ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hwt t ht
    have h3 : |ε₂ * (w * t)| ≤ 1 * 1 := by
      rw [abs_mul, abs_of_pos hε₂]
      exact mul_le_mul hε₂1 (abs_le.2 ⟨h1, h2⟩) (abs_nonneg _) zero_le_one
    exact ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩
  refine ⟨thinBand w b2, ⟨bandSet (thinBand w b2), n, _, hb3, rfl⟩, ε₁ * ε₂ * w, ε₂ * w, hb3, rfl,
    Relation.EqvGen.trans _ _ _ hiso1 (Relation.EqvGen.trans _ _ _ hiso2 hiso3.isotopic),
    fun i s => ?_, by positivity, ?_, by positivity, ?_, fun x hx t ht => ?_,
    fun y hy t ht => ?_, fun i s t ht q h0 h1 hq => ?_⟩
  · rw [thinBand_apply, mul_zero, hbc2]
  · have h1 : ε₁ * ε₂ ≤ 1 := mul_le_one₀ hε₁1 hε₂.le hε₂1
    calc ε₁ * ε₂ * w ≤ 1 * w := mul_le_mul_of_nonneg_right h1 hwpos.le
      _ ≤ 1 / 4 := by linarith
  · calc ε₂ * w ≤ 1 * w := mul_le_mul_of_nonneg_right hε₂1 hwpos.le
      _ ≤ 1 / 4 := by linarith
  · rw [thinBand_apply, hform1 x hx (w * t) (hε₂wt t ht)]
    have h2 : e₁ * (ε₁ * (ε₂ * (w * t))) = e₁ * (ε₁ * ε₂ * w) * t := by ring
    simp only [hG₁, h2]
  · rw [thinBand_apply, hwin2 y hy (w * t) (hwt t ht)]
    have h2 : e₂ * (ε₂ * (w * t)) = e₂ * (ε₂ * w) * t := by ring
    simp only [hG₂, h2]
  · rw [thinBand_apply] at hq
    refine htube i s (w * t) ?_ q h0 h1 hq
    rw [abs_mul, abs_of_pos hwpos]
    exact (mul_le_of_le_one_right hwpos.le ht).trans hww₀

end Standard

end Skein.Fibred
