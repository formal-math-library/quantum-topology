/-
The cores of two parametrisations of an annulus.
-/
import Canon.Lemmas.Skein.SameBands.CorePath
import Canon.Lemmas.Skein.SameBands.NormalizedLift
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The cores of two parametrisations of an annulus

Let the `i`-th band of the family `b` be an annulus and let it be, as a set, the `i'`-th band of
the family `b'`.  Then the core `s ↦ b i (s, 0)` moves to the core `s ↦ b' i' (± s, 0)` through
embedded closed curves inside the band (`Skein.IsCorePath`), in two steps:

* inside `b i`, from the core to a parallel level `s ↦ b i (s, 1 - η)` near the upper edge
  (`Skein.IsTwistedBandFamily.isCorePath_level`);
* the change of parameters `ψ` between the two parametrisations
  (`Skein.IsTwistedBandFamily.exists_isStripImmersion`) maps this level, for small `η`, to a
  graph over the first coordinate (`Skein.IsStripImmersion.exists_fst_deriv_pos`), and graphs in
  `b' i'` are moved to the core by the straight-line homotopy
  (`Skein.IsTwistedBandFamily.isCorePath_graph`).

## Main results

* `Skein.IsTwistedBandFamily.exists_isCorePath_of_periodic`: the cores of two parametrisations
  of an annulus are joined by a family of embedded closed curves inside the annulus, up to the
  direction of the second core.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

namespace IsTwistedBandFamily

/-- **Parallel levels of an annulus.**  In an annulus the core moves to the level `a` through
the levels in between, which are embedded closed curves inside the annulus. -/
theorem isCorePath_level (hb : IsTwistedBandFamily I b) (i : Fin n)
    (hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)) {a : ℝ} (ha : |a| ≤ 1) :
    IsCorePath I (band b i) fun u s => b i (s, u * a) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, u * a ∈ Icc (-1 : ℝ) 1 := fun u hu => by
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_one₀ hu.2 (abs_nonneg a) ha
  refine isCorePath_comp (f := b i) (Γ := fun u s => (s, u * a)) (hb.1 i) (by fun_prop)
    (fun u hu s => ⟨hb.2.2.1 i s _ (hmem u hu), hb.2.2.2.2 i s _ (hmem u hu),
      ⟨(s, u * a), ⟨mem_univ _, hmem u hu⟩, rfl⟩⟩)
    (fun u _ s => hper s _) (fun u _ s => ?_) fun u hu s s' hss' => ?_
  · have hd : HasDerivAt (fun s : ℝ => (s, u * a)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (u * a))
    rw [hd.deriv]
    simp
  · obtain ⟨-, k, hk, -⟩ := hb.eq_and_exists_int_of_apply_eq (abs_le.2 (hmem u hu)) (abs_le.2 (hmem u hu)) hss'
    exact ⟨k, hk⟩

/-- **Graphs in an annulus.**  Let `φ` be a curve in the strip which commutes with the
translation by `2π` and whose first coordinate increases.  In an annulus the image of `φ`, with
the parameters of the strip reflected by the signs `κ` and `e`, moves to the core by the
straight-line homotopy `(1 - u) φ(s) + u (s, 0)`, through embedded closed curves inside the
annulus. -/
theorem isCorePath_graph (hb : IsTwistedBandFamily I b) (i : Fin n)
    (hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)) {κ e : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (he : e = 1 ∨ e = -1) {φ : ℝ → ℝ × ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφper : ∀ s, φ (s + 2 * Real.pi) = ((φ s).1 + 2 * Real.pi, (φ s).2))
    (hφpos : ∀ s, 0 < (deriv φ s).1) (hφ2 : ∀ s, |(φ s).2| ≤ 1) :
    IsCorePath I (band b i) fun u s =>
      b i (κ * ((1 - u) * (φ s).1 + u * s), e * ((1 - u) * (φ s).2)) := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, e * ((1 - u) * (φ s).2) ∈ Icc (-1 : ℝ) 1 :=
    fun u hu s => by
      have he' : |e| = 1 := by rcases he with rfl | rfl <;> simp
      refine abs_le.1 ?_
      rw [abs_mul, abs_mul, he', one_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
      exact mul_le_one₀ (by linarith [hu.1]) (abs_nonneg _) (hφ2 s)
  -- the first coordinate of the homotopy
  have hφd : ∀ s, HasDerivAt φ (deriv φ s) s := fun s =>
    (hφ.differentiable (by simp) s).hasDerivAt
  have hφ1 : ∀ s, HasDerivAt (fun s => (φ s).1) (deriv φ s).1 s := fun s =>
    (hasFDerivAt_fst (𝕜 := ℝ) (p := φ s)).comp_hasDerivAt s (hφd s)
  have hφ2' : ∀ s, HasDerivAt (fun s => (φ s).2) (deriv φ s).2 s := fun s =>
    (hasFDerivAt_snd (𝕜 := ℝ) (p := φ s)).comp_hasDerivAt s (hφd s)
  have hF : ∀ u s, HasDerivAt (fun s => (1 - u) * (φ s).1 + u * s)
      ((1 - u) * (deriv φ s).1 + u) s := fun u s => by
    have h := ((hφ1 s).const_mul (1 - u)).add ((hasDerivAt_id s).const_mul u)
    rw [mul_one] at h
    exact h
  have hFpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, 0 < (1 - u) * (deriv φ s).1 + u := fun u hu s => by
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]
      simpa using hφpos s
    · have := mul_nonneg (sub_nonneg.2 hu.2) (hφpos s).le
      linarith
  have hFmono : ∀ u ∈ Icc (0 : ℝ) 1, StrictMono fun s => (1 - u) * (φ s).1 + u * s :=
    fun u hu => strictMono_of_deriv_pos fun s => by
      rw [(hF u s).deriv]
      exact hFpos u hu s
  have hφint : ∀ (k : ℤ) (s : ℝ), (φ (s + k * (2 * Real.pi))).1 = (φ s).1 + k * (2 * Real.pi) :=
    fun k s => by
      have hP : Periodic (fun s => (φ s).1 - s) (2 * Real.pi) := fun s => by
        simp only [hφper]
        ring
      have : (φ (s + k * (2 * Real.pi))).1 - (s + k * (2 * Real.pi)) = (φ s).1 - s :=
        (hP.int_mul k) s
      linarith
  have hFint : ∀ (u : ℝ) (k : ℤ) (s : ℝ),
      (1 - u) * (φ (s + k * (2 * Real.pi))).1 + u * (s + k * (2 * Real.pi)) =
        (1 - u) * (φ s).1 + u * s + k * (2 * Real.pi) := fun u k s => by
    rw [hφint]
    ring
  refine isCorePath_comp (f := b i)
    (Γ := fun u s => (κ * ((1 - u) * (φ s).1 + u * s), e * ((1 - u) * (φ s).2))) (hb.1 i)
    ?_ (fun u hu s => ⟨hb.2.2.1 i _ _ (hmem u hu s), hb.2.2.2.2 i _ _ (hmem u hu s),
      ⟨_, ⟨mem_univ _, hmem u hu s⟩, rfl⟩⟩) (fun u _ s => ?_) (fun u hu s => ?_)
    fun u hu s s' hss' => ?_
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => φ q.2 := hφ.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (φ q.2).1 := contDiff_fst.comp h1
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (φ q.2).2 := contDiff_snd.comp h1
    fun_prop
  · simp only [hφper]
    rcases hκ with rfl | rfl
    · rw [show 1 * ((1 - u) * ((φ s).1 + 2 * Real.pi) + u * (s + 2 * Real.pi)) =
        1 * ((1 - u) * (φ s).1 + u * s) + 2 * Real.pi by ring]
      exact hper _ _
    · rw [show -1 * ((1 - u) * (φ s).1 + u * s) =
        -1 * ((1 - u) * ((φ s).1 + 2 * Real.pi) + u * (s + 2 * Real.pi)) + 2 * Real.pi by ring]
      exact (hper _ _).symm
  · have hd := HasDerivAt.prodMk ((hF u s).const_mul κ)
      (((hφ2' s).const_mul (1 - u)).const_mul e)
    rw [hd.deriv]
    intro h0
    have h1 : κ * ((1 - u) * (deriv φ s).1 + u) = 0 := congrArg Prod.fst h0
    have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
    exact (mul_ne_zero hκ0 (hFpos u hu s).ne') h1
  · obtain ⟨-, k, hk, -⟩ :=
      hb.eq_and_exists_int_of_apply_eq (abs_le.2 (hmem u hu s)) (abs_le.2 (hmem u hu s')) hss'
    have hk' : κ * ((1 - u) * (φ s').1 + u * s') =
        κ * ((1 - u) * (φ s).1 + u * s) + k * (2 * Real.pi) := hk
    rcases hκ with rfl | rfl
    · refine ⟨k, (hFmono u hu).injective ?_⟩
      show (1 - u) * (φ s').1 + u * s' =
        (1 - u) * (φ (s + k * (2 * Real.pi))).1 + u * (s + k * (2 * Real.pi))
      rw [hFint]
      linarith
    · refine ⟨-k, (hFmono u hu).injective ?_⟩
      show (1 - u) * (φ s').1 + u * s' =
        (1 - u) * (φ (s + (-k : ℤ) * (2 * Real.pi))).1 + u * (s + (-k : ℤ) * (2 * Real.pi))
      rw [hFint]
      push_cast
      linarith

/-- **The cores of two parametrisations of an annulus.**  If the `i`-th band of `b` is an
annulus and is, as a set, the `i'`-th band of `b'`, the core of the first parametrisation moves
to the core of the second, run in one of its two directions, through embedded closed curves
inside the annulus. -/
theorem exists_isCorePath_of_periodic (hb : IsTwistedBandFamily I b)
    (hb' : IsTwistedBandFamily I b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i')
    (hper : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u)) :
    ∃ (κ : ℝ) (c : ℝ → ℝ → M), (κ = 1 ∨ κ = -1) ∧ IsCorePath I (band b i) c ∧
      (∀ s, c 0 s = b i (s, 0)) ∧ ∀ s, c 1 s = b' i' (κ * s, 0) := by
  have hper' : ∀ s u, b' i' (s + 2 * Real.pi, u) = b' i' (s, u) :=
    (hb.periodic_iff_of_band_eq hb' h).1 hper
  obtain ⟨κ, e, ψ, hκ, he, hψ, hcomp, hequi⟩ := hb.exists_isStripImmersion hb' h
  have hw : windSign b i 1 = 1 := by simp only [windSign, hper, implies_true, if_true]
  simp only [hw, one_mul] at hequi
  obtain ⟨η, hη0, hη1, hpos⟩ := hψ.exists_fst_deriv_pos hequi
  have hη : |1 - η| < 1 := by rw [abs_lt]; constructor <;> linarith
  -- the image of the level `1 - η` in the second parametrisation
  have hφ : ContDiff ℝ ∞ fun s : ℝ => ψ (s, 1 - η) :=
    contDiff_iff_contDiffAt.2 fun s => (hψ.contDiffAt (p := (s, 1 - η)) hη).comp s
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have hφd : ∀ s, deriv (fun s : ℝ => ψ (s, 1 - η)) s = fderiv ℝ ψ (s, 1 - η) (1, 0) :=
    fun s => by
      have h1 : HasDerivAt (fun s : ℝ => (s, 1 - η)) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (1 - η))
      have h2 : HasFDerivAt ψ (fderiv ℝ ψ (s, 1 - η)) (s, 1 - η) :=
        ((hψ.contDiffAt (p := (s, 1 - η)) hη).differentiableAt (by simp)).hasFDerivAt
      exact (h2.comp_hasDerivAt s h1).deriv
  have h1 := hb.isCorePath_level i hper hη.le
  have h2 := hb'.isCorePath_graph i' hper' hκ he hφ (fun s => hequi (s, 1 - η) hη.le)
    (fun s => by rw [hφd]; exact hpos s) fun s => hψ.abs_snd_le (p := (s, 1 - η)) hη.le
  obtain ⟨c, hc, hc0, hc1⟩ := h1.trans (h ▸ h2) (by
    funext s
    simp only [one_mul, sub_zero, zero_mul, add_zero]
    exact (hcomp (s, 1 - η) hη.le).symm)
  refine ⟨κ, c, hκ, hc, fun s => ?_, fun s => ?_⟩
  · rw [hc0]
    simp
  · rw [hc1]
    simp

end IsTwistedBandFamily

end Skein
