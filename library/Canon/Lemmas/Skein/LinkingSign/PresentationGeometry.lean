/-
A homeomorphism which carries the centre lines of a family of bands to the centre lines of
another family with the same bands and fixes the edges.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Main
import Canon.Lemmas.Skein.SameBands.CollarLevels
import Canon.Lemmas.Skein.SameBands.NormalizedLift
import Canon.Lemmas.Skein.TwistedBandFamily

/-!
# Moving the centre lines of one parametrisation of a framed link to those of another

Two families of bands `b` and `b'` with the same underlying set have the same bands, but the
centre lines `s ↦ b i (s, 0)` and `s ↦ b' j (s, 0)` of a common band are in general different
curves.  This file constructs, in a Hausdorff three-manifold, a homeomorphism which carries
every centre line of `b` to the centre line of the matching band of `b'`, run in one of its two
directions, and fixes every point of the edges of the bands
(`Skein.IsBandFamily.exists_homeomorph_core_of_bandSet_eq`).

The homeomorphism is the end of two ambient isotopies (`Skein.isotopyCarries_family`).  Both
move thin bands cut lengthwise out of the bands, next to thin bands along the two edges which
stay where they are, so that the ends of the isotopies fix the edges.  The first moves the thin
band about the centre line of `b i` to a level near the upper edge, along which the change of
parameters to `b'` is a graph over the direction of the band; the second moves the thin band
about this graph, read in `b'`, to the centre line of `b'` by the straight-line homotopy.

## Main results

* `Skein.IsotopyCarries.exists_homeomorph`: the end of an ambient isotopy, as a homeomorphism.
* `Skein.IsBandFamily.comp_graph`: thin bands about graphs in the bands of a family form a
  family of bands.
* `Skein.IsBandFamily.exists_homeomorph_of_family`: a smooth one-parameter family of families of
  bands is carried along by a homeomorphism.
* `Skein.IsBandFamily.exists_homeomorph_core_of_bandSet_eq`: the homeomorphism above.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The end of an ambient isotopy which carries `f` to `f'` on `A` is a homeomorphism of the
manifold which sends `f a` to `f' a` for every `a ∈ A`. -/
theorem IsotopyCarries.exists_homeomorph {α : Type*} {A : Set α} {f f' : α → M}
    (h : IsotopyCarries I A f f') : ∃ φ : M ≃ₜ M, ∀ a ∈ A, φ (f a) = f' a := by
  obtain ⟨Φ, h1, -, -, hA⟩ := h
  have key : ∀ t x, Φ (t, x) = (t, (Φ (t, x)).2) := fun t x => Prod.ext (h1 (t, x)) rfl
  have key' : ∀ t x, Φ.symm (t, x) = (t, (Φ.symm (t, x)).2) := fun t x => by
    have h2 := h1 (Φ.symm (t, x))
    rw [Φ.apply_symm_apply] at h2
    exact Prod.ext h2.symm rfl
  refine ⟨⟨⟨fun x => (Φ (1, x)).2, fun x => (Φ.symm (1, x)).2, fun x => ?_, fun x => ?_⟩, ?_, ?_⟩,
    fun a ha => congrArg Prod.snd (hA a ha)⟩
  · show (Φ.symm (1, (Φ (1, x)).2)).2 = x
    rw [← key, Φ.symm_apply_apply]
  · show (Φ (1, (Φ.symm (1, x)).2)).2 = x
    rw [← key', Φ.apply_symm_apply]
  · exact continuous_snd.comp (Φ.continuous.comp (by fun_prop))
  · exact continuous_snd.comp (Φ.symm.continuous.comp (by fun_prop))

/-- A function `A` with `A (s + 1) = A s + κ` satisfies `A (s + j) = A s + κ * j` for every
integer `j`. -/
theorem apply_add_int_of_add_one_eq {A : ℝ → ℝ} {κ : ℝ} (h : ∀ s, A (s + 1) = A s + κ) (s : ℝ)
    (j : ℤ) : A (s + j) = A s + κ * j := by
  have hper : Periodic (fun s => A s - κ * s) 1 := fun s => by
    show A (s + 1) - κ * (s + 1) = A s - κ * s
    rw [h]
    ring
  have h1 := hper.int_mul j s
  simp only [mul_one] at h1
  linarith

/-- **Thin bands about graphs.**  Let `b` be a family of bands.  For every index `k` of a second
index set let a band `ι k` of the family be given with a curve `s ↦ (A k s, B k s)` of its strip
which advances along the band, `A k (s + 1) = A k s ± 1` with `A k` injective with nowhere
vanishing derivative, and closes up, `B k (s + 1) = B k s`; and let `r k ≠ 0` be a half-width
such that the strip `|t - B k s| ≤ |r k|` about the curve lies in the strip of the band.  If the
strips about the curves in one band are pairwise disjoint, the thin bands
`(s, t) ↦ b (ι k) (A k s, B k s + r k * t)` form a family of bands. -/
theorem IsBandFamily.comp_graph {n N : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (ι : Fin N → Fin n) {A B : Fin N → ℝ → ℝ} {κ r : Fin N → ℝ}
    (hA : ∀ k, ContDiff ℝ ∞ (A k)) (hB : ∀ k, ContDiff ℝ ∞ (B k))
    (hκ : ∀ k, κ k = 1 ∨ κ k = -1) (hAper : ∀ k s, A k (s + 1) = A k s + κ k)
    (hBper : ∀ k s, B k (s + 1) = B k s) (hAd : ∀ k s, deriv (A k) s ≠ 0)
    (hAinj : ∀ k, Injective (A k)) (hr : ∀ k, r k ≠ 0)
    (hstrip : ∀ k s t, |t| ≤ 1 → |B k s + r k * t| ≤ 1)
    (hsep : ∀ k k', ι k = ι k' → k ≠ k' → ∀ s s' t t', |t| ≤ 1 → |t'| ≤ 1 →
      B k s + r k * t ≠ B k' s' + r k' * t') :
    IsBandFamily I fun k (p : ℝ × ℝ) => b (ι k) (A k p.1, B k p.1 + r k * p.2) := by
  obtain ⟨hsm, hper, hder, hemb, hint⟩ := hb
  have hperZ : ∀ i (j : ℤ) s t, b i (s + j, t) = b i (s, t) := fun i j s t => by
    have hp : Periodic (fun s => b i (s, t)) 1 := fun s => hper i s t
    have h1 := hp.int_mul j s
    simpa using h1
  have hθ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (A k p.1, B k p.1 + r k * p.2) := fun k =>
    ((hA k).comp contDiff_fst).prodMk
      (((hB k).comp contDiff_fst).add (contDiff_const.mul contDiff_snd))
  refine ⟨fun k => (hsm (ι k)).comp (hθ k).contMDiff, fun k s t => ?_, fun k s t ht => ?_,
    fun k k' s t s' t' ht ht' h => ?_, fun k s t ht => hint (ι k) _ _ (hstrip k s t ht)⟩
  · show b (ι k) (A k (s + 1), B k (s + 1) + r k * t) = b (ι k) (A k s, B k s + r k * t)
    rw [hAper, hBper]
    rcases hκ k with h1 | h1
    · rw [h1]
      exact hper _ _ _
    · rw [h1]
      have h2 := hperZ (ι k) (-1) (A k s) (B k s + r k * t)
      simpa using h2
  · -- the differential of the change of parameters
    have hdA : HasDerivAt (A k) (deriv (A k) s) s :=
      ((hA k).differentiable (by simp)).differentiableAt.hasDerivAt
    have hdB : HasDerivAt (B k) (deriv (B k) s) s :=
      ((hB k).differentiable (by simp)).differentiableAt.hasDerivAt
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (deriv (A k) s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv (B k) s • ContinuousLinearMap.fst ℝ ℝ ℝ + r k • ContinuousLinearMap.snd ℝ ℝ ℝ)
      with hL
    have hθd : HasFDerivAt (fun p : ℝ × ℝ => (A k p.1, B k p.1 + r k * p.2)) L (s, t) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => A k p.1)
          (deriv (A k) s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
        hdA.comp_hasFDerivAt (s, t) hasFDerivAt_fst
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => B k p.1)
          (deriv (B k) s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
        hdB.comp_hasFDerivAt (s, t) hasFDerivAt_fst
      have h3 : HasFDerivAt (fun p : ℝ × ℝ => r k * p.2)
          (r k • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
        hasFDerivAt_snd.const_mul (r k)
      exact h1.prodMk (h2.add h3)
    have hLinj : Injective L := by
      rintro ⟨u, v⟩ ⟨u', v'⟩ huv
      simp only [hL, ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.coe_fst', FunLike.coe_smul, ContinuousLinearMap.coe_snd',
        Pi.smul_apply, smul_eq_mul, Prod.mk.injEq] at huv
      obtain ⟨h1, h2⟩ := huv
      have hu : u = u' := mul_left_cancel₀ (hAd k s) h1
      subst hu
      exact Prod.ext rfl (mul_left_cancel₀ (hr k) (add_left_cancel h2))
    have hmθ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun p : ℝ × ℝ => (A k p.1, B k p.1 + r k * p.2)) (s, t) :=
      hθd.differentiableAt.mdifferentiableAt
    have hmb : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b (ι k)) (A k s, B k s + r k * t) :=
      (hsm (ι k)).mdifferentiableAt (by simp)
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I
        (fun p : ℝ × ℝ => b (ι k) (A k p.1, B k p.1 + r k * p.2)) (s, t) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b (ι k)) (A k s, B k s + r k * t)).comp L := by
      have h1 := mfderiv_comp (s, t) hmb hmθ
      rw [mfderiv_eq_fderiv, hθd.fderiv] at h1
      exact h1
    rw [hcomp]
    exact (hder (ι k) _ _ (hstrip k s t ht)).comp hLinj
  · obtain ⟨h1, h2, m, hm⟩ := hemb (ι k) (ι k') _ _ _ _ (hstrip k s t ht) (hstrip k' s' t' ht') h
    have hkk : k = k' := by
      by_contra hne
      exact hsep k k' h1 hne s s' t t' ht ht' h2
    subst hkk
    -- the integer by which the parameters along the band differ
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (j : ℝ) = κ k * m := by
      rcases hκ k with h3 | h3
      · exact ⟨m, by rw [h3, one_mul]⟩
      · exact ⟨-m, by rw [h3]; push_cast; ring⟩
    have hκκ : κ k * κ k = 1 := by rcases hκ k with h3 | h3 <;> rw [h3] <;> norm_num
    have hs' : s' = s + j := by
      refine hAinj k ?_
      rw [hm, apply_add_int_of_add_one_eq (hAper k), hj, ← mul_assoc, hκκ, one_mul]
    refine ⟨rfl, ?_, j, hs'⟩
    have hBj : B k s' = B k s := by
      rw [hs']
      have hp : Periodic (B k) 1 := hBper k
      have h4 := hp.int_mul j s
      simpa using h4
    rw [hBj] at h2
    exact mul_left_cancel₀ (hr k) (add_left_cancel h2)

variable [T2Space M] [IsManifold I ∞ M]

/-- **A family of families of bands is carried along by a homeomorphism.**  For a smooth
one-parameter family of families of bands `G u`, `u ∈ [0, 1]`, in a Hausdorff three-manifold
there is a homeomorphism of the manifold which sends every point `G 0 k (s, t)` of the bands at
time `0` to the point `G 1 k (s, t)` with the same parameters at time `1`. -/
theorem IsBandFamily.exists_homeomorph_of_family (hE : Module.finrank ℝ E = 3) {N : ℕ}
    {G : ℝ → Fin N → ℝ × ℝ → M}
    (hG : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 k p.2)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (G u)) :
    ∃ φ : M ≃ₜ M, ∀ k s t, |t| ≤ 1 → φ (G 0 k (s, t)) = G 1 k (s, t) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hG' : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun p : ℝ × ℝ × ℝ => G p.1 k (p.2.1 / (2 * Real.pi), p.2.2) := fun k =>
    (hG k).comp (contMDiff_iff_contDiff.2 (by fun_prop :
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1 / (2 * Real.pi), p.2.2))))
  obtain ⟨φ, hφ⟩ := (isotopyCarries_family hE
    (G := fun u k (x : ℝ × ℝ) => G u k (x.1 / (2 * Real.pi), x.2)) hG'
    fun u hu => (hband u hu).isTwistedBandFamily).exists_homeomorph
  refine ⟨φ, fun k s t ht => ?_⟩
  have h1 := hφ (k, 2 * Real.pi * s, t) ht
  simp only [mul_div_cancel_left₀ _ hpi] at h1
  exact h1

/-- **A level of one parametrisation of a band is a graph in another.**  Let the `i`-th band of
the family `b` and the `j`-th band of the family `b'` be the same set.  Then there are a level
`l` of the upper half of the first band, signs `κ` and `e`, and a curve `s ↦ (X s, Y s)` with
`X` increasing, `X (s + 1) = X s + 1`, `Y (s + 1) = Y s` and `0 < Y s < m < 1`, such that the
level curve `s ↦ b i (s, l)` is the curve `s ↦ b' j (κ * X s, e * Y s)`; moreover the edges of
the first band are the edges of the second, the upper edge of the first being the edge at the
level `e` of the second. -/
theorem IsBandFamily.exists_level_graph {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b') {i : Fin n}
    {j : Fin n'}
    (hij : band (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) i =
      band (fun i (x : ℝ × ℝ) => b' i (x.1 / (2 * Real.pi), x.2)) j) :
    ∃ (κ e l m : ℝ) (X Y : ℝ → ℝ), (κ = 1 ∨ κ = -1) ∧ (e = 1 ∨ e = -1) ∧ 0 < l ∧ l < 1 ∧
      0 < m ∧ m < 1 ∧ ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ (∀ s, X (s + 1) = X s + 1) ∧
      (∀ s, Y (s + 1) = Y s) ∧ (∀ s, 0 < deriv X s) ∧ (∀ s, 0 < Y s) ∧ (∀ s, Y s < m) ∧
      (∀ s, b' j (κ * X s, e * Y s) = b i (s, l)) ∧ (∀ s, ∃ x, b i (s, 1) = b' j (x, e)) ∧
      ∀ s, ∃ x, b i (s, -1) = b' j (x, -e) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi' : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
  have hB := hb.isTwistedBandFamily
  have hB' := hb'.isTwistedBandFamily
  obtain ⟨κ, e, ψ, hκ, he, hψ, hlift, hequi⟩ := hB.exists_isStripImmersion hB' hij
  -- the bands are annuli: going once around is a translation
  have hwind : windSign (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) i 1 = 1 := by
    unfold windSign
    rw [if_pos]
    intro s u
    show b i ((s + 2 * Real.pi) / (2 * Real.pi), u) = b i (s / (2 * Real.pi), u)
    rw [add_div, div_self hpi']
    exact hb.2.1 i _ u
  have hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, p.2) = ((ψ p).1 + 2 * Real.pi, (ψ p).2) := by
    intro p hp
    have h1 := hequi p hp
    rwa [hwind, one_mul, one_mul] at h1
  have hlift' : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      b' j (κ * (ψ p).1 / (2 * Real.pi), e * (ψ p).2) = b i (p.1 / (2 * Real.pi), p.2) :=
    hlift
  obtain ⟨l, l₁, m, hl0, hll, hl1, hm0, hm1, hpos, -, hY0, hYm, -⟩ := hψ.exists_levels hpi hper
  have hl1' : l < 1 := hll.trans hl1
  have habs : |l| < 1 := abs_lt.2 ⟨by linarith, hl1'⟩
  -- the level curve, read in the second parametrisation
  have hcurve : ContDiff ℝ ∞ fun s : ℝ => ψ (2 * Real.pi * s, l) :=
    contDiff_iff_contDiffAt.2 fun s =>
      (hψ.contDiffAt (p := (2 * Real.pi * s, l)) habs).comp s
        ((contDiff_const.mul contDiff_id).prodMk contDiff_const).contDiffAt
  have hcurved : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ψ (2 * Real.pi * s, l))
      (fderiv ℝ ψ (2 * Real.pi * s, l) (2 * Real.pi, 0)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s, l) : ℝ × ℝ)) (2 * Real.pi, 0) s := by
      have h2 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      exact h2.prodMk (hasDerivAt_const s l)
    have h3 : HasFDerivAt ψ (fderiv ℝ ψ (2 * Real.pi * s, l)) (2 * Real.pi * s, l) :=
      ((hψ.contDiffAt (p := (2 * Real.pi * s, l)) habs).differentiableAt (by simp)).hasFDerivAt
    exact h3.comp_hasDerivAt s h1
  refine ⟨κ, e, l, m, fun s => (ψ (2 * Real.pi * s, l)).1 / (2 * Real.pi),
    fun s => (ψ (2 * Real.pi * s, l)).2, hκ, he, hl0, hl1', hm0, hm1,
    (contDiff_fst.comp hcurve).div_const _, contDiff_snd.comp hcurve, fun s => ?_, fun s => ?_,
    fun s => ?_, fun s => hY0 _, fun s => hYm _, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · show (ψ (2 * Real.pi * (s + 1), l)).1 / (2 * Real.pi) =
      (ψ (2 * Real.pi * s, l)).1 / (2 * Real.pi) + 1
    rw [mul_add, mul_one, hper (2 * Real.pi * s, l) habs.le, add_div, div_self hpi']
  · show (ψ (2 * Real.pi * (s + 1), l)).2 = (ψ (2 * Real.pi * s, l)).2
    rw [mul_add, mul_one, hper (2 * Real.pi * s, l) habs.le]
  · have h1 : HasDerivAt (fun s : ℝ => (ψ (2 * Real.pi * s, l)).1 / (2 * Real.pi))
        ((fderiv ℝ ψ (2 * Real.pi * s, l) (2 * Real.pi, 0)).1 / (2 * Real.pi)) s :=
      (hasFDerivAt_fst.comp_hasDerivAt s (hcurved s)).div_const _
    rw [h1.deriv]
    have h2 : ((2 * Real.pi, 0) : ℝ × ℝ) = (2 * Real.pi) • ((1, 0) : ℝ × ℝ) := by
      ext <;> simp
    rw [h2, map_smul, Prod.smul_fst, smul_eq_mul, mul_div_cancel_left₀ _ hpi']
    exact hpos _
  · have h1 := hlift' (2 * Real.pi * s, l) habs.le
    rw [mul_div_cancel_left₀ _ hpi'] at h1
    rw [← h1, mul_div_assoc]
  · have h1 := hlift' (2 * Real.pi * s, 1) (by simp)
    rw [mul_div_cancel_left₀ _ hpi', hψ.snd_top, mul_one] at h1
    exact ⟨_, h1.symm⟩
  · have h1 := hlift' (2 * Real.pi * s, -1) (by simp)
    rw [mul_div_cancel_left₀ _ hpi', hψ.snd_bot, mul_neg, mul_one] at h1
    exact ⟨_, h1.symm⟩

/-! ### Moving a graph to the centre line next to the edges -/

/-- The parameter along the band of the three thin bands cut out of one band at the time `u`:
the moving band about the curve `(κ * ((1 - u) * X s + u * s), …)`, and the two bands along the
edges. -/
def stageAlong (κ : ℝ) (X : ℝ → ℝ) (u : ℝ) (c : Fin 3) (s : ℝ) : ℝ :=
  ![κ * ((1 - u) * X s + u * s), s, s] c

/-- The level across the band of the centre lines of the three thin bands cut out of one band
at the time `u`: the moving band about the curve `(…, e * ((1 - u) * Y s))`, and the two bands
of half-width `w` along the edges. -/
def stageLevel (e w : ℝ) (Y : ℝ → ℝ) (u : ℝ) (c : Fin 3) (s : ℝ) : ℝ :=
  ![e * ((1 - u) * Y s), 1 - w, -(1 - w)] c

/-- The thin bands of a stage: out of every band `b i` the band of half-width `(1 - m i) / 4`
about the curve which the straight-line homotopy has moved for the time `u` from the graph
`s ↦ (κ i * X i s, e i * Y i s)` towards the centre line, and the two bands of the same
half-width along the edges. -/
def stageBand {n : ℕ} (b : Fin n → ℝ × ℝ → M) (κ e m : Fin n → ℝ) (X Y : Fin n → ℝ → ℝ) (u : ℝ)
    (k : Fin (n * 3)) (p : ℝ × ℝ) : M :=
  b (finProdFinEquiv.symm k).1
    (stageAlong (κ (finProdFinEquiv.symm k).1) (X (finProdFinEquiv.symm k).1) u
        (finProdFinEquiv.symm k).2 p.1,
      stageLevel (e (finProdFinEquiv.symm k).1) ((1 - m (finProdFinEquiv.symm k).1) / 4)
        (Y (finProdFinEquiv.symm k).1) u (finProdFinEquiv.symm k).2 p.1 +
          (1 - m (finProdFinEquiv.symm k).1) / 4 * p.2)

omit [T2Space M] [IsManifold I ∞ M] in
/-- The thin bands of a stage form a family of bands at every time of `[0, 1]`. -/
theorem IsBandFamily.stageBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {κ e m : Fin n → ℝ} {X Y : Fin n → ℝ → ℝ} (hκ : ∀ i, κ i = 1 ∨ κ i = -1)
    (he : ∀ i, e i = 1 ∨ e i = -1) (hm0 : ∀ i, 0 < m i) (hm1 : ∀ i, m i < 1)
    (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hXper : ∀ i s, X i (s + 1) = X i s + 1) (hYper : ∀ i s, Y i (s + 1) = Y i s)
    (hXd : ∀ i s, 0 < deriv (X i) s) (hY0 : ∀ i s, 0 < Y i s) (hYm : ∀ i s, Y i s < m i)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsBandFamily I (stageBand b κ e m X Y u) := by
  have hXdiff : ∀ i s, HasDerivAt (X i) (deriv (X i) s) s := fun i s =>
    ((hX i).differentiable (by simp)).differentiableAt.hasDerivAt
  have hXmono : ∀ i, StrictMono (X i) := fun i => strictMono_of_deriv_pos (hXd i)
  -- the moving curve advances along the band
  have hmove : ∀ i s, HasDerivAt (fun s => κ i * ((1 - u) * X i s + u * s))
      (κ i * ((1 - u) * deriv (X i) s + u * 1)) s := fun i s =>
    ((((hXdiff i s).const_mul (1 - u)).add ((hasDerivAt_id s).const_mul u)).const_mul (κ i))
  have hκ0 : ∀ i, κ i ≠ 0 := fun i => by rcases hκ i with h | h <;> rw [h] <;> norm_num
  have hpos : ∀ i s, 0 < (1 - u) * deriv (X i) s + u * 1 := fun i s => by
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hXd i s
    · have h1 : 0 ≤ (1 - u) * deriv (X i) s := mul_nonneg (by linarith [hu.2]) (hXd i s).le
      linarith
  have hinj : ∀ i, Injective fun s => κ i * ((1 - u) * X i s + u * s) := fun i => by
    have hmono : StrictMono fun s => (1 - u) * X i s + u * s := fun s s' hss' => by
      have h1 := hXmono i hss'
      show (1 - u) * X i s + u * s < (1 - u) * X i s' + u * s'
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using h1
      · have h2 : (1 - u) * X i s ≤ (1 - u) * X i s' :=
          mul_le_mul_of_nonneg_left h1.le (by linarith [hu.2])
        have h3 : u * s < u * s' := mul_lt_mul_of_pos_left hss' h0
        linarith
    exact fun s s' hss' => hmono.injective (mul_left_cancel₀ (hκ0 i) hss')
  have hw : ∀ i, 0 < (1 - m i) / 4 := fun i => by linarith [hm1 i]
  -- the levels of the moving band
  have hlev : ∀ i s t, |t| ≤ 1 → |e i * ((1 - u) * Y i s) + (1 - m i) / 4 * t| ≤
      m i + (1 - m i) / 4 := fun i s t ht => by
    have h1 : 0 ≤ (1 - u) * Y i s := mul_nonneg (by linarith [hu.2]) (hY0 i s).le
    have h2 : (1 - u) * Y i s ≤ m i :=
      (mul_le_of_le_one_left (hY0 i s).le (by linarith [hu.1])).trans (hYm i s).le
    have h3 := abs_le.1 ht
    have h4 : -((1 - m i) / 4) ≤ (1 - m i) / 4 * t := by nlinarith [hw i]
    have h5 : (1 - m i) / 4 * t ≤ (1 - m i) / 4 := by nlinarith [hw i]
    rw [abs_le]
    rcases he i with h | h <;> rw [h] <;> constructor <;> linarith
  have key := hb.comp_graph (N := n * 3) (fun k => (finProdFinEquiv.symm k).1)
    (A := fun k => stageAlong (κ (finProdFinEquiv.symm k).1) (X (finProdFinEquiv.symm k).1) u
      (finProdFinEquiv.symm k).2)
    (B := fun k => stageLevel (e (finProdFinEquiv.symm k).1)
      ((1 - m (finProdFinEquiv.symm k).1) / 4) (Y (finProdFinEquiv.symm k).1) u
      (finProdFinEquiv.symm k).2)
    (κ := fun k => ![κ (finProdFinEquiv.symm k).1, 1, 1] (finProdFinEquiv.symm k).2)
    (r := fun k => (1 - m (finProdFinEquiv.symm k).1) / 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact key
  · intro k
    generalize finProdFinEquiv.symm k = q
    obtain ⟨i, c⟩ := q
    fin_cases c
    · exact contDiff_const.mul ((contDiff_const.mul (hX i)).add (contDiff_const.mul contDiff_id))
    · exact contDiff_id
    · exact contDiff_id
  · intro k
    generalize finProdFinEquiv.symm k = q
    obtain ⟨i, c⟩ := q
    fin_cases c
    · exact contDiff_const.mul (contDiff_const.mul (hY i))
    · exact contDiff_const
    · exact contDiff_const
  · intro k
    generalize finProdFinEquiv.symm k = q
    obtain ⟨i, c⟩ := q
    fin_cases c
    · exact hκ i
    · exact Or.inl rfl
    · exact Or.inl rfl
  · intro k s
    generalize finProdFinEquiv.symm k = q
    obtain ⟨i, c⟩ := q
    fin_cases c
    · show κ i * ((1 - u) * X i (s + 1) + u * (s + 1)) = κ i * ((1 - u) * X i s + u * s) + κ i
      rw [hXper]
      ring
    · rfl
    · rfl
  · intro k s
    generalize finProdFinEquiv.symm k = q
    obtain ⟨i, c⟩ := q
    fin_cases c
    · show e i * ((1 - u) * Y i (s + 1)) = e i * ((1 - u) * Y i s)
      rw [hYper]
    · rfl
    · rfl
  · intro k s
    generalize finProdFinEquiv.symm k = q
    obtain ⟨i, c⟩ := q
    fin_cases c
    · show deriv (fun s => κ i * ((1 - u) * X i s + u * s)) s ≠ 0
      rw [(hmove i s).deriv]
      exact mul_ne_zero (hκ0 i) (hpos i s).ne'
    · show deriv (fun s : ℝ => s) s ≠ 0
      rw [deriv_id'']
      exact one_ne_zero
    · show deriv (fun s : ℝ => s) s ≠ 0
      rw [deriv_id'']
      exact one_ne_zero
  · intro k
    generalize finProdFinEquiv.symm k = q
    obtain ⟨i, c⟩ := q
    fin_cases c
    · exact hinj i
    · exact fun s s' h => h
    · exact fun s s' h => h
  · exact fun k => (hw _).ne'
  · intro k s t ht
    generalize finProdFinEquiv.symm k = q
    obtain ⟨i, c⟩ := q
    have h3 := abs_le.1 ht
    have h4 : -((1 - m i) / 4) ≤ (1 - m i) / 4 * t := by nlinarith [hw i]
    have h5 : (1 - m i) / 4 * t ≤ (1 - m i) / 4 := by nlinarith [hw i]
    fin_cases c
    · exact (hlev i s t ht).trans (by linarith [hm1 i])
    · show |1 - (1 - m i) / 4 + (1 - m i) / 4 * t| ≤ 1
      rw [abs_le]
      constructor <;> linarith [hm0 i, hm1 i]
    · show |-(1 - (1 - m i) / 4) + (1 - m i) / 4 * t| ≤ 1
      rw [abs_le]
      constructor <;> linarith [hm0 i, hm1 i]
  · intro k k' hkk hne s s' t t' ht ht'
    have hne' : finProdFinEquiv.symm k ≠ finProdFinEquiv.symm k' := fun h =>
      hne (finProdFinEquiv.symm.injective h)
    revert hkk hne'
    generalize finProdFinEquiv.symm k = q
    generalize finProdFinEquiv.symm k' = q'
    obtain ⟨i, c⟩ := q
    obtain ⟨i', c'⟩ := q'
    intro hkk hne'
    have hii : i = i' := hkk
    subst hii
    have h0 := abs_le.1 (hlev i s t ht)
    have h0' := abs_le.1 (hlev i s' t' ht')
    have h3 := abs_le.1 ht
    have h4 : -((1 - m i) / 4) ≤ (1 - m i) / 4 * t := by nlinarith [hw i]
    have h5 : (1 - m i) / 4 * t ≤ (1 - m i) / 4 := by nlinarith [hw i]
    have h3' := abs_le.1 ht'
    have h4' : -((1 - m i) / 4) ≤ (1 - m i) / 4 * t' := by nlinarith [hw i]
    have h5' : (1 - m i) / 4 * t' ≤ (1 - m i) / 4 := by nlinarith [hw i]
    fin_cases c <;> fin_cases c'
    · exact absurd rfl hne'
    · show e i * ((1 - u) * Y i s) + (1 - m i) / 4 * t ≠ 1 - (1 - m i) / 4 + (1 - m i) / 4 * t'
      intro h
      linarith [hm1 i]
    · show e i * ((1 - u) * Y i s) + (1 - m i) / 4 * t ≠
        -(1 - (1 - m i) / 4) + (1 - m i) / 4 * t'
      intro h
      linarith [hm1 i]
    · show 1 - (1 - m i) / 4 + (1 - m i) / 4 * t ≠
        e i * ((1 - u) * Y i s') + (1 - m i) / 4 * t'
      intro h
      linarith [hm1 i]
    · exact absurd rfl hne'
    · show 1 - (1 - m i) / 4 + (1 - m i) / 4 * t ≠ -(1 - (1 - m i) / 4) + (1 - m i) / 4 * t'
      intro h
      linarith [hm0 i, hm1 i]
    · show -(1 - (1 - m i) / 4) + (1 - m i) / 4 * t ≠
        e i * ((1 - u) * Y i s') + (1 - m i) / 4 * t'
      intro h
      linarith [hm1 i]
    · show -(1 - (1 - m i) / 4) + (1 - m i) / 4 * t ≠ 1 - (1 - m i) / 4 + (1 - m i) / 4 * t'
      intro h
      linarith [hm0 i, hm1 i]
    · exact absurd rfl hne'

omit [T2Space M] [IsManifold I ∞ M] in
/-- The thin bands of a stage depend smoothly on the time and the parameters together. -/
theorem IsBandFamily.contMDiff_stageBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (κ e m : Fin n → ℝ) {X Y : Fin n → ℝ → ℝ} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (k : Fin (n * 3)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun p : ℝ × ℝ × ℝ => Skein.stageBand b κ e m X Y p.1 k p.2 := by
  unfold Skein.stageBand
  generalize finProdFinEquiv.symm k = q
  obtain ⟨i, c⟩ := q
  refine (hb.1 i).comp (ContDiff.contMDiff ?_)
  have hXi : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => X i p.2.1 :=
    (hX i).comp (contDiff_fst.comp contDiff_snd)
  have hYi : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Y i p.2.1 :=
    (hY i).comp (contDiff_fst.comp contDiff_snd)
  fin_cases c
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (κ i * ((1 - p.1) * X i p.2.1 + p.1 * p.2.1),
      e i * ((1 - p.1) * Y i p.2.1) + (1 - m i) / 4 * p.2.2)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, 1 - (1 - m i) / 4 + (1 - m i) / 4 * p.2.2)
    fun_prop
  · show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (p.2.1, -(1 - (1 - m i) / 4) + (1 - m i) / 4 * p.2.2)
    fun_prop

/-- **Moving graphs to the centre lines.**  Let `b` be a family of bands in a Hausdorff
three-manifold and, in every band, let `s ↦ (κ i * X i s, e i * Y i s)` be a curve with signs
`κ i`, `e i`, with `X i` increasing, `X i (s + 1) = X i s + 1`, `Y i (s + 1) = Y i s` and
`0 < Y i s < m i < 1`.  There is a homeomorphism of the manifold which carries the point of
parameter `s` of every such curve to the point `b i (κ i * s, 0)` of the centre line, and fixes
every point of the edges of the bands. -/
theorem IsBandFamily.exists_homeomorph_graph (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {κ e m : Fin n → ℝ} {X Y : Fin n → ℝ → ℝ}
    (hκ : ∀ i, κ i = 1 ∨ κ i = -1) (he : ∀ i, e i = 1 ∨ e i = -1) (hm0 : ∀ i, 0 < m i)
    (hm1 : ∀ i, m i < 1) (hX : ∀ i, ContDiff ℝ ∞ (X i)) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hXper : ∀ i s, X i (s + 1) = X i s + 1) (hYper : ∀ i s, Y i (s + 1) = Y i s)
    (hXd : ∀ i s, 0 < deriv (X i) s) (hY0 : ∀ i s, 0 < Y i s) (hYm : ∀ i s, Y i s < m i) :
    ∃ φ : M ≃ₜ M, (∀ i s, φ (b i (κ i * X i s, e i * Y i s)) = b i (κ i * s, 0)) ∧
      ∀ i s, φ (b i (s, 1)) = b i (s, 1) ∧ φ (b i (s, -1)) = b i (s, -1) := by
  obtain ⟨φ, hφ⟩ := IsBandFamily.exists_homeomorph_of_family hE
    (G := fun u => Skein.stageBand b κ e m X Y u) (hb.contMDiff_stageBand κ e m hX hY)
    fun u hu => hb.stageBand hκ he hm0 hm1 hX hY hXper hYper hXd hY0 hYm hu
  refine ⟨φ, fun i s => ?_, fun i s => ⟨?_, ?_⟩⟩
  · have h1 := hφ (finProdFinEquiv (i, 0)) s 0 (by simp)
    simp only [Skein.stageBand, Equiv.symm_apply_apply, stageAlong, stageLevel,
      Matrix.cons_val_zero, sub_zero, one_mul, zero_mul, add_zero, mul_zero, sub_self,
      zero_add] at h1
    exact h1
  · have h1 : φ (b i (s, 1 - (1 - m i) / 4 + (1 - m i) / 4 * 1)) =
        b i (s, 1 - (1 - m i) / 4 + (1 - m i) / 4 * 1) := by
      have h2 := hφ (finProdFinEquiv (i, 1)) s 1 (by simp)
      simp only [Skein.stageBand, Equiv.symm_apply_apply] at h2
      exact h2
    rwa [show 1 - (1 - m i) / 4 + (1 - m i) / 4 * 1 = (1 : ℝ) by ring] at h1
  · have h1 : φ (b i (s, -(1 - (1 - m i) / 4) + (1 - m i) / 4 * -1)) =
        b i (s, -(1 - (1 - m i) / 4) + (1 - m i) / 4 * -1) := by
      have h2 := hφ (finProdFinEquiv (i, 2)) s (-1) (by simp)
      simp only [Skein.stageBand, Equiv.symm_apply_apply] at h2
      exact h2
    rwa [show -(1 - (1 - m i) / 4) + (1 - m i) / 4 * -1 = (-1 : ℝ) by ring] at h1

/-- **The centre lines of two parametrisations of a framed link.**  Let `b` and `b'` be two
families of bands in a Hausdorff three-manifold with the same underlying set.  There are a
bijection `σ` of the indices and a homeomorphism of the manifold which carries the centre line
of every band of `b` to the centre line of the band `σ i` of `b'`, run forwards or backwards,
parameter by parameter, and which fixes every point of the edges of the bands. -/
theorem IsBandFamily.exists_homeomorph_core_of_bandSet_eq (hE : Module.finrank ℝ E = 3)
    {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (h : bandSet b = bandSet b') :
    ∃ (σ : Fin n ≃ Fin n') (κ : Fin n → ℝ) (φ : M ≃ₜ M), (∀ i, κ i = 1 ∨ κ i = -1) ∧
      (∀ i s, φ (b i (s, 0)) = b' (σ i) (κ i * s, 0)) ∧
      ∀ i s, φ (b i (s, 1)) = b i (s, 1) ∧ φ (b i (s, -1)) = b i (s, -1) := by
  have hset : bandSet (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) =
      bandSet (fun i (x : ℝ × ℝ) => b' i (x.1 / (2 * Real.pi), x.2)) := by
    rw [bandSet_comp_div_two_pi, bandSet_comp_div_two_pi, h]
  obtain ⟨σ, hσ⟩ := hb.isTwistedBandFamily.exists_equiv_band_eq hb'.isTwistedBandFamily hset
  choose κ e l m X Y hκ he hl0 hl1 hm0 hm1 hX hY hXper hYper hXd hY0 hYm hlift hedge1 hedge2
    using fun i => hb.exists_level_graph hb' (hσ i)
  -- the first stage, run backwards: the levels `l i` of `b` go to its centre lines
  obtain ⟨φ₁, hφ₁c, hφ₁e⟩ := hb.exists_homeomorph_graph hE (κ := fun _ => 1) (e := fun _ => 1)
    (m := fun i => (l i + 1) / 2) (X := fun _ s => s) (Y := fun i _ => l i)
    (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (fun i => by linarith [hl0 i])
    (fun i => by linarith [hl1 i]) (fun _ => contDiff_id) (fun _ => contDiff_const)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i s => by rw [deriv_id'']; exact one_pos)
    (fun i _ => hl0 i) (fun i s => by linarith [hl1 i])
  -- the second stage: the graphs of these levels in `b'` go to the centre lines of `b'`
  obtain ⟨φ₂, hφ₂c, hφ₂e⟩ := hb'.exists_homeomorph_graph hE (κ := fun j => κ (σ.symm j))
    (e := fun j => e (σ.symm j)) (m := fun j => m (σ.symm j)) (X := fun j => X (σ.symm j))
    (Y := fun j => Y (σ.symm j)) (fun j => hκ _) (fun j => he _) (fun j => hm0 _)
    (fun j => hm1 _) (fun j => hX _) (fun j => hY _) (fun j => hXper _) (fun j => hYper _)
    (fun j => hXd _) (fun j => hY0 _) (fun j => hYm _)
  refine ⟨σ, κ, φ₁.symm.trans φ₂, hκ, fun i s => ?_, fun i s => ⟨?_, ?_⟩⟩
  · show φ₂ (φ₁.symm (b i (s, 0))) = b' (σ i) (κ i * s, 0)
    have h1 : φ₁.symm (b i (s, 0)) = b i (s, l i) := by
      rw [Homeomorph.symm_apply_eq]
      have h2 := hφ₁c i s
      simp only [one_mul] at h2
      exact h2.symm
    rw [h1, ← hlift i s]
    have h3 := hφ₂c (σ i) s
    simp only [Equiv.symm_apply_apply] at h3
    exact h3
  · show φ₂ (φ₁.symm (b i (s, 1))) = b i (s, 1)
    have h1 : φ₁.symm (b i (s, 1)) = b i (s, 1) := by
      rw [Homeomorph.symm_apply_eq]
      exact (hφ₁e i s).1.symm
    obtain ⟨x, hx⟩ := hedge1 i s
    rw [h1, hx]
    rcases he i with h2 | h2
    · rw [h2]
      exact (hφ₂e (σ i) x).1
    · rw [h2]
      exact (hφ₂e (σ i) x).2
  · show φ₂ (φ₁.symm (b i (s, -1))) = b i (s, -1)
    have h1 : φ₁.symm (b i (s, -1)) = b i (s, -1) := by
      rw [Homeomorph.symm_apply_eq]
      exact (hφ₁e i s).2.symm
    obtain ⟨x, hx⟩ := hedge2 i s
    rw [h1, hx]
    rcases he i with h2 | h2
    · rw [h2]
      exact (hφ₂e (σ i) x).2
    · rw [h2, neg_neg]
      exact (hφ₂e (σ i) x).1

end Skein
