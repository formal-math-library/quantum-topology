/-
The lower edges of two parametrisations of a family of annuli, and their derivatives.
-/
import Canon.Lemmas.Skein.SameBands.NormalizedLift
import Canon.Lemmas.Skein.TwistedBandFamily

/-!
# The edges of two parametrisations of the same annuli

Two families of pairwise disjoint embedded annuli (`Skein.IsBandFamily`) with the same underlying
set have the same bands up to a bijection of the indices, and each band of the first family is
the matching band of the second after a change of parameters of the closed strip
(`Skein.IsTwistedBandFamily.exists_isStripImmersion`).  This change of parameters maps the lower
edge of the strip to itself, so along the lower edge its derivative is triangular with positive
diagonal.  Hence the lower edge of a band of the first family is an edge of the matching band of
the second, run in one of its two directions, and along it the derivative of the first band along
the strip is a positive multiple of that of the second, while the derivative across the strip is
a combination of the two derivatives of the second with a positive coefficient on the derivative
across.

This is the form in which an invariant of a band read off from the line of its first derivative
and the half-plane of its second derivative is seen not to depend on the parametrisation.

## Main results

* `Skein.IsStripImmersion.fderivWithin_bot_fst_pos`: along the lower edge the first coordinate of
  a strip immersion that commutes with the translation increases.
* `Skein.IsBandFamily.exists_edge_eq`: the comparison of the lower edges and of the derivatives
  along them.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace IsStripImmersion

variable {ψ : ℝ × ℝ → ℝ × ℝ}

/-- **Along the lower edge the first coordinate increases.**  For a strip immersion which commutes
with the translation by `2π` along the strip, the derivative along the lower edge of the first
coordinate is positive. -/
theorem fderivWithin_bot_fst_pos (hψ : IsStripImmersion ψ)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, p.2) = ((ψ p).1 + 2 * Real.pi, (ψ p).2)) (s : ℝ) :
    0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, -1) (1, 0)).1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set f : ℝ × ℝ → ℝ := fun p => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (1, 0)).1
    with hf
  have hfc : ContinuousOn f (univ ×ˢ Icc (-1 : ℝ) 1) :=
    continuous_fst.comp_continuousOn (hψ.continuousOn_fderivWithin_apply (1, 0))
  have hbot : ∀ s : ℝ, ((s, -1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := fun s =>
    ⟨mem_univ _, by simp⟩
  -- on the lower edge `f` does not vanish
  have hne : ∀ s, f (s, -1) ≠ 0 := by
    intro s h0
    have h1 : fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, -1) (1, 0) = 0 := Prod.ext
        h0 (hψ.fderivWithin_bot_snd s)
    have h2 := hψ.injective_fderivWithin _ (hbot s) (h1.trans (map_zero _).symm)
    simpa using congrArg Prod.fst h2
  -- it is the derivative of the first coordinate along the lower edge
  have hder : ∀ s, HasDerivAt (fun t => (ψ (t, -1)).1) (f (s, -1)) s := by
    intro s
    have hγ : HasDerivAt (fun t : ℝ => ((t, -1) : ℝ × ℝ)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (-1))
    have h1 := (hψ.hasFDerivWithinAt (hbot s)).comp_hasDerivAt s hγ
      (Eventually.of_forall fun t => hbot t)
    exact hasFDerivAt_fst.comp_hasDerivAt s h1
  -- which increases by `2π` over a period, so `f` is positive somewhere on the edge
  obtain ⟨s₀, -, hs₀⟩ := exists_hasDerivAt_eq_slope (fun t => (ψ (t, -1)).1) (fun s => f (s, -1))
    hpi (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have hpos0 : 0 < f (s₀, -1) := by
    rw [hs₀]
    have h1 := congrArg Prod.fst (hper (0, -1) (by simp))
    simp only [zero_add] at h1
    rw [h1]
    have : (ψ (0, -1)).1 + 2 * Real.pi - (ψ (0, -1)).1 = 2 * Real.pi - 0 := by ring
    rw [this, div_self (by linarith)]
    exact one_pos
  -- hence everywhere on the edge
  by_contra hle
  have hlt : f (s, -1) ≤ 0 := not_lt.1 hle
  have hcont : ContinuousOn (fun t => f (t, -1)) (uIcc s s₀) :=
    hfc.comp (by fun_prop : Continuous fun t : ℝ => ((t, -1) : ℝ × ℝ)).continuousOn
      (fun t _ => hbot t)
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont
    (show (0 : ℝ) ∈ uIcc (f (s, -1)) (f (s₀, -1)) from mem_uIcc.2 (Or.inl ⟨hlt, hpos0.le⟩))
  exact hne t ht

end IsStripImmersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- **The lower edges of two parametrisations of the same annuli.**  Let `b` and `b'` be two
families of pairwise disjoint embedded annuli with the same underlying set.  There is a bijection
`σ` of the indices such that, for every `i`, the lower edge `t ↦ b i (t, -1)` of the `i`-th band
of `b` is the edge `t ↦ b' (σ i) (κ * φ t, -e)` of the band `σ i` of `b'`, for signs `κ`, `e` and a
continuous change of the parameter `φ` with `φ (t + 1) = φ t + 1`; and along this edge the
derivative of `b i` along the strip is the positive multiple `a t` of the derivative of
`b' (σ i)` in the direction `(κ, 0)`, while its derivative across the strip is the sum of a
multiple `c t` of the latter and the positive multiple `d t` of the derivative of `b' (σ i)` in
the direction `(0, e)`.  The derivatives are compared as vectors of the model vector space. -/
theorem IsBandFamily.exists_edge_eq (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ σ : Fin n ≃ Fin n', ∀ i, ∃ (κ e : ℝ) (φ a c d : ℝ → ℝ), (κ = 1 ∨ κ = -1) ∧
      (e = 1 ∨ e = -1) ∧ Continuous φ ∧ (∀ t, φ (t + 1) = φ t + 1) ∧ (∀ t, 0 < a t) ∧
      (∀ t, 0 < d t) ∧
      ∀ t, b i (t, -1) = b' (σ i) (κ * φ t, -e) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, -1) (1, 0) : E) =
          a t • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (κ * φ t, -e) (κ, 0) : E) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, -1) (0, 1) : E) =
          c t • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (κ * φ t, -e) (κ, 0) : E) +
            d t • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (κ * φ t, -e) (0, e) : E) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi' : (2 * Real.pi : ℝ) ≠ 0 := hpi.ne'
  have hB := hb.isTwistedBandFamily
  have hB' := hb'.isTwistedBandFamily
  have hset : bandSet (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) =
      bandSet (fun i (x : ℝ × ℝ) => b' i (x.1 / (2 * Real.pi), x.2)) := by
    rw [bandSet_comp_div_two_pi, bandSet_comp_div_two_pi, h]
  obtain ⟨σ, hσ⟩ := hB.exists_equiv_band_eq hB' hset
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨κ, e, ψ, hκ, he, hψ, hlift, hequi⟩ := hB.exists_isStripImmersion hB' (hσ i)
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
      b' (σ i) (κ * (ψ p).1 / (2 * Real.pi), e * (ψ p).2) = b i (p.1 / (2 * Real.pi), p.2) :=
    hlift
  have hbot : ∀ s : ℝ, ((s, -1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := fun s =>
    ⟨mem_univ _, by simp⟩
  -- the change of parameters in the variables of period `1`
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun p =>
    (κ * (ψ (2 * Real.pi * p.1, p.2)).1 / (2 * Real.pi), e * (ψ (2 * Real.pi * p.1, p.2)).2)
    with hΨ
  have hΨb : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → b' (σ i) (Ψ p) = b i p := by
    intro p hp
    have h1 := hlift' (2 * Real.pi * p.1, p.2) hp
    rw [mul_div_cancel_left₀ _ hpi'] at h1
    exact h1
  -- the two linear changes of variables
  set L₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL₁
  set L₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((κ / (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (e • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL₂
  have hL₁app : ∀ q : ℝ × ℝ, L₁ q = (2 * Real.pi * q.1, q.2) := fun q => rfl
  have hL₂app : ∀ q : ℝ × ℝ, L₂ q = (κ / (2 * Real.pi) * q.1, e * q.2) := fun q => rfl
  have hΨeq : Ψ = fun p => L₂ (ψ (L₁ p)) := by
    funext p
    rw [hL₂app, hL₁app]
    show (κ * (ψ (2 * Real.pi * p.1, p.2)).1 / (2 * Real.pi), e * (ψ (2 * Real.pi * p.1, p.2)).2) =
      _
    rw [mul_div_right_comm]
  have hmaps : MapsTo L₁ (univ ×ˢ Icc (-1 : ℝ) 1) (univ ×ˢ Icc (-1 : ℝ) 1) := fun q hq =>
    ⟨mem_univ _, hq.2⟩
  -- the derivative of the change of parameters at a point of the lower edge
  have hΨder : ∀ t : ℝ, HasFDerivWithinAt Ψ
      (L₂.comp ((fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1)).comp L₁))
      (univ ×ˢ Icc (-1 : ℝ) 1) (t, -1) := by
    intro t
    rw [hΨeq]
    have h1 : HasFDerivWithinAt ψ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1)
        (2 * Real.pi * t, -1)) (univ ×ˢ Icc (-1 : ℝ) 1) (L₁ (t, -1)) :=
      hψ.hasFDerivWithinAt (hbot _)
    exact L₂.hasFDerivAt.comp_hasFDerivWithinAt (t, -1)
      (h1.comp (t, -1) L₁.hasFDerivAt.hasFDerivWithinAt hmaps)
  have hunique : ∀ t : ℝ,
      UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (-1 : ℝ) 1) ((t, -1) : ℝ × ℝ) :=
    fun t => uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_closedStrip _ (hbot t))
  -- the chain rule along the lower edge
  have hchain : ∀ t : ℝ, ∀ v : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, -1) v : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (Ψ (t, -1))
          (L₂ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1) (L₁ v))) := by
    intro t v
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Ψ (univ ×ˢ Icc (-1 : ℝ) 1) (t, -1)
        (L₂.comp ((fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1)).comp L₁)) :=
      (hΨder t).hasMFDerivWithinAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (Ψ (t, -1))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (Ψ (t, -1))) :=
      ((hb'.1 (σ i)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h2.comp_hasMFDerivWithinAt (t, -1) h1
    have h4 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) I (b i) (univ ×ˢ Icc (-1 : ℝ) 1) (t, -1)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (Ψ (t, -1))).comp
          (L₂.comp ((fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1)).comp L₁))) :=
      h3.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun p hp => (hΨb p (abs_le.2 hp.2)).symm)
        (hΨb _ (by simp)).symm
    have h5 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) I (b i) (univ ×ˢ Icc (-1 : ℝ) 1) (t, -1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, -1)) :=
      ((hb.1 i).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
    have h6 := (hunique t).eq h5 h4
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] E => A v) h6
  -- the point of the second band
  have hpt : ∀ t : ℝ, Ψ (t, -1) = (κ * ((ψ (2 * Real.pi * t, -1)).1 / (2 * Real.pi)), -e) := by
    intro t
    show (κ * (ψ (2 * Real.pi * t, -1)).1 / (2 * Real.pi), e * (ψ (2 * Real.pi * t, -1)).2) = _
    rw [hψ.snd_bot, mul_neg_one, mul_div_assoc]
  refine ⟨κ, e, fun t => (ψ (2 * Real.pi * t, -1)).1 / (2 * Real.pi),
    fun t => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1) (1, 0)).1,
    fun t => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1) (0, 1)).1 /
      (2 * Real.pi),
    fun t => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1) (0, 1)).2,
    hκ, he, ?_, fun t => ?_, fun t => hψ.fderivWithin_bot_fst_pos hper _,
    fun t => hψ.fderivWithin_bot_pos _, fun t => ⟨?_, ?_, ?_⟩⟩
  · have h1 : Continuous fun t : ℝ => ψ (2 * Real.pi * t, -1) :=
      hψ.continuousOn.comp_continuous (by fun_prop) fun t => hbot _
    exact (continuous_fst.comp h1).div_const _
  · show (ψ (2 * Real.pi * (t + 1), -1)).1 / (2 * Real.pi) =
      (ψ (2 * Real.pi * t, -1)).1 / (2 * Real.pi) + 1
    have h1 := congrArg Prod.fst (hper (2 * Real.pi * t, -1) (by simp))
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, h1, add_div,
      div_self hpi']
  · rw [← hpt t]
    exact (hΨb _ (by simp)).symm
  · rw [hchain t (1, 0), ← hpt t]
    set D := fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1) with hD
    have h1 : L₁ (1, 0) = (2 * Real.pi) • ((1, 0) : ℝ × ℝ) := by
      rw [hL₁app]
      ext <;> simp
    have h2 : (D (1, 0)).2 = 0 := hψ.fderivWithin_bot_snd _
    have h3 : L₂ (D (L₁ (1, 0))) = (D (1, 0)).1 • ((κ, 0) : ℝ × ℝ) := by
      rw [h1, map_smul, map_smul, hL₂app]
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        field_simp
      · simp only [Prod.smul_snd, smul_eq_mul, h2]
        ring
    rw [h3]
    exact (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (Ψ (t, -1))).map_smul _ _
  · rw [hchain t (0, 1), ← hpt t]
    set D := fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (2 * Real.pi * t, -1) with hD
    have h1 : L₁ (0, 1) = ((0, 1) : ℝ × ℝ) := by
      rw [hL₁app]
      ext <;> simp
    have h3 : L₂ (D (L₁ (0, 1))) =
        ((D (0, 1)).1 / (2 * Real.pi)) • ((κ, 0) : ℝ × ℝ) + (D (0, 1)).2 • ((0, e) : ℝ × ℝ) := by
      rw [h1, hL₂app]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    rw [h3]
    exact ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (Ψ (t, -1))).map_add _ _).trans
      (congrArg₂ (· + ·) ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (Ψ (t, -1))).map_smul _ _)
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (σ i)) (Ψ (t, -1))).map_smul _ _))

end Skein
