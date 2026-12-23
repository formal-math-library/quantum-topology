/-
Generic jets of a perturbed family of closed plane curves which moves only in a disc.
-/
import Canon.Lemmas.Reidemeister.Smooth.GenericOn
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy

/-!
# Generic jets of a perturbed family which moves only in a disc

A smooth family `c` of closed plane curves moves only in a disc: every parameter point either
is stationary during `[0, 1]` or stays in the closed disc of radius `r`; at the time `0` the
curves are in general position at the parameters whose image lies outside this disc.  The family
is perturbed as in `Canon/Lemmas/Reidemeister/Smooth/MultiJet.lean`, with a damping function
which does not vanish at the parameter points whose image lies in a larger disc, at the times of
a set `U ⊆ [0, 1]`.  Then for almost every small coefficient vector the perturbed family has the
generic properties `Reidemeister.Smooth.GenericJets` at the times of `U`: inside the larger disc
by the transversality theorem `Reidemeister.Smooth.ae_genericJetsOn`, and near and outside its
boundary because general position is an open condition
(`Reidemeister.eventually_isGenericOn`), uniformly in the time.

## Main results

* `Reidemeister.Smooth.pertCurve_zero`, `Reidemeister.Smooth.periodic_pertCurve`,
  `Reidemeister.Smooth.contDiff_pertCurve_right`: first properties of the perturbed family.
* `Reidemeister.Smooth.eventually_isGenericOn_pertCurve`: general position on closed sets of
  parameters survives small perturbations, uniformly in the time.
* `Reidemeister.Smooth.eventually_forall_dist_pertCurve_lt`: small coefficients move the curves
  little, uniformly in the time.
* `Reidemeister.Smooth.exists_ae_genericJets_of_local`: the theorem described above.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace Reidemeister.Smooth

variable {ι : Type*} {S D : ℕ} {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
  {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- With zero coefficients the family of plane curves is not perturbed. -/
theorem pertCurve_zero (S D : ℕ) (θ : ℝ → ι → ℝ → ℝ) (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) (t : ℝ) :
    pertCurve S D θ F c 0 u i t = c u i t := by
  simp [pertCurve, pertField_zero]

/-- The perturbation of a family of closed curves, along closed space curves and with a periodic
damping function, is a family of closed curves. -/
theorem periodic_pertCurve (S D : ℕ) {T : ℝ} (hθ : ∀ u i, Function.Periodic (θ u i) T)
    (hF : ∀ u i, Function.Periodic (F u i) T) (hc : ∀ u i, Function.Periodic (c u i) T)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (u : ℝ) (i : ι) :
    Function.Periodic (pertCurve S D θ F c p u i) T := by
  intro t
  simp only [pertCurve]
  rw [hθ u i t, hF u i t, hc u i t]

/-- For fixed coefficients the perturbed family is jointly smooth in the time and the
parameter. -/
theorem contDiff_pertCurve_right (S D : ℕ)
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => pertCurve S D θ F c p q.1 i q.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      (((p, z.1), z.2) : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  exact (contDiff_pertCurve S D hθ hF hc i).comp h1

section Local

variable [Finite ι]

/-- **General position on closed sets of parameters survives small perturbations, uniformly in
the time.**  If the curves of a family of closed plane curves are in general position on the
closed sets `R i` of parameters at all times of a compact set, so are the curves of the family
perturbed with small coefficients. -/
theorem eventually_isGenericOn_pertCurve (S D : ℕ)
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hθper : ∀ u i, Function.Periodic (θ u i) (2 * Real.pi))
    (hFper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    (hcper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) {R : ι → Set ℝ}
    (hR : ∀ i, IsClosed (R i)) (hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * (2 * Real.pi) ∈ R i)
    {K : Set ℝ} (hK : IsCompact K) (hgen : ∀ u ∈ K, IsGenericOn (2 * Real.pi) (c u) R) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ u ∈ K,
      IsGenericOn (2 * Real.pi) (pertCurve S D θ F c p u) R := by
  refine hK.eventually_forall_of_forall_eventually fun u₀ hu₀ => ?_
  have hg : ∀ i, ContDiff ℝ 1 (Function.uncurry
      fun (q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) (t : ℝ) =>
        pertCurve S D θ F c q.1 q.2 i t) :=
    fun i => (contDiff_pertCurve S D hθ hF hc i).of_le (by simp)
  have h0 : IsGenericOn (2 * Real.pi) (fun i x => Function.uncurry
      (fun (q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) (t : ℝ) =>
        pertCurve S D θ F c q.1 q.2 i t) ((0, u₀), x)) R := by
    have e : (fun i x => Function.uncurry
        (fun (q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) (t : ℝ) =>
          pertCurve S D θ F c q.1 q.2 i t) ((0, u₀), x)) = c u₀ := by
      funext i x
      exact pertCurve_zero S D θ F c u₀ i x
    rw [e]
    exact hgen u₀ hu₀
  exact eventually_isGenericOn Real.two_pi_pos hg
    (fun i a => periodic_pertCurve S D hθper hFper hcper a.1 a.2 i) hR hRper h0

/-- **Small coefficients move the curves little, uniformly in the time.**  For small
coefficients the perturbed curves are uniformly close to the given ones at all times of a
compact set. -/
theorem eventually_forall_dist_pertCurve_lt (S D : ℕ)
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hθper : ∀ u i, Function.Periodic (θ u i) (2 * Real.pi))
    (hFper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    (hcper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi))
    {K : Set ℝ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ u ∈ K, ∀ i t,
      dist (pertCurve S D θ F c p u i t) (c u i t) < δ := by
  have key : ∀ i, ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ u ∈ K,
      ∀ t, dist (pertCurve S D θ F c p u i t) (c u i t) < δ := by
    intro i
    refine hK.eventually_forall_of_forall_eventually fun u₀ _ => ?_
    have hcont : Continuous fun w : ((Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) × ℝ =>
        pertCurve S D θ F c w.1.1 w.1.2 i w.2 - c w.1.2 i w.2 :=
      (contDiff_pertCurve S D hθ hF hc i).continuous.sub
        ((hc i).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    have h := eventually_forall_dist_lt Real.two_pi_pos hcont (fun a t => by
      simp only
      rw [periodic_pertCurve S D hθper hFper hcper a.1 a.2 i t, hcper a.2 i t]) (0, u₀) hδ
    filter_upwards [h] with a ha t
    have := ha t
    simp only [pertCurve_zero, sub_self, dist_zero_right] at this
    rwa [dist_eq_norm]
  filter_upwards [eventually_all.2 key] with p hp u hu i t
  exact hp i u hu t

/-- **Generic jets of a perturbed family which moves only in a disc.**  Let `c` be a smooth family
of closed plane curves which moves only in the closed disc of radius `r`: every parameter point
either is stationary during `[0, 1]` or stays in this disc; and let the curves at the time `0`
be in general position at the parameters whose image lies outside this disc.  Let the family be
perturbed along a smooth family `F` of closed space curves with a damping function `θ`, and let
`r < r' < r₂` be such that at the times of a set `U ⊆ [0, 1]` and at the parameter points whose
image lies in the open disc of radius `r₂` the damping function and the velocities of the space
curves do not vanish and the space curves are embedded.  Then there is `ε > 0` such that for all
coefficients `p` of norm less than `ε` the perturbed curves are in general position, at all
times of `[0, 1]`, at the parameters whose image lies outside the open disc of radius `r'`, and
for almost every such `p` the perturbed family has the generic properties at the times of `U`. -/
theorem exists_ae_genericJets_of_local (hS : 42 < S) (hD : 23 ≤ D)
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hθper : ∀ u i, Function.Periodic (θ u i) (2 * Real.pi))
    (hFper : ∀ u i, Function.Periodic (F u i) (2 * Real.pi))
    (hcper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi))
    {U : Set ℝ} (hU : U ⊆ Icc 0 1) {r r' r₂ : ℝ} (hr : r < r') (hr' : r' < r₂)
    (hloc : ∀ i t, (∀ u ∈ Icc (0 : ℝ) 1, c u i t = c 0 i t) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, ‖c u i t‖ ≤ r)
    (hgen : IsGenericOn (2 * Real.pi) (c 0) fun i => {t | r < ‖c 0 i t‖})
    (hθ0 : ∀ u ∈ U, ∀ i t, ‖c u i t‖ < r₂ → θ u i t ≠ 0)
    (hder : ∀ u ∈ U, ∀ i t, ‖c u i t‖ < r₂ → deriv (F u i) t ≠ 0)
    (hinj : ∀ u ∈ U, ∀ i j s t, ‖c u i s‖ < r₂ → ‖c u j t‖ < r₂ → F u i s = F u j t →
      SameParam (2 * Real.pi) i j s t)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∃ ε > 0,
      (∀ p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2), ‖p‖ < ε → ∀ u ∈ Icc (0 : ℝ) 1,
        IsGenericOn (2 * Real.pi) (pertCurve S D θ F c p u)
          fun i => {t | r' ≤ ‖pertCurve S D θ F c p u i t‖}) ∧
      ∀ᵐ p ∂μ, ‖p‖ < ε → GenericJets (pertCurve S D θ F c p) U := by
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- parameter points outside the disc are stationary
  have hstat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, r < ‖c u i t‖ → c u i t = c 0 i t := by
    intro u hu i t hrt
    rcases hloc i t with h | h
    · exact h u hu
    · exact absurd (h u hu) (not_le.2 hrt)
  have hstat0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, r < ‖c 0 i t‖ → c u i t = c 0 i t := by
    intro u hu i t hrt
    rcases hloc i t with h | h
    · exact h u hu
    · exact absurd (h 0 h0mem) (not_le.2 hrt)
  -- the closed sets of parameters on which the unperturbed curves are in general position
  obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r₁, r < r₁ ∧ r₁ < r' ∧ r₁ ≤ (r + r') / 2 :=
    ⟨(r + r') / 2, by linarith, by linarith, le_rfl⟩
  obtain ⟨hr₁', hr₁''⟩ := hr₁'
  have hc0 : ∀ i, Continuous (c 0 i) := fun i =>
    (contDiff_of_contDiff_uncurry (f := fun u t => c u i t) (hc i) 0).continuous
  have hR : ∀ i, IsClosed {t | r₁ ≤ ‖c 0 i t‖} := fun i =>
    isClosed_le continuous_const (hc0 i).norm
  have hRper : ∀ i τ (m : ℤ), τ ∈ {t | r₁ ≤ ‖c 0 i t‖} →
      τ - m * (2 * Real.pi) ∈ {t | r₁ ≤ ‖c 0 i t‖} := by
    intro i τ m hτ
    change r₁ ≤ ‖c 0 i (τ - m * (2 * Real.pi))‖
    rw [(hcper 0 i).sub_int_mul_eq m]
    exact hτ
  have hopen : ∀ i, IsOpen {t | r < ‖c 0 i t‖} := fun i =>
    isOpen_lt continuous_const (hc0 i).norm
  have hsub : ∀ i, {t | r₁ ≤ ‖c 0 i t‖} ⊆ {t | r < ‖c 0 i t‖} := fun i t ht =>
    lt_of_lt_of_le hr₁ ht
  have hgenR : ∀ u ∈ Icc (0 : ℝ) 1,
      IsGenericOn (2 * Real.pi) (c u) fun i => {t | r₁ ≤ ‖c 0 i t‖} := by
    intro u hu
    have hval : ∀ i, ∀ t ∈ {t | r₁ ≤ ‖c 0 i t‖}, c u i t = c 0 i t := fun i t ht =>
      hstat0 u hu i t (hsub i ht)
    have hev : ∀ i, ∀ t ∈ {t | r₁ ≤ ‖c 0 i t‖}, deriv (c u i) t = deriv (c 0 i) t := by
      intro i t ht
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(hopen i).mem_nhds (hsub i ht)] with t' ht'
      exact hstat0 u hu i t' ht'
    refine ⟨fun i t ht => ?_, fun i j s hs t ht hst hns => ?_,
      fun i j k s hs t ht v hv h1 h2 => ?_⟩
    · rw [hev i t ht]
      exact hgen.deriv_ne_zero i t (hsub i ht)
    · rw [hev i s hs, hev j t ht]
      rw [hval i s hs, hval j t ht] at hst
      exact hgen.transversal i j s (hsub i hs) t (hsub j ht) hst hns
    · rw [hval i s hs, hval j t ht] at h1
      rw [hval j t ht, hval k v hv] at h2
      exact hgen.no_triple i j k s (hsub i hs) t (hsub j ht) v (hsub k hv) h1 h2
  -- small coefficients
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ (r' - r) / 2 ∧ δ ≤ r₂ - r' :=
    ⟨min ((r' - r) / 2) (r₂ - r'), lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have hE := eventually_isGenericOn_pertCurve S D hθ hF hc hθper hFper hcper hR hRper
    isCompact_Icc hgenR
  have hDl := eventually_forall_dist_pertCurve_lt S D hθ hF hc hθper hFper hcper
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hδ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hE.and hDl)
  have hsmall : ∀ p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2), ‖p‖ < ε →
      (∀ u ∈ Icc (0 : ℝ) 1, IsGenericOn (2 * Real.pi) (pertCurve S D θ F c p u)
        fun i => {t | r₁ ≤ ‖c 0 i t‖}) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, dist (pertCurve S D θ F c p u i t) (c u i t) < δ :=
    fun p hp => hball (by rwa [dist_zero_right])
  -- outside the disc of radius `r'` the perturbed curves are in general position
  have hout : ∀ p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2), ‖p‖ < ε →
      ∀ u ∈ Icc (0 : ℝ) 1, IsGenericOn (2 * Real.pi) (pertCurve S D θ F c p u)
        fun i => {t | r' ≤ ‖pertCurve S D θ F c p u i t‖} := by
    intro p hp u hu
    refine ((hsmall p hp).1 u hu).mono fun i t ht => ?_
    have hd := (hsmall p hp).2 u hu i t
    have h1 : ‖pertCurve S D θ F c p u i t‖ - ‖c u i t‖ ≤
        dist (pertCurve S D θ F c p u i t) (c u i t) := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le _ _
    have ht' : r' ≤ ‖pertCurve S D θ F c p u i t‖ := ht
    have h3 : r₁ < ‖c u i t‖ := by linarith
    have h5 := hstat u hu i t (lt_trans hr₁ h3)
    change r₁ ≤ ‖c 0 i t‖
    rw [← h5]
    exact h3.le
  refine ⟨ε, hε, hout, ?_⟩
  filter_upwards [ae_genericJetsOn hS hD hθ hF hc μ] with p hp hpε
  refine hp.genericJets_of_isGenericOn
    (B := fun u i => {t | r' ≤ ‖pertCurve S D θ F c p u i t‖})
    (fun u hu => hout p hpε u (hU hu)) (fun u _ i j s t hs ht heq => ?_)
    fun k κ x hx hd hlt => ?_
  · have hs' : ¬ r' ≤ ‖pertCurve S D θ F c p u i s‖ := hs
    rw [heq] at hs'
    exact hs' ht
  have hin : ∀ l, ‖c x.1 (κ l) (x.2 l)‖ < r₂ := by
    intro l
    have hd' := (hsmall p hpε).2 x.1 (hU hx) (κ l) (x.2 l)
    have h1 : ‖c x.1 (κ l) (x.2 l)‖ - ‖pertCurve S D θ F c p x.1 (κ l) (x.2 l)‖ ≤
        dist (pertCurve S D θ F c p x.1 (κ l) (x.2 l)) (c x.1 (κ l) (x.2 l)) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_norm_le _ _
    have hl : ‖pertCurve S D θ F c p x.1 (κ l) (x.2 l)‖ < r' := not_le.1 (hlt l)
    linarith
  exact ⟨fun l => hθ0 x.1 hx _ _ (hin l), fun l => hder x.1 hx _ _ (hin l),
    fun l l' hne heq => hd l l' hne (hinj x.1 hx _ _ _ _ (hin l) (hin l') heq)⟩

end Local

end Reidemeister.Smooth
