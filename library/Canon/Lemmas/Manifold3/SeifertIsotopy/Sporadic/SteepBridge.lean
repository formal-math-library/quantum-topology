/-
Low and high stretches over embedded curves made steep.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LayeredStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnReverse
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnedStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.ReturnCurve

/-!
# Steep bridges over embedded curves

A low stretch over an embedded curve of the level is carried some way up the rise after it, to a
height above that of its start, and is then made steep at the start: by an isotopy the height is
kept and the curve is run through slowly at first. The same for a high stretch follows by turning
the knot over and running it backwards, so stretches as short as wanted give bridge pairs.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsLowStretch.exists_bridge`
* `Manifold3.SeifertIsotopy.Thin.hasBridgePairs_of_stretches`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- Near a point of positive slope a function rises and differs little from its value there. -/
theorem exists_rise_near {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B ε : ℝ} (hB : 0 < deriv f B)
    (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ StrictMonoOn f (Icc (B - δ) (B + δ)) ∧
      ∀ u ∈ Icc (B - δ) (B + δ), 0 < deriv f u ∧ |f u - f B| < ε := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((hf.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hB)).and
      (hf.continuous.continuousAt.eventually (Metric.ball_mem_nhds (f B) hε)))
  have hpos : 0 < min δ ε := lt_min hδ hε
  have hin : ∀ u ∈ Icc (B - min δ ε) (B + min δ ε), 0 < deriv f u ∧ |f u - f B| < ε := by
    intro u hu
    have h1 : u ∈ Metric.closedBall B δ := by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [hu.1, min_le_left δ ε], by linarith [hu.2, min_le_left δ ε]⟩
    exact hsub h1
  exact ⟨min δ ε, hpos, min_le_right _ _, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hf.continuous.continuousOn fun u hu => (hin u (interior_subset hu)).1, hin⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {t₀ t₁ T c d : ℝ}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A knot run backwards keeps its flow. -/
theorem IsKnotFlow.flip (hΘ : IsKnotFlow h γ Θ c d) :
    IsKnotFlow h (fun u => γ (-u)) Θ c d :=
  { hΘ with
    knot := fun s r hr hs => by
      obtain ⟨v, hv⟩ := hΘ.knot s (-r) hr hs
      exact ⟨-v, (congrArg γ (neg_neg v)).trans hv⟩ }

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Backwards, a regular curve is regular. -/
theorem curveVelocity_comp_neg_ne_zero {W : ℝ → M} (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W) {r : ℝ}
    (hr : curveVelocity W (-r) ≠ 0) : curveVelocity (fun u => W (-u)) r ≠ 0 := by
  rw [curveVelocity_comp (hW.mdifferentiableAt (by simp)) (hasDerivAt_neg r),
    show (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) by simp]
  exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero (by norm_num) hr)

/-- **A low stretch becomes a bridge up to a point of the rise after it.** The curve is regular and
off the knot inside, the stretch lies lower than that point and the rest of the moved knot stays
or is higher. -/
theorem IsLowStretch.exists_bridge (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hΘ : IsKnotFlow h γ Θ c d) (hc : c ≤ t₀) (ht : t₀ < t₁)
    (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁) {W : ℝ → M} (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W)
    (hWt : ∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T) (hWi : InjOn W (Icc (-1) 1))
    (hWv : ∀ r ∈ Ioo (-1 : ℝ) 1, curveVelocity W r ≠ 0)
    (hWoff : ∀ r ∈ Ioo (-1 : ℝ) 1, W r ∉ range γ)
    {f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {A B ρ' ρ p q η m q₁ : ℝ} {y τ : ℝ → ℝ}
    (hlow : IsLowStretch h γ Θ f t₀ t₁ T W A B ρ' y τ p q η m) (hρ : ρ' ≤ ρ)
    (hq₁ : q₁ ∈ Ioo q (B + ρ))
    (htail : ∀ u ∈ Ioc q (q₁ + η), h (f (γ u)) ∈ Ioo t₀ t₁ ∧
      0 < deriv (fun v => h (f (γ v))) u ∧ f (γ u) = Θ (h (f (γ u)) - T) (W 1))
    (hlo : t₀ + ρ' < h (f (γ q₁))) (hhi : h (f (γ q₁)) ≤ t₀ + ρ) {u₀ : ℝ}
    (hwin : Ioo (p - η) (q₁ + η) ⊆ Ioo u₀ (u₀ + 1))
    (hrest : ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ Ioo (p - η) (q₁ + η) →
      f (γ r) = γ r ∨ t₀ + ρ < h (f (γ r))) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (y' τ' : ℝ → ℝ) (a₁ : ℝ),
      Homeomorph.IsotopicThrough ⊤ g.toHomeomorph 1 ∧
      IsLowBridge h γ Θ (f.trans g) t₀ t₁ T W A B ρ ζ y' τ' p q₁ η m a₁ ∧
      ∀ r ∈ Icc u₀ (u₀ + 1), r ∉ Ioo p q₁ → g (f (γ r)) = f (γ r) := by
  obtain ⟨hy, -, hpA, hBq, hη, hηρ, hm, hym, hyl, hyr, hyd, hlay, hbound, hdn, hup⟩ := hlow
  have hpq : p < q := hm.1.trans hm.2
  have hpq₁ : p < q₁ := hpq.trans hq₁.1
  have hmI : m ∈ Ioo p q₁ := ⟨hm.1, hm.2.trans hq₁.1⟩
  set O := Ioo (p - η) (q₁ + η)
  have hI : Icc p q₁ ⊆ O := Icc_subset_Ioo (by linarith) (by linarith)
  have hyI : ∀ u, y u ∈ Icc (-1 : ℝ) 1 := fun u => by
    rcases le_or_gt u p with h1 | h1
    · rw [hyl u h1]; norm_num
    rcases le_or_gt q u with h2 | h2
    · rw [hyr u h2]; norm_num
    · exact ⟨(hyl p le_rfl).ge.trans (hym.monotoneOn (left_mem_Icc.2 hpq.le) ⟨h1.le, h2.le⟩ h1.le),
        (hym.monotoneOn ⟨h1.le, h2.le⟩ (right_mem_Icc.2 hpq.le) h2.le).trans (hyr q le_rfl).le⟩
  -- the height of the moved knot
  set τ' : ℝ → ℝ := fun u => h (f (γ u)) - t₀
  have hfK : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f ∘ γ) := f.contMDiff.comp hγ
  have hτ' : ContDiff ℝ ∞ τ' := (hh.comp hfK).contDiff.sub contDiff_const
  have hτeq : ∀ u ∈ Ioo (p - η) (q + η), τ' u = τ u := fun u hu => by
    simp only [τ', (hlay u hu).2.1]
    ring
  have hτd : ∀ u ∈ Icc p q, deriv τ' u = deriv τ u := fun u hu => EventuallyEq.deriv_eq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩) hτeq)
  have hbase : ∀ u ∈ O, t₀ + τ' u ∈ Ioo t₀ t₁ ∧ f (γ u) = Θ (t₀ + τ' u - T) (W (y u)) :=
    fun u hu => by
      rcases lt_or_ge u (q + η) with h1 | h1
      · obtain ⟨k1, -, k3⟩ := hlay u ⟨hu.1, h1⟩
        rw [hτeq u ⟨hu.1, h1⟩]
        exact ⟨k1, k3⟩
      · obtain ⟨k1, -, k3⟩ := htail u ⟨by linarith, hu.2.le⟩
        simp only [τ', add_sub_cancel, hyr u (by linarith)]
        exact ⟨k1, k3⟩
  have hτr : ∀ u ∈ Ioc q (q₁ + η), 0 < deriv τ' u := fun u hu => by
    simp only [τ', deriv_sub_const]
    exact (htail u hu).2.1
  have hdn' : ∀ u ∈ Ico p m, deriv τ' u < 0 := fun u hu => by
    rw [hτd u ⟨hu.1, by linarith [hu.2, hm.2]⟩]
    exact hdn u hu
  have hup' : ∀ u ∈ Ioc m q₁, 0 < deriv τ' u := fun u hu => by
    rcases le_or_gt u q with h1 | h1
    · rw [hτd u ⟨by linarith [hu.1, hm.1], h1⟩]
      exact hup u ⟨hu.1, h1⟩
    · exact hτr u ⟨h1, by linarith [hu.2]⟩
  have hrise : StrictMonoOn τ' (Icc q q₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hτ'.continuous.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact hτr u ⟨hu.1, by linarith [hu.2]⟩
  have hbound' : ∀ u ∈ Icc p q₁, τ' u ≤ ρ := fun u hu => by
    rcases le_or_gt u q with h1 | h1
    · rw [hτeq u ⟨by linarith [hu.1], by linarith⟩]
      exact (hbound u ⟨hu.1, h1⟩).trans hρ
    · refine (hrise.monotoneOn ⟨h1.le, hu.2⟩ (right_mem_Icc.2 hq₁.1.le) hu.2).trans ?_
      simp only [τ']
      linarith
  -- the time at which it is again as high as at the start
  have hpτ : τ' p ≤ ρ' :=
    (hτeq p ⟨by linarith, by linarith⟩).trans_le (hbound p (left_mem_Icc.2 hpq.le))
  have hmτ : τ' m < τ' p := by
    have hst := strictAntiOn_of_deriv_neg (convex_Icc p m) hτ'.continuous.continuousOn
      fun u hu => by
      rw [interior_Icc] at hu
      exact hdn' u ⟨hu.1.le, hu.2⟩
    exact hst (left_mem_Icc.2 hm.1.le) (right_mem_Icc.2 hm.1.le) hm.1
  obtain ⟨a₁, ha₁, hτa⟩ := intermediate_value_Ioo hmI.2.le hτ'.continuous.continuousOn
    (show τ' p ∈ Ioo (τ' m) (τ' q₁) from ⟨hmτ, by simp only [τ'] at hpτ ⊢; linarith⟩)
  obtain ⟨N, hN⟩ := exists_steepStep_le
    (show a₁ ∈ Ioo p q₁ from ⟨hm.1.trans ha₁.1, ha₁.2⟩) hζ
  set y' : ℝ → ℝ := steepStep N p q₁
  have hy'l : ∀ u ≤ p, y' u = -1 := fun u hu => steepStep_of_le N hpq₁ hu
  have hy'r : ∀ u, q₁ ≤ u → y' u = 1 := fun u hu => steepStep_of_ge N hpq₁ hu
  have hy'm := strictMonoOn_steepStep N p q₁
  -- the foot moves along the curve
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set Λ : ℝ → ℝ → ℝ := fun s u => (1 - σ s) * y u + σ s * y' u
  have hΛI : ∀ s u, Λ s u ∈ Icc (-1 : ℝ) 1 := fun s u => by
    obtain ⟨h1, h2⟩ := hyI u
    obtain ⟨h3, h4⟩ := steepStep_mem N p q₁ u
    constructor <;> simp only [Λ, y'] <;> nlinarith [(hσ s).1, (hσ s).2]
  have hyM : MonotoneOn y (Icc p q₁) := fun u hu v _ huv => by
    rcases le_or_gt v q with h2 | h2
    · exact hym.monotoneOn ⟨hu.1, huv.trans h2⟩ ⟨hu.1.trans huv, h2⟩ huv
    · exact (hyI u).2.trans (hyr v h2.le).ge
  have hΛm : ∀ s, 0 < σ s → StrictMonoOn (Λ s) (Icc p q₁) := fun s hs u hu v hv huv => by
    have h1 := hyM hu hv huv.le
    have h2 := hy'm hu hv huv
    simp only [Λ]
    nlinarith [(hσ s).2]
  have hΛin : ∀ s, 0 < σ s → ∀ u ∈ Ioo p q₁, Λ s u ∈ Ioo (-1 : ℝ) 1 := fun s hs u hu => by
    have h1 := hΛm s hs (left_mem_Icc.2 hpq₁.le) (Ioo_subset_Icc_self hu) hu.1
    have h2 := hΛm s hs (Ioo_subset_Icc_self hu) (right_mem_Icc.2 hpq₁.le) hu.2
    simp only [Λ, hyl p le_rfl, hy'l p le_rfl, hyr q₁ hq₁.1.le, hy'r q₁ le_rfl] at h1 h2 ⊢
    constructor <;> linarith
  have hΛout : ∀ s u, u ∉ Ioo p q₁ → Λ s u = y u ∧ (y u = -1 ∨ y u = 1) := fun s u hu => by
    rcases le_or_gt u p with h1 | h1
    · exact ⟨by simp only [Λ, hyl u h1, hy'l u h1]; ring, Or.inl (hyl u h1)⟩
    · have h2 := not_lt.1 fun h2 => hu ⟨h1, h2⟩
      have h3 : y u = 1 := hyr u (hq₁.1.le.trans h2)
      exact ⟨by simp only [Λ, h3, hy'r u h2]; ring, Or.inr h3⟩
  set φ : ℝ → ℝ := fun u => t₀ + τ' u - T
  set δ := (t₁ - t₀) / 2
  have hB : IsBandFlow h Θ T δ :=
    hΘ.isBandFlow (by simp only [δ]; linarith) (by simp only [δ]; linarith)
      (by simp only [δ]; linarith)
  have hφδ : ∀ u ∈ O, |φ u| ≤ δ := fun u hu => by
    obtain ⟨h1, h2⟩ := (hbase u hu).1
    rw [abs_le]
    constructor <;> simp only [φ, δ] <;> linarith
  have hfv : ∀ s, curveVelocity (f ∘ γ) s ≠ 0 := fun s h0 => by
    refine hγ' s ((f.mfderivToContinuousLinearEquiv (by simp) (γ s)).injective
      (Eq.trans ?_ (map_zero _).symm))
    have hc' := mfderiv_comp s (f.mdifferentiable (by simp) (γ s))
      (hγ.mdifferentiableAt (x := s) (by simp))
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc').symm).trans h0
  have hat : ∀ u ∈ O, Θ (φ u) (W (y u)) = f (γ u) := fun u hu => (hbase u hu).2.symm
  have hsame : ∀ u ∈ O, ∀ v ∈ Ico u₀ (u₀ + 1), f (γ u) = f (γ v) → u = v := fun u hu v hv he => by
    obtain ⟨k, hk⟩ := hγi u v (f.injective he)
    exact eq_of_eq_add_int hk (by linarith [(hwin hu).1, hv.2]) (by linarith [(hwin hu).2, hv.1])
  obtain ⟨g, hg, hgO, hgout⟩ := exists_isotopic_layered hh hΘ.smooth hB hfK (hper.comp f)
    (fun s r he => hγi s r (f.injective he)) hfv isOpen_Ioo (isCompact_Icc (a := p) (b := q₁)) hI
    hwin (φ := fun _ => φ) (x := fun s u => W (Λ s u))
    (((contDiff_const.add hτ').sub contDiff_const).comp contDiff_snd).contDiffOn
    ((hW.comp (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hy.comp contDiff_snd)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_steepStep N p q₁).comp contDiff_snd))).contMDiff).contMDiffOn)
    (fun _ _ => hφδ) (fun s u _ => hWt _ (hΛI s u))
    (fun s u hu hu' => by
      rw [(hΛout s u fun h => hu' (Ioo_subset_Icc_self h)).1]
      exact hat u hu)
    (fun u hu => by simp [Λ, σ, Real.smoothTransition.zero_of_nonpos le_rfl, hat u hu])
    (fun s _ u hu v hv hφe hWe => by
      have hΛe := hWi (hΛI s u) (hΛI s v) hWe
      rcases (hσ s).1.eq_or_lt with h0 | h0
      · simp only [Λ, ← h0, sub_zero, one_mul, zero_mul, add_zero] at hΛe
        refine hsame u hu v (Ioo_subset_Ico_self (hwin hv)) ?_
        rw [← hat u hu, ← hat v hv, show φ u = φ v from hφe, hΛe]
      by_cases hu' : u ∈ Ioo p q₁
      · refine (hΛm s h0).injOn (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self ?_) hΛe
        by_contra hv'
        obtain ⟨h1, h2⟩ := hΛout s v hv'
        have h3 := hΛin s h0 u hu'
        rw [hΛe, h1] at h3
        rcases h2 with h2 | h2 <;> linarith [h3.1, h3.2]
      by_cases hv' : v ∈ Ioo p q₁
      · obtain ⟨h1, h2⟩ := hΛout s u hu'
        rcases h2 with h2 | h2 <;> linarith [(hΛin s h0 v hv').1, (hΛin s h0 v hv').2]
      rw [(hΛout s u hu').1, (hΛout s v hv').1] at hWe
      refine hsame u hu v (Ioo_subset_Ico_self (hwin hv)) ?_
      rw [← hat u hu, ← hat v hv, show φ u = φ v from hφe, hWe])
    (fun s _ u hu r hr hrO hhr hfoot => by
      have hh' : h (f (γ r)) = t₀ + τ' u := by
        simp only [comp_apply, φ] at hhr
        linarith
      rcases hrest r hr hrO with hfix | hne
      swap
      · linarith [hbound' u hu]
      simp only [comp_apply, hfix] at hfoot hh'
      by_cases hin : 0 < σ s ∧ u ∈ Ioo p q₁
      · refine hWoff _ (hΛin s hin.1 u hin.2) ?_
        rw [← hfoot]
        exact (hΘ.levelProj_mem_range_iff ⟨by linarith, by linarith⟩ (by
          obtain ⟨h1, h2⟩ := (hbase u (hI hu)).1
          rw [hh']
          exact ⟨by linarith, by linarith⟩)).2 (mem_range_self r)
      · have hΛy : Λ s u = y u := by
          rcases (hσ s).1.eq_or_lt with h0 | h0
          · simp only [Λ, ← h0]
            ring
          · exact (hΛout s u fun h' => hin ⟨h0, h'⟩).1
        refine hrO (hsame u (hI hu) r hr ?_ ▸ hI hu)
        rw [← hat u (hI hu), ← hΛy, ← hfoot, hfix,
          show φ u = h (γ r) - T by simp only [φ, hh'], ← hΘ.map_add, sub_add_sub_cancel, sub_self,
          hΘ.map_zero])
    (fun s _ u hu => by
      have hdφ : deriv φ u = deriv τ' u := by
        simp only [φ]
        rw [deriv_sub_const, deriv_const_add]
      rcases eq_or_ne u m with rfl | hne
      swap
      · refine Or.inl ?_
        rw [hdφ]
        rcases lt_or_gt_of_ne hne with h1 | h1
        · exact (hdn' u ⟨hu.1, h1⟩).ne
        · exact (hup' u ⟨h1, hu.2⟩).ne'
      refine Or.inr ?_
      have hy'd := deriv_steepStep_pos N hmI
      have hd : HasDerivAt (fun r => Λ s r) ((1 - σ s) * deriv y u + σ s * deriv y' u) u :=
        (((hy.differentiable (by simp) u).hasDerivAt.const_mul _).add
          (((contDiff_steepStep N p q₁).differentiable (by simp) u).hasDerivAt.const_mul _))
      have hin : Λ s u ∈ Ioo (-1 : ℝ) 1 := by
        rcases (hσ s).1.eq_or_lt with h0 | h0
        · simp only [Λ, ← h0, sub_zero, one_mul, zero_mul, add_zero]
          exact ⟨(hyl p le_rfl).ge.trans_lt
            (hym (left_mem_Icc.2 hpq.le) (Ioo_subset_Icc_self hm) hm.1),
            (hym (Ioo_subset_Icc_self hm) (right_mem_Icc.2 hpq.le) hm.2).trans_le
              (hyr q le_rfl).le⟩
        · exact hΛin s h0 u hmI
      rw [curveVelocity_comp (hW.mdifferentiableAt (by simp)) hd,
        show (1 - σ s) * deriv y u + σ s * deriv y' u =
          ((1 - σ s) * deriv y u + σ s * deriv y' u) • (1 : ℝ) by simp]
      refine ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero (ne_of_gt ?_) (hWv _ hin))
      rcases (hσ s).1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith [hyd u hm]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hσ s).2) (hyd u hm).le)
          (mul_pos h0 hy'd))
  have hgO' : ∀ u ∈ O, g (f (γ u)) = Θ (φ u) (W (y' u)) := fun u hu => by
    simpa [Λ, σ, Real.smoothTransition.one_of_one_le le_rfl] using hgO u hu
  have hfix : ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ Ioo p q₁ → g (f (γ r)) = f (γ r) := fun r hr hr' => by
    by_cases hrO : r ∈ O
    · have h1 := (hΛout 1 r hr').1
      simp only [Λ, σ, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_mul, one_mul,
        zero_add] at h1
      rw [hgO' r hrO, ← hat r hrO, h1]
    · exact hgout r hr hrO
  refine ⟨g, y', τ', a₁, hg,
    ⟨⟨contDiff_steepStep N p q₁, hτ', ⟨by linarith [hpA.1], hpA.2⟩, ⟨hBq.1.trans hq₁.1, hq₁.2⟩,
      hη, hηρ.trans hρ, hmI, hy'm, hy'l, hy'r, fun u hu => deriv_steepStep_pos N hu,
      fun u hu => ?_, hbound', hdn', hup'⟩, ha₁, hτa, hN⟩, fun r hr hr' => ?_⟩
  · refine ⟨(hbase u hu).1, ?_, hgO' u hu⟩
    show h (g (f (γ u))) = _
    rw [hgO' u hu, hB.height_of_eq (hφδ u hu) (hWt _ (steepStep_mem N p q₁ u))]
    simp only [φ]
    ring
  · rcases hr.2.eq_or_lt with rfl | hlt
    · rw [hper u₀]
      refine hfix u₀ ⟨le_rfl, by linarith⟩ fun h' => ?_
      exact lt_irrefl _ (hwin (hI (Ioo_subset_Icc_self h'))).1
    · exact hfix r ⟨hr.1, hlt⟩ hr'

/-- **Stretches over embedded curves give bridge pairs.** The knot rises out of the low segment
and into the high one; stretches as short as wanted along the curves, which are regular and off
the knot inside, need no condition on the heights of their ends. -/
theorem hasBridgePairs_of_stretches (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hΘ : IsKnotFlow h γ Θ c d)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite) (hc : c ≤ t₀) (ht : t₀ < t₁) (hd : t₁ ≤ d)
    (hT : 2 * T = t₀ + t₁) {W W' : ℝ → M} (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W)
    (hWt : ∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T) (hWi : InjOn W (Icc (-1) 1))
    (hWv : ∀ r ∈ Ioo (-1 : ℝ) 1, curveVelocity W r ≠ 0)
    (hWoff : ∀ r ∈ Ioo (-1 : ℝ) 1, W r ∉ range γ) (hW' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W')
    (hW't : ∀ r ∈ Icc (-1 : ℝ) 1, h (W' r) = T) (hW'i : InjOn W' (Icc (-1) 1))
    (hW'v : ∀ r ∈ Ioo (-1 : ℝ) 1, curveVelocity W' r ≠ 0)
    (hW'off : ∀ r ∈ Ioo (-1 : ℝ) 1, W' r ∉ range γ) {A₁ B₁ A₂ B₂ : ℝ}
    (hB₁ : h (γ B₁) = t₀) (hdB₁ : 0 < deriv (h ∘ γ) B₁)
    (hW1 : W 1 = levelProj h Θ T (γ B₁)) (hA₂ : h (γ A₂) = t₁) (hdA₂ : 0 < deriv (h ∘ γ) A₂)
    (hW'1 : W' (-1) = levelProj h Θ T (γ A₂))
    (hP : ∀ ρ : ℝ, 0 < ρ → B₁ + 5 * ρ ≤ A₂ → B₂ + 5 * ρ ≤ A₁ + 1 → t₀ + 2 * ρ < t₁ →
      ∃ (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (y τ y' τ' : ℝ → ℝ) (p q η m p' q' η' m' : ℝ),
        Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
        IsLowStretch h γ Θ f t₀ t₁ T W A₁ B₁ ρ y τ p q η m ∧
        IsHighStretch h γ Θ f t₀ t₁ T W' A₂ B₂ ρ y' τ' p' q' η' m' ∧
        ∀ u ∈ Ico (A₁ - 2 * ρ) (A₁ - 2 * ρ + 1), u ∉ Ioo p q → u ∉ Ioo p' q' → f (γ u) = γ u) :
    HasBridgePairs h γ Θ t₀ t₁ T A₁ B₁ A₂ B₂ W W' := by
  intro ρ ζ hρ hζ hw₁ hw₂ hmid
  set F := h ∘ γ
  have hF : ContDiff ℝ ∞ F := (hh.comp hγ).contDiff
  obtain ⟨δ, hδ, hδρ, hmB, hnB⟩ := exists_rise_near hF hdB₁ (half_pos hρ)
  obtain ⟨δ', hδ', hδρ', hmA, hnA⟩ := exists_rise_near hF hdA₂ (half_pos hρ)
  have hTI : T ∈ Icc c d := ⟨by linarith, by linarith⟩
  set Q := B₁ + δ / 2
  set P := A₂ - δ' / 2
  have hupB : ∀ u ∈ Ioc B₁ (B₁ + δ), F u ∈ Ioo t₀ (t₀ + ρ) := fun u hu => by
    have h1 := abs_lt.1 (hnB u ⟨by linarith [hu.1], hu.2⟩).2
    have h2 := hmB ⟨by linarith, by linarith⟩ ⟨by linarith [hu.1], hu.2⟩ hu.1
    rw [show F B₁ = t₀ from hB₁] at h1 h2
    exact ⟨h2, by linarith [h1.2]⟩
  have hdnA : ∀ u ∈ Ico (A₂ - δ') A₂, F u ∈ Ioo (t₁ - ρ) t₁ := fun u hu => by
    have h1 := abs_lt.1 (hnA u ⟨hu.1, by linarith [hu.2]⟩).2
    have h2 := hmA ⟨hu.1, by linarith [hu.2]⟩ ⟨by linarith, by linarith⟩ hu.2
    rw [show F A₂ = t₁ from hA₂] at h1 h2
    exact ⟨by linarith [h1.1], h2⟩
  have hfootB : ∀ u ∈ Ioc B₁ (B₁ + δ), γ u = Θ (h (γ u) - T) (W 1) := fun u hu => by
    rw [hW1, hΘ.levelProj_eq_of_mem hh.continuous hγ.continuous hfin hTI (A := B₁) (B := u)
      (fun r hr => by
        rcases hr.1.eq_or_lt with rfl | hlt
        · rw [hB₁]; exact ⟨hc, ht.le.trans hd⟩
        · have h1 := hupB r ⟨hlt, hr.2.trans hu.2⟩
          exact ⟨hc.trans h1.1.le, le_trans h1.2.le (by linarith)⟩)
      (left_mem_Icc.2 hu.1.le) (right_mem_Icc.2 hu.1.le), levelProj, ← hΘ.map_add]
    simp [hΘ.map_zero]
  have hfootA : ∀ u ∈ Ico (A₂ - δ') A₂, γ u = Θ (h (γ u) - T) (W' (-1)) := fun u hu => by
    rw [hW'1, hΘ.levelProj_eq_of_mem hh.continuous hγ.continuous hfin hTI (A := u) (B := A₂)
      (fun r hr => by
        rcases hr.2.eq_or_lt with rfl | hlt
        · rw [hA₂]; exact ⟨hc.trans ht.le, hd⟩
        · have h1 := hdnA r ⟨hu.1.trans hr.1, hlt⟩
          exact ⟨le_trans (by linarith) h1.1.le, h1.2.le.trans hd⟩)
      (right_mem_Icc.2 hu.2.le) (left_mem_Icc.2 hu.2.le), levelProj, ← hΘ.map_add]
    simp [hΘ.map_zero]
  have hQ := hupB Q ⟨by simp only [Q]; linarith, by simp only [Q]; linarith⟩
  have hP' := hdnA P ⟨by simp only [P]; linarith, by simp only [P]; linarith⟩
  set μ := min (min (δ / 2) (δ' / 2)) (min (F Q - t₀) (t₁ - F P))
  have hμ : 0 < μ := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith [hQ.1]) (by linarith [hP'.2]))
  set ρ' := μ / 2
  have hρ'δ : ρ' ≤ δ / 4 ∧ ρ' ≤ δ' / 4 := by
    have h1 : μ ≤ min (δ / 2) (δ' / 2) := min_le_left _ _
    exact ⟨by simp only [ρ']; linarith [min_le_left (δ / 2) (δ' / 2)],
      by simp only [ρ']; linarith [min_le_right (δ / 2) (δ' / 2)]⟩
  have hρ'h : t₀ + ρ' < F Q ∧ F P < t₁ - ρ' := by
    have h1 : μ ≤ min (F Q - t₀) (t₁ - F P) := min_le_right _ _
    exact ⟨by simp only [ρ']; linarith [min_le_left (F Q - t₀) (t₁ - F P)],
      by simp only [ρ']; linarith [min_le_right (F Q - t₀) (t₁ - F P)]⟩
  have hρ' : ρ' ≤ ρ := by linarith [hρ'δ.1]
  obtain ⟨f, y, τ, y', τ', p, q, η, m, p', q', η', m', hf, hlow, hhigh, hfix⟩ :=
    hP ρ' (half_pos hμ) (by linarith) (by linarith) (by linarith)
  have h1 := hlow.start_mem
  have h2 := hlow.finish_mem
  have h3 := hhigh.start_mem
  have h4 := hhigh.finish_mem
  have h5 := hlow.η_le
  have h6 := hhigh.η_le
  have h7 := hlow.pos
  have h8 := hhigh.pos
  obtain ⟨hlo₁, hlo₂⟩ := hlow.min_mem
  obtain ⟨hhi₁, hhi₂⟩ := hhigh.min_mem
  obtain ⟨hp₁, hp₂⟩ := h1
  obtain ⟨hq₁, hq₂⟩ := h2
  obtain ⟨hp₁', hp₂'⟩ := h3
  obtain ⟨hq₁', hq₂'⟩ := h4
  have hqQ : q < Q := by simp only [Q]; linarith [hq₂, hρ'δ.1]
  have hPp : P < p' := by simp only [P]; linarith [hp₁', hρ'δ.2]
  have hQb : Q + η < P - η' := by simp only [P, Q]; linarith
  set u₀ := A₁ - 2 * ρ
  have hfix' : ∀ u ∈ Icc u₀ (u₀ + 1), u ∉ Ioo p q → u ∉ Ioo p' q' → f (γ u) = γ u := by
    intro u hu hu₁ hu₂
    rcases lt_or_ge u (A₁ - 2 * ρ') with h9 | h9
    · have h10 := hfix (u + 1) ⟨by simp only [u₀] at hu; linarith [hu.1], by linarith⟩
        (fun h' => by simp only [u₀] at hu; linarith [h'.2, hu.1])
        (fun h' => by simp only [u₀] at hu; linarith [h'.2, hu.1])
      rwa [hper u] at h10
    · exact hfix u ⟨h9, by simp only [u₀] at hu; linarith [hu.2]⟩ hu₁ hu₂
  -- the low bridge
  have hgap : ∀ w ∈ Ioo q p', f (γ w) = γ w := fun w hw =>
    hfix' w ⟨by simp only [u₀]; linarith [hw.1, hq₁, hp₂, hlo₂],
      by simp only [u₀]; linarith [hw.2, hp₂', hq₁', hhi₂]⟩
      (fun h' => by linarith [h'.2, hw.1]) fun h' => by linarith [h'.1, hw.2]
  have hηQ : ∀ u ∈ Ioc q (Q + η), u ∈ Ioc B₁ (B₁ + δ) := fun u hu =>
    ⟨hq₁.trans hu.1, by simp only [Q] at hu; linarith [hu.2, hρ'δ.1]⟩
  have hstay : ∀ u ∈ Ioc q (Q + η), f (γ u) = γ u := fun u hu =>
    hgap u ⟨hu.1, by linarith [hu.2]⟩
  have hderiv : ∀ {u : ℝ}, u ∈ Ioc q (Q + η) →
      deriv (fun v => h (f (γ v))) u = deriv F u := fun {u} hu => by
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hu.1 (show u < p' by linarith [hu.2])] with v hv
    exact congrArg h (hgap v hv)
  have hwin : Ioo (p - η) (Q + η) ⊆ Ioo u₀ (u₀ + 1) :=
    Ioo_subset_Ioo (by simp only [u₀]; linarith)
      (by simp only [u₀]; linarith [hq₁', hhi₂])
  obtain ⟨g, y₁, τ₁, a₁, hg, hbr, hgfix⟩ := hlow.exists_bridge hγ hper hγi hγ' hh hΘ hc ht hd hT
    hW hWt hWi hWv hWoff hρ' (q₁ := Q) ⟨hqQ, by simp only [Q]; linarith⟩
    (fun u hu => by
      rw [hderiv hu, hstay u hu]
      have k := hupB u (hηQ u hu)
      exact ⟨⟨k.1, k.2.trans (by linarith)⟩, (hnB u ⟨by linarith [(hηQ u hu).1], (hηQ u hu).2⟩).1,
        hfootB u (hηQ u hu)⟩)
    (by rw [hstay Q ⟨hqQ, by linarith⟩]; exact hρ'h.1)
    (by rw [hstay Q ⟨hqQ, by linarith⟩]; exact hQ.2.le) hwin
    (fun r hr hrO => by
      by_cases hrH : r ∈ Ioo p' q'
      · refine Or.inr ?_
        rw [(hhigh.layer r ⟨by linarith [hrH.1], by linarith [hrH.2]⟩).2.1]
        linarith [hhigh.bound r (Ioo_subset_Icc_self hrH)]
      · exact Or.inl (hfix' r (Ico_subset_Icc_self hr)
          (fun h' => hrO ⟨by linarith [h'.1], by linarith [h'.2]⟩) hrH)) hζ
  -- the high bridge, as a low one of the knot turned over and run backwards
  set f₁ := f.trans g
  have hkeep : ∀ r ∈ Ioo (P - η') (q' + η'), f₁ (γ r) = f (γ r) := fun r hr =>
    hgfix r ⟨by simp only [u₀]; linarith [hr.1, hp₂, hlo₂],
      by simp only [u₀]; linarith [hr.2, hq₂']⟩ fun h' => by linarith [h'.2, hr.1]
  have hhigh₁ : IsHighStretch h γ Θ f₁ t₀ t₁ T W' A₂ B₂ ρ' y' τ' p' q' η' m' :=
    { hhigh with
      layer := fun r hr => by
        rw [hkeep r ⟨by linarith [hr.1], hr.2⟩]
        exact hhigh.layer r hr }
  have hηP : ∀ u ∈ Ico (P - η') p', u ∈ Ico (A₂ - δ') A₂ := fun u hu =>
    ⟨by simp only [P] at hu; linarith [hu.1, hρ'δ.2], hu.2.trans hp₂'⟩
  have hkeep₁ : ∀ u ∈ Ico (P - η') p', f₁ (γ u) = γ u := fun u hu => by
    have hg1 : g (f (γ u)) = f (γ u) :=
      hgfix u ⟨by simp only [u₀]; linarith [hu.1, hp₂, hlo₂],
        by simp only [u₀]; linarith [hu.2, hp₂', hq₁', hhi₂]⟩
        fun h' => by linarith [h'.2, hu.1]
    exact hg1.trans (hgap u ⟨by linarith [hu.1], hu.2⟩)
  have hderiv' : ∀ {u : ℝ}, u ∈ Ico (P - η') p' →
      deriv (fun v => h (f₁ (γ v))) u = deriv F u := fun {u} hu => by
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds (show Q + η < u by linarith [hu.1]) hu.2] with v hv
    refine congrArg h ((hgfix v ⟨?_, ?_⟩ fun h' => ?_).trans (hgap v ⟨?_, hv.2⟩))
    · simp only [u₀]; linarith [hv.1, hp₂, hlo₂]
    · simp only [u₀]; linarith [hv.2, hp₂', hq₁', hhi₂]
    · linarith [h'.2, hv.1]
    · linarith [hv.1]
  obtain ⟨g', y₂, τ₂, b, hg', hbr', hg'fix⟩ := hhigh₁.neg.flip.exists_bridge
    (γ := fun u => γ (-u)) (hγ.comp contDiff_neg.contMDiff)
    (fun u => by
      show γ (-(u + 1)) = γ (-u)
      rw [show -(u + 1) = -u - 1 by ring, hper.sub_eq])
    (fun s r he => by
      obtain ⟨k, hk⟩ := hγi _ _ he
      exact ⟨-k, by push_cast; linarith⟩)
    (fun s => curveVelocity_comp_neg_ne_zero hγ (hγ' (-s))) hh.neg hΘ.neg.flip (neg_le_neg hd)
    (neg_lt_neg ht) (neg_le_neg hc) (by linarith) (hW'.comp contDiff_neg.contMDiff)
    (fun r hr => congrArg Neg.neg (hW't (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩))
    (fun r hr s hs he => neg_injective
      (hW'i ⟨by linarith [hr.2], by linarith [hr.1]⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ he))
    (fun r hr => curveVelocity_comp_neg_ne_zero hW' (hW'v _
      ⟨by linarith [hr.2], by linarith [hr.1]⟩))
    (fun r hr => fun ⟨v, hv⟩ => hW'off (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      ⟨-v, hv⟩)
    hρ' (q₁ := -P) ⟨neg_lt_neg hPp, by simp only [P]; linarith⟩
    (fun u hu => by
      have hu' : -u ∈ Ico (P - η') p' := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have k := hdnA _ (hηP _ hu')
      have hd3 : deriv (fun v => -h (f₁ (γ (-v)))) u = deriv F (-u) := by
        rw [deriv.fun_neg, deriv_comp_neg (fun v => h (f₁ (γ v))), neg_neg, hderiv' hu']
      refine ⟨?_, hd3 ▸ (hnA _ ⟨(hηP _ hu').1, by linarith [(hηP _ hu').2]⟩).1, ?_⟩
      · show -h (f₁ (γ (-u))) ∈ _
        rw [hkeep₁ _ hu']
        exact ⟨neg_lt_neg k.2, neg_lt_neg (lt_trans (by linarith) k.1)⟩
      · show f₁ (γ (-u)) = Θ (-(-h (f₁ (γ (-u))) - -T)) (W' (-1))
        rw [hkeep₁ _ hu', show -(-h (γ (-u)) - -T) = h (γ (-u)) - T by ring]
        exact hfootA _ (hηP _ hu'))
    (by
      show -t₁ + ρ' < -h (f₁ (γ (- -P)))
      rw [neg_neg, hkeep₁ P ⟨by linarith, hPp⟩]
      exact lt_neg.1 (hρ'h.2.trans_eq (by ring)))
    (by
      show -h (f₁ (γ (- -P))) ≤ -t₁ + ρ
      rw [neg_neg, hkeep₁ P ⟨by linarith, hPp⟩]
      exact neg_le.1 (le_trans (by linarith) hP'.1.le))
    (u₀ := -(u₀ + 1))
    (Ioo_subset_Ioo (by simp only [u₀]; linarith [hq₂'])
      (by simp only [u₀]; linarith [hp₂, hlo₂]))
    (fun r hr hrO => by
      have hr' : -r ∈ Ioc u₀ (u₀ + 1) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      show f₁ (γ (-r)) = γ (-r) ∨ -t₁ + ρ < -h (f₁ (γ (-r)))
      by_cases hrL : -r ∈ Ioo p Q
      · refine Or.inr ?_
        rw [(hbr.layer (-r) ⟨by linarith [hrL.1], by linarith [hrL.2]⟩).2.1]
        linarith [hbr.bound (-r) (Ioo_subset_Icc_self hrL)]
      · refine Or.inl ((hgfix (-r) (Ioc_subset_Icc_self hr') hrL).trans
          (hfix' (-r) (Ioc_subset_Icc_self hr') (fun h' => hrL ⟨h'.1, h'.2.trans hqQ⟩)
            fun h' => hrO ⟨by linarith [h'.2], by linarith [h'.1]⟩)))
    hζ
  have hiso : Homeomorph.IsotopicThrough ⊤ (f₁.trans g').toHomeomorph 1 := by
    have h := hg'.mul (hg.mul hf)
    rw [mul_one, mul_one] at h
    exact h
  have hout : ∀ r ∈ Icc u₀ (u₀ + 1), r ∉ Ioo P q' → g' (f₁ (γ r)) = f₁ (γ r) := fun r hr hr' => by
    have := hg'fix (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      fun h' => hr' ⟨by linarith [h'.2], by linarith [h'.1]⟩
    simpa using this
  refine ⟨f₁.trans g', y₁, τ₁, fun u => -y₂ (-u), fun u => τ₂ (-u), p, Q, η, m, a₁, P, q', η', m',
    -b, hiso, { hbr with layer := fun r hr => ?_ }, ?_, fun u hu hu₁ hu₂ => ?_⟩
  · have he : (f₁.trans g') (γ r) = f₁ (γ r) :=
      hout r (Ioo_subset_Icc_self (hwin hr)) fun h' => by linarith [h'.1, hr.2]
    rw [he]
    exact hbr.layer r hr
  · have hst := hbr'.toIsLowStretch.flip.neg
    simp only [comp_def, neg_neg] at hst
    refine ⟨hst, ⟨by linarith [hbr'.steep_mem.2], by linarith [hbr'.steep_mem.1]⟩, ?_,
      fun u hu => ?_⟩
    · simpa using hbr'.steep_height
    · linarith [hbr'.steep_foot (-u) ⟨neg_le_neg hu.2, neg_le.1 hu.1⟩]
  · have hu' := Ico_subset_Icc_self hu
    exact (hout u hu' hu₂).trans ((hgfix u hu' hu₁).trans
      (hfix' u hu' (fun h' => hu₁ ⟨h'.1, h'.2.trans hqQ⟩) fun h' => hu₂ ⟨hPp.trans h'.1, h'.2⟩))

end Manifold3.SeifertIsotopy.Thin

end
