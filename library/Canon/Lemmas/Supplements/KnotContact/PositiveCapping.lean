/-
Positive capping operators of chords, and the signs of what they close up.
-/
import Canon.KnotContact.DiscOrientation
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists

/-!
# Positive capping operators

Every chord has a positive capping operator, if the chords are nondegenerate.  A problem over a
capping operator of the chord is closed up by it.  The sign of the closed disc is that of the
problem, times a number that depends on the two operators alone.

## Main definitions

* `Supplements.bordered A φ`: the operator `A` with added unknowns of images `φ`.

## Main results

* `Supplements.isPositiveCapping_iff`, `Supplements.exists_isPositiveCapping`
* `Supplements.exists_hasGluedSign`: the number does not depend on the radius at the neck.
* `Supplements.exists_hasCanonicalSign`: the sign of the closed disc.
* `Supplements.exists_isComparable_capped`: discs with capping operators are such problems.
-/

open Filter KnotContact Set SingularInstanton Topology

noncomputable section

namespace Supplements

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}
  {A C C₀ : EndOperator} {m : ℕ} {φ : Fin m → ℂ → Vec}

/-- Any point off the knot tells whether an operator is a positive capping operator. -/
theorem isPositiveCapping_iff (hp : ∀ s, K 0 s ≠ p) :
    IsPositiveCapping J c C ↔ IsCocapping J (c.toLinkChord p) C := by
  have h {p : Space} (hp : ∀ s, K 0 s ≠ p) (x : Phase) (hx : x ∈ unitConormal K) :
      linkCondition K p J x = coneCondition K J x := by
    obtain ⟨s, hs, -⟩ := hx
    exact congrArg _ (if_neg fun h => hp s (hs.trans h))
  refine ⟨fun hC => hC p hp, fun ⟨h1, h2, ⟨hJ, R, h3, h4, h5, h6⟩, h7⟩ q hq => ?_⟩
  change IsCocapping J (c.toLinkChord q) C
  rw [c.degree_toLinkChord] at h1
  rw [LinkChord.cocapIndex, c.degree_toLinkChord] at h2
  refine ⟨c.degree_toLinkChord.trans_le h1, ?_, ⟨hJ, R, h3, fun s hs => ?_, fun s hs => ?_, h6⟩, h7⟩
  · rw [LinkChord.cocapIndex, c.degree_toLinkChord, h2]
  · exact (h4 s hs).trans ((h hp _ c.finish_mem).trans (h hq _ c.finish_mem).symm)
  · exact (h5 s hs).trans ((h hp _ c.start_mem).trans (h hq _ c.start_mem).symm)

/-- **Positive capping operators exist.** -/
theorem exists_isPositiveCapping (hJ : IsCylindrical J) (h : HasMorseChords K) (c : ReebChord K) :
    ∃ C, IsPositiveCapping J c C := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  obtain ⟨C, hC⟩ := (c.toLinkChord p).exists_isCocapping hJ hp
  exact ⟨C, (isPositiveCapping_iff hp.notMem).2 hC⟩

/-- The operators of a chord are glued with one sign at all large radii at the neck. -/
theorem exists_hasGluedSign (h : HasMorseLinkChords K p) {c : LinkChord K p}
    (hC₀ : IsCapping J c C₀) (hC : IsCocapping J c C) :
    ∃ κ : ℤˣ, ∀ᶠ R in atTop, C₀.HasGluedSign C (c.radial J) R κ := by
  obtain ⟨ρ, Θ, hN⟩ := hC₀.exists_isNeck h hC
  obtain ⟨κ, hκ⟩ := hC₀.exists_hasClosedSign h hC
  refine ⟨κ, hN.mono fun R hR => ?_⟩
  obtain ⟨κ', hκ'⟩ := hR.exists_hasGluedSign
  have hs := hR.isOpposite.isStatic_turned
  obtain ⟨ε₁, hε₁, h1⟩ := hκ'.exists_hasClosedSign_neck hR hs
  obtain ⟨ε₂, hε₂, h2⟩ := hκ R hs
  obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₁ hε₂)
  obtain ⟨⟨Φ, hΦ⟩, h1⟩ := h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h3 := (h1 Φ hΦ).unique ((h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩).2 Φ hΦ)
  rwa [Units.ext h3] at hκ'

/-- The operator `A` with added unknowns of images `φ`. -/
def bordered (A : EndOperator) (φ : Fin m → ℂ → Vec) : EndProblem :=
  ⟨A.frame, A.potential, m, φ, A.index, A.forms⟩

/-- An operator that is closed up is a closed star. -/
theorem hasCanonicalSign_iff {s : ℤˣ} : HasCanonicalSign J c C A φ s ↔
    ∀ᶠ R in atTop, ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ((bordered A φ).neckStar C
      (invertForm (C.operator (neckVariation (radialVector J c) R))) ε (closedFrame A C ε)
        (closedPotential A C ε)).HasClosedSign s := by
  refine eventually_congr (.of_forall fun R => exists_congr fun ε₀ => and_congr_right fun _ =>
    forall₂_congr fun ε hε => and_congr Iff.rfl (forall₂_congr fun Φ _ => ?_))
  set neck := invertForm (C.operator (neckVariation (radialVector J c) R))
  have h1 : (fun j z => (Φ z).inverse
      (Fin.append (fun _ : Fin 1 => neck z) (fun j => ε⁻¹ • φ j (ε⁻¹ • z)) j)) = fun j z =>
        (Φ z).inverse (Fin.append (fun _ : Fin 1 => neck) (fun j z => ε⁻¹ • φ j (z / ε)) j z) := by
    funext j z
    cases j using Fin.addCases with
    | left j => simp
    | right j => simp [div_eq_inv_mul]
  have h2 : (fun ξ : ℂ → Vec => Fin.append
      (fun i => C.forms i fun z => Φ (invert z) (ξ (invert z)))
        fun i => A.forms i fun z => Φ (ε • z) (ξ (ε • z))) = fun ξ i =>
          Fin.append (fun j (ξ : ℂ → Vec) => C.forms j fun z => ξ (invert z))
            (fun j (ξ : ℂ → Vec) => A.forms j fun z => ξ (ε * z)) i fun z => Φ z (ξ z) := by
    funext ξ i
    cases i using Fin.addCases <;> simp
  exact iff_of_eq (congrArg₂ (fun ψ Q => HasClosedSign (gaugePotential Φ (closedPotential A C ε))
    (⟨1 + m, C.index + A.index, ψ, Q, 0⟩ : Border (ℂ → Vec) (ℂ → Vec)) s) h1 h2)

/-- A problem over an operator has the end of this operator. -/
private theorem isOpposite_of_isOver {R₀ : ℝ} (h : C₀.IsOpposite C R₀)
    (hA : (bordered A φ).IsOver C₀) : ∀ᶠ R in atTop, A.IsOpposite C R := by
  obtain ⟨R₁, hF, hB⟩ := hA.eq_top
  replace hF (s : ℝ) (hs : R₁ ≤ |s|) : A.frame s = C₀.frame s := hF s hs
  replace hB (z : ℂ) (hz : z ∈ upperHalf) (h : R₁ ≤ ‖z‖) : A.potential z = C₀.potential z :=
    hB z hz h
  filter_upwards [eventually_ge_atTop R₀, eventually_ge_atTop R₁] with R h0 h1
  obtain ⟨⟨hR, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h.mono h0
  have e1 : A.frame R = C₀.frame R := hF R (h1.trans (le_abs_self R))
  have e2 : A.frame (-R) = C₀.frame (-R) := hF _ (h1.trans (by rw [abs_neg]; exact le_abs_self R))
  refine ⟨⟨hR, fun s hs => ?_, fun s hs => ?_, fun z hz hzR t ht => ?_⟩, h5, h6.trans e1.symm,
    h7.trans e2.symm, fun z hz hz1 => (hB _ ?_ ?_).trans (h8 z hz hz1)⟩
  · rw [hF s (h1.trans (hs.le.trans (le_abs_self s))), e1, h2 s hs]
  · rw [hF s (h1.trans ((le_neg.1 hs).trans (neg_le_abs s))), e2, h3 s hs]
  · rw [hB z hz (h1.trans hzR), hB, h4 z hz hzR t ht]
    · simpa [upperHalf] using mul_nonneg (zero_le_one.trans ht) hz
    · refine (h1.trans hzR).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht)]
      exact le_mul_of_one_le_left (norm_nonneg z) ht
  · simpa [upperHalf] using mul_nonneg hR.le hz
  · simpa [hz1, abs_of_pos hR] using h1

/-- The sign of a problem that is closed up, for a given sign of the two operators. -/
private theorem hasCanonicalSign_of_hasSign {κ σ : ℤˣ} {R₀ : ℝ}
    (hκ : ∀ᶠ R in atTop, C₀.HasGluedSign C (radialVector J c) R κ)
    (hC₀ : C₀.IsCap (radialVector J c)) (hC : C.IsCap (radialVector J c))
    (h : C₀.IsOpposite C R₀) (hm : Even m)
    (hA : (bordered A φ).IsComparable C₀ (radialVector J c))
    (hσ : (bordered A φ).HasSign C₀ (radialVector J c) σ) :
    HasCanonicalSign J c C A φ ((-1) ^ (C₀.index * C.index) * κ * σ) := by
  have hn : A.index = m + C₀.index :=
    (hC₀.exists_isGauge_iff hA.isOver hA.isFramed).1 hA.exists_gauge
  obtain ⟨δ₁, hδ₁, h1⟩ := hC₀.exists_isFramed_iff
  obtain ⟨L, hF, hB⟩ := hA.isOver.eq_top
  refine hasCanonicalSign_iff.2 ?_
  filter_upwards [hκ, isOpposite_of_isOver h hA.isOver, eventually_gt_atTop L]
    with R ⟨δ₂, hδ₂, h2⟩ hR hL
  obtain ⟨δ, hδ⟩ := nonempty_Ioo.2 (lt_min hδ₁ hδ₂)
  obtain ⟨N, M, M', hp⟩ := (h1 δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ (bordered A φ) hA.isOver
    hA.isFramed.1 hA.image_far hA.isFramed.2.1).1 hA.isFramed
  obtain ⟨Λ, η, hη, h2⟩ := h2 δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N M M'
  have hR0 := hR.isStatic.1
  set Λ' := max Λ 0
  refine ⟨((1 + 2 * R) * Real.exp Λ')⁻¹ ^ 2, by positivity, fun ε hε => ?_⟩
  have h3 : (1 + 2 * R) * (Real.exp Λ' * √ε) ≤ 1 := by
    have h3 := (Real.sqrt_lt' (by positivity)).2 hε.2
    rw [← mul_assoc, ← le_inv_mul_iff₀ (by positivity), mul_one]
    exact h3.le
  have h4 : 0 ≤ Real.exp Λ' * √ε := by positivity
  have hst := hR.isClosedStar hA.isOver.contDiff_frame hA.isOver.contDiffOn_potential
    hC.isFramed hε.1 (le_max_right Λ 0) hη.le (by nlinarith) (by nlinarith)
  have hst : (bordered A φ).IsClosedStar C ε √ε Λ' η (closedFrame A C ε) (closedPotential A C ε) :=
    ⟨hst.1, hst.2, hst.3, hst.4, hst.5, hst.6, hst.7, hst.8, hst.9, hst.10⟩
  have hfar {z : ℂ} (hz : Real.exp (-Λ) * √ε ≤ ε * ‖z‖) : L < ‖z‖ := by
    have h5 : 0 < √ε := Real.sqrt_pos.2 hε.1
    have h6 : Real.exp (-Λ) ≤ √ε * ‖z‖ := by
      refine le_of_mul_le_mul_left ?_ h5
      rwa [← mul_assoc, Real.mul_self_sqrt hε.1.le, mul_comm]
    have h7 : 1 ≤ Real.exp Λ' * √ε * ‖z‖ := by
      refine (Real.one_le_exp (sub_nonneg.2 (le_max_left Λ 0))).trans ?_
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    have h8 : 1 + 2 * R ≤ ‖z‖ :=
      le_of_mul_le_mul_left ((mul_comm _ _).trans_le (h3.trans h7)) (by positivity)
    linarith
  have hclose : IsClose {-Complex.I} {z | Real.exp (-Λ) * √ε ≤ ε * ‖z‖} η C₀.frame A.frame
      C₀.potential A.potential := by
    refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
    · rw [show A.frame s = C₀.frame s from hF s (by simpa using (hfar hs.1).le), sub_self,
        norm_zero]
      exact hη.le
    · have h5 : A.frame =ᶠ[𝓝 s] C₀.frame := by
        have h6 : L < |s| := by simpa using hfar hs.1
        filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h6)] with t ht
          using hF t ht.le
      rw [h5.deriv_eq, sub_self, norm_zero, mul_zero]
      exact hη.le
    · rw [show A.potential z = C₀.potential z from hB z hz.1.2 (hfar hz.1.1).le, sub_self,
        norm_zero, mul_zero]
      exact hη.le
  have key := h2 _ (bordered A φ) σ ε √ε _ _ (hC.image_neck_mem hR.isStatic_turned)
    (C.isNearNeck_self _ R hη.le) hA hm hσ hA.isFramed.1 hp hclose
    (hst.mono (le_max_left _ _) le_rfl)
  refine (EndProblem.hasClosedSign_neckStar_iff
    (hst.mem_closedPotentials hC.isFramed.2.2.1)).2 ?_
  convert key using 1
  change (-1) ^ (m + A.index * C.index) * _ = _
  rw [hn, add_mul, ← add_assoc, pow_add, (hm.add (hm.mul_right _)).neg_one_pow, one_mul, mul_assoc,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **The sign of a problem that is closed up** is its own, times a number that depends on the
operators alone. -/
theorem exists_hasCanonicalSign (h : HasMorseLinkChords K p)
    (hC₀ : IsCapping J (c.toLinkChord p) C₀) (hC : IsPositiveCapping J c C) :
    ∃ κ : ℤˣ, ∀ {m : ℕ} (A : EndOperator) (φ : Fin m → ℂ → Vec) (σ : ℤˣ), Even m →
      (bordered A φ).IsComparable C₀ (radialVector J c) →
        (bordered A φ).HasSign C₀ (radialVector J c) σ → HasCanonicalSign J c C A φ (κ * σ) := by
  have hC := (isPositiveCapping_iff h.notMem).1 hC
  obtain ⟨κ, hκ⟩ := exists_hasGluedSign h hC₀ hC
  obtain ⟨R, hR⟩ := hC₀.exists_isOpposite hC
  exact ⟨_, fun A φ σ hm hA hσ =>
    hasCanonicalSign_of_hasSign hκ (hC₀.isCap h) (hC.isCap h) hR hm hA hσ⟩

/-- A disc with operators inserted at its punctures is a problem over the operator at infinity, at
small scales. -/
theorem exists_isComparable_capped {P : DiscProblem} {k : ℤ} {C : Fin P.arity → EndOperator}
    {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {σ : ℤˣ} (hP : P.HasIndex k)
    (hC₀ : C₀.IsCap P.radial) (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds C₀ C)
    (hQ : P.IsFramedBy Q) (h : P.HasSign C₀ C Q σ) : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (P.capped C₀ C Q ε).IsComparable C₀ P.radial ∧ (P.capped C₀ C Q ε).HasSign C₀ P.radial σ := by
  have hZ i := (hC i).isFramed.isComparable
  obtain ⟨ε₁, hε₁, h1⟩ := DiscProblem.exists_isComparable_filled hP hC₀ hC hends hQ
    (h.add_eq hP hC₀ hC hends hQ) (fun i => .const (C i).toProblem (hZ i).isOver (hZ i).isFramed.1
      (hZ i).image_far (hZ i).isFramed.2.1) (fun i t _ => hZ i) (mem_univ 0)
  obtain ⟨ε₂, hε₂, h2⟩ := h
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε =>
    ⟨?_, h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩⟩⟩
  rw [DiscProblem.capped_eq_filled]
  exact h1.self_of_nhdsWithin (mem_univ 0) ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩

end Supplements

end
