/-
A linear equation on a punctured half plane that is onto without added unknowns.
-/
import Canon.KnotContact.CauchyRiemann
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ExpDecay

/-!
# Equations that are onto with fixed ends

If a linearised equation on the half plane with punctures is onto already for the sections that
decay at the punctures, then its index is not negative: equations that frame it outnumber the
unknowns that are added.

## Main result

* `Supplements.le_of_isFraming_of_onto`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Supplements

open KnotContact SingularInstanton

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ R : ℝ} {f g : ℂ → E}

/-- Combinations of smooth maps that decay exponentially. -/
theorem isExpDecaying_smul_add (hf : IsExpDecaying σ f) (hg : IsExpDecaying σ g)
    (hfs : ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re})
    (hgs : ContDiffOn ℝ ∞ g {w ∈ endStrip | R ≤ σ * w.re}) (a : ℝ) :
    IsExpDecaying σ (a • f + g) := by
  intro n
  obtain ⟨δ, hδ, C, N, hC⟩ := hf n
  obtain ⟨δ', hδ', C', N', hC'⟩ := hg n
  refine ⟨min δ δ', lt_min hδ hδ', |a| * |C| + |C'|, max (max N N') (|R| + 1), fun w hw h => ?_⟩
  simp only [max_le_iff] at h
  have h1 : R < σ * w.re := by linarith [le_abs_self R]
  have h2 : 0 ≤ σ * w.re := by linarith [abs_nonneg R]
  have h3 : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h4 := (contDiffWithinAt_of_end hfs hw h1).of_le h3
  have key {γ B : ℝ} (hγ : min δ δ' ≤ γ) :
      B * Real.exp (-γ * (σ * w.re)) ≤ |B| * Real.exp (-min δ δ' * (σ * w.re)) :=
    mul_le_mul (le_abs_self B) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hγ) h2))
      (Real.exp_pos _).le (abs_nonneg B)
  rw [iteratedFDerivWithin_add_apply (f := a • f) (h4.const_smul a)
    ((contDiffWithinAt_of_end hgs hw h1).of_le h3) uniqueDiffOn_endStrip hw,
    iteratedFDerivWithin_const_smul_apply h4 uniqueDiffOn_endStrip hw, add_mul, mul_assoc]
  refine norm_add_le_of_le ?_ ((hC' w hw h.1.2).trans (key (min_le_right _ _)))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC w hw h.1.1).trans (key (min_le_left _ _))) (abs_nonneg a)

end Decay

variable {k : ℕ} (x : Fin k → ℝ)

/-- Near its ends the half plane is free of punctures. -/
theorem exists_mapsTo_ends : ∃ R : ℝ,
    (∀ i, MapsTo (fun w => x i + Complex.exp w) {w ∈ endStrip | R ≤ -1 * w.re} (puncturedHalf x)) ∧
      MapsTo Complex.exp {w ∈ endStrip | R ≤ 1 * w.re} (puncturedHalf x) := by
  have him {w : ℂ} (hw : w ∈ endStrip) : 0 ≤ (Complex.exp w).im := by
    rw [Complex.exp_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2)
  have h1 (i j) : ∀ᶠ R in atTop, x j ≠ x i → Real.exp (-R) < |x j - x i| := by
    by_cases h : x j = x i
    · exact .of_forall fun _ h' => (h' h).elim
    · filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const
        (abs_pos.2 (sub_ne_zero.2 h))] with R hR _ using hR
  obtain ⟨R, hR, hR'⟩ := ((eventually_all.2 fun i => eventually_all.2 (h1 i)).and
    (eventually_all.2 fun j => Real.tendsto_exp_atTop.eventually_gt_atTop |x j|)).exists
  refine ⟨R, fun i w hw => ⟨?_, fun j hj => ?_⟩, fun w hw => ⟨him hw.1, fun j hj => ?_⟩⟩
  · simpa [upperHalf] using him hw.1
  · have h2 : Complex.exp w = ((x j - x i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← hj, add_sub_cancel_left]
    have h3 : x j ≠ x i := fun h =>
      Complex.exp_ne_zero w (by rw [h2, h, sub_self, Complex.ofReal_zero])
    have h4 := congrArg norm h2
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h4
    exact ((hR i j h3).trans_eq h4.symm).not_ge (Real.exp_le_exp.2 (by linarith [hw.2]))
  · have h4 := congrArg norm hj
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at h4
    exact ((hR' j).trans_le (Real.exp_le_exp.2 (by linarith [hw.2]))).ne' h4

variable {x} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {r : Vec} {B : ℂ → Vec →L[ℝ] Vec} {ξ η : ℂ → Vec}

/-- Combinations of admitted right-hand sides. -/
theorem smul_add_mem_discTargets (hξ : ξ ∈ discTargets x) (hη : η ∈ discTargets x) (a : ℝ) :
    a • ξ + η ∈ discTargets x := by
  obtain ⟨R, h1, h2⟩ := exists_mapsTo_ends x
  have h3 : ContDiff ℝ ∞ fun w => (starRingEnd ℂ) (Complex.exp w) :=
    Complex.conjCLE.contDiff.comp Complex.contDiff_exp
  refine ⟨fun z hz => by simp [hξ.1 z hz, hη.1 z hz], (hξ.2.1.const_smul a).add hη.2.1,
    fun i => ?_, ?_⟩
  · have h4 := (contDiff_const.add Complex.contDiff_exp : ContDiff ℝ ∞ fun w => x i + Complex.exp w)
    convert isExpDecaying_smul_add (hξ.2.2.1 i) (hη.2.2.1 i)
      (h3.contDiffOn.smul (hξ.2.1.comp h4.contDiffOn (h1 i)))
      (h3.contDiffOn.smul (hη.2.1.comp h4.contDiffOn (h1 i))) a using 1
    ext1 w
    simp [smul_comm a]
  · convert isExpDecaying_smul_add hξ.2.2.2 hη.2.2.2
      (h3.contDiffOn.smul (hξ.2.1.comp Complex.contDiff_exp.contDiffOn h2))
      (h3.contDiffOn.smul (hη.2.1.comp Complex.contDiff_exp.contDiffOn h2)) a using 1
    ext1 w
    simp [smul_comm a]

/-- Combinations of admitted unknowns. -/
theorem smul_add_mem_discSections (hξ : ξ ∈ discSections x F r) (hη : η ∈ discSections x F r)
    (a : ℝ) : a • ξ + η ∈ discSections x F r := by
  obtain ⟨R, h1, h2⟩ := exists_mapsTo_ends x
  obtain ⟨hξ0, hξs, hξF, hξe, b, hξt⟩ := hξ
  obtain ⟨hη0, hηs, hηF, hηe, c, hηt⟩ := hη
  refine ⟨fun z hz => by simp [hξ0 z hz, hη0 z hz], (hξs.const_smul a).add hηs,
    fun s hs => (F s).range.add_mem ((F s).range.smul_mem a (hξF s hs)) (hηF s hs),
    fun i => ?_, a * b + c, ?_⟩
  · have h4 := (contDiff_const.add Complex.contDiff_exp : ContDiff ℝ ∞ fun w => x i + Complex.exp w)
    exact isExpDecaying_smul_add (hξe i) (hηe i) (hξs.comp h4.contDiffOn (h1 i))
      (hηs.comp h4.contDiffOn (h1 i)) a
  · convert isExpDecaying_smul_add hξt hηt
      ((hξs.comp Complex.contDiff_exp.contDiffOn h2).sub contDiffOn_const)
      ((hηs.comp Complex.contDiff_exp.contDiffOn h2).sub contDiffOn_const) a using 1
    ext1 w
    simp [smul_sub, add_smul, mul_smul, add_sub_add_comm]

/-- The operator is linear on smooth maps. -/
theorem dbarOperator_smul_add (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x))
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf x)) (a : ℝ) :
    dbarOperator x B (a • ξ + η) = a • dbarOperator x B ξ + dbarOperator x B η := by
  ext1 z
  by_cases hz : z ∈ puncturedHalf x
  · have h1 : puncturedHalf x ∈ 𝓝[upperHalf] z := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (eventually_all.2 fun i => isOpen_compl_singleton.mem_nhds (hz.2 i))] with w hw hw'
      exact ⟨hw, hw'⟩
    have h2 {ζ : ℂ → Vec} (h : ContDiffOn ℝ ∞ ζ (puncturedHalf x)) :
        DifferentiableWithinAt ℝ ζ upperHalf z :=
      ((h z hz).mono_of_mem_nhdsWithin h1).differentiableWithinAt (by simp)
    have h3 := uniqueDiffOn_upperHalf z hz.1
    simp only [dbarOperator, if_pos hz, Pi.add_apply, Pi.smul_apply]
    rw [fderivWithin_add h3 ((h2 hξ).const_smul a) (h2 hη), fderivWithin_const_smul h3 (h2 hξ)]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_add, smul_comm a]
    abel
  · simp [dbarOperator, hz]

/-- **The index** of an equation that is onto is not negative: in a framing the equations are at
least as many as the added unknowns. -/
theorem le_of_isFraming_of_onto {b : Border (ℂ → Vec) (ℂ → Vec)}
    (hb : b.IsFraming (dbarOperator x B) (discSections x F r) (discTargets x) (discForms x))
    (h : ∀ f ∈ discTargets x, ∃ ξ ∈ discSections x F r, dbarOperator x B ξ = f) : b.m ≤ b.n := by
  have h0 (σ : ℝ) : IsExpDecaying σ fun _ => (0 : Vec) := fun n =>
    ⟨1, one_pos, 0, 0, fun w _ _ => by simp⟩
  have hU : 0 ∈ discSections x F r := ⟨fun _ _ => rfl, contDiffOn_const,
    fun s _ => ⟨0, map_zero _⟩, fun i => h0 _, 0, by simpa using h0 1⟩
  have hT : 0 ∈ discTargets x := ⟨fun _ _ => rfl, contDiffOn_const, by simpa using fun _ => h0 (-1),
    by simpa using h0 1⟩
  let U : Submodule ℝ (ℂ → Vec) :=
    { carrier := discSections x F r
      zero_mem' := hU
      add_mem' := fun h1 h2 => by simpa using smul_add_mem_discSections h1 h2 1
      smul_mem' := fun a _ h1 => by simpa using smul_add_mem_discSections h1 hU a }
  let T : Submodule ℝ (ℂ → Vec) :=
    { carrier := discTargets x
      zero_mem' := hT
      add_mem' := fun h1 h2 => by simpa using smul_add_mem_discTargets h1 h2 1
      smul_mem' := fun a _ h1 => by simpa using smul_add_mem_discTargets h1 hT a }
  have hD : IsLinearMap ℝ fun u : U => dbarOperator x B u :=
    { map_add := fun u v => by simpa using dbarOperator_smul_add u.2.2.1 v.2.2.1 1
      map_smul := fun a u => by
        have h1 : dbarOperator x B 0 = 0 := by
          ext1 z
          simp [dbarOperator]
        simpa [h1] using dbarOperator_smul_add (B := B) u.2.2.1 hU.2.1 a }
  let S : Submodule ℝ (ℂ → Vec) := Submodule.span ℝ (range b.ψ)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hS : S ≤ T := Submodule.span_le.2 (range_subset_iff.2 hb.1)
  have h1 := hb.finrank_eq (U0 := U) (T0 := T) hD S hS fun j => Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨-, -, hadd, hsmul, hsol⟩ := hb
  let L : S.comap (IsLinearMap.mk' _ hD) →ₗ[ℝ] S := (IsLinearMap.mk' _ hD).restrict fun _ hu => hu
  let P : S.comap (IsLinearMap.mk' _ hD) →ₗ[ℝ] Fin b.n → ℝ :=
    { toFun := fun u => b.Q u.1
      map_add' := fun u v => hadd _ u.1.2 _ v.1.2
      map_smul' := fun a u => hsmul a _ u.1.2 }
  have hinj : Function.Injective (L.prod P) := fun u v huv => by
    have h2 : dbarOperator x B u.1 = dbarOperator x B v.1 :=
      congrArg Subtype.val (congrArg Prod.fst huv)
    have h3 : b.Q u.1 = b.Q v.1 := congrArg Prod.snd huv
    have h4 := (hsol _ (hS v.2) (b.Q v.1)).unique (y₁ := (u.1, 0)) (y₂ := (v.1, 0))
      ⟨u.1.2, Prod.ext (by simpa [Border.extend] using h2) (by simpa [Border.extend] using h3)⟩
      ⟨v.1.2, Prod.ext (by simp [Border.extend]) (by simp [Border.extend])⟩
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst h4))
  have := Module.Finite.of_injective _ hinj
  have h2 := LinearMap.finrank_le_finrank_of_surjective (f := L) fun f => by
    obtain ⟨ξ, hξ, h2⟩ := h f (hS f.2)
    exact ⟨⟨⟨ξ, hξ⟩, by simp [h2]⟩, Subtype.ext h2⟩
  omega

end Supplements
