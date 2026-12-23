import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Surface.BandAnnulus
import Canon.Lemmas.Surface.SmoothLoop
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Surface.DehnTwist

/-!
# Twists about smooth loops

Every smooth loop of an oriented surface without boundary is the core of an annulus that keeps the
orientation, and so has a right-handed twist.

## Main results

* `StatementNotions.exists_isDehnTwist_of_isSmoothLoop`
-/

open Set Function Surface
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S]

omit [FiniteDimensional ℝ E] in
/-- A smooth loop of a surface without boundary has a parametrisation of period one. -/
theorem exists_isLoop_of_isSmoothLoop {c : Set S} (hc : IsSmoothLoop I c) :
    ∃ γ : ℝ → S, Skein.KCF.IsLoop I γ ∧ range γ = c := by
  obtain ⟨γ, hsm, hper, hd, hinj, rfl⟩ := hc.exists_periodic
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  let u : ℝ → ℝ := fun t => 2 * Real.pi * t
  have hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ u := (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨γ ∘ u, ⟨hsm.comp hu, fun t => ?_, fun t h0 => hd (u t) ?_, fun t t' h => ?_,
    fun _ => BoundarylessManifold.isInteriorPoint⟩, (mul_left_surjective₀ h2).range_comp γ⟩
  · change γ (2 * Real.pi * (t + 1)) = γ (2 * Real.pi * t)
    rw [mul_add, mul_one, hper]
  · have hu' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) u t = (2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      exact ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_mul (2 * Real.pi)).fderiv
    rw [mfderiv_comp t (hsm.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp)),
      hu'] at h0
    let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ (u t)
    change L.comp ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) = 0 at h0
    rw [ContinuousLinearMap.comp_smul] at h0
    exact (smul_eq_zero.1 h0).resolve_left h2
  · obtain ⟨k, hk⟩ := hinj _ _ h
    refine ⟨-k, mul_left_cancel₀ h2 ?_⟩
    push_cast
    linear_combination -hk

/-- **Every smooth loop of an oriented surface** without boundary has a right-handed twist. -/
theorem exists_isDehnTwist_of_isSmoothLoop (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {c : Set S} (hc : IsSmoothLoop I c) :
    ∃ s, IsDehnTwist o ∅ c s := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isLoop_of_isSmoothLoop hc
  obtain ⟨τ, hτ, hcore, -⟩ := AnnulusExtension.exists_band_of_isLoop hE o hγ isClosed_empty
    fun _ => notMem_empty _
  set e := AnnulusExtension.bandAnnulus τ (-1) 1 with he
  have hinj : Injective e := AnnulusExtension.injective_bandAnnulus hτ le_rfl (by norm_num) le_rfl
  have hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e :=
    AnnulusExtension.contMDiff_bandAnnulus (hτ.1 0) (hτ.2.1 0) _ _
  have hbij := AnnulusExtension.bijective_mfderiv_bandAnnulus hE hτ le_rfl (by norm_num) le_rfl
  have hrange : e '' {p | (p.2 : ℝ) = 1 / 2} = range γ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Complex.arg (p.1 : ℂ) / (2 * Real.pi), ?_⟩
      rw [← hcore, he, AnnulusExtension.bandAnnulus, show (p.2 : ℝ) = 1 / 2 from hp]
      norm_num
    · rintro ⟨t, rfl⟩
      refine ⟨(Circle.exp (2 * Real.pi * t), ⟨1 / 2, by norm_num⟩), rfl, ?_⟩
      rw [he, AnnulusExtension.bandAnnulus_exp (hτ.2.1 0), ← hcore]
      norm_num
  -- an orientation-preserving annulus has a twist
  have key : ∀ f : Circle × Icc (0 : ℝ) 1 → S, Injective f →
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ f →
      (∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I f p)) →
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o f →
      f '' {p | (p.2 : ℝ) = 1 / 2} = range γ → ∃ s, IsDehnTwist o ∅ (range γ) s := by
    intro f hf hfsm hfb hfo hfr
    obtain ⟨g, hg, hg'⟩ := AnnulusExtension.exists_twist o hf hfsm hfb (disjoint_empty _)
    exact ⟨_, f, g, (hfsm.continuous.isClosedEmbedding hf).isEmbedding, hfsm, hfo,
      disjoint_empty _, hfr, hg, hg', rfl⟩
  obtain ⟨p₀⟩ : Nonempty (Circle × Icc (0 : ℝ) 1) := inferInstance
  have hpre : ∀ o' : Manifold.Orientation I S,
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt o' e p₀ →
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o' e := fun o' h p =>
    h.of_isPreconnected isPreconnected_univ (fun x _ => (hsm x).of_le (by simp))
      (fun x _ => hbij x) (mem_univ _) (mem_univ p)
  rcases Manifold.Orientation.preservesAt_or_neg _ o (hbij p₀) with h | h
  · exact key e hinj hsm hbij (hpre o h) hrange
  · let v : Circle × Icc (0 : ℝ) 1 → Circle × Icc (0 : ℝ) 1 := Prod.map (fun z => z⁻¹) id
    have hv : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ v :=
      (contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id
    have hvv : Involutive v := fun p => Prod.ext (inv_inv p.1) rfl
    have hvo := Manifold.Orientation.Preserves.prodMap (reverses_circleOrientation_inv)
      (Manifold.Orientation.preservesAt_id (Manifold.Orientation.icc 0 1))
      ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero) mdifferentiable_id
    have hO : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o (e ∘ v) :=
      fun p => by
      have h1 := hpre _ h (v p)
      rw [← Manifold.Orientation.preservesAt_neg_neg_iff, Manifold.Orientation.neg_neg,
        ← Manifold.Orientation.neg_prod] at h1
      exact h1.comp (hvo p) ((hsm _).mdifferentiableAt (by simp))
        ((hv _).mdifferentiableAt (by simp))
    refine key (e ∘ v) (hinj.comp hvv.injective) (hsm.comp hv)
      (AnnulusExtension.bijective_mfderiv_of_preserves hO) hO ?_
    rw [image_comp, ← hrange]
    congr 1
    ext p
    exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨v p, hp, hvv p⟩⟩

end StatementNotions

end
