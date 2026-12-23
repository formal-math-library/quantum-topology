/-
The double of a piece of a level cut along a transversal function.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Band
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Calculus
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Cut
import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler

/-!
# The double of a piece of a level cut along a transversal function

Let a part of a level be cut along the zeros of a function transversal to it and to the edge.
Doubled along the cut, the non-negative side is again a part of a level: over a point where the
function is `s` it has the two heights `±√(κ s)` of a band about the level.

## Main definitions

* `Manifold3.DoubleSum.IsCut`: the hypotheses on the cutting function.
* `Manifold3.DoubleSum.doubled`: the double of a part of the non-negative side.

## Main results

* `Manifold3.DoubleSum.IsCut.exists_scale`
* `Manifold3.DoubleSum.IsCut.isLevelPart_doubled`
* `Manifold3.DoubleSum.IsCut.nonempty_homeomorph_doubled_half`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The function `H` cuts the part `L` of the level `F = 0` transversally, also on the edge. -/
structure IsCut (L O : Set N) (h F H : N → ℝ) : Prop where
  isLevelPart : IsLevelPart L O h F
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H
  pair : ∀ x ∈ L, H x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, H y)) x)
  triple : ∀ x ∈ L, H x = 0 → h x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, H y), h y)) x)

variable [IsManifold (𝓡 3) ∞ N]

/-- The points over `P` of the band in the side at the two heights `±√(κ H)`. -/
def doubled {L : Set N} {h F Θ : N → ℝ} {A₀ : Set N} (b : SideBand L h F Θ A₀) (κ : ℝ)
    (H : N → ℝ) (P : Set N) : Set N :=
  {z | z ∈ b.band ∧ 0 ≤ h z ∧ b.foot z ∈ P ∧ F z ^ 2 = κ * H (b.foot z)}

namespace IsCut

variable {L O : Set N} {h F H Θ : N → ℝ} {A₀ : Set N} (hc : IsCut L O h F H)
  (b : SideBand L h F Θ A₀)

include hc

/-- A small scale keeps the heights within the band. -/
theorem exists_scale : ∃ κ > (0 : ℝ), ∀ p ∈ L, |√(κ * H p)| < b.radius := by
  obtain ⟨M, hM⟩ := hc.isLevelPart.isCompact.exists_bound_of_continuousOn
    hc.contMDiff.continuous.continuousOn
  set r := b.radius
  have hr : 0 < r := b.radius_pos
  refine ⟨(r / 2) ^ 2 / (|M| + 1), by positivity, fun p hp => ?_⟩
  have h1 : H p ≤ |M| + 1 := by
    linarith [le_abs_self (H p), le_abs_self M, show |H p| ≤ M from Real.norm_eq_abs _ ▸ hM p hp]
  have h2 : (r / 2) ^ 2 / (|M| + 1) * H p ≤ (r / 2) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc √((r / 2) ^ 2 / (|M| + 1) * H p) ≤ √((r / 2) ^ 2) := Real.sqrt_le_sqrt h2
    _ = r / 2 := Real.sqrt_sq (by positivity)
    _ < r := half_lt_self hr

variable {κ : ℝ} (hκ : 0 < κ) (hκr : ∀ p ∈ L, |√(κ * H p)| < b.radius)

include hκ in
/-- The two graphs that make up the double. -/
theorem doubled_eq_union {P : Set N} (hP : P ⊆ L ∩ {x | 0 ≤ H x}) :
    doubled b κ H P =
      {z | z ∈ b.band ∧ b.foot z ∈ P ∧ F z = √(κ * H (b.foot z))} ∪
        {z | z ∈ b.band ∧ b.foot z ∈ P ∧ F z = -√(κ * H (b.foot z))} := by
  ext z
  constructor
  · rintro ⟨hz, -, hp, he⟩
    rcases le_total 0 (F z) with h0 | h0
    · exact Or.inl ⟨hz, hp, by rw [← he, Real.sqrt_sq h0]⟩
    · exact Or.inr ⟨hz, hp, by rw [← he, ← neg_sq, Real.sqrt_sq (neg_nonneg.2 h0), neg_neg]⟩
  · have hside : ∀ {z}, z ∈ b.band → b.foot z ∈ P → 0 ≤ h z := fun {z} hz hp =>
      (b.sign_iff z hz).2.2 ((hc.isLevelPart.eq.subset (hP hp).1).2.1)
    rintro (⟨hz, hp, he⟩ | ⟨hz, hp, he⟩) <;> refine ⟨hz, hside hz hp, hp, ?_⟩
    · rw [he, Real.sq_sqrt]
      exact mul_nonneg hκ.le (hP hp).2
    · rw [he, neg_sq, Real.sq_sqrt]
      exact mul_nonneg hκ.le (hP hp).2

include hκ in
/-- In the double the height is zero exactly over the zeros of the cutting function. -/
theorem doubled_inter_zero {P : Set N} (hP : P ⊆ L ∩ {x | 0 ≤ H x}) :
    doubled b κ H P ∩ {z | F z = 0} = P ∩ {x | H x = 0} := by
  ext z
  constructor
  · rintro ⟨⟨hz, -, hp, he⟩, h0 : F z = 0⟩
    have hf : b.foot z = z := by
      have := b.flow_foot z
      rwa [h0, b.isFlowOf.map_zero] at this
    rw [h0, zero_pow two_ne_zero, hf, zero_eq_mul] at he
    exact ⟨hf ▸ hp, he.resolve_left hκ.ne'⟩
  · rintro ⟨hz, h0 : H z = 0⟩
    obtain ⟨hzb, hF, hf⟩ := b.mem_band_self (hP hz).1
    exact ⟨⟨hzb, (hc.isLevelPart.eq.subset (hP hz).1).2.1, hf.symm ▸ hz,
      by rw [hF, hf, h0, zero_pow two_ne_zero, mul_zero]⟩, hF⟩

variable [T2Space N]

include hκ hκr in
/-- Each side of the double is a copy of the part. -/
theorem nonempty_homeomorph_doubled_half {P : Set N} (hP : P ⊆ L ∩ {x | 0 ≤ H x})
    (hPc : IsCompact P) :
    Nonempty (↥(doubled b κ H P ∩ {z | F z ≤ 0}) ≃ₜ P) ∧
      Nonempty (↥(doubled b κ H P ∩ {z | 0 ≤ F z}) ≃ₜ P) := by
  have hsqrt : ContinuousOn (fun p => √(κ * H p)) P :=
    (Real.continuous_sqrt.comp (continuous_const.mul hc.contMDiff.continuous)).continuousOn
  obtain ⟨e₁⟩ := b.nonempty_homeomorph_graph hPc (fun p hp => (hP hp).1) (τ := fun p => -√(κ * H p))
    hsqrt.neg fun p hp => by rw [abs_neg]; exact hκr p (hP hp).1
  obtain ⟨e₂⟩ := b.nonempty_homeomorph_graph hPc (fun p hp => (hP hp).1) (τ := fun p => √(κ * H p))
    hsqrt fun p hp => hκr p (hP hp).1
  refine ⟨⟨(Homeomorph.setCongr ?_).trans e₁⟩, ⟨(Homeomorph.setCongr ?_).trans e₂⟩⟩ <;>
    rw [hc.doubled_eq_union b hκ hP] <;> ext z
  · constructor
    · rintro ⟨⟨hz, hp, he⟩ | h, h0 : F z ≤ 0⟩
      · have := Real.sqrt_nonneg (κ * H (b.foot z))
        exact ⟨hz, hp, show F z = -√(κ * H (b.foot z)) by linarith⟩
      · exact h
    · rintro ⟨hz, hp, he : F z = -√(κ * H (b.foot z))⟩
      exact ⟨Or.inr ⟨hz, hp, he⟩, show F z ≤ 0 by rw [he]; exact neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  · constructor
    · rintro ⟨h | ⟨hz, hp, he⟩, h0 : 0 ≤ F z⟩
      · exact h
      · have := Real.sqrt_nonneg (κ * H (b.foot z))
        exact ⟨hz, hp, show F z = √(κ * H (b.foot z)) by linarith⟩
    · rintro ⟨hz, hp, he : F z = √(κ * H (b.foot z))⟩
      exact ⟨Or.inl ⟨hz, hp, he⟩, show 0 ≤ F z by rw [he]; exact Real.sqrt_nonneg _⟩

omit [T2Space N] in
/-- The differential of the equation of the double. -/
theorem mvfderiv_doubledFun {z : N} (v : TangentSpace (𝓡 3) z) :
    mvfderiv (𝓡 3) (fun y => F y ^ 2 - κ * H (b.foot y)) z v =
      2 * F z * mvfderiv (𝓡 3) F z v - κ * mvfderiv (𝓡 3) (fun y => H (b.foot y)) z v := by
  have hF := (hc.isLevelPart.contMDiff z).mdifferentiableAt (n := ∞) (by simp)
  have hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => H (b.foot y)) z :=
    ((hc.contMDiff.comp (b.contMDiff_foot hc.isLevelPart.contMDiff)) z).mdifferentiableAt
      (by simp)
  have e1 : mvfderiv (𝓡 3) (fun y => F y ^ 2) z v = 2 * F z * mvfderiv (𝓡 3) F z v := by
    refine mvfderiv_comp_real (a := fun t => t ^ 2) ?_ hF v
    simpa using hasDerivAt_pow 2 (F z)
  have e2 : mvfderiv (𝓡 3) (fun y => κ * H (b.foot y)) z v =
      κ * mvfderiv (𝓡 3) (fun y => H (b.foot y)) z v :=
    mvfderiv_comp_real ((hasDerivAt_id _).const_mul κ |>.congr_deriv (by simp)) hH v
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => F y ^ 2) z :=
    ((contDiff_id.pow 2).contMDiff.comp hc.isLevelPart.contMDiff z).mdifferentiableAt
      (n := ∞) (by simp)
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => κ * H (b.foot y)) z :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp
      (hc.contMDiff.comp (b.contMDiff_foot hc.isLevelPart.contMDiff)) z).mdifferentiableAt
        (n := ∞) (by simp)
  have e3 := DFunLike.congr_fun (mvfderiv_sub h1 h2) v
  show mvfderiv (𝓡 3) ((fun y => F y ^ 2) - fun y => κ * H (b.foot y)) z v = _
  rw [e3]
  show mvfderiv (𝓡 3) (fun y => F y ^ 2) z v - mvfderiv (𝓡 3) (fun y => κ * H (b.foot y)) z v = _
  rw [e1, e2]

omit [T2Space N] in
/-- At a point of the double at height zero there is a vector along the level that moves the
equation, along the edge if the point is on it. -/
theorem exists_vector_doubled {z : N} (hz : z ∈ L) (h0 : H z = 0) :
    ∃ v, mvfderiv (𝓡 3) F z v = 0 ∧ (h z = 0 → mvfderiv (𝓡 3) h z v = 0) ∧
      mvfderiv (𝓡 3) (fun y => H (b.foot y)) z v = 1 := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF := hc.isLevelPart.contMDiff
  have hh := hc.isLevelPart.isCompactSide.contMDiff
  obtain ⟨hzb, -, hf⟩ := b.mem_band_self hz
  have hzh : 0 ≤ h z := (hc.isLevelPart.eq.subset hz).2.1
  obtain ⟨v, hv1, hv2, hv3⟩ : ∃ v : TangentSpace (𝓡 3) z, mvfderiv (𝓡 3) F z v = 0 ∧
      mvfderiv (𝓡 3) H z v = 1 ∧ (h z = 0 → mvfderiv (𝓡 3) h z v = 0) := by
    by_cases he : h z = 0
    · obtain ⟨v, a, b', c'⟩ := exists_triple_vector ((hF z).mdifferentiableAt hd)
        ((hc.contMDiff z).mdifferentiableAt hd) ((hh z).mdifferentiableAt hd)
        (hc.triple z hz h0 he) 0 1 0
      exact ⟨v, a, b', fun _ => c'⟩
    · obtain ⟨v, a, b'⟩ := exists_pair_vector ((hF z).mdifferentiableAt hd)
        ((hc.contMDiff z).mdifferentiableAt hd) (hc.pair z hz h0) 0 1
      exact ⟨v, a, b', fun h' => absurd h' he⟩
  have key : ∀ (p : N) (_ : b.foot z = p) (v : TangentSpace (𝓡 3) p),
      mvfderiv (𝓡 3) F p v = 0 → mvfderiv (𝓡 3) H p v = 1 →
      (h p = 0 → mvfderiv (𝓡 3) h p v = 0) →
      ∃ v, mvfderiv (𝓡 3) F z v = 0 ∧ (h z = 0 → mvfderiv (𝓡 3) h z v = 0) ∧
        mvfderiv (𝓡 3) (fun y => H (b.foot y)) z v = 1 := by
    rintro p rfl v h1 h2 h3
    obtain ⟨w, w1, w2, w3⟩ := b.exists_lift_vector hF hh hzb hzh h1
    exact ⟨w, w1, fun he => (w2 he).trans (h3 ((b.sign_iff z hzb).1.1 he)),
      (w3 H ((hc.contMDiff _).mdifferentiableAt hd)).trans h2⟩
  exact key z hf v hv1 hv2 hv3

include hκ hκr in
/-- The double of a closed and relatively open part of the non-negative side is a part of a level
in the side. -/
theorem isLevelPart_doubled {P U : Set N} (hU : IsOpen U) (hP : P = L ∩ {x | 0 ≤ H x} ∩ U)
    (hPc : IsCompact P) :
    IsLevelPart (doubled b κ H P) (b.band ∩ b.foot ⁻¹' U) h
      (fun y => F y ^ 2 - κ * H (b.foot y)) := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF := hc.isLevelPart.contMDiff
  have hh := hc.isLevelPart.isCompactSide.contMDiff
  have hft := b.contMDiff_foot hF
  have hPsub : P ⊆ L ∩ {x | 0 ≤ H x} := hP ▸ inter_subset_left
  have hfun : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => F y ^ 2 - κ * H (b.foot y) :=
    ((contDiff_fst.pow 2).sub (contDiff_const.mul contDiff_snd)).contMDiff.comp
      (hF.prodMk_space (hc.contMDiff.comp hft))
  have hvec : ∀ x ∈ doubled b κ H P, ∃ v,
      mvfderiv (𝓡 3) (fun y => F y ^ 2 - κ * H (b.foot y)) x v ≠ 0 ∧
        (h x = 0 → mvfderiv (𝓡 3) h x v = 0) := fun x hx => by
    by_cases h0 : F x = 0
    · obtain ⟨hxP, hH0⟩ := (hc.doubled_inter_zero b hκ hPsub).subset ⟨hx, h0⟩
      obtain ⟨v, v1, v2, v3⟩ := hc.exists_vector_doubled b (hPsub hxP).1 hH0
      exact ⟨v, by rw [hc.mvfderiv_doubledFun b, v1, v3]; simp [hκ.ne'], v2⟩
    · refine ⟨b.field x, ?_, fun he => b.mvfderiv_height_field hF hh hx.1 he⟩
      have e := hc.mvfderiv_doubledFun b (κ := κ) (z := x) (b.field x : TangentSpace (𝓡 3) x)
      refine ne_of_eq_of_ne e ?_
      have e1 : mvfderiv (𝓡 3) F x (b.field x) = 1 := b.field_fst x hx.1
      have e2 : mvfderiv (𝓡 3) (fun y => H (b.foot y)) x (b.field x) = 0 :=
        b.mvfderiv_comp_foot_field hF hx.1 ((hc.contMDiff _).mdifferentiableAt hd)
      erw [e1, e2]
      simp [h0]
  refine ⟨hc.isLevelPart.isCompactSide, hfun,
    b.isOpen_band.inter (hU.preimage hft.continuous), ?_, ?_, fun x hx => ?_, fun x hx he => ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, hzh, hp, he⟩
      exact ⟨⟨hz, (hP.subset hp).2⟩, hzh, sub_eq_zero.2 he⟩
    · rintro ⟨⟨hz, hzU⟩, hzh, he⟩
      have he' : F z ^ 2 = κ * H (b.foot z) := sub_eq_zero.1 he
      exact ⟨hz, hzh, hP.superset ⟨⟨b.foot_mem z hz hzh,
        nonneg_of_mul_nonneg_right (he' ▸ sq_nonneg (F z)) hκ⟩, hzU⟩, he'⟩
  · obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hc.nonempty_homeomorph_doubled_half b hκ hκr hPsub hPc
    have := isCompact_iff_compactSpace.1 hPc
    have h₁ := isCompact_iff_compactSpace.2 e₁.symm.compactSpace
    have h₂ := isCompact_iff_compactSpace.2 e₂.symm.compactSpace
    convert h₁.union h₂ using 1
    ext z
    exact ⟨fun hz => (le_total (F z) 0).imp (⟨hz, ·⟩) (⟨hz, ·⟩),
      fun hz => hz.elim And.left And.left⟩
  · obtain ⟨v, hv, -⟩ := hvec x hx
    exact mfderiv_ne_zero_of_vector hv
  · obtain ⟨v, hv, hv0⟩ := hvec x hx
    obtain ⟨w, hw⟩ := exists_vector_ne_zero (hc.isLevelPart.isCompactSide.regular x he)
    exact surjective_pair_of_vectors ((hfun x).mdifferentiableAt hd) ((hh x).mdifferentiableAt hd)
      hv (hv0 he) hw

end IsCut

end Manifold3.DoubleSum

end
