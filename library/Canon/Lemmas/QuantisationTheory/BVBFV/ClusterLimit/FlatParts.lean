/-
Families whose flat limit is a sum of base parts and odd pair parts.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.BasePart
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ChartLimit

/-!
# Families with flat parts

A family has flat parts over a part of a stratum when its limit there is a finite sum of flat
families, each a base part or a pair part of an odd kernel, round at a seam surface, in given
motions and shears.  Such families restrict to smaller parts, and may be cut off by a set which
near the stratum does not see the relative coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.HasFlatParts`: the property.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.hasFlatParts_of_base`
* `QuantisationTheory.BVBFV.ClusterLimit.HasFlatParts.indicator`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Filter Set Function
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V Q : Type*} [Fintype V]
  {l : Coord (n + 2) →L[ℝ] ℝ} {e : Coord (n + 2)} {cls : V → Q}
  {z : (V → Coord (n + 2)) × E} {J K : Type} {H : J → (V → Coord (n + 2)) × E →L[ℝ] ℝ}
  {D : K → (V → Coord (n + 2)) × E →L[ℝ] Coord (n + 2)}
  {S S' T : Set ((V → Coord (n + 2)) × E)}
  {A : (V → Coord (n + 2)) × E → V → Coord (n + 2) →L[ℝ] Coord N}
  {M : (V → Coord (n + 2)) × E → V → (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N}
  {Sh : (V → Coord (n + 2)) × E → V →
    Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2)}
  {ends : V × V} {q : ℕ}
  {η : ℝ → (V → Coord (n + 2)) × E → (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin q]→L[ℝ] ℝ}

/-- **Flat parts** over `S` at the stratum of `z`, for the pair `ends` in the fields `A`, the
motions `M` and the shears `Sh`. -/
def HasFlatParts (l : Coord (n + 2) →L[ℝ] ℝ) (e : Coord (n + 2)) (cls : V → Q)
    (z : (V → Coord (n + 2)) × E) (H : J → (V → Coord (n + 2)) × E →L[ℝ] ℝ)
    (D : K → (V → Coord (n + 2)) × E →L[ℝ] Coord (n + 2))
    (S : Set ((V → Coord (n + 2)) × E))
    (A : (V → Coord (n + 2)) × E → V → Coord (n + 2) →L[ℝ] Coord N)
    (M : (V → Coord (n + 2)) × E → V → (V → Coord (n + 2)) × E →L[ℝ] NormalMotions n N)
    (Sh : (V → Coord (n + 2)) × E → V →
      Coord (n + 2) →L[ℝ] ((V → Coord (n + 2)) × E) →L[ℝ] Coord (n + 2))
    (ends : V × V)
    (η : ℝ → (V → Coord (n + 2)) × E → (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin q]→L[ℝ] ℝ) :
    Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ part : Fin m → ℝ → (V → Coord (n + 2)) × E →
      (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin q]→L[ℝ] ℝ,
    (∀ p, IsFlatFamily (stratumRel l e cls z) H D S (part p)) ∧
    IsFlatLimit (stratumRel l e cls z) H D S η (∑ p, part p) ∧
    ∀ x ∈ S, stratumRel l e cls z x = 0 → ∀ p,
      IsBasePart (stratumRel l e cls z) x (part p 1) ∨
      (ends.1, ends.2) ∈ collapsedPairs l cls z ∧ ∃ F : PairKernel n N,
        IsReflectionOdd (A x (blockRoot cls z ends.1)) l F ∧
        IsRoundKernel (A x (blockRoot cls z ends.1)) l F ∧
        IsPairPart (stratumRel l e cls z) x (seamPairMap l ends.1 ends.2)
          (M x (blockRoot cls z ends.1)) (Sh x (blockRoot cls z ends.1)) F (part p 1)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A family with a base part as its limit. -/
theorem hasFlatParts_of_base
    {flat : ℝ → (V → Coord (n + 2)) × E → (((V → Coord (n + 2)) × E) × ℝ) [⋀^Fin q]→L[ℝ] ℝ}
    (hflat : IsFlatFamily (stratumRel l e cls z) H D S flat)
    (hlim : IsFlatLimit (stratumRel l e cls z) H D S η flat)
    (hbase : ∀ x ∈ S, stratumRel l e cls z x = 0 →
      IsBasePart (stratumRel l e cls z) x (flat 1)) :
    HasFlatParts l e cls z H D S A M Sh ends η :=
  ⟨1, one_pos, fun _ => flat, fun _ => hflat, by simpa using hlim,
    fun x hx hx0 _ => Or.inl (hbase x hx hx0)⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Flat parts restrict to smaller parts of the stratum. -/
theorem HasFlatParts.mono (h : HasFlatParts l e cls z H D S A M Sh ends η) (hS : S' ⊆ S) :
    HasFlatParts l e cls z H D S' A M Sh ends η := by
  obtain ⟨m, hm, part, hfam, hlim, hkind⟩ := h
  refine ⟨m, hm, part, fun p => ⟨fun C => ?_, fun c hc w hw => (hfam p).homogeneous c hc w (hS hw),
    (hfam p).measurable⟩, fun C => ?_, fun x hx => hkind x (hS hx)⟩
  · obtain ⟨B, hB, hb⟩ := (hfam p).bound C
    exact ⟨B, hB, fun w hw => hb w (hS hw)⟩
  · obtain ⟨r₀, hr₀, κ, hκ, hb⟩ := hlim C
    exact ⟨r₀, hr₀, κ, hκ, fun w hw => hb w (hS hw)⟩

omit [FiniteDimensional ℝ E] in
/-- **Cutting off** by a set which near the stratum does not see the relative coordinates: flat
parts over the part in it are enough. -/
theorem HasFlatParts.indicator (he : l e = 1)
    (h : HasFlatParts l e cls z H D (S ∩ T) A M Sh ends η) (hT : MeasurableSet T) {ρ : ℝ}
    (hρ : 0 < ρ) (hinv : ∀ x ∈ S, ∀ y, stratumRel l e cls z y = y → ‖y‖ ≤ ρ →
      (x + y ∈ T ↔ x ∈ T)) :
    HasFlatParts l e cls z H D S A M Sh ends
      (fun t w => T.indicator (fun _ => (1 : ℝ)) w • η t w) := by
  obtain ⟨m, hm, part, hfam, hlim, hkind⟩ := h
  have hR : ∀ w, stratumRel l e cls z (stratumRel l e cls z w) = stratumRel l e cls z w :=
    stratumRel_stratumRel he
  refine ⟨m, hm,
    fun p σ w => T.indicator (fun _ => (1 : ℝ)) (w - stratumRel l e cls z w) • part p σ w,
    fun p => ⟨fun C => ?_, fun c hc w hw σ hσ => ?_, fun u => ?_⟩, fun C => ?_,
    fun x hx hx0 p => ?_⟩
  · obtain ⟨B, hB, hb⟩ := (hfam p).bound C
    refine ⟨B, hB, fun w hw hw1 σ hσ u hu => ?_⟩
    by_cases hwT : w - (stratumRel l e cls z) w ∈ T
    · simpa [hwT] using hb w ⟨hw, hwT⟩ hw1 σ hσ u hu
    · simpa [hwT] using hB
  · have hsub : radiusScale (stratumRel l e cls z) c w -
        stratumRel l e cls z (radiusScale (stratumRel l e cls z) c w) =
          w - stratumRel l e cls z w := by
      simp [radiusScale_apply, hR]
    simp only [hsub]
    by_cases hwT : w - (stratumRel l e cls z) w ∈ T
    · simpa [hwT] using (hfam p).homogeneous c hc w ⟨hw, hwT⟩ σ hσ
    · refine ContinuousAlternatingMap.ext fun u => ?_
      simp [hwT]
  · exact (((measurable_const.indicator hT).comp
      (continuous_id.sub (stratumRel l e cls z).continuous).measurable).mul ((hfam p).measurable u))
  · obtain ⟨r₀, hr₀, κ, hκ, hb⟩ := hlim C
    refine ⟨min r₀ ρ, lt_min hr₀ hρ, fun r => |κ r|, by simpa using hκ.abs,
      fun w hw hw1 σ hσ u hu r hr => ?_⟩
    have hy : stratumRel l e cls z (r • stratumRel l e cls z w) = r • stratumRel l e cls z w := by
      rw [map_smul, hR]
    have hy' : ‖r • (stratumRel l e cls z) w‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      exact (mul_le_of_le_one_right hr.1.le hw1).trans (hr.2.trans (min_le_right _ _))
    by_cases hwT : w - (stratumRel l e cls z) w ∈ T
    · have hT' : radiusScale (stratumRel l e cls z) r w ∈ T := by
        rw [radiusScale_apply]
        exact (hinv _ hw _ hy hy').2 hwT
      refine (le_of_eq ?_).trans ((hb w ⟨hw, hwT⟩ hw1 σ hσ u hu r
        ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).trans (le_abs_self _))
      simp [hwT, hT', Finset.sum_apply]
    · have hT' : radiusScale (stratumRel l e cls z) r w ∉ T := by
        rw [radiusScale_apply]
        exact fun h' => hwT ((hinv _ hw _ hy hy').1 h')
      simp [hwT, hT', Finset.sum_apply]
  · have hxy : ∀ y, stratumRel l e cls z y = y → (x + y) - stratumRel l e cls z (x + y) = x :=
      fun y hy => by simp [hx0, hy]
    by_cases hxT : x ∈ T
    · rcases hkind x ⟨hx, hxT⟩ hx0 p with hb | ⟨hp, F, hodd, hround, hk, hF⟩
      · refine Or.inl fun y hy u => ?_
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hxy y hy]
        simpa [hxT, hx0] using hb y hy u
      · refine Or.inr ⟨hp, F, hodd, hround, hk, fun y hy u => ?_⟩
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hxy y hy]
        simpa [hxT] using hF y hy u
    · refine Or.inl fun y hy u => ?_
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hxy y hy]
      simp [hxT, hx0]

end QuantisationTheory.BVBFV.ClusterLimit

end
