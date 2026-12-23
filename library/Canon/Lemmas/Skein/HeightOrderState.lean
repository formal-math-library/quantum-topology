/-
The increasing order of the states is kept when a tangle is deformed.
-/
import Canon.Skein.HeightOrderState
import Canon.Lemmas.Skein.TangleStates

/-!
# States that increase with the height, along a deformation

During a deformation of stated tangles the boundary point under an end stays on its boundary
edge, and two ends on one edge never come to the same height.  So the order of the heights of two
ends on one edge stays the same, and a state that increases with the height keeps this property.

## Main statement

* `Skein.hasIncreasingState_of_deformation`: the state increases with the height at the last
  stage of a deformation if it does at the first stage.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Deformations keep increasing states.**  If the bands `a u j` and `c u i` are boundary
tangles depending smoothly on `u ∈ [0, 1]` and the state `σ` increases with the height at
`u = 0`, then it does at `u = 1`. -/
theorem hasIncreasingState_of_deformation {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → ℤˣ}
    (hsm : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (c u) (a u))
    {T T' : StatedSurfaceTangle I S} (hT : T.1.2 = bandEnds (a 0) σ)
    (hT' : T'.1.2 = bandEnds (a 1) σ) (h : T.HasIncreasingState) : T'.HasIncreasingState := by
  intro l l' p hp q hq hcomp hle
  rw [hT'] at hp hq
  obtain ⟨k, rfl, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
  obtain ⟨k', rfl, s', hs', rfl⟩ := mem_bandEnds_iff.1 hq
  by_contra hlt
  have hcont : ∀ (k : Fin m × Bool), ∀ s ∈ Icc (-1 : ℝ) 1,
      ContinuousOn (fun u => a u k.1 (endParam k.2, s)) (Icc 0 1) := fun k s hs =>
    ((hsm.2 k.1).continuousOn.comp
      (Continuous.prodMk continuous_id continuous_const).continuousOn
      fun u _ => ⟨mem_univ u, endParam_mem_bandRect k.2 hs⟩)
  have hbdry : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (k : Fin m × Bool), ∀ s ∈ Icc (-1 : ℝ) 1,
      (a u k.1 (endParam k.2, s)).1 ∈ I.boundary S := fun u hu k s hs =>
    ((hpar u hu).2.1 k.1 _ (endParam_mem k.2) s hs).1
  -- each end moves inside one boundary edge
  have hedge : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (k : Fin m × Bool), ∀ s ∈ Icc (-1 : ℝ) 1,
      connectedComponentIn (I.boundary S) (a u k.1 (endParam k.2, s)).1 =
        connectedComponentIn (I.boundary S) (a 1 k.1 (endParam k.2, s)).1 := by
    intro u hu k s hs
    have hpre : IsPreconnected ((fun u => (a u k.1 (endParam k.2, s)).1) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn (hcont k s hs))
    refine connectedComponentIn_eq (hpre.subset_connectedComponentIn
      (mem_image_of_mem _ hu) ?_ (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)))
    rintro _ ⟨v, hv, rfl⟩
    exact hbdry v hv k s hs
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- at the start the first end is higher
  have hgt : (a 0 k'.1 (endParam k'.2, s')).2 ≤ (a 0 k.1 (endParam k.2, s)).2 := by
    refine le_of_not_gt fun hgt => hlt ?_
    exact h (σ k.1 k.2) (σ k'.1 k'.2) _ (hT ▸ mem_bandEnds_iff.2 ⟨k, rfl, s, hs, rfl⟩) _
      (hT ▸ mem_bandEnds_iff.2 ⟨k', rfl, s', hs', rfl⟩)
      (by rw [hedge 0 h0 k s hs, hedge 0 h0 k' s' hs', hcomp]) hgt.le
  -- so at some stage the two ends have one height
  obtain ⟨u, hu, he⟩ : ∃ u ∈ Icc (0 : ℝ) 1,
      (a u k.1 (endParam k.2, s)).2 - (a u k'.1 (endParam k'.2, s')).2 = 0 := by
    have hf : ContinuousOn
        (fun u => (a u k.1 (endParam k.2, s)).2 - (a u k'.1 (endParam k'.2, s')).2) (Icc 0 1) :=
      (continuous_snd.comp_continuousOn (hcont k s hs)).sub
        (continuous_snd.comp_continuousOn (hcont k' s' hs'))
    obtain ⟨u, hu, he⟩ :=
      intermediate_value_Icc' (zero_le_one (α := ℝ)) hf ⟨sub_nonpos.2 hle, sub_nonneg.2 hgt⟩
    exact ⟨u, hu, he⟩
  have hend : ∀ (k : Fin m × Bool), ∀ s ∈ Icc (-1 : ℝ) 1,
      a u k.1 (endParam k.2, s) ∈ bandSystemSet (c u) (a u) ∧
        a u k.1 (endParam k.2, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun k s hs => by
    have hr := endParam_mem_bandRect k.2 hs
    exact ⟨Or.inr (mem_iUnion.2 ⟨k.1, _, hr, rfl⟩),
      ((hpar u hu).1.2.2.2.2.1 k.1 _ hr).2 (by simpa using endParam_mem k.2)⟩
  have hpq := (hpar u hu).2.2.2 _ (hend k s hs).1 _ (hend k' s' hs').1 (hend k s hs).2
    (hend k' s' hs').2 (by rw [hedge u hu k s hs, hedge u hu k' s' hs', hcomp]) (sub_eq_zero.1 he)
  obtain ⟨e1, e2⟩ := (hpar u hu).1.2.2.2.1 k.1 k'.1 _ (endParam_mem_bandRect k.2 hs) _
    (endParam_mem_bandRect k'.2 hs') hpq
  have e3 : endParam k.2 = endParam k'.2 := congrArg Prod.fst e2
  have e4 : k.2 = k'.2 := by
    cases hk : k.2 <;> cases hk' : k'.2 <;> simp [hk, hk', endParam] at e3 ⊢
  exact hlt (by rw [e1, e4])

end Skein
