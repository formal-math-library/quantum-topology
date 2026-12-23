/-
Standard smoothings and standard loops do not change the half-twist number.
-/
import Canon.Lemmas.Skein.Fibred.HalfTwistRelative
import Canon.Lemmas.Skein.Fibred.LoopShadow
import Canon.Lemmas.Skein.Fibred.StandardRegular

/-!
# The half-twist number of the standard germs

Over a square of a fibre chart a standard crossing, its two standard smoothings and a standard
loop are bands which are nowhere vertical, and away from the square a smoothing is the crossing
germ, and a germ with a standard loop beside it is the germ, up to the parameters.  Since the
half-twist number is local (`Skein.Fibred.IsHalfTwistNumber.eq_of_eventually_eq_comp`), the three
links of a skein triple in standard position have the same half-twist number, and so do a link
and its union with a trivial component in standard position.

## Main results

* `Skein.Fibred.IsSmoothingGerm.halfTwistNumber_eq`: a standard smoothing has the half-twist
  number of the crossing.
* `Skein.Fibred.IsLoopGerm.halfTwistNumber_eq`: a standard loop does not change the half-twist
  number.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A standard smoothing has the half-twist number of the crossing.**  Let the band germ `g`
be a standard crossing over the square of half side `ρ > 5/2` of a fibre chart and `g'` a
standard smoothing of it.  If both germs are regular, they have the same half-twist number:
neither is vertical over the closed square of half side `5/2`, and away from it they are the
same germ up to the parameters. -/
theorem IsSmoothingGerm.halfTwistNumber_eq [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} (hρ : 5 / 2 < ρ) {C : Set (EuclideanSpace ℝ (Fin 3))} {n n' : ℕ}
    {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M} (hc : IsCrossingGerm o p e ψ ρ g)
    (h : IsSmoothingGerm p e ψ ρ C g g') (hg : IsRegularGerm o p g) (hg' : IsRegularGerm o p g')
    {k k' : ℤ} (hk : IsHalfTwistNumber o p g k) (hk' : IsHalfTwistNumber o p g' k') :
    k = k' := by
  have hsub : e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} ⊆
      e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ} :=
    image_mono fun v hv => ⟨hv.1.trans_lt hρ, hv.2.trans_lt hρ⟩
  refine hk.eq_of_eventually_eq_comp hp hg hg'
    (U := e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2}) (fun i s hU => ?_) (fun i s hU => ?_)
    (fun i s hU => ?_) h.outside_mem hk'
  · obtain ⟨q, h0, h1, hq⟩ :=
      hc.chart.exists_eq_of_proj_mem_square (hg.1.2.2.2.2 i s) (hsub hU)
    exact hc.chart.not_isVerticalAt_of_twistDet_ne_zero hg.1.1 i (hg.1.2.2.2.2 i s)
      (hc.chart.mem_symm_image_iff.1 hU).1 (hc.twistDet_ne_zero h0 h1 hq)
  · obtain ⟨q, h0, h1, hq⟩ :=
      hc.chart.exists_eq_of_proj_mem_square (hg'.1.2.2.2.2 i s) (hsub hU)
    exact hc.chart.not_isVerticalAt_of_twistDet_ne_zero hg'.1.1 i (hg'.1.2.2.2.2 i s)
      (hc.chart.mem_symm_image_iff.1 hU).1 (h.twist i s q h0 h1 hq)
  · obtain ⟨i₀, a, w, ε, hw, hε, hev⟩ := h.outside i s hU
    refine ⟨i₀, fun x => a + w * x, ε, hε, ?_, ?_, hev⟩
    · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    · have hd : HasDerivAt (fun x : ℝ => a + w * x) w s := by
        simpa using ((hasDerivAt_id s).const_mul w).const_add a
      rw [hd.deriv]
      exact hw

/-- **A standard loop does not change the half-twist number.**  Let `a` be a standard loop
beside the band germ `g` over the square of half side `ρ > 5/2` of a fibre chart.  If `g` and
`g` with the loop added are regular, they have the same half-twist number: `g` has no point over
the closed square of half side `5/2`, and the loop lies over it and is nowhere vertical. -/
theorem IsLoopGerm.halfTwistNumber_eq [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} (hρ : 5 / 2 < ρ) {n : ℕ} {g : Fin n → ℝ × ℝ → M} {a : ℝ × ℝ → M}
    (h : IsLoopGerm o p e ψ ρ g a) (hg : IsRegularGerm o p g)
    (hg' : IsRegularGerm o p (Fin.append g fun _ : Fin 1 => a))
    {k k' : ℤ} (hk : IsHalfTwistNumber o p g k)
    (hk' : IsHalfTwistNumber o p (Fin.append g fun _ : Fin 1 => a) k') : k = k' := by
  -- no point of a core of `g` lies over the closed square
  have hfree : ∀ i s, p (g i (s, 0)) ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} := by
    rintro i s ⟨v, hv, hveq⟩
    exact h.proj_ne (hg.1.2.2.2.2 i s) (hv.1.trans_lt hρ) (hv.2.trans_lt hρ) hveq.symm
  -- the core of the loop lies over the closed square
  have hloop : ∀ s, p (a (s, 0)) ∈ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} := by
    intro s
    refine ⟨Reidemeister.shadowL (tiltedBand 0 (s, 0)), ⟨?_, ?_⟩, (h.proj_core s).symm⟩
    · have h1 := Real.abs_cos_le_one (2 * Real.pi * s)
      have e0 : tiltedBand 0 (s, 0) 0 = 3 / 2 * Real.cos (2 * Real.pi * s) := by
        simp [tiltedBand]
      rw [Reidemeister.shadowL_apply_zero, e0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
    · have h1 := Real.abs_sin_le_one (2 * Real.pi * s)
      have e1 : tiltedBand 0 (s, 0) 1 = 3 / 2 * Real.sin (2 * Real.pi * s) := by
        simp [tiltedBand]
      rw [Reidemeister.shadowL_apply_one, e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
  have hlast : ∀ j : Fin 1, Fin.natAdd n j = Fin.last n := fun j => by
    rw [Fin.fin_one_eq_zero j]
    rfl
  refine hk.eq_of_eventually_eq_comp hp hg hg'
    (U := e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2}) (fun i s hU => absurd hU (hfree i s))
    (fun i s hU => ?_) (fun i s hU => ?_) (fun i s _ => ⟨Fin.castAdd 1 i, s, ?_⟩) hk'
  · have hsrc := (h.chart.mem_symm_image_iff.1 hU).1
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left] at hU
      exact absurd hU (hfree j s)
    | right j =>
      rw [hlast j] at hsrc ⊢
      exact h.chart.not_isVerticalAt_of_twistDet_ne_zero hg'.1.1 _ (hg'.1.2.2.2.2 _ s) hsrc
        (h.twistDet_ne_zero s)
  · induction i using Fin.addCases with
    | left j =>
      refine ⟨j, id, 1, by simp, contDiffAt_id, by simp, Eventually.of_forall fun q => ?_⟩
      rw [Fin.append_left]
      simp
    | right j =>
      rw [Fin.append_right] at hU
      exact absurd (hloop s) hU
  · rw [Fin.append_left]

end Skein.Fibred
