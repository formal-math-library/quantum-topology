/-
Plane tangles carried along by motions of the plane.
-/
import Canon.Lemmas.PlaneTangle.Movie

/-!
# Plane tangles carried along by motions of the plane

The preimages of a framed tangle of the plane under a smooth family of maps are isotopic.

## Main definitions

* `PlaneTangle.IsPush`: a smooth family of maps of the plane that starts with the identity.
* `PlaneTangle.pull`: the normal vectors of a preimage.

## Main results

* `PlaneTangle.IsPush.exists_shows`: preimages are isotopic.
-/

open Set Filter Topology HigherBord FurtherTheorems FurtherTheorems.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b w : List Bool} {V : ℂ × ℝ → ℂ}

/-- The maps of the family `V` take the points with heights in `s` to points with heights in `s`,
possibly others, and change their first coordinates by an increasing map of the line which is the
same for all these heights. -/
def IsLevel (V : ℂ × ℝ → ℂ) (s : Set ℝ) : Prop :=
  ∀ u, ∃ κ : ℝ ≃o ℝ, ∀ z : ℂ, z.im ∈ s → (V (z, u)).im ∈ s ∧ (V (z, u)).re = κ z.re ∧
    ∃ c : ℝ, 0 < c ∧ ∀ v, (fderiv ℝ V (z, u) (v, 0)).re = c * v.re

/-- The maps `V` form a smooth family of local diffeomorphisms of the plane which starts with the
identity and keeps the points beside, below and above the square there; below the square, and above
it, the first coordinate moves in the same way at all heights. -/
structure IsPush (V : ℂ × ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ V
  zero (z : ℂ) : V (z, 0) = z
  surjective (y : ℂ × ℝ) (v : ℂ) : ∃ w, fderiv ℝ V y (w, 0) = v
  side (y : ℂ × ℝ) (hy : 1 / 2 ≤ |y.1.re|) : 1 / 2 ≤ |(V y).re|
  low : IsLevel V (Iic 0)
  high : IsLevel V (Ici 1)

/-- The normal vector at `y` of a preimage, for a curve with the normal vectors `n`. -/
def pull (V : ℂ × ℝ → ℂ) (n : ℂ → ℂ) (y : ℂ × ℝ) : ℂ :=
  ContinuousLinearMap.adjoint ((fderiv ℝ V y).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) (n (V y))

theorem inner_pull (n : ℂ → ℂ) (y : ℂ × ℝ) (v : ℂ) :
    ⟪pull V n y, v⟫ = ⟪n (V y), fderiv ℝ V y (v, 0)⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The ends of a preimage. -/
theorem IsLevel.hasEnds {s : Set ℝ} (hV : IsLevel V s) {S : Set ℂ} {n : ℂ → ℂ}
    (h : HasEnds S n s w) (u : ℝ) :
    HasEnds {z | V (z, u) ∈ S} (fun z => pull V n (z, u)) s w := by
  obtain ⟨l, hl, hp, h⟩ := h
  obtain ⟨κ, hκ⟩ := hV u
  refine ⟨l.map fun p => (κ.symm p.1, p.2), ?_, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · rw [List.map_map]
    exact hl
  · rw [List.pairwise_map]
    exact hp.imp fun h => by simpa using h
  · refine ((h _ (hκ z hz).1).1).trans ⟨?_, ?_⟩
    · rintro ⟨p, hp, e⟩
      refine ⟨_, List.mem_map_of_mem hp, ?_⟩
      rw [← e, (hκ z hz).2.1, κ.symm_apply_apply]
    · rintro ⟨_, hp', e⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      exact ⟨p, hp, by rw [(hκ z hz).2.1, e, κ.apply_symm_apply]⟩
  · rintro _ hp' e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨h1, h2, c, hc, h3⟩ := hκ z hz
    obtain ⟨c', hc', h4⟩ := (h _ h1).2 p hp (by rw [h2, e, κ.apply_symm_apply])
    refine ⟨c' * c, by positivity, ext_inner_right ℝ fun v => ?_⟩
    rw [inner_pull, h4]
    have h5 : ∀ (r : ℝ) (v : ℂ), ⟪(r : ℂ), v⟫ = r * v.re := fun r v => by
      simp [Complex.inner, mul_comm]
    rw [h5, h5, h3]
    cases p.2 <;> simp <;> ring

/-- **Preimages are isotopic.** -/
theorem IsPush.exists_shows (hV : IsPush V) (M : FramedCurves 0 a b) :
    ∃ M' : FramedCurves 0 a b, M.IsIsotopic M' ∧
      Shows M' {z | V (z, 1) ∈ pic M} fun z => pull V (nor M) (z, 1) := by
  have h0 := isMovie_still M
  have hT : IsMovie a b {y | V y ∈ pic M} fun y => pull V (fun z => dir (nor M z)) y := by
    refine ⟨h0.isClosed.preimage (hV.contDiff.continuous.prodMk continuous_snd), fun y hy => ?_,
      fun y hy => ?_, fun u => hV.low.hasEnds (h0.bottom 0) u,
      fun u => hV.high.hasEnds (h0.top 0) u⟩
    · by_contra h
      exact (h0.abs_re_lt (V y, 0) hy).not_ge (hV.side y (not_lt.1 h))
    · refine (h0.framed (V y, y.2) hy).preimage (σ := id) hV.contDiff contDiff_id fun v => ?_
      obtain ⟨w, hw⟩ := hV.surjective y v
      exact ⟨w, 0, fun c F _ => by rw [Prod.mk_zero_zero, map_zero], by rw [hw, add_zero]⟩
  have hpos : ∀ y, V y ∈ pic M → ∃ c : ℝ, 0 < c ∧
      pull V (nor M) y = c • pull V (fun z => dir (nor M z)) y := fun y hy => by
    refine ⟨‖nor M (V y)‖, norm_pos_iff.2 (nor_ne_zero hy), ?_⟩
    rw [pull, pull, ← map_smul, norm_smul_dir (nor_ne_zero hy)]
  refine ⟨_, hT.isIsotopic ⟨?_, fun z hz => ?_⟩ (hT.shows_curves 1), (hT.shows_curves 1).1,
    fun z hz => ?_⟩
  · ext z
    change z ∈ pic M ↔ V (z, 0) ∈ pic M
    rw [hV.zero]
  · have hz' : V (z, 0) ∈ pic M := hz
    have hd : (fderiv ℝ V (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) = .id ℝ ℂ := by
      have h1 := ((hV.contDiff.differentiable (by simp) (z, 0)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ℝ)))
      exact h1.unique ((hasFDerivAt_id z).congr_of_eventuallyEq (.of_forall hV.zero))
    rw [hV.zero] at hz'
    refine ⟨‖nor M z‖, norm_pos_iff.2 (nor_ne_zero hz'), ?_⟩
    simp only [pull, hd, hV.zero, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      norm_smul_dir (nor_ne_zero hz')]
  · obtain ⟨c, hc, h⟩ := (hT.shows_curves 1).2 z hz
    obtain ⟨c', hc', h'⟩ := hpos _ hz
    refine ⟨c * c'⁻¹, by positivity, ?_⟩
    beta_reduce
    rw [h, h', smul_smul, mul_assoc, inv_mul_cancel₀ hc'.ne', mul_one]

end PlaneTangle
