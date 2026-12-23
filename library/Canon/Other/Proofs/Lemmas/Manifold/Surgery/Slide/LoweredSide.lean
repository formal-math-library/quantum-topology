import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.FamilyShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.WideSite

/-!
# Lowering a side of a wide site through a map

When the lower component of a wide site is the image of a curve under a smooth map, short pushes
of that curve are carried to curves which are joined to the straight pushes of the component by
curves that all miss the band, the component and the other components.

## Main results

* `Canon.SpatialFramedLink.WideSite.eventually_isLoweredFamily`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open BandAxes Skein.Slide

/-- The curves from the image under `Θ` of the push of `β` by `-r • v` to the straight push of
the image by the image of `-r • v`. -/
def loweredCurve (Θ : E3 → E3) (β v : ℝ → E3) (r x t : ℝ) : E3 :=
  (1 - x) • Θ (β t - r • v t) + x • (Θ (β t) - r • fderiv ℝ Θ (β t) (v t))

/-- The fields of the curves between the two pushes. -/
def loweredField (Θ : E3 → E3) (β v : ℝ → E3) (r x t : ℝ) : E3 :=
  (1 - x) • fderiv ℝ Θ (β t - r • v t) (v t) + x • fderiv ℝ Θ (β t) (v t)

namespace SpatialFramedLink

/-- The lowered curves at the length `r` are framed simple closed curves which miss the band
square, the component `j` and the other components. -/
structure IsLoweredFamily (L : SpatialFramedLink) (j : Fin L.numComponents) (Θ : E3 → E3)
    (β v : ℝ → E3) (r : ℝ) : Prop where
  independent : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t,
    LinearIndependent ℝ ![deriv (loweredCurve Θ β v r x) t, loweredField Θ β v r x t]
  eq_imp : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t u,
    loweredCurve Θ β v r x t = loweredCurve Θ β v r x u → ∃ m : ℤ, u = t + m
  ne_curve : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t k u, loweredCurve Θ β v r x t ≠ L.curve k u
  notMem_square : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t,
    loweredCurve Θ β v r x t ∉ crossingBand 0 (1 / 16) '' bandSquare

variable {L : SpatialFramedLink} {i j : Fin L.numComponents}

/-- Short lowered curves are admissible. -/
theorem WideSite.eventually_isLoweredFamily (h : L.WideSite i j) {Θ : E3 → E3}
    (hΘ : ContDiff ℝ ∞ Θ) {β v : ℝ → E3} (hβ : ContDiff ℝ ∞ β) (hv : ContDiff ℝ ∞ v)
    (pβ : Periodic β 1) (pv : Periodic v 1) (hc : ∀ t, L.curve j t = Θ (β t))
    (hf : ∀ t, L.framing j t = (40 : ℝ) • fderiv ℝ Θ (β t) (v t)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), L.IsLoweredFamily j Θ β v r := by
  set G := loweredCurve Θ β v
  set γ := L.curve j
  have hdΘ : Continuous (fderiv ℝ Θ) := hΘ.continuous_fderiv (by simp)
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2 := by
    have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
    have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    exact ((contDiff_const.sub hx).smul
      (hΘ.comp ((hβ.comp ht).sub (contDiff_fst.smul (hv.comp ht))))).add
      (hx.smul ((hΘ.comp (hβ.comp ht)).sub (contDiff_fst.smul
        (((hΘ.fderiv_right (m := ∞) (by simp)).comp (hβ.comp ht)).clm_apply (hv.comp ht)))))
  have hGd : ∀ r x t, HasDerivAt (fun y => G y x t) (-loweredField Θ β v r x t) r :=
    fun r x t => by
      have h₁ : HasDerivAt (fun y => Θ (β t - y • v t))
          (fderiv ℝ Θ (β t - r • v t) (-v t)) r :=
        ((hΘ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r
          (by simpa using ((hasDerivAt_id r).smul_const (v t)).const_sub (β t))
      have h₂ : HasDerivAt (fun y => Θ (β t) - y • fderiv ℝ Θ (β t) (v t))
          (-fderiv ℝ Θ (β t) (v t)) r := by
        simpa using ((hasDerivAt_id r).smul_const (fderiv ℝ Θ (β t) (v t))).const_sub (Θ (β t))
      refine ((h₁.const_smul (1 - x)).add (h₂.const_smul x)).congr_deriv ?_
      simp only [loweredField, map_neg]
      module
  have hG0 : ∀ x t, G 0 x t = γ t := fun x t => by
    simp [G, γ, loweredCurve, hc]
    module
  have hper : ∀ r x, Periodic (G r x) 1 := fun r x t => by
    simp [G, loweredCurve, pβ t, pv t]
  have hW0 : ∀ x t, loweredField Θ β v 0 x t = (1 / 40 : ℝ) • L.framing j t := fun x t => by
    rw [hf, smul_smul]
    simp [loweredField]
    module
  have hind : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t,
      LinearIndependent ℝ ![deriv γ t, -loweredField Θ β v 0 x t] := fun x _ t => by
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    rw [hW0, smul_neg, smul_smul, ← neg_smul] at e
    obtain ⟨e₁, e₂⟩ :=
      LinearIndependent.pair_iff.1 (L.linearIndependent_deriv_framing j t) _ _ e
    exact ⟨e₁, by linarith⟩
  -- the push as a multiple of a continuous field
  set U : ℝ × ℝ × ℝ → E3 := fun z => (1 - z.2.1) • chordSlope Θ β (fun t => -v t) (z.1, z.2.2) -
    z.2.1 • fderiv ℝ Θ (β z.2.2) (v z.2.2)
  have hGU : ∀ r x t, G r x t = γ t + r • U (r, x, t) := fun r x t => by
    have := add_smul_chordSlope (f := Θ) (p := β) (v := fun t => -v t) r t
    simp only [G, γ, U, loweredCurve, hc]
    rw [show β t - r • v t = β t + r • -v t by module, ← this]
    module
  have hUc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t, ContinuousAt U (0, x, t) := fun x _ t => by
    refine ((continuous_const.sub (continuous_fst.comp continuous_snd)).continuousAt.smul
      (ContinuousAt.comp (g := chordSlope Θ β fun t => -v t) ?_ ((continuous_fst.prodMk
        (continuous_snd.comp continuous_snd)).continuousAt))).sub ?_
    · exact continuousAt_chordSlope (hΘ.of_le (by simp)) hβ.continuous hv.continuous.neg t
    · exact ((continuous_fst.comp continuous_snd).smul
        (((hdΘ.comp (hβ.continuous.comp (continuous_snd.comp continuous_snd)))).clm_apply
          (hv.continuous.comp (continuous_snd.comp continuous_snd)))).continuousAt
  have hUp : ∀ r x t, U (r, x, t + 1) = U (r, x, t) := fun r x t => by
    simp [U, chordSlope, pβ t, pv t]
  have hU0 : ∀ x t, U (0, x, t) = -((1 / 40 : ℝ) • L.framing j t) := fun x t => by
    rw [hf, smul_smul]
    simp [U, chordSlope_zero]
    module
  have hsimple : IsSimpleLoop γ :=
    ⟨(L.smooth j).continuous, L.periodic j, fun s t e => (L.eq_imp j j s t e).2⟩
  have hd1 : ContDiff ℝ 1 γ := (L.smooth j).of_le (by simp)
  have hrange := hsimple.eventually_push_notMem_range hd1 isCompact_Icc hUc hUp
    (K := Icc (0 : ℝ) 1) (U := U) fun x _ t => by
      refine LinearIndependent.pair_iff.2 fun a b e => ?_
      rw [hU0, smul_neg, smul_smul, ← neg_smul] at e
      obtain ⟨e₁, e₂⟩ :=
        LinearIndependent.pair_iff.1 (L.linearIndependent_deriv_framing j t) _ _ e
      exact ⟨e₁, by linarith⟩
  have hφ := isBandChart_crossingBand (p := 0) (κ := 1 / 16) (by norm_num)
  have hsquare := hφ.eventually_push_notMem_square hsimple hd1 (L.deriv_ne_zero j)
    h.preimage_lower isCompact_Icc hUc hUp (K := Icc (0 : ℝ) 1) (U := U)
    fun x _ t q hq e => by
      refine ⟨-‖fderiv ℝ (crossingBand 0 (1 / 16)) q (EuclideanSpace.single 2 1)‖,
        neg_ne_zero.2 (norm_ne_zero_iff.2 (hφ.vertical_ne q)), ?_⟩
      rw [hU0, h.framing_lower hq e, IsBandChart.vertical, smul_smul, smul_smul, neg_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (hφ.vertical_ne q))]
      simp [chartVertical]
  set S : Set E3 := ⋃ k : {k // k ≠ j}, range (L.curve k.1)
  have hS : IsClosed S :=
    isClosed_iUnion_of_finite fun k => (L.toLink.isCompact_range_curve k.1).isClosed
  have hmiss : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, ∀ t, G r x t ∉ S :=
    CurveShift.eventually_forall (fun r x t => by simp only [hper r x t]) fun x _ t => by
      refine hG.continuous.continuousAt.preimage_mem_nhds (hS.isOpen_compl.mem_nhds ?_)
      show G 0 x t ∈ Sᶜ
      rw [hG0]
      intro hm
      obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
      exact k.2 (L.eq_imp _ _ _ _ hu).1
  have hinj := CurveShift.eventually_injective hG hGd hG0 hper hind
    fun s t e => (L.eq_imp j j s t e).2
  have hlin := CurveShift.eventually_linearIndependent hG hGd hG0 hper hind
  have hdiag : Tendsto (fun r : ℝ => (r, r)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_id).tendsto' 0 0 rfl |>.mono_left nhdsWithin_le_nhds
  filter_upwards [hdiag.eventually hinj, hlin.filter_mono nhdsWithin_le_nhds,
    hmiss.filter_mono nhdsWithin_le_nhds, hrange.filter_mono nhdsWithin_le_nhds,
    hsquare.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h₁ h₂ h₃ h₄ h₅ hr
  have hr' : r ≠ 0 := ne_of_gt hr
  refine ⟨fun x hx t => ?_, fun x hx t u e => (h₁ x hx t u e).2, fun x hx t k u e => ?_,
    fun x hx t => by
      rw [show loweredCurve Θ β v r x t = _ from hGU r x t]
      exact h₅ hr' x hx t⟩
  · refine LinearIndependent.pair_iff.2 fun a b e => ?_
    obtain ⟨e₁, e₂⟩ := LinearIndependent.pair_iff.1 (h₂ x hx t) a (-b) (by
      simpa [G] using e)
    exact ⟨e₁, by linarith⟩
  · rcases eq_or_ne k j with rfl | hk
    · refine h₄ hr' x hx t ?_
      rw [← hGU r x t, show G r x t = _ from e]
      exact mem_range_self u
    · exact h₃ x hx t (mem_iUnion.2 ⟨⟨k, hk⟩, u, e.symm⟩)

end SpatialFramedLink

end Canon

end
