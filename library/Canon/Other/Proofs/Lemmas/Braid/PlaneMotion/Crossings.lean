import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Insert

/-!
# Arcs with the crossings of tracks

Tracks may be lifted or lowered: arcs that have the plan projection of tracks and, wherever two
points of the projection meet, the same one below as the tracks, rising where the projection
stands still, may be moved linearly in height onto the tracks.

## Main results

* `Canon.PlaneMotion.IsTracks.isArcs_heights`
* `Canon.PlaneMotion.MeetsInLines.isotopicNear_replace_insert`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {C S : Set ℂ} {τ : ℂ → ℝ → ℂ}

/-- Tracks with other heights are arcs if the heights rise where the tracks stand still and
order the crossings of the projection as the times do. -/
theorem IsTracks.isArcs_heights (hτ : IsTracks C S τ) {Z : ℂ → ℝ → ℝ}
    (hZ : ∀ q ∈ S, ContDiff ℝ ∞ (Z q)) (hends : ∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, Z q z = z)
    (hmem : ∀ q ∈ S, MapsTo (Z q) (Icc 0 1) (Icc 0 1))
    (hvert : ∀ q ∈ S, ∀ z ∈ Ioo (0 : ℝ) 1, deriv (τ q) z = 0 → 0 < deriv (Z q) z)
    (horder : ∀ q ∈ S, ∀ q' ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1,
      z < z' → τ q z = τ q' z' → Z q z < Z q' z') :
    IsArcs C S fun q z => point (τ q z) (Z q z) where
  contDiff q hq := contDiff_point.comp ((hτ.contDiff q hq).prodMk (hZ q hq))
  ends q hq z hz := by rw [hτ.ends q hq z hz, hends q hq z hz]
  mem q hq z hz := ⟨by simpa using hτ.mem q hq z, by simpa using hmem q hq hz⟩
  deriv_ne_zero q hq z hz h0 := by
    have hdiff : ContDiff ℝ ∞ fun z => point (τ q z) (Z q z) :=
      contDiff_point.comp ((hτ.contDiff q hq).prodMk (hZ q hq))
    have hd : HasDerivAt (fun z => point (τ q z) (Z q z)) 0 z :=
      h0 ▸ (hdiff.differentiable (by simp) z).hasDerivAt
    have hτ' : HasDerivAt (τ q) 0 z := by
      simpa [Function.comp_def] using
        ((contDiff_shadow.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt z hd
    have hZ' : HasDerivAt (Z q) 0 z := by simpa using hasDerivAt_two hd
    exact (hvert q hq z hz hτ'.deriv).ne' hZ'.deriv
  injective q hq q' hq' z hz z' hz' e := by
    obtain ⟨e₁, e₂⟩ := point_inj.1 e
    rcases lt_trichotomy z z' with hlt | rfl | hlt
    · exact absurd e₂ (horder q hq q' hq' z hz z' hz' hlt e₁).ne
    · exact ⟨hτ.injective q hq q' hq' z e₁, rfl⟩
    · exact absurd e₂ (horder q' hq' q hq z' hz' z hz hlt e₁.symm).ne'

variable {K : Knot}

/-- Arcs with the projection and the crossings of tracks give a knot that is isotopic near the
slab to the knot with the tracks. -/
theorem MeetsInLines.isotopicNear_replace_insert (h : MeetsInLines K C S) {A : ℂ → ℝ → V}
    (hA : IsArcs C S A) (hτ : IsTracks C S τ)
    (hsh : ∀ q ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, shadow (A q z) = τ q z)
    (hvert : ∀ q ∈ S, ∀ z ∈ Ioo (0 : ℝ) 1,
      deriv (τ q) z = 0 → 0 < deriv (fun z => A q z 2) z)
    (horder : ∀ q ∈ S, ∀ q' ∈ S, ∀ z ∈ Icc (0 : ℝ) 1, ∀ z' ∈ Icc (0 : ℝ) 1,
      z < z' → τ q z = τ q' z' → A q z 2 < A q' z' 2) :
    (h.replace hA).IsotopicNear (slab C) (h.insert hτ) := by
  set Z : ℝ → ℂ → ℝ → ℝ := fun s q z => (1 - s) * A q z 2 + s * z
  have h2 : ∀ q ∈ S, ContDiff ℝ ∞ fun z => A q z 2 := fun q hq =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hA.contDiff q hq)
  have hsm : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => Z x.1 q x.2 := fun q hq =>
    ((contDiff_const.sub contDiff_fst).mul ((h2 q hq).comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_snd)
  have hmid : ∀ s ∈ Icc (0 : ℝ) 1, IsArcs C S fun q z => point (τ q z) (Z s q z) := by
    intro s hs
    refine hτ.isArcs_heights (fun q hq => (hsm q hq).comp (f := fun z => (s, z))
      (contDiff_const.prodMk contDiff_id)) (fun q hq z hz => ?_) (fun q hq z hz => ?_)
      (fun q hq z hz h0 => ?_) fun q hq q' hq' z hz z' hz' hlt e => ?_
    · simp only [Z, hA.ends q hq z hz, point_two]
      ring
    · simpa [Z, AffineMap.lineMap_apply_module] using
        (convex_Icc (0 : ℝ) 1).lineMap_mem (hA.mem q hq z hz).2 hz hs
    · have hd := (((h2 q hq).differentiable (by simp) z).hasDerivAt.const_mul (1 - s)).add
        ((hasDerivAt_id z).const_mul s)
      rw [show Z s q = fun z => (1 - s) * A q z 2 + s * z from rfl]
      rw [(show HasDerivAt (fun z => (1 - s) * A q z 2 + s * z) _ z from hd).deriv]
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa using hvert q hq z hz h0
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (hvert q hq z hz h0).le]
    · have hle := horder q hq q' hq' z hz z' hz' hlt e
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa [Z] using hle
      · simp only [Z]
        nlinarith [mul_le_mul_of_nonneg_left hle.le (sub_nonneg.2 hs.2)]
  refine ((Knot.IsotopicNear.of_curve_eq ?_).trans (h.isotopicNear_replace_family
    (A := fun s q z => point (τ q z) (Z s q z))
    (fun q hq => contDiff_point.comp (((hτ.contDiff q hq).comp contDiff_snd).prodMk (hsm q hq)))
    hmid)).trans (.of_curve_eq ?_)
  · exact h.replace_congr hA _ fun q hq z hz => by simp [Z, ← hsh q hq z hz]
  · exact h.replace_congr _ hτ.isArcs fun q _ z _ => by simp [Z]

end Canon.PlaneMotion
