/-
The band around an embedded solid cylinder that other bands run through.
-/
import Canon.Lemmas.Skein.CylinderLinking

/-!
# The band around a solid cylinder that is pierced by other bands

Let `Ψ` be a continuous injective map of the solid cylinder `D × [-1, 1]` into Euclidean
3-space, and let a family of bands miss the side `∂D × [-1, 1]` of the cylinder, while some of
its bands may run through the inside.  When the side of the cylinder is added as a new band, the
total linking integral changes only by the linking of the new band with the bands that enter the
inside of the cylinder: the two edges of the new band are not linked with each other, and the new
band is not linked with a band that stays outside, since its curves shrink to a point in the
cylinder.  The linking with a band through the inside is counted twice, as the Gauss linking
integral of the two cores.

## Main results

* `Skein.IsBandFamily.exists_band_eq_of_isConnected`: a connected piece of the set swept out by
  a family of bands, closed and with closed complement in that set, is one of the bands.
* `Skein.exists_int_totalLinkingIntegral_piercedCylinderUnion`: the total linking integral when
  the side of a solid cylinder is added to a family of bands.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-- **A connected piece of the set swept out by a family of bands is one of the bands.**  If
the bands of a family sweep out the union of two disjoint closed sets `C` and `U`, and `U` is
connected, then `U` is one of the bands and all the other bands lie in `C`. -/
theorem IsBandFamily.exists_band_eq_of_isConnected {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) {C U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsConnected U) (hUclosed : IsClosed U) (hC : IsClosed C) (hUC : Disjoint U C)
    (h : bandSet b = C ∪ U) : ∃ k₀, band b k₀ = U ∧ ∀ k, k ≠ k₀ → band b k ⊆ C := by
  have hband : ∀ k, band b k ⊆ bandSet b := fun k => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion (band b) k
  have hdich : ∀ k, band b k ⊆ C ∨ band b k ⊆ U := fun k =>
    (hb.isConnected_band k).isPreconnected.subset_or_subset_of_isClosed hC hUclosed
      hUC.symm ((hband k).trans h.subset)
  obtain ⟨y, hy⟩ := hU.nonempty
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, y ∈ band b k₀ := by
    have hy' : y ∈ bandSet b := h ▸ Or.inr hy
    rw [bandSet_eq_iUnion] at hy'
    exact mem_iUnion.1 hy'
  have hk₀U : band b k₀ ⊆ U := (hdich k₀).resolve_left fun hc =>
    disjoint_left.1 hUC hy (hc hk₀)
  have hUk₀ : U ⊆ band b k₀ := by
    have hcl : IsClosed (⋃ k ∈ {k | k ≠ k₀}, band b k) :=
      (Set.toFinite _).isClosed_biUnion fun k _ => (hb.isCompact_band k).isClosed
    have hcov : U ⊆ band b k₀ ∪ ⋃ k ∈ {k | k ≠ k₀}, band b k := by
      intro x hx
      have hx' : x ∈ bandSet b := h ▸ Or.inr hx
      rw [bandSet_eq_iUnion] at hx'
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
      by_cases hkk : k = k₀
      · exact Or.inl (hkk ▸ hk)
      · exact Or.inr (mem_biUnion hkk hk)
    have hdj : Disjoint (band b k₀) (⋃ k ∈ {k | k ≠ k₀}, band b k) := by
      rw [disjoint_iUnion₂_right]
      exact fun k hk => hb.pairwise_disjoint_band (Ne.symm hk)
    refine (hU.isPreconnected.subset_or_subset_of_isClosed (hb.isCompact_band k₀).isClosed
      hcl hdj hcov).resolve_right fun hc => ?_
    exact disjoint_left.1 hdj hk₀ (hc hy)
  refine ⟨k₀, subset_antisymm hk₀U hUk₀, fun k hk => (hdich k).resolve_right fun hc => ?_⟩
  obtain ⟨x, hx⟩ := (hb.isConnected_band k).nonempty
  exact disjoint_left.1 (hb.pairwise_disjoint_band hk) hx (hUk₀ (hc hx))

/-- **Adding the band around an embedded solid cylinder that other bands run through.**  Let
`b` be a family of bands in Euclidean 3-space and `Ψ` a continuous injective map of the solid
cylinder `D × [-1, 1]` whose side `∂D × [-1, 1]` misses the bands.  If a family of bands `b'`
sweeps out the union of the bands of `b` and the image of the side, then `b'` has one band more
than `b`: one band `b' k₀` is the side, and the others lie in the bands of `b`.  The core of
the side has Gauss linking integral `0` with the core of every other band that misses the image
of the inside `(D ∖ ∂D) × [-1, 1]` of the cylinder, and the total linking integrals of `b'` and
`b` differ by twice the sum of the Gauss linking integrals of the core of the side with the
cores of the other bands, up to an integer multiple of `16π`. -/
theorem exists_int_totalLinkingIntegral_piercedCylinderUnion {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    {Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (hΨc : ContinuousOn Ψ solidCylinder)
    (hΨi : InjOn Ψ solidCylinder)
    (hdisj : Disjoint (Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1)) (bandSet b))
    (h : bandSet b' = bandSet b ∪ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1)) :
    n' = n + 1 ∧ ∃ k₀ : Fin n', band b' k₀ = Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) ∧
      (∀ k, k ≠ k₀ → band b' k ⊆ bandSet b) ∧
      (∀ k, k ≠ k₀ → Disjoint (band b' k) (Ψ '' (Metric.ball 0 1 ×ˢ Icc (-1) 1)) →
        gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' k 0) = 0) ∧
      ∃ z : ℤ, totalLinkingIntegral b' = totalLinkingIntegral b +
        2 * ∑ k ∈ Finset.univ.erase k₀,
          gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' k 0) + 16 * Real.pi * z := by
  set B : Set (EuclideanSpace ℝ (Fin 3)) := Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) with hB
  have hsub : Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ solidCylinder :=
    prod_mono Metric.sphere_subset_closedBall subset_rfl
  have hBconn : IsConnected B :=
    ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)
      zero_le_one).prod (isConnected_Icc (by norm_num))).image Ψ (hΨc.mono hsub)
  have hBclosed : IsClosed B :=
    (((isCompact_sphere (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn
      (hΨc.mono hsub)).isClosed
  have hBdisj : Disjoint B (bandSet b) := hdisj
  have hbclosed : IsClosed (bandSet b) := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hb.isCompact_band i).isClosed
  -- the band that sweeps out the side of the cylinder
  obtain ⟨k₀, hk₀eq, hother⟩ := hb'.exists_band_eq_of_isConnected hBconn hBclosed hbclosed
    hBdisj h
  have hk₀B : band b' k₀ ⊆ B := hk₀eq.subset
  obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := k₀.pos; omega⟩
  set b'' : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i => b' (k₀.succAbove i) with hb''def
  have hb'' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b'' :=
    hb'.reindex Fin.succAbove_right_injective
  have hset : bandSet b'' = bandSet b := by
    rw [bandSet_eq_iUnion]
    refine subset_antisymm (iUnion_subset fun i => hother _ (Fin.succAbove_ne k₀ i)) fun x hx => ?_
    have hx' : x ∈ bandSet b' := h ▸ Or.inl hx
    rw [bandSet_eq_iUnion] at hx'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    have hkk : k ≠ k₀ := by
      rintro rfl
      exact disjoint_left.1 hBdisj (hk₀B hk) hx
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkk
    exact mem_iUnion.2 ⟨i, hk⟩
  have hm : m = n := hb.card_eq_of_bandSet_eq hb'' hset
  -- the curves of the side do not enter the inside of the cylinder
  have hnotball : ∀ (t u : ℝ), |t| ≤ 1 →
      ofCoords3 (edgeCurve b' k₀ t u) ∉ Ψ '' (Metric.ball 0 1 ×ˢ Icc (-1) 1) := by
    rintro t u ht ⟨w, hw, hwe⟩
    rw [edgeCurve, ofCoords3_coords3] at hwe
    have hwS : w ∈ solidCylinder := prod_mono Metric.ball_subset_closedBall subset_rfl hw
    have hmemband : b' k₀ (u, t) ∈ band b' k₀ := ⟨(u, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    obtain ⟨w', hw', hwe'⟩ := hk₀B hmemband
    have hww : w = w' := hΨi hwS (hsub hw') (hwe.trans hwe'.symm)
    have h1 : ‖w.1‖ < 1 := mem_ball_zero_iff.1 hw.1
    have h2 : ‖w'.1‖ = 1 := mem_sphere_zero_iff_norm.1 hw'.1
    rw [hww, h2] at h1
    exact lt_irrefl _ h1
  have hside : ∀ (t s : ℝ), |t| ≤ 1 →
      ofCoords3 (edgeCurve b' k₀ t s) ∈ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) := by
    intro t s ht
    rw [edgeCurve, ofCoords3_coords3]
    exact hk₀B ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have h2 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  -- the two edges of the side are not linked
  have hself : gaussLinking 1 (edgeCurve b' k₀ 1) (edgeCurve b' k₀ (-1)) = 0 :=
    gaussLinking_eq_zero_of_solidCylinder hΨc hΨi
      (hb'.contDiff_edgeCurve_apply k₀ 1 ENat.LEInfty.out)
      (hb'.contDiff_edgeCurve_apply k₀ (-1) ENat.LEInfty.out)
      (fun u => hb'.edgeCurve_add_one k₀ 1 u) (fun s => hb'.edgeCurve_add_one k₀ (-1) s)
      (fun s => hside (-1) s h2) (fun u => hnotball 1 u h1)
      (fun u s => hb'.edgeCurve_ne h1 h2 (Or.inr (by norm_num)) u s)
  -- the pairs of an edge of the side and an edge of another band are pairs of cores
  have hcore : ∀ k, k ≠ k₀ →
      gaussLinking 1 (edgeCurve b' k₀ 1) (edgeCurve b' k (-1)) =
          gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' k 0) ∧
        gaussLinking 1 (edgeCurve b' k 1) (edgeCurve b' k₀ (-1)) =
          gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' k 0) := by
    intro k hk
    refine ⟨hb'.gaussLinking_edgeCurve_eq (Ne.symm hk) h1 h2, ?_⟩
    rw [hb'.gaussLinking_edgeCurve_eq hk h1 h2]
    exact gaussLinking_symm zero_le_one (hb'.contDiff_edgeCurve_apply k 0 ENat.LEInfty.out)
      (hb'.contDiff_edgeCurve_apply k₀ 0 ENat.LEInfty.out)
      (fun u s => hb'.edgeCurve_ne h0 h0 (Or.inl hk) u s)
  -- the side is not linked with a band that stays outside the cylinder
  have hzero : ∀ k, k ≠ k₀ → Disjoint (band b' k) (Ψ '' (Metric.ball 0 1 ×ˢ Icc (-1) 1)) →
      gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' k 0) = 0 := by
    intro k hk hkd
    have hc : ContDiff ℝ 1 (edgeCurve b' k 0) :=
      hb'.contDiff_edgeCurve_apply k 0 ENat.LEInfty.out
    have hγ : ContDiff ℝ 1 (edgeCurve b' k₀ 0) :=
      hb'.contDiff_edgeCurve_apply k₀ 0 ENat.LEInfty.out
    have hne : ∀ u s, edgeCurve b' k 0 u ≠ edgeCurve b' k₀ 0 s := fun u s =>
      hb'.edgeCurve_ne h0 h0 (Or.inl hk) u s
    have hz := gaussLinking_eq_zero_of_solidCylinder hΨc hΨi hc hγ
      (fun u => hb'.edgeCurve_add_one k 0 u) (fun s => hb'.edgeCurve_add_one k₀ 0 s)
      (fun s => hside 0 s h0)
      (fun u hu => by
        rw [edgeCurve, ofCoords3_coords3] at hu
        exact disjoint_left.1 hkd ⟨(u, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩ hu) hne
    exact (gaussLinking_symm zero_le_one hγ hc fun s u => (hne u s).symm).trans hz
  have key : totalLinkingIntegral b' = totalLinkingIntegral b'' +
      2 * ∑ j : Fin m, gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' (k₀.succAbove j) 0) := by
    unfold totalLinkingIntegral
    rw [Fin.sum_univ_succAbove _ k₀, Fin.sum_univ_succAbove _ k₀, hself, zero_add,
      Finset.sum_congr rfl (fun j _ => (hcore (k₀.succAbove j) (Fin.succAbove_ne k₀ j)).1)]
    have hrow : ∀ i : Fin m,
        ∑ j, gaussLinking 1 (edgeCurve b' (k₀.succAbove i) 1) (edgeCurve b' j (-1)) =
          gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' (k₀.succAbove i) 0) +
            ∑ j, gaussLinking 1 (edgeCurve b'' i 1) (edgeCurve b'' j (-1)) := by
      intro i
      rw [Fin.sum_univ_succAbove _ k₀, (hcore (k₀.succAbove i) (Fin.succAbove_ne k₀ i)).2]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => hrow i), Finset.sum_add_distrib]
    ring
  -- the sum over the other bands
  have hsum : ∑ j : Fin m, gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' (k₀.succAbove j) 0) =
      ∑ k ∈ Finset.univ.erase k₀, gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' k 0) := by
    have h3 := Finset.add_sum_erase Finset.univ
      (fun k => gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' k 0)) (Finset.mem_univ k₀)
    rw [Fin.sum_univ_succAbove _ k₀] at h3
    exact (add_left_cancel h3).symm
  obtain ⟨z, hz⟩ := hb.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb'' hset
  refine ⟨by rw [hm], k₀, hk₀eq, hother, hzero, z, ?_⟩
  rw [key, hsum, hz]
  ring

end Skein
