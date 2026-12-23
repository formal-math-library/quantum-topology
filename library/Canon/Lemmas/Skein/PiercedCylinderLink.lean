/-
A framed link and the band around a solid cylinder that one of its components runs through.
-/
import Canon.Lemmas.Skein.BandLoopLinking
import Canon.Lemmas.Skein.PiercedCylinder

/-!
# A framed link and a band around one of its components

Let a framed link `X₀` of Euclidean 3-space be made of a framed link `Y` and one more component,
swept out by a family `u` of one band, and let `Ψ` be a continuous injective map of the solid
cylinder `D × [-1, 1]` whose side `∂D × [-1, 1]` misses `X₀` and whose inside misses `Y`, so
that only the component `u` may run through the cylinder.  If the boundary circle `ζ ↦ Ψ (ζ, 1)`
of the side has an odd linking number with the edge of `u`, then a framed link made of `X₀` and
the side of the cylinder has one component more than `X₀`, and its total self-linking number
modulo `4` is that of `X₀` plus `2`.

* `Skein.FramedLink.numComponents_selfLinking_piercedCylinderUnion_of_annulus`: the statement,
  with the loop taken from any parametrisation of the side by an annulus.
* `Skein.FramedLink.numComponents_selfLinking_piercedCylinderUnion`: the statement.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open GaussLinking

/-- **Adding the band around a solid cylinder that one component runs through, the side as an
annulus.**  Let the framed link `X₀` of Euclidean 3-space be the union of a framed link `Y` and a
disjoint band, swept out by a family `u` of one band.  Let `Ψ` be a continuous injective map of
the solid cylinder `D × [-1, 1]` whose side `∂D × [-1, 1]` misses `X₀` and whose inside
`(D ∖ ∂D) × [-1, 1]` misses `Y`.  Let the image of the side be the image of a continuous
injective map `β` of the annulus `Circle × [-1, 1]`, and let its boundary circle `ζ ↦ β (ζ, 1)`,
a loop `ℓ` in the complement of the edge `x ↦ u 0 (x / 2π, 1)` of the band, have an odd linking
number with that edge.  Then a framed link `X₁` made of `X₀` and the image of the side has one
component more than `X₀`, and its total self-linking number modulo `4` is that of `X₀`
plus `2`. -/
theorem FramedLink.numComponents_selfLinking_piercedCylinderUnion_of_annulus
    {X₀ X₁ Y : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (hΨc : ContinuousOn Ψ solidCylinder)
    (hΨi : InjOn Ψ solidCylinder) {u : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u)
    (hX₀ : (X₀ : Set (EuclideanSpace ℝ (Fin 3))) = (Y : Set _) ∪ bandSet u)
    (hYu : Disjoint (Y : Set (EuclideanSpace ℝ (Fin 3))) (bandSet u))
    (hin : Disjoint (Ψ '' (Metric.ball 0 1 ×ˢ Icc (-1) 1))
      (Y : Set (EuclideanSpace ℝ (Fin 3))))
    (hside : Disjoint (Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1))
      (X₀ : Set (EuclideanSpace ℝ (Fin 3))))
    (hX₁ : (X₁ : Set (EuclideanSpace ℝ (Fin 3))) =
      (X₀ : Set _) ∪ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1))
    (β : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3))) (hβ : Function.Injective β)
    (hr : range β = Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1))
    (ℓ : C(Circle, ↥(range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ))
    (hℓ : ∀ ζ : Circle, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) =
      β (ζ, ⟨1, by constructor <;> norm_num⟩))
    (hodd : Odd (Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ)) :
    X₁.numComponentsB = X₀.numComponentsB + 1 ∧ X₁.selfLinking = X₀.selfLinking + 2 := by
  have hsub : Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ solidCylinder :=
    prod_mono Metric.sphere_subset_closedBall subset_rfl
  have hBclosed : IsClosed (Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1)) :=
    (((isCompact_sphere (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn
      (hΨc.mono hsub)).isClosed
  obtain ⟨n, b, hb, hL⟩ := X₀.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := X₁.exists_bands
  have hL0 : (X₀ : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b := hL
  have hL0' : (X₁ : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b' := hL'
  obtain ⟨hn, k₀, hk₀, hother, hzero, w, hw⟩ :=
    exists_int_totalLinkingIntegral_piercedCylinderUnion hb hb' hΨc hΨi (hL0 ▸ hside)
      (by rw [← hL0', hX₁, hL0])
  refine ⟨by rw [FramedLink.numComponents_eq hb' hL0', FramedLink.numComponents_eq hb hL0, hn], ?_⟩
  -- the band of `b'` that is the band `u`
  have hu0 : bandSet u = band u 0 := by
    rw [bandSet_eq_iUnion]
    ext x
    rw [mem_iUnion, Fin.exists_fin_one]
  have hUconn : IsConnected (bandSet u) := hu0 ▸ hu.isConnected_band 0
  have hUclosed : IsClosed (bandSet u) := hu0 ▸ (hu.isCompact_band 0).isClosed
  have hUX₀ : bandSet u ⊆ (X₀ : Set (EuclideanSpace ℝ (Fin 3))) := hX₀ ▸ subset_union_right
  have hYclosed : IsClosed (Y : Set (EuclideanSpace ℝ (Fin 3))) := by
    obtain ⟨m, c, hc, hY⟩ := Y.exists_bands
    have hY0 : (Y : Set (EuclideanSpace ℝ (Fin 3))) = bandSet c := hY
    rw [hY0, bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hc.isCompact_band i).isClosed
  obtain ⟨j₀, hj₀, hrest⟩ := hb'.exists_band_eq_of_isConnected hUconn hUclosed
    (hYclosed.union hBclosed)
    (disjoint_union_right.2 ⟨hYu.symm, (hside.mono_right hUX₀).symm⟩)
    (by rw [← hL0', hX₁, hX₀, union_right_comm])
  have hkj : k₀ ≠ j₀ := by
    rintro rfl
    obtain ⟨x, hx⟩ := hUconn.nonempty
    exact disjoint_left.1 hside (hk₀.subset (hj₀.superset hx)) (hUX₀ hx)
  -- the bands of `Y` stay outside the cylinder: only the band `u` is linked with its side
  have hsum : ∑ k ∈ Finset.univ.erase k₀,
      gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' k 0) =
        gaussLinking 1 (edgeCurve b' k₀ 0) (edgeCurve b' j₀ 0) := by
    refine Finset.sum_eq_single j₀ (fun k hk hkj' => ?_)
      (fun h => absurd (Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ _⟩) h)
    have hk : k ≠ k₀ := Finset.ne_of_mem_erase hk
    have hkY : band b' k ⊆ (Y : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx =>
      (hrest k hkj' hx).resolve_right fun hxB =>
        disjoint_left.1 hside hxB (hL0 ▸ hother k hk hx)
    exact hzero k hk (hin.mono_right hkY).symm
  obtain ⟨ε, hε, hlink⟩ := hb'.exists_gaussLinking_core_eq_loopLinking hkj hu
    (hu0.symm.trans hj₀.symm) β hβ (hr.trans hk₀.symm) ℓ hℓ
  -- the total linking integrals
  obtain ⟨z, hz⟩ := hb.exists_int_totalLinkingIntegral
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨q, hq⟩ : ∃ q : ℤ, z + 2 * (ε *
      Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ) + 4 * w =
        z + 2 + 4 * q := by
    rcases hε with rfl | rfl
    · exact ⟨m + w, by rw [hm]; ring⟩
    · exact ⟨w - m - 1, by rw [hm]; ring⟩
  have hz' : totalLinkingIntegral b' = 4 * Real.pi * ((z + 2 + 4 * q : ℤ) : ℝ) := by
    rw [← hq, hw, hsum, hlink, hz]
    push_cast
    ring
  rw [X₀.selfLinking_eq hb hL0 hz, X₁.selfLinking_eq hb' hL0' hz']
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, add_zero]

/-- **Adding the band around a solid cylinder that one component runs through.**  Let the
framed link `X₀` of Euclidean 3-space be the union of a framed link `Y` and a disjoint band,
swept out by a family `u` of one band.  Let `Ψ` be a continuous injective map of the solid
cylinder `D × [-1, 1]` whose side `∂D × [-1, 1]` misses `X₀` and whose inside
`(D ∖ ∂D) × [-1, 1]` misses `Y`, and let the boundary circle `ζ ↦ Ψ (ζ, 1)` of the side, a loop
`ℓ` in the complement of the edge `x ↦ u 0 (x / 2π, 1)` of the band, have an odd linking number
with that edge.  Then a framed link `X₁` made of `X₀` and the image of the side has one
component more than `X₀`, and its total self-linking number modulo `4` is that of `X₀`
plus `2`. -/
theorem FramedLink.numComponents_selfLinking_piercedCylinderUnion
    {X₀ X₁ Y : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (hΨc : ContinuousOn Ψ solidCylinder)
    (hΨi : InjOn Ψ solidCylinder) {u : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u)
    (hX₀ : (X₀ : Set (EuclideanSpace ℝ (Fin 3))) = (Y : Set _) ∪ bandSet u)
    (hYu : Disjoint (Y : Set (EuclideanSpace ℝ (Fin 3))) (bandSet u))
    (hin : Disjoint (Ψ '' (Metric.ball 0 1 ×ˢ Icc (-1) 1))
      (Y : Set (EuclideanSpace ℝ (Fin 3))))
    (hside : Disjoint (Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1))
      (X₀ : Set (EuclideanSpace ℝ (Fin 3))))
    (hX₁ : (X₁ : Set (EuclideanSpace ℝ (Fin 3))) =
      (X₀ : Set _) ∪ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1))
    (ℓ : C(Circle, ↥(range fun x : ℝ => u 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ))
    (hℓ : ∀ ζ : Circle, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) = Ψ ((ζ : ℂ), 1))
    (hodd : Odd (Knot.loopLinking hu.contDiff_edge_two_pi hu.periodic_edge_two_pi ℓ)) :
    X₁.numComponentsB = X₀.numComponentsB + 1 ∧ X₁.selfLinking = X₀.selfLinking + 2 := by
  have hsub : Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ solidCylinder :=
    prod_mono Metric.sphere_subset_closedBall subset_rfl
  -- the side of the cylinder as an embedded annulus
  have hmem : ∀ p : Circle × Icc (-1 : ℝ) 1,
      ((p.1 : ℂ), (p.2 : ℝ)) ∈ Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p =>
    ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe p.1), p.2.2⟩
  let β : C(Circle × Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun p => Ψ ((p.1 : ℂ), (p.2 : ℝ)), hΨc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun p => hsub (hmem p)⟩
  have hβ : Function.Injective β := fun p q hpq => by
    have h := hΨi (hsub (hmem p)) (hsub (hmem q)) hpq
    exact Prod.ext (Circle.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hr : range β = Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨p, rfl⟩
      exact ⟨_, hmem p, rfl⟩
    · rintro x ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      exact ⟨(⟨z, hz⟩, ⟨t, ht⟩), rfl⟩
  exact FramedLink.numComponents_selfLinking_piercedCylinderUnion_of_annulus hΨc hΨi hu hX₀ hYu
    hin hside hX₁ β hβ hr ℓ hℓ hodd

end Skein
