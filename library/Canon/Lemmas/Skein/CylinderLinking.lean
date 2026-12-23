/-
The band around an embedded solid cylinder does not change the total linking of a framed link.
-/
import Canon.Lemmas.Skein.TrivialUnionLinking
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Analysis.GaussLinking.Similarity

/-!
# The total linking integral and the band around a solid cylinder

A closed curve that can be shrunk to a point in the complement of another closed curve is not
linked with it, even when the shrinking is only continuous: the Gauss linking integral is the
value of the linking homomorphism of the fundamental group of the complement.  This is applied to
a solid cylinder `D × [-1, 1]` that is embedded in Euclidean 3-space by a map which is only
continuous, as the cylinders over the closed discs around the marked points of a surface are.
The side `∂D × [-1, 1]` of such a cylinder, when it is a band of a framed link and the rest of
the link misses the cylinder, is an unknotted band without twist which is not linked with the
rest: adding it changes neither the total linking integral of a family of bands, up to multiples
of `16π`, nor the total self-linking number modulo `4`.

## Main results

* `Skein.gaussLinking_eq_zero_of_continuous_contraction`: a closed curve that contracts in the
  complement of another one has Gauss linking integral `0` with it.
* `Skein.gaussLinking_eq_zero_of_solidCylinder`: a curve on the side of an embedded solid
  cylinder is not linked with a curve that avoids the inside of the cylinder.
* `Skein.exists_int_totalLinkingIntegral_cylinderUnion`: the statement for families of bands.
* `Skein.FramedLink.numComponents_selfLinking_cylinderUnion`: the statement for framed links.
-/

open Set

open scoped unitInterval Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

/-- **A closed curve that can be contracted away from another one is not linked with it.**  Let
`c` and `γ` be closed continuously differentiable curves of period `1` in space, and let `F` be a
continuous family of closed curves `F (ρ, ·)`, `ρ ∈ [0, 1]`, none of which meets `c`, from a
constant curve at `ρ = 0` to `γ` at `ρ = 1`.  Then the Gauss linking integral of `c` and `γ`
vanishes.  The family need not be differentiable. -/
theorem gaussLinking_eq_zero_of_continuous_contraction {c γ : ℝ → ℝ × ℝ × ℝ}
    (hc : ContDiff ℝ 1 c) (hγ : ContDiff ℝ 1 γ) (hpc : Function.Periodic c 1)
    (hpγ : Function.Periodic γ 1) {F : I × I → ℝ × ℝ × ℝ} (hFc : Continuous F)
    (hF : ∀ ρ, F (ρ, 0) = F (ρ, 1))
    (hF1 : ∀ s : I, F (1, s) = γ s) (hF0 : ∀ s : I, F (0, s) = F (0, 0))
    (hne : ∀ p u, c u ≠ F p) : gaussLinking 1 c γ = 0 := by
  have hpi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  set K : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => ofCoords3 (c ((2 * Real.pi)⁻¹ * u)) with hKdef
  set γ' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => ofCoords3 (γ ((2 * Real.pi)⁻¹ * t)) with hγdef
  have hK : ContDiff ℝ 1 K := ofCoords3.contDiff.comp (hc.comp (contDiff_const.mul contDiff_id))
  have hγ' : ContDiff ℝ 1 γ' := ofCoords3.contDiff.comp (hγ.comp (contDiff_const.mul contDiff_id))
  have hp : Function.Periodic K (2 * Real.pi) := by
    intro u
    have e : (2 * Real.pi)⁻¹ * (u + 2 * Real.pi) = (2 * Real.pi)⁻¹ * u + 1 := by
      field_simp
    simp only [hKdef, e, hpc _]
  have hinj : Function.Injective ofCoords3 := fun p q h => by
    rw [← coords3_ofCoords3 p, ← coords3_ofCoords3 q, h]
  -- the family as a map into the complement of the first curve
  have hmem : ∀ p : I × I, ofCoords3 (F p) ∈ (range K)ᶜ := by
    rintro p ⟨u, hu⟩
    exact hne p _ (hinj hu)
  let G : C(I × I, ↥(range K)ᶜ) :=
    ⟨fun p => ⟨ofCoords3 (F p), hmem p⟩, (ofCoords3.continuous.comp hFc).subtype_mk _⟩
  have hG : ∀ ρ, G (ρ, 0) = G (ρ, 1) := fun ρ => Subtype.ext (congrArg ofCoords3 (hF ρ))
  let q : Path (G (1, 0)) (G (1, 0)) :=
    { toFun := fun t => G (1, t)
      continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := (hG 1).symm }
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap q
  have hnull : ℓ.Nullhomotopic := by
    refine ⟨G (0, 0), ContinuousMap.Homotopic.symm ?_⟩
    exact FundamentalGroup.homotopic_of_square G hG
      (γ₀ := ContinuousMap.const Circle (G (0, 0))) (γ₁ := ℓ)
      (fun t => (Subtype.ext (congrArg ofCoords3 (hF0 t))).symm) hℓ
  have hrefl := (FundamentalGroup.circleLoop_homotopic_refl_iff ℓ).2 hnull
  have hγI : ∀ x : ℝ, ∃ s : I, γ x = γ s := fun x =>
    ⟨⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, by
      have h := (hpγ.int_mul ⌊x⌋) (Int.fract x)
      rw [mul_one] at h
      rw [← h, Int.fract_add_floor]⟩
  have hne' : ∀ u t, K u ≠ γ' t := by
    intro u t h
    obtain ⟨s, hs⟩ := hγI ((2 * Real.pi)⁻¹ * t)
    exact hne (1, s) _ ((hinj h).trans (hs.trans (hF1 s).symm))
  have key := Knot.toAdd_linkingHom_mul hK hp hγ' hne' (FundamentalGroup.circleLoop ℓ)
    (fun s => by
      show ((ℓ (Circle.exp (2 * Real.pi * s)) : ↥(range K)ᶜ) : EuclideanSpace ℝ (Fin 3)) = _
      rw [hℓ s]
      show ofCoords3 (F (1, s)) = ofCoords3 (γ ((2 * Real.pi)⁻¹ * (2 * Real.pi * s)))
      rw [hF1 s, inv_mul_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0)])
  rw [Path.Homotopic.Quotient.eq.2 hrefl] at key
  have h1 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl (ℓ 1))) = 1 := rfl
  rw [h1, map_one, toAdd_one, Int.cast_zero, zero_mul] at key
  have h2 : Knot.linkingIntegral K γ' = gaussLinking 1 c γ := by
    unfold Knot.linkingIntegral
    simp only [hKdef, hγdef, coords3_ofCoords3]
    have h3 := gaussLinking_comp_mul_left hpi 1 c γ
    rwa [one_div, inv_inv] at h3
  rw [← h2, ← key]

/-- The solid cylinder `D × [-1, 1]` over the closed unit disc of `ℂ`. -/
def solidCylinder : Set (ℂ × ℝ) := Metric.closedBall 0 1 ×ˢ Icc (-1) 1

/-- **A curve on the side of an embedded solid cylinder is not linked with a curve that avoids
its interior.**  Let `Ψ` be a continuous injective map of the solid cylinder `D × [-1, 1]` into
space; it need not be differentiable.  Let `γ` be a closed continuously differentiable curve on
the image of the side `∂D × [-1, 1]`, and `c` a closed continuously differentiable curve which
misses `γ` and the image of `(D ∖ ∂D) × [-1, 1]`.  Then the Gauss linking integral of `c` and
`γ` vanishes: in the cylinder, `γ` shrinks to a point through curves that leave the side at
once. -/
theorem gaussLinking_eq_zero_of_solidCylinder {Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΨc : ContinuousOn Ψ solidCylinder) (hΨi : InjOn Ψ solidCylinder)
    {c γ : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ 1 c) (hγ : ContDiff ℝ 1 γ)
    (hpc : Function.Periodic c 1) (hpγ : Function.Periodic γ 1)
    (hγΨ : ∀ s, ofCoords3 (γ s) ∈ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1))
    (hcΨ : ∀ u, ofCoords3 (c u) ∉ Ψ '' (Metric.ball 0 1 ×ˢ Icc (-1) 1))
    (hne : ∀ u s, c u ≠ γ s) : gaussLinking 1 c γ = 0 := by
  have hcomp : CompactSpace solidCylinder :=
    isCompact_iff_compactSpace.1 ((isCompact_closedBall 0 1).prod isCompact_Icc)
  have hemb : Topology.IsEmbedding (solidCylinder.domRestrict Ψ) :=
    ((continuousOn_iff_continuous_domRestrict.1 hΨc).isClosedEmbedding
      (injOn_iff_injective.1 hΨi)).isEmbedding
  have hsub : Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ solidCylinder :=
    prod_mono Metric.sphere_subset_closedBall subset_rfl
  -- the curve read in the cylinder
  choose g hg hgΨ using hγΨ
  let g' : I → solidCylinder := fun s => ⟨g s, hsub (hg s)⟩
  have hg'c : Continuous g' := by
    rw [hemb.continuous_iff]
    have : (solidCylinder.domRestrict Ψ) ∘ g' = fun s : I => ofCoords3 (γ s) :=
      funext fun s => hgΨ s
    rw [this]
    exact ofCoords3.continuous.comp (hγ.continuous.comp continuous_subtype_val)
  have hsmul : ∀ (ρ : I) (x : ℂ × ℝ), x ∈ solidCylinder → (ρ : ℝ) • x ∈ solidCylinder := by
    rintro ρ ⟨z, h⟩ ⟨hz, hh⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      show ‖(ρ : ℝ) • z‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg ρ.2.1]
      exact mul_le_one₀ ρ.2.2 (norm_nonneg z) hz
    · show (ρ : ℝ) • h ∈ Icc (-1 : ℝ) 1
      rw [smul_eq_mul, mem_Icc, ← abs_le, abs_mul, abs_of_nonneg ρ.2.1]
      exact mul_le_one₀ ρ.2.2 (abs_nonneg h) (abs_le.2 hh)
  let G : I × I → solidCylinder := fun p =>
    ⟨(p.1 : ℝ) • (g' p.2 : ℂ × ℝ), hsmul p.1 _ (g' p.2).2⟩
  have hGc : Continuous G :=
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp (hg'c.comp continuous_snd))).subtype_mk _
  have h01 : g' 0 = g' 1 := by
    apply injOn_iff_injective.1 hΨi
    show Ψ (g 0) = Ψ (g 1)
    rw [hgΨ, hgΨ]
    have := hpγ 0
    rw [zero_add] at this
    simp [this]
  refine gaussLinking_eq_zero_of_continuous_contraction hc hγ hpc hpγ
    (F := fun p => coords3 (Ψ (G p)))
    (coords3.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hΨc).comp hGc))
    (fun ρ => ?_) (fun s => ?_) (fun s => ?_) ?_
  · show coords3 (Ψ ((ρ : ℝ) • (g' 0 : ℂ × ℝ))) = coords3 (Ψ ((ρ : ℝ) • (g' 1 : ℂ × ℝ)))
    rw [h01]
  · show coords3 (Ψ (((1 : I) : ℝ) • g s)) = γ s
    rw [Set.Icc.coe_one, one_smul, hgΨ, coords3_ofCoords3]
  · show coords3 (Ψ (((0 : I) : ℝ) • g s)) = coords3 (Ψ (((0 : I) : ℝ) • g 0))
    rw [Set.Icc.coe_zero, zero_smul, zero_smul]
  · rintro ⟨ρ, s⟩ u heq
    rcases eq_or_lt_of_le ρ.2.2 with h1 | h1
    · have hρ : ρ = 1 := Subtype.ext h1
      subst hρ
      refine hne u s ?_
      rw [heq]
      show coords3 (Ψ (((1 : I) : ℝ) • g s)) = γ s
      rw [Set.Icc.coe_one, one_smul, hgΨ, coords3_ofCoords3]
    · refine hcΨ u ⟨(ρ : ℝ) • g s, ?_, ?_⟩
      · obtain ⟨hz, hh⟩ := hg s
        rw [mem_sphere_zero_iff_norm] at hz
        refine ⟨?_, (hsmul ρ _ (hsub (hg s))).2⟩
        rw [Metric.mem_ball, dist_zero_right]
        show ‖(ρ : ℝ) • (g s).1‖ < 1
        rw [norm_smul, Real.norm_of_nonneg ρ.2.1, hz, mul_one]
        exact h1
      · rw [heq]
        show Ψ ((ρ : ℝ) • g s) = ofCoords3 (coords3 (Ψ ((ρ : ℝ) • g s)))
        rw [ofCoords3_coords3]

/-- A preconnected set covered by two disjoint closed sets lies in one of them. -/
theorem _root_.IsPreconnected.subset_or_subset_of_isClosed {X : Type*} [TopologicalSpace X]
    {s t t' : Set X} (hs : IsPreconnected s) (ht : IsClosed t) (ht' : IsClosed t')
    (hd : Disjoint t t') (hst : s ⊆ t ∪ t') : s ⊆ t ∨ s ⊆ t' := by
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨x, hxs, hxt⟩, ⟨y, hys, hyt'⟩⟩ := hcon
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 hs t t' ht ht' hst
    ⟨y, hys, (hst hys).resolve_right hyt'⟩ ⟨x, hxs, (hst hxs).resolve_left hxt⟩
  exact disjoint_left.1 hd hz.1 hz.2

/-- **Adding the band around an embedded solid cylinder.**  Let `b` be a family of bands in
Euclidean 3-space and `Ψ` a continuous injective map of the solid cylinder `D × [-1, 1]` whose
image misses the bands.  If a family of bands `b'` sweeps out the union of the bands of `b` and
the image of the side `∂D × [-1, 1]` of the cylinder, then `b'` has one band more than `b`, and
the total linking integrals of `b'` and `b` differ by an integer multiple of `16π`. -/
theorem exists_int_totalLinkingIntegral_cylinderUnion {n n' : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    {Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (hΨc : ContinuousOn Ψ solidCylinder)
    (hΨi : InjOn Ψ solidCylinder) (hdisj : Disjoint (Ψ '' solidCylinder) (bandSet b))
    (h : bandSet b' = bandSet b ∪ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1)) :
    n' = n + 1 ∧
      ∃ z : ℤ, totalLinkingIntegral b' = totalLinkingIntegral b + 16 * Real.pi * z := by
  set B : Set (EuclideanSpace ℝ (Fin 3)) := Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1) with hB
  have hsub : Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ solidCylinder :=
    prod_mono Metric.sphere_subset_closedBall subset_rfl
  have hBconn : IsConnected B :=
    ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)
      zero_le_one).prod (isConnected_Icc (by norm_num))).image Ψ (hΨc.mono hsub)
  have hBclosed : IsClosed B :=
    (((isCompact_sphere (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn
      (hΨc.mono hsub)).isClosed
  have hBdisj : Disjoint B (bandSet b) := hdisj.mono_left (image_mono hsub)
  have hbclosed : IsClosed (bandSet b) := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hb.isCompact_band i).isClosed
  have hband : ∀ k, band b' k ⊆ bandSet b' := fun k => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion (band b') k
  have hdich : ∀ k, band b' k ⊆ bandSet b ∨ band b' k ⊆ B := fun k =>
    (hb'.isConnected_band k).isPreconnected.subset_or_subset_of_isClosed hbclosed hBclosed
      hBdisj.symm ((hband k).trans h.subset)
  -- the band that sweeps out the side of the cylinder
  obtain ⟨y, hy⟩ := hBconn.nonempty
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, y ∈ band b' k₀ := by
    have hy' : y ∈ bandSet b' := h ▸ Or.inr hy
    rw [bandSet_eq_iUnion] at hy'
    exact mem_iUnion.1 hy'
  have hk₀B : band b' k₀ ⊆ B := (hdich k₀).resolve_left fun hc =>
    disjoint_left.1 hBdisj hy (hc hk₀)
  have hBk₀ : B ⊆ band b' k₀ := by
    have hcl : IsClosed (⋃ k ∈ {k | k ≠ k₀}, band b' k) :=
      (Set.toFinite _).isClosed_biUnion fun k _ => (hb'.isCompact_band k).isClosed
    have hcov : B ⊆ band b' k₀ ∪ ⋃ k ∈ {k | k ≠ k₀}, band b' k := by
      intro x hx
      have hx' : x ∈ bandSet b' := h ▸ Or.inr hx
      rw [bandSet_eq_iUnion] at hx'
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
      by_cases hkk : k = k₀
      · exact Or.inl (hkk ▸ hk)
      · exact Or.inr (mem_biUnion hkk hk)
    have hdj : Disjoint (band b' k₀) (⋃ k ∈ {k | k ≠ k₀}, band b' k) := by
      rw [disjoint_iUnion₂_right]
      exact fun k hk => hb'.pairwise_disjoint_band (Ne.symm hk)
    refine (hBconn.isPreconnected.subset_or_subset_of_isClosed (hb'.isCompact_band k₀).isClosed
      hcl hdj hcov).resolve_right fun hc => ?_
    exact disjoint_left.1 hdj hk₀ (hc hy)
  have hk₀eq : band b' k₀ = B := subset_antisymm hk₀B hBk₀
  have hother : ∀ k, k ≠ k₀ → band b' k ⊆ bandSet b := fun k hk =>
    (hdich k).resolve_right fun hc => by
      obtain ⟨x, hx⟩ := (hb'.isConnected_band k).nonempty
      exact disjoint_left.1 (hb'.pairwise_disjoint_band hk) hx (hBk₀ (hc hx))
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
  refine ⟨by rw [hm], ?_⟩
  -- no curve of the bands enters the inside of the cylinder
  have hnotball : ∀ (k : Fin (m + 1)) (t u : ℝ), |t| ≤ 1 →
      ofCoords3 (edgeCurve b' k t u) ∉ Ψ '' (Metric.ball 0 1 ×ˢ Icc (-1) 1) := by
    rintro k t u ht ⟨w, hw, hwe⟩
    rw [edgeCurve, ofCoords3_coords3] at hwe
    have hwS : w ∈ solidCylinder := prod_mono Metric.ball_subset_closedBall subset_rfl hw
    have hmemband : b' k (u, t) ∈ band b' k := ⟨(u, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    by_cases hk : k = k₀
    · rw [hk] at hmemband
      obtain ⟨w', hw', hwe'⟩ := hk₀B hmemband
      have hww : w = w' := hΨi hwS (hsub hw') (hwe.trans (by rw [hwe', hk]))
      have h1 : ‖w.1‖ < 1 := mem_ball_zero_iff.1 hw.1
      have h2 : ‖w'.1‖ = 1 := mem_sphere_zero_iff_norm.1 hw'.1
      rw [hww, h2] at h1
      exact lt_irrefl _ h1
    · exact disjoint_left.1 hdisj ⟨w, hwS, hwe⟩ (hother k hk hmemband)
  -- the curves of the new band are not linked with any other curve of the bands
  have hzero : ∀ (k : Fin (m + 1)) (t t' : ℝ), |t| ≤ 1 → |t'| ≤ 1 → (k ≠ k₀ ∨ t' ≠ t) →
      gaussLinking 1 (edgeCurve b' k t') (edgeCurve b' k₀ t) = 0 ∧
        gaussLinking 1 (edgeCurve b' k₀ t) (edgeCurve b' k t') = 0 := by
    intro k t t' ht ht' hkt
    have hc : ContDiff ℝ 1 (edgeCurve b' k t') :=
      hb'.contDiff_edgeCurve_apply k t' ENat.LEInfty.out
    have hγ : ContDiff ℝ 1 (edgeCurve b' k₀ t) :=
      hb'.contDiff_edgeCurve_apply k₀ t ENat.LEInfty.out
    have hne : ∀ u s, edgeCurve b' k t' u ≠ edgeCurve b' k₀ t s := fun u s =>
      hb'.edgeCurve_ne ht' ht hkt u s
    have h0 := gaussLinking_eq_zero_of_solidCylinder hΨc hΨi hc hγ
      (fun u => hb'.edgeCurve_add_one k t' u) (fun s => hb'.edgeCurve_add_one k₀ t s)
      (fun s => by
        rw [edgeCurve, ofCoords3_coords3]
        exact hk₀B ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩)
      (fun u => hnotball k t' u ht') hne
    exact ⟨h0, (gaussLinking_symm zero_le_one hγ hc fun s u => (hne u s).symm).trans h0⟩
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have h2 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have key : totalLinkingIntegral b' = totalLinkingIntegral b'' := by
    unfold totalLinkingIntegral
    rw [Fin.sum_univ_succAbove _ k₀, Fin.sum_univ_succAbove _ k₀,
      (hzero k₀ (-1) 1 h2 h1 (Or.inr (by norm_num))).1,
      Finset.sum_eq_zero (fun j _ => (hzero (k₀.succAbove j) 1 (-1) h1 h2
        (Or.inl (Fin.succAbove_ne k₀ j))).2), add_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succAbove _ k₀, (hzero (k₀.succAbove i) (-1) 1 h2 h1
      (Or.inl (Fin.succAbove_ne k₀ i))).1, zero_add]
    rfl
  rw [key]
  exact hb.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb'' hset

/-- **Adding the band around an embedded solid cylinder to a framed link.**  Let `L` be a framed
link of Euclidean 3-space and `Ψ` a continuous injective map of the solid cylinder `D × [-1, 1]`
whose image misses `L`.  A framed link `L'` made of `L` and the image of the side
`∂D × [-1, 1]` of the cylinder has one component more than `L` and the same total self-linking
number modulo `4`. -/
theorem FramedLink.numComponents_selfLinking_cylinderUnion
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (hΨc : ContinuousOn Ψ solidCylinder)
    (hΨi : InjOn Ψ solidCylinder)
    (hdisj : Disjoint (Ψ '' solidCylinder) (L : Set (EuclideanSpace ℝ (Fin 3))))
    (h : (L' : Set (EuclideanSpace ℝ (Fin 3))) =
      (L : Set _) ∪ Ψ '' (Metric.sphere 0 1 ×ˢ Icc (-1) 1)) :
    L'.numComponentsB = L.numComponentsB + 1 ∧ L'.selfLinking = L.selfLinking := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := L'.exists_bands
  have hL0 : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b := hL
  have hL0' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b' := hL'
  obtain ⟨hn, w, hw⟩ := exists_int_totalLinkingIntegral_cylinderUnion hb hb' hΨc hΨi
    (hL0 ▸ hdisj) (by rw [← hL0', h, hL0])
  refine ⟨by rw [FramedLink.numComponents_eq hb' hL0', FramedLink.numComponents_eq hb hL0, hn], ?_⟩
  obtain ⟨z, hz⟩ := hb.exists_int_totalLinkingIntegral
  have hz' : totalLinkingIntegral b' = 4 * Real.pi * ((z + 4 * w : ℤ) : ℝ) := by
    rw [hw, hz]
    push_cast
    ring
  rw [L.selfLinking_eq hb hL0 hz, L'.selfLinking_eq hb' hL0' hz']
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, add_zero]

end Skein
