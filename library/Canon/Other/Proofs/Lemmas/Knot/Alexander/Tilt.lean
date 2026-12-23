import Canon.Other.Proofs.Lemmas.Knot.Alexander.Supports

/-!
# The tilt of a piece within a slab

Radial pushes with disjoint supports at all circles of a piece within a slab make up one
diffeomorphism, which tilts the vertical collars of the piece towards its region.

## Main definitions

* `Canon.Alexander.Slicing.SlabShear.Tilt`

## Main results

* `Canon.Alexander.Slicing.SlabShear.exists_tilt`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing.SlabShear

variable {S : Set (ℂ × ℝ)} {D : Slicing S} {T : Set (ℂ × ℝ)}

/-- The choices making up a tilt of a piece whose outer circle is the unit circle. -/
structure Tilt (P : D.SlabShear T) (O : Fin D.numCircles) where
  borders_outer : D.Borders T O
  image_outer : ∀ y, P.image O y = y
  region_subset : P.region ⊆ ball 0 1
  /-- The thickness of the supports. -/
  κ : ℝ
  /-- The size of the pushes. -/
  ε : ℝ
  κ_pos : 0 < κ
  κ_lt : 3 * κ < 1 / 2
  ε_pos : 0 < ε
  ε_lt : ε < 1
  /-- The heights up to which the models reach. -/
  reach : Fin D.numCircles → ℝ
  reach_lt : ∀ j, D.Borders T j → reach j < freezeStep D.width (3 * D.width / 4)
  model : ∀ j, D.Borders T j → P.IsModel j (D.outward O j) (reach j) (3 * κ)
  /-- The push at a circle, in the coordinates there. -/
  push : Fin D.numCircles → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)
  push_apply : ∀ j q, push j q =
    ((1 + ε * D.amount O j q.2 * D.cutoff O j κ_pos q.1) • q.1, q.2)
  push_abs : ∀ j y t, |ε * D.amount O j t * D.cutoff O j κ_pos y| < 1
  push_deriv : ∀ j y t, 0 < 1 + ε * D.amount O j t * D.cutoff O j κ_pos y +
      ε * D.amount O j t * fderiv ℝ (D.cutoff O j κ_pos) y y ∧
    fderiv ℝ (push j).symm (push j (y, t)) (0, 1) =
      ((-(ε * deriv (D.amount O j) t * D.cutoff O j κ_pos y) /
        (1 + ε * D.amount O j t * D.cutoff O j κ_pos y +
          ε * D.amount O j t * fderiv ℝ (D.cutoff O j κ_pos) y y)) • y, 1)
  supports_disjoint : ∀ j k, D.Borders T j → D.Borders T k → j ≠ k →
    Disjoint (P.image j '' D.supportShape O j (3 * κ)) (P.image k '' D.supportShape O k (3 * κ))
  support_subset : ∀ j, D.Borders T j → j ≠ O →
    P.image j '' D.supportShape O j (3 * κ) ⊆ ball 0 1
  /-- A point of the region outside the supports. -/
  base : ℂ
  base_mem : base ∈ P.region
  base_notMem : ∀ j, D.Borders T j → base ∉ P.image j '' D.supportShape O j (3 * κ)
  /-- The pushes put together. -/
  total : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)
  total_near : ∀ j, D.Borders T j → ∀ q, q.1 ∈ P.image j '' D.supportShape O j (3 * κ) →
    total q = P.frame j (push j ((P.frame j).symm q))
  total_far : ∀ q : ℂ × ℝ,
    (∀ j, D.Borders T j → q.1 ∉ P.image j '' D.supportShape O j (2 * κ)) → total q = q

/-- Every piece within a slab, with its outer circle the unit circle, has a tilt. -/
theorem exists_tilt {P : D.SlabShear T} {O : Fin D.numCircles} (hO : D.Borders T O)
    (hid : ∀ y, P.image O y = y) (hball : P.region ⊆ ball 0 1) : Nonempty (Tilt P O) := by
  classical
  have ha : P.Around O := fun x hx => ⟨x, hball hx, hid x⟩
  set b : ℝ := freezeStep D.width (3 * D.width / 4)
  have hb : 0 < b := freezeStep_pos D.width_pos (by linarith [D.width_pos])
  have hmod : ∀ j, ∃ ι, D.Borders T j →
      ι < b ∧ ∀ᶠ κ in 𝓝[>] (0 : ℝ), P.IsModel j (D.outward O j) ι κ := fun j => by
    by_cases hj : D.Borders T j
    · obtain ⟨s, ι, hs, hι, hιb, hev⟩ := P.exists_model hj (half_pos hb)
      refine ⟨ι, fun _ => ⟨by linarith, ?_⟩⟩
      obtain ⟨κ, hκ, hκ0 : 0 < κ⟩ := (hev.and self_mem_nhdsWithin).exists
      have h := P.around_iff hj hs hκ0 hκ
      have he : D.outward O j = s := by
        rcases eq_or_ne j O with rfl | hjO
        · rw [outward, if_pos rfl, h.1 ha]
        · rw [outward, if_neg hjO]
          exact (hs.resolve_right fun e => around_unique hO ha hj hjO (h.2 e)).symm
      rwa [he]
    · exact ⟨0, fun h => absurd h hj⟩
  choose ι hι using hmod
  obtain ⟨x₀, hx₀⟩ := P.isConnected_region.nonempty
  have h3 : Tendsto (fun κ : ℝ => 3 * κ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      exact mul_pos (show (0 : ℝ) < 3 by norm_num) hκ
  obtain ⟨κ, hκm, hκs, hκ0, hκ1⟩ : ∃ κ : ℝ, (∀ j, D.Borders T j →
      P.IsModel j (D.outward O j) (ι j) (3 * κ)) ∧ ((∀ j k, D.Borders T j → D.Borders T k → j ≠ k →
        Disjoint (P.image j '' D.supportShape O j (3 * κ))
          (P.image k '' D.supportShape O k (3 * κ))) ∧
      ∀ j, D.Borders T j → x₀ ∉ P.image j '' D.supportShape O j (3 * κ) ∧
        (j ≠ O → P.image j '' D.supportShape O j (3 * κ) ⊆ ball 0 1)) ∧
      0 < κ ∧ 3 * κ < 1 / 2 := by
    have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ j, D.Borders T j →
        P.IsModel j (D.outward O j) (ι j) (3 * κ) := eventually_all.2 fun j => by
      by_cases hj : D.Borders T j
      · filter_upwards [h3.eventually (hι j hj).2] with κ hκ _
        exact hκ
      · exact Eventually.of_forall fun _ h => absurd h hj
    have h4 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioo (0 : ℝ) (1 / 6) := Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨κ, h1, h2, h4⟩ :=
      (h1.and ((h3.eventually (eventually_supports hO hid hball hx₀)).and h4)).exists
    exact ⟨κ, h1, h2, h4.1, by linarith [h4.2]⟩
  have hpush : ∀ j, ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      (∀ q, Φ q = ((1 + ε * D.amount O j q.2 * D.cutoff O j hκ0 q.1) • q.1, q.2)) ∧
      (∀ y t, |ε * D.amount O j t * D.cutoff O j hκ0 y| < 1) ∧
      ∀ y t, 0 < 1 + ε * D.amount O j t * D.cutoff O j hκ0 y +
          ε * D.amount O j t * fderiv ℝ (D.cutoff O j hκ0) y y ∧
        fderiv ℝ Φ.symm (Φ (y, t)) (0, 1) =
          ((-(ε * deriv (D.amount O j) t * D.cutoff O j hκ0 y) /
            (1 + ε * D.amount O j t * D.cutoff O j hκ0 y +
              ε * D.amount O j t * fderiv ℝ (D.cutoff O j hκ0) y y)) • y, 1) := fun j => by
    obtain ⟨B, hB⟩ := exists_amount_bound O j
    exact exists_radialPush (contDiff_amount O j) hB (contDiff_cutoff hκ0 O j)
      (hasCompactSupport_cutoff hκ0 (by linarith))
  obtain ⟨ε, hε, hε01⟩ := (((eventually_all.2 hpush).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  choose push hp1 hp2 hp3 using hε
  let Φ : {j // D.Borders T j} → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun j =>
    ((P.frame j.1).symm.trans (push j.1)).trans (P.frame j.1)
  let U : {j // D.Borders T j} → Set (ℂ × ℝ) := fun j =>
    Prod.fst ⁻¹' (P.image j.1 '' D.supportShape O j.1 (2 * κ))
  have hsub : ∀ j, P.image j '' D.supportShape O j (2 * κ) ⊆
      P.image j '' D.supportShape O j (3 * κ) := fun j =>
    image_mono (supportShape_mono (by linarith))
  have hfix : ∀ j, ∀ q ∉ U j, Φ j q = q := fun j q hq => by
    show P.frame j.1 (push j.1 ((P.frame j.1).symm q)) = q
    have hy : D.cutoff O j.1 hκ0 ((P.frame j.1).symm q).1 = 0 :=
      cutoff_eq_zero hκ0 (by linarith) fun h => hq ⟨_, h, (P.image j.1).apply_symm_apply _⟩
    rw [hp1, hy, mul_zero, add_zero, one_smul]
    exact (P.frame j.1).apply_symm_apply q
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_diffeomorph_disjoint Φ U (fun a b hab =>
    Disjoint.preimage _ ((hκs.1 a.1 b.1 a.2 b.2 fun e => hab (Subtype.ext e)).mono
      (hsub _) (hsub _))) hfix
  refine ⟨{
    borders_outer := hO
    image_outer := hid
    region_subset := hball
    κ := κ
    ε := ε
    κ_pos := hκ0
    κ_lt := hκ1
    ε_pos := hε01.1
    ε_lt := hε01.2
    reach := ι
    reach_lt := fun j hj => (hι j hj).1
    model := hκm
    push := push
    push_apply := hp1
    push_abs := hp2
    push_deriv := hp3
    supports_disjoint := hκs.1
    support_subset := fun j hj => (hκs.2 j hj).2
    base := x₀
    base_mem := hx₀
    base_notMem := fun j hj => (hκs.2 j hj).1
    total := Ψ
    total_near := fun j hj q hq => hΨ1 ⟨j, hj⟩ q fun k hk hm =>
      disjoint_left.1 (hκs.1 j k.1 hj k.2 fun e => hk (Subtype.ext e.symm)) hq (hsub _ hm)
    total_far := fun q hq => hΨ2 q fun k => hq k.1 k.2 }⟩

end Canon.Alexander.Slicing.SlabShear

end
