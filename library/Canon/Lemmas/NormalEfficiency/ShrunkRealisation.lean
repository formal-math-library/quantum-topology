/-
Normal surfaces off the corners that are cut off from a triangulated space.
-/
import Canon.Lemmas.Checks.NormalSurface.Manifold
import Canon.Lemmas.FurtherTheory.Ptolemy.CoordinatePowers
import Canon.Lemmas.NormalEfficiency.TruncatedInclusion

/-!
# Realisations in a space with ideal vertices

Every vector of a normal surface is realised in the space glued from the whole tetrahedra.  A small
power of the barycentric coordinates moves the surface off the corners, so that it becomes a subset
of the triangulated space, whose tetrahedra are truncated.

## Main results

* `ComparisonTheorems.NormalEfficiency.eventually_power_lt`: a small power moves closed sets off the
  corners.
* `ComparisonTheorems.NormalEfficiency.exists_realisation`: every vector is realised in the triangulated
  space.
-/

open Set Topology Filter TuraevViro FurtherTheory NormalSurface

namespace ComparisonTheorems.NormalEfficiency

/-- **A small power moves a closed set off the corners**, if it contains none of them. -/
theorem eventually_power_lt {K : Set (stdSimplex ℝ (Fin 4))} (hK : IsClosed K)
    (hc : ∀ a, cornerPoint a ∉ K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ hr : 0 < r, ∀ x ∈ K, ∀ a, (power hr x : Fin 4 → ℝ) a < 2 / 3 := by
  have key : ∀ a : Fin 4, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ hr : 0 < r, ∀ x ∈ K,
      (power hr x : Fin 4 → ℝ) a < 2 / 3 := fun a => by
    obtain ⟨δ, hδ, hle⟩ := hK.isCompact.exists_forall_le'
      (f := fun x : stdSimplex ℝ (Fin 4) => 1 - (x : Fin 4 → ℝ) a) (a := 0)
      (continuous_const.sub ((continuous_apply a).comp continuous_subtype_val)).continuousOn
      fun x hx => by
        refine sub_pos.2 (lt_of_le_of_ne (coord_le_one x a) fun e => hc a ?_)
        rwa [← (eq_cornerPoint_iff a x).2 fun i hi => ?_]
        have h : x.1 i + x.1 a ≤ 1 := by
          rw [← x.2.2, ← Finset.sum_pair hi]
          exact Finset.sum_le_univ_sum_of_nonneg x.2.1
        exact le_antisymm (show x.1 i ≤ 0 by linarith [show x.1 a = 1 from e]) (x.2.1 i)
    have hδ3 : 0 < δ / 3 := by positivity
    have ht := (Real.continuousAt_const_rpow (b := 0) hδ3.ne').tendsto
    rw [Real.rpow_zero] at ht
    filter_upwards [nhdsWithin_le_nhds
      (ht.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))] with r hr' hr x hx
    obtain ⟨b, hba, hb⟩ : ∃ b ≠ a, δ / 3 ≤ x.1 b := by
      by_contra! h
      have hs : ∑ i, x.1 i = 1 := x.2.2
      have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.univ.erase a)
        (Finset.card_pos.1 (by simp)) fun b hb => h b (Finset.ne_of_mem_erase hb)
      have hx' : δ ≤ 1 - x.1 a := hle x hx
      simp at hlt
      linarith
    have h1 : x.1 a ^ r ≤ 1 :=
      Real.rpow_le_one (x.2.1 a) (coord_le_one x a) hr.le
    have h2 : (δ / 3) ^ r ≤ x.1 b ^ r := Real.rpow_le_rpow hδ3.le hb hr.le
    have h3 : x.1 b ^ r + x.1 a ^ r ≤ ∑ j, x.1 j ^ r := by
      rw [← Finset.sum_pair (f := fun j => x.1 j ^ r) hba]
      exact Finset.sum_le_univ_sum_of_nonneg fun i => Real.rpow_nonneg (x.2.1 i) r
    show x.1 a ^ r / ∑ j, x.1 j ^ r < 2 / 3
    rw [div_lt_iff₀ (sum_rpow_pos r x)]
    linarith
  filter_upwards [eventually_all.2 key] with r h hr x hx a using h a hr x hx

/-- A positive power of the coordinates as a homeomorphism of the tetrahedron. -/
noncomputable def powerSimplex {r : ℝ} (hr : 0 < r) :
    stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4) where
  toFun := power hr
  invFun := power (inv_pos.2 hr)
  left_inv := power_power hr (inv_pos.2 hr) (mul_inv_cancel₀ hr.ne')
  right_inv := power_power (inv_pos.2 hr) hr (inv_mul_cancel₀ hr.ne')
  continuous_toFun := (power hr).continuous
  continuous_invFun := (power (inv_pos.2 hr)).continuous

/-- It preserves the faces. -/
theorem isFacePreserving_powerSimplex {r : ℝ} (hr : 0 < r) : IsFacePreserving (powerSimplex hr) :=
  fun x a => by
    show x.1 a ^ r / ∑ j, x.1 j ^ r = 0 ↔ x.1 a = 0
    rw [div_eq_zero_iff, or_iff_left (sum_rpow_pos r x).ne', Real.rpow_eq_zero (x.2.1 a) hr.ne']

/-- The parts of a set move by the power of the coordinates. -/
theorem tetrahedronPart_image_powerHomeo {τ : Type*} (g : TetrahedralGluing τ) {r : ℝ} (hr : 0 < r)
    (S : Set g.space) (t : τ) :
    g.tetrahedronPart t (powerHomeo hr g '' S) = powerSimplex hr '' g.tetrahedronPart t S := by
  rw [← Homeomorph.preimage_symm, ← Homeomorph.preimage_symm]
  rfl

/-- Disjoint normal discs moved by a face-preserving homeomorphism are disjoint normal discs. -/
theorem isNormalPieces_image {A : Set (stdSimplex ℝ (Fin 4))} (hA : IsNormalPieces A)
    {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} (hφ : IsFacePreserving φ) :
    IsNormalPieces (φ '' A) := by
  obtain ⟨F, hfin, hdisj, hF, rfl⟩ := hA
  refine ⟨image φ '' F, hfin.image _, ?_, ?_, (image_sUnion ..).symm⟩
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hne
    exact disjoint_image_of_injective φ.injective (hdisj hD hE fun e => hne (e ▸ rfl))
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨ψ, c, hψ, hc, hneg, hpos, rfl⟩ := hF D hD
    exact ⟨ψ.trans φ, c, fun y a => (hφ _ a).trans (hψ y a), hc, hneg, hpos, by
      rw [image_image]; rfl⟩

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- **Every vector is realised in the triangulated space**: there is a closed surface in it that
consists of disjoint normal discs off the truncation triangles, in the given numbers. -/
theorem exists_realisation (hg : T.HasSamePairings g) (N : T.NormalSurface) :
    ∃ S : Set M, TopManifold.IsClosedManifold 2 S ∧ g.IsNormalSurface (inclusion hg '' S) ∧
      (∀ t, ∀ x ∈ g.tetrahedronPart t (inclusion hg '' S), ∀ a, (x : Fin 4 → ℝ) a < 2 / 3) ∧
        g.HasPieceCoordinates (inclusion hg '' S) N.pieceCoordinates := by
  obtain ⟨S, hS, hx, -⟩ := N.exists_isNormalSurface hg
  obtain ⟨r, h, hr⟩ := ((eventually_all.2 fun t : T.Tet => eventually_power_lt
    (NormalSurfaces.IsNormalPieces.isClosed (hS t)) fun a => hx.cornerPoint_notMem t a).and
      self_mem_nhdsWithin).exists
  have hpart := tetrahedronPart_image_powerHomeo g hr S
  have hlt : ∀ t, ∀ x ∈ g.tetrahedronPart t (powerHomeo hr g '' S), ∀ a,
      (x : Fin 4 → ℝ) a < 2 / 3 := fun t x hx => by
    rw [hpart t] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact h t hr y hy
  obtain ⟨S', hS'⟩ := exists_image_inclusion_eq hg fun t x hx a _ => (hlt t x hx a).le
  have hn : g.IsNormalSurface (powerHomeo hr g '' S) := fun t => by
    rw [hpart t]
    exact isNormalPieces_image (hS t) (isFacePreserving_powerSimplex hr)
  have hm := TetrahedralGluing.Checks.isClosedManifold_of_isNormalSurface hn
  rw [← hS'] at hm hn hlt
  refine ⟨S', hm.of_homeomorph
    ((isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage S').symm, hn, hlt, fun t => ?_⟩
  obtain ⟨D, hD, hd, hU⟩ := hx t
  refine ⟨fun p => powerSimplex hr '' D p, fun p => (hD p).image (isFacePreserving_powerSimplex hr),
    fun p q hpq => disjoint_image_of_injective (powerSimplex hr).injective (hd hpq), ?_⟩
  rw [hS', hpart t, hU, image_iUnion]

end ComparisonTheorems.NormalEfficiency
