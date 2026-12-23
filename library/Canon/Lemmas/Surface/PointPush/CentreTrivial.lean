/-
The fundamental group of a surface of negative Euler characteristic has trivial centre.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Surface.LoneBandModel
import Canon.Lemmas.Surface.PlanarHomotopy
import Canon.Lemmas.Surface.StandardGroup
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Canon.Lemmas.Surface.TorusType

/-!
# The centre of the fundamental group of a surface

A surface of type `(g, b, n)` is homotopy equivalent to any surface of type `(g, b', n')` with
`b + n = b' + n'`.  If `b + n = 0` it has the group of the closed surface of genus `g`, and
otherwise the group of a disc with `2 g + b + n - 1` bands, which is free.  When
`2 < 2 g + b + n`, that is, when the Euler characteristic is negative, both have trivial centre.

## Main results

* `Surface.IsOfType.center_fundamentalGroup_eq_bot`.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

/-- A group isomorphic to one with trivial centre has trivial centre. -/
theorem center_eq_bot_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : Subgroup.center H = ⊥) : Subgroup.center G = ⊥ := by
  refine eq_bot_iff.2 fun z hz => ?_
  have he : e z ∈ Subgroup.center H := Subgroup.mem_center_iff.2 fun w => by
    obtain ⟨u, rfl⟩ := e.surjective w
    rw [← map_mul, Subgroup.mem_center_iff.1 hz u, map_mul]
  rw [h, Subgroup.mem_bot] at he
  exact Subgroup.mem_bot.2 (e.injective (he.trans (map_one e).symm))

/-- The disc with `2 g` crossed bands and `n` lone bands has a fundamental group with trivial
centre, if there are at least two bands. -/
theorem center_fundamentalGroup_loneCarrier_eq_bot {g n : ℕ} (h : 2 ≤ 2 * g + n)
    {a₀ : ℂ × ℝ} (ha₀ : a₀ ∈ range BandModel.disc) :
    Subgroup.center
      (FundamentalGroup ↥(BandModel.loneCarrier g n) ⟨a₀, mem_union_left _ ha₀⟩) = ⊥ := by
  obtain ⟨ψ, -⟩ := FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands
    (isCompact_range BandModel.disc.continuous) BandModel.isSimplyConnected_range_disc
    (BandModel.loneBand g n) (BandModel.injective_loneBand g n)
    (fun _ _ hne => BandModel.disjoint_range_loneBand g n hne)
    (BandModel.range_loneBand_inter_range_disc g n) ha₀
  have : Nontrivial ((Fin g ⊕ Fin g) ⊕ Fin n) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  exact center_eq_bot_of_mulEquiv ψ FreeGroup.center_eq_bot

/-- The fundamental group, at any point, of a surface of type `(g, b, n)` with `2 < 2 g + b + n`
has trivial centre. -/
theorem IsOfType.center_fundamentalGroup_eq_bot {S : Type*} [TopologicalSpace S] {g b n : ℕ}
    (h : IsOfType S g b n) (hχ : 2 < 2 * g + b + n) (x : S) :
    Subgroup.center (FundamentalGroup S x) = ⊥ := by
  by_cases h0 : b + n = 0
  · have hT : IsOfType (standard g) g 0 0 :=
      isOfType_of_homeomorph_standard (Homeomorph.refl _)
    obtain ⟨f⟩ := h.nonempty_homotopyEquiv hT h0
    obtain ⟨e⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (f x)
    exact center_eq_bot_of_mulEquiv ((FundamentalGroup.mulEquivOfHomotopyEquiv f x).trans e)
      (center_surfaceRelator_eq_bot (by omega))
  · obtain ⟨m, hm⟩ : ∃ m, b + n = m + 1 := ⟨b + n - 1, by omega⟩
    have hT : IsOfType ↥(BandModel.loneCarrier g m) g (m + 1) 0 :=
      (BandModel.isMarked_loneCarrier_outerChain (by omega)).isOfType
    obtain ⟨f⟩ := h.nonempty_homotopyEquiv hT hm
    have : PathConnectedSpace ↥(BandModel.loneCarrier g m) :=
      isPathConnected_iff_pathConnectedSpace.1 (BandModel.isPathConnected_loneCarrier g m)
    have h0 : BandModel.disc ⟨0, by simp⟩ ∈ range BandModel.disc := mem_range_self _
    exact center_eq_bot_of_mulEquiv ((FundamentalGroup.mulEquivOfHomotopyEquiv f x).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (f x)
          ⟨_, mem_union_left _ h0⟩))
      (center_fundamentalGroup_loneCarrier_eq_bot (by omega) h0)

end Surface
