import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.TubeEnd
import Canon.Lemmas.Hyperbolic.PeripheralAnnuli

/-!
# Peripheral elements of a punctured surface

The proof calls an element of the fundamental group of an end of a tubed surface peripheral when it
is, up to a path, a loop in the disc about one of the punctures.  The official peripheral subgroups
are carried by the punctured closed discs that are closed in the surface without all the punctures
and the foot of the tube, and their elements are the peripheral elements of the end and the loops
round the foot.
-/

noncomputable section

open Set Metric Function Topology Canon
open Path.Homotopic.Quotient renaming mk → qmk

namespace Published3.Links.PeripheralLoops

section Loops

variable {X : Type*} [TopologicalSpace X]

theorem pi1Image_eq {W : Set X} {x₀ : X} (a : W) (γ : Path x₀ (a : X)) :
    CharacterVariety.pi1Image W a γ = FundamentalGroup.peripheralSubgroupB W a γ.symm := by
  have key : ∀ g, (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm g =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm g := fun g => by
    have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply γ.symm g
    rw [Path.symm_symm] at h
    rw [MulEquiv.symm_apply_eq, h]
  ext c
  rw [FundamentalGroup.mem_peripheralSubgroup_iff]
  exact exists_congr fun l => by rw [← key]; rfl

/-- An element fixes a piece of a set when it lies in a subgroup carried by the set. -/
theorem exists_smul_eq_iff {x₀ : X} {W : Set X} {c : FundamentalGroup X x₀} :
    (∃ v : Piece x₀ W, c • v = v) ↔
      ∃ (a : W) (γ : Path (a : X) x₀), c ∈ FundamentalGroup.peripheralSubgroupB W a γ := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, hx, q, rfl⟩ := v.exists_of
    induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
    exact ⟨⟨x, hx⟩, γ.symm, pi1Image_eq ⟨x, hx⟩ γ ▸ (Piece.smul_mk_eq_iff c hx γ).1 hv⟩
  · rintro ⟨a, γ, h⟩
    refine ⟨Piece.of a.2 (qmk γ.symm), (Piece.smul_mk_eq_iff c a.2 γ.symm).2 ?_⟩
    rw [pi1Image_eq]
    exact (Path.symm_symm γ).symm ▸ h

end Loops

/-- The elements of the official peripheral subgroups of an end are its peripheral elements and the
loops round the foot. -/
theorem exists_mem_isPeripheralSubgroup_iff {T : ClosedOrientedManifold 2} {Q : Set T.carrier}
    {y₀ : (Qᶜ : Set T.carrier)} (E : CyclicSurgery.TubeEnd y₀) (c : E.group) :
    (∃ π, Hyperbolic.IsPeripheralSubgroup E.base π ∧ c ∈ π) ↔
      c ∈ E.peripheral ∨ ∃ v : Piece E.base (Subtype.val ⁻¹' range (E.disc E.foot) :
        Set ((insert E.foot E.punctures)ᶜ : Set E.surface.carrier)), c • v = v := by
  have hdis : (insert E.foot E.punctures).PairwiseDisjoint fun p => range (E.disc p) :=
    fun p hp q hq => E.disjoint_disc p hp q hq
  have key : (∃ p ∈ insert E.foot E.punctures, ∃ v : Piece E.base (Subtype.val ⁻¹'
      range (E.disc p) : Set ((insert E.foot E.punctures)ᶜ : Set E.surface.carrier)), c • v = v) ↔
      c ∈ E.peripheral ∨ ∃ v : Piece E.base (Subtype.val ⁻¹' range (E.disc E.foot) :
        Set ((insert E.foot E.punctures)ᶜ : Set E.surface.carrier)), c • v = v := by
    rw [exists_mem_insert, or_comm]
    rfl
  rw [← key]
  constructor
  · rintro ⟨π, hπ, hc⟩
    obtain ⟨a, γ, rfl⟩ := (Hyperbolic.isPeripheralSubgroup_iff_exists_annulus
      E.isOpenEmbedding_disc E.disc_zero hdis).1 hπ
    obtain ⟨p, hp, ha⟩ := mem_iUnion₂.1 a.2
    exact ⟨p, hp, exists_smul_eq_iff.2 ⟨⟨a, ha⟩, γ,
      (Hyperbolic.peripheralSubgroup_annulus E.isOpenEmbedding_disc hdis hp ha γ).ge hc⟩⟩
  · rintro ⟨p, hp, v, hv⟩
    obtain ⟨⟨a, ha⟩, γ, hc⟩ := exists_smul_eq_iff.1 ⟨v, hv⟩
    exact ⟨_, (Hyperbolic.isPeripheralSubgroup_iff_exists_annulus E.isOpenEmbedding_disc
      E.disc_zero hdis).2 ⟨⟨a, mem_biUnion hp ha⟩, γ, rfl⟩,
      (Hyperbolic.peripheralSubgroup_annulus E.isOpenEmbedding_disc hdis hp ha γ).le hc⟩

end Published3.Links.PeripheralLoops
