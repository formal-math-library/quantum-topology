/-
A toral piece with a normal cyclic subgroup has a bordered group with it on the fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Star
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Commutative
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.KleinSlope
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalSeifert
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceGroup

/-!
# The bordered group of a normal cyclic subgroup

A class of infinite order that spans a normal subgroup and fixes all planes of a toral piece is,
up to powers, the fibre of a fibration of the piece: the fibre alone fixes two planes unless the
piece is small, and a small piece has a fibration along any such class.  A commutative group is
that of the annulus, where an automorphism puts the class on the fibre.

## Main results

* `LowDimensionalTopology.Chambers.exists_borderedGroup_of_normal`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece manifoldBoundary)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Fibred
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary)
open NormalSurfaces.TorusFamily (IsOrbitClass)

namespace LowDimensionalTopology.Chambers

variable {X : Type} [TopologicalSpace X] (hX : IsToralPiece X) (x₀ : X)
include hX

/-- **A class fixing all planes is commensurable with the fibre of some fibration**, when the group
is not commutative. -/
theorem exists_orbitClass_of_normal {c : FundamentalGroup X x₀} (hc : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal) (hW : ∀ w : Piece x₀ (manifoldBoundary 3 X), c • w = w)
    (hne : ∃ a b : FundamentalGroup X x₀, ¬ Commute a b) :
    ∃ (S : Manifold3.SeifertFibration X) (t : FundamentalGroup X x₀) (i j : ℤ),
      IsOrbitClass S t ∧ i ≠ 0 ∧ j ≠ 0 ∧ c ^ i = t ^ j := by
  by_cases hvb : IsVirtuallyBoundary X
  swap
  · obtain ⟨S⟩ := nonempty_seifertFibration_of_normal hX x₀ c hc hn hW
    obtain ⟨t, ht, htf⟩ := exists_isFibreElement hX S x₀
    obtain ⟨u, w, huw⟩ := exists_ne_planes hX x₀
    obtain ⟨k, hk, j, e⟩ := exists_pow_eq_of_two_planes hX hvb htf huw (hW u) (hW w)
    refine ⟨S, t, k, j, ht, by exact_mod_cast hk.ne', fun hj => hc ?_, by rwa [zpow_natCast]⟩
    rw [hj, zpow_zero] at e
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, e⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨z, hz⟩ := hX.boundary_nonempty
  let γ : Path x₀ z := PathConnectedSpace.somePath _ _
  set Φ := fundamentalGroupMulEquivOfPath γ
  have hinf : ¬ IsOfFinOrder (Φ c) := fun h =>
    hc (Φ.symm_apply_apply c ▸ Φ.symm.toMonoidHom.isOfFinOrder h)
  have hconj : ∀ g, g * Φ c * g⁻¹ = Φ c ∨ g * Φ c * g⁻¹ = (Φ c)⁻¹ := fun g => by
    obtain ⟨g, rfl⟩ := Φ.surjective g
    simp only [← map_inv, ← map_mul, Φ.injective.eq_iff]
    obtain ⟨k, hk⟩ := hn.conj_mem c (Subgroup.mem_zpowers c) g
    obtain ⟨l, hl⟩ := hn.conj_mem c (Subgroup.mem_zpowers c) g⁻¹
    simp only [inv_inv] at hk hl
    have h1 : c ^ (k * l) = c ^ (1 : ℤ) := by
      rw [zpow_mul, hk, conj_zpow, hl, zpow_one]
      group
    rcases Int.eq_one_or_neg_one_of_mul_eq_one
      ((injective_zpow_iff_not_isOfFinOrder.2 hc) h1) with rfl | rfl
    · exact .inl (by rw [← hk, zpow_one])
    · exact .inr (by rw [← hk, zpow_neg_one])
  obtain ⟨S, h, i, j, hh, hi, hj, e⟩ := exists_seifertFibration_of_normal_plane hX
    (TorusTheorem.manifold3_isOrientableManifold hX) hvb ⟨z, hz⟩
    (by
      obtain ⟨a, b, hab⟩ := hne
      exact ⟨Φ a, Φ b, fun h => hab (Φ.injective (by rw [map_mul, map_mul, h.eq]))⟩) hinf
    (TorusTheorem.mem_range_of_smul_eq ⟨z, hz⟩ γ (hW _)) hconj
  refine ⟨S, Φ.symm h, i, j, ?_, hi, hj, Φ.injective ?_⟩
  · have : T2Space X := S.isOrientableManifold.t2Space
    have := hh.mulEquivOfPath γ.symm
    rwa [show fundamentalGroupMulEquivOfPath γ.symm h = Φ.symm h from
      (congrArg _ (Φ.apply_symm_apply h).symm).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply γ _)] at this
  · rw [map_zpow, map_zpow, MulEquiv.apply_symm_apply, ← e]

/-- **A normal cyclic subgroup fixing all planes lies on the fibre of a bordered group.** -/
theorem exists_borderedGroup_of_normal {c : FundamentalGroup X x₀} (hc : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal) (hW : ∀ w : Piece x₀ (manifoldBoundary 3 X), c • w = w) :
    ∃ (ε : Bool) (g r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
      (φ : Fin n → C(Circle × Circle, X)) (e : FundamentalGroup X x₀ ≃* BorderedGroup ε g n α β),
      0 < n ∧ (ε = false → g ≠ 0) ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      (∀ i, IsClosedEmbedding (φ i)) ∧
      (Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) ∧
      ⋃ i, range (φ i) = manifoldBoundary 3 X ∧
      (∀ i, ∃ p : Path (φ i (1, 1)) x₀,
        (FundamentalGroup.map (φ i) (1, 1)).range.map
          (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
            peripheralSubgroup i) ∧
      ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ e c ^ i = fibre ^ j := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  by_cases hcomm : ∀ a b : FundamentalGroup X x₀, Commute a b
  · obtain ⟨S⟩ := nonempty_seifertFibration_of_normal hX x₀ c hc hn hW
    obtain ⟨ε, g, r, n, α, β, φ, e, hn0, hg, hα, hco, hφ, hd, hcov, -, -, hper⟩ :=
      exists_borderedGroup hX S x₀
    have hce : ∀ a b : BorderedGroup ε g n α β, Commute a b := fun a b => by
      simpa using (hcomm (e.symm a) (e.symm b)).map e
    obtain ⟨u, -, -⟩ := exists_ne_planes hX x₀
    obtain ⟨E⟩ := TorusTheorem.nonempty_stabilizer_equiv hX u
    set a := E.symm (.ofAdd (1, 0))
    set b := E.symm (.ofAdd (0, 1))
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_annulus_of_commute hn0 hα hg hce (a := e a) (b := e b)
      fun m k h => by
        rw [← map_zpow, ← map_zpow, ← map_mul, ← map_one e, e.injective.eq_iff,
          ← SubgroupClass.coe_zpow, ← SubgroupClass.coe_zpow, ← Subgroup.coe_mul,
          OneMemClass.coe_eq_one] at h
        have h1 := congrArg (fun q => (E q).toAdd) h
        simpa [a, b, Prod.ext_iff] using h1
    have htop : ∀ (i : Fin 2) x, x ∈ (peripheralSubgroup i :
        Subgroup (BorderedGroup true 0 2 α β)) := mem_peripheralSubgroup_of_annulus
    obtain ⟨A, j, hj, hA⟩ := exists_automorphism_to_fibre hce (htop 0) (x := e c)
      fun h => hc (e.injective (h.trans (map_one e).symm) ▸ IsOfFinOrder.one)
    refine ⟨true, 0, 0, 2, α, β, φ, e.trans A, two_pos, hg, hα, hco, hφ, hd,
      hcov.trans hM.boundary_eq_other, fun i => ?_, 1, j, one_ne_zero, hj,
      (zpow_one _).trans hA⟩
    obtain ⟨p, hp⟩ := hper i
    refine ⟨p, ?_⟩
    have h2 : (peripheralSubgroup i : Subgroup (BorderedGroup true 0 2 α β)) = ⊤ :=
      (Subgroup.eq_top_iff' _).2 (htop i)
    rw [show ((e.trans A).toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
      A.toMonoidHom.comp (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom)
        from rfl, ← Subgroup.map_map, hp, h2, Subgroup.map_top_of_surjective _ A.surjective]
  push Not at hcomm
  obtain ⟨S, t, i, j, ht, hi, hj, hit⟩ := exists_orbitClass_of_normal hX x₀ hc hn hW hcomm
  obtain ⟨ε, g, r, n, α, β, φ, e, hn0, hg, hα, hco, hφ, hd, hcov, -, horb, hper⟩ :=
    exists_borderedGroup hX S x₀
  refine ⟨ε, g, r, n, α, β, φ, e, hn0, hg, hα, hco, hφ, hd, hcov.trans hM.boundary_eq_other,
    hper, i, ?_⟩
  rw [← map_zpow, hit, map_zpow]
  rcases horb t ht with h | h
  · exact ⟨j, hi, hj, by rw [h]⟩
  · exact ⟨-j, hi, neg_ne_zero.2 hj, by rw [h, inv_zpow, zpow_neg]⟩

end LowDimensionalTopology.Chambers
