/-
Separation of the boundary groups of a piece that is not virtually boundary.
-/
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.Knot.Menasco.CommutingEdges
import Canon.Manifold3.TorusDecomposition.Proofs.Commensurable
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.HakenBoundary

/-!
# Boundary groups outside the exceptional case

Let no boundary group of a toral piece have finite index.  If two peripheral subgroups are
commensurable then the path between their points is homotopic to one of the boundary, so the
points lie in one component and the subgroups are equal.  In particular a peripheral subgroup is
its own normaliser.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_path_boundary_of_relIndex_ne_zero`
* `NormalSurfaces.TorusUniqueness.joined_and_eq_of_relIndex_ne_zero`
* `NormalSurfaces.TorusUniqueness.joined_and_eq_of_peripheralSubgroupB_le`
* `NormalSurfaces.TorusUniqueness.mem_peripheralSubgroupB_of_map_conj_eq`

This file contains auxiliary lemmas only.
-/

open Set Function Topology
open FundamentalGroup (peripheralSubgroupB fundamentalGroupMulEquivOfPath)
open Path.Homotopic (Quotient)

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- Outside the exceptional case, if the boundary group at `a`, moved along `l`, meets the one at
`c` in finite index, then `l` is homotopic to a path of the boundary. -/
theorem exists_path_boundary_of_relIndex_ne_zero (hX : IsToralPiece X)
    (hnv : ¬ IsVirtuallyBoundary X) {a c : Canon.manifoldBoundary 3 X} (l : Path (a : X) c)
    (h : (((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 X, X)) a).range).map
          (fundamentalGroupMulEquivOfPath l).toMonoidHom).relIndex
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 X, X)) c).range ≠ 0) :
    ∃ η : Path a c, (η.map continuous_subtype_val).Homotopic l := by
  have := hX.compactSpace
  have := hX.connectedSpace
  let ι : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let K := ((FundamentalGroup.map ι a).range.map
    (fundamentalGroupMulEquivOfPath l).toMonoidHom).comap (FundamentalGroup.map ι c)
  have : K.FiniteIndex := ⟨by rwa [Subgroup.index_comap]⟩
  by_contra hno
  refine hnv ⟨a, (TorusFamily.finiteIndex_range_of_commensurable_boundary_groups
    hX.isOrientableManifold.1
    (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
      hX.boundary_nonempty) IsEmbedding.subtypeVal Subtype.range_val (ι := ι) (a := a) (c := c)
    (hX.isPi1Injective a) (.mk l) (fun η hη => ?_) K fun β hβ => ?_).1⟩
  · induction η using Path.Homotopic.Quotient.ind with | mk r => ?_
    exact hno ⟨r, Path.Homotopic.Quotient.exact hη⟩
  · obtain ⟨_, ⟨α, rfl⟩, hα⟩ := hβ
    exact ⟨α, trans_eq_trans_of_conj l hα⟩

/-- Outside the exceptional case, commensurable peripheral subgroups come from one component of
the boundary and are equal. -/
theorem joined_and_eq_of_relIndex_ne_zero (hX : IsToralPiece X) (hnv : ¬ IsVirtuallyBoundary X)
    {A : Set X} (hA : A = Canon.manifoldBoundary 3 X) {x : X} {a c : A} (γ : Path (a : X) x)
    (γ' : Path (c : X) x)
    (h : (peripheralSubgroupB A a γ).relIndex (peripheralSubgroupB A c γ') ≠ 0) :
    Joined a c ∧ peripheralSubgroupB A a γ = peripheralSubgroupB A c γ' := by
  subst hA
  let ι : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let l : Path (a : X) c := γ.trans γ'.symm
  have hl : γ.Homotopic (l.trans γ') := Path.Homotopic.Quotient.eq.1 <| by
    simp only [l, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hP : peripheralSubgroupB (Canon.manifoldBoundary 3 X) a γ =
      ((FundamentalGroup.map ι a).range.map
      (fundamentalGroupMulEquivOfPath l).toMonoidHom).map
        (fundamentalGroupMulEquivOfPath γ').toMonoidHom := by
    rw [FundamentalGroup.peripheralSubgroup_congrB (Canon.manifoldBoundary 3 X) a hl,
      FundamentalGroup.peripheralSubgroup_trans]
    rfl
  rw [hP] at h
  change (Subgroup.map _ _).relIndex (Subgroup.map _ _) ≠ 0 at h
  rw [Subgroup.relIndex_map_map_of_injective _ _
    (fundamentalGroupMulEquivOfPath γ').injective] at h
  obtain ⟨η, hη⟩ := exists_path_boundary_of_relIndex_ne_zero hX hnv l h
  refine ⟨⟨η⟩, ?_⟩
  rw [FundamentalGroup.peripheralSubgroup_congrB (Canon.manifoldBoundary 3 X) a
      (hl.trans (hη.symm.hcomp (Path.Homotopic.refl γ'))),
    FundamentalGroup.peripheralSubgroup_path_in]

/-- A peripheral subgroup of a toral piece is free abelian of rank two. -/
theorem IsToralPiece.nonempty_mulEquiv_peripheralSubgroupB (hX : IsToralPiece X) {A : Set X}
    (hA : A = Canon.manifoldBoundary 3 X) {x : X} (a : A) (γ : Path (a : X) x) :
    Nonempty (peripheralSubgroupB A a γ ≃* Multiplicative (ℤ × ℤ)) := by
  subst hA
  obtain ⟨f⟩ := hX.nonempty_mulEquiv a
  exact ⟨(((MonoidHom.ofInjective (hX.isPi1Injective a)).trans
    ((FundamentalGroup.map _ a).range.equivMapOfInjective _
      (fundamentalGroupMulEquivOfPath γ).injective)).symm).trans f⟩

/-- Outside the exceptional case, nested peripheral subgroups come from one component of the
boundary and are equal. -/
theorem joined_and_eq_of_peripheralSubgroupB_le (hX : IsToralPiece X)
    (hnv : ¬ IsVirtuallyBoundary X) {A : Set X} (hA : A = Canon.manifoldBoundary 3 X) {x : X}
    {a c : A} (γ : Path (a : X) x) (γ' : Path (c : X) x)
    (h : peripheralSubgroupB A a γ ≤ peripheralSubgroupB A c γ') :
    Joined a c ∧ peripheralSubgroupB A a γ = peripheralSubgroupB A c γ' := by
  obtain ⟨e⟩ := hX.nonempty_mulEquiv_peripheralSubgroupB hA a γ
  obtain ⟨e'⟩ := hX.nonempty_mulEquiv_peripheralSubgroupB hA c γ'
  exact joined_and_eq_of_relIndex_ne_zero hX hnv hA γ γ'
    (Subgroup.relIndex_ne_zero_of_mulEquiv_prod_int h e e')

/-- Outside the exceptional case, an element that normalises a peripheral subgroup belongs to
it. -/
theorem mem_peripheralSubgroupB_of_map_conj_eq (hX : IsToralPiece X)
    (hnv : ¬ IsVirtuallyBoundary X) {A : Set X} (hA : A = Canon.manifoldBoundary 3 X) {x : X}
    {a : A} (γ : Path (a : X) x) {g : FundamentalGroup X x}
    (hg : (peripheralSubgroupB A a γ).map (MulAut.conj g).toMonoidHom =
      peripheralSubgroupB A a γ) :
    g ∈ peripheralSubgroupB A a γ := by
  subst hA
  induction g using Path.Homotopic.Quotient.ind with | mk w => ?_
  let l : Path (a : X) a := γ.trans (w.trans γ.symm)
  have hl : (γ.trans w).Homotopic (l.trans γ) := Path.Homotopic.Quotient.eq.1 <| by
    simp only [l, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  let ι : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have h0 : ((FundamentalGroup.map ι a).range.map
      (fundamentalGroupMulEquivOfPath l).toMonoidHom).map
        (fundamentalGroupMulEquivOfPath γ).toMonoidHom =
      (FundamentalGroup.map ι a).range.map (fundamentalGroupMulEquivOfPath γ).toMonoidHom := by
    change _ = peripheralSubgroupB (Canon.manifoldBoundary 3 X) a γ
    rw [← hg, show (MulAut.conj _).toMonoidHom =
      (MulAut.conj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w))).toMonoidHom from rfl,
      ← FundamentalGroup.peripheralSubgroup_trans_loop,
      FundamentalGroup.peripheralSubgroup_congrB (Canon.manifoldBoundary 3 X) a hl,
      FundamentalGroup.peripheralSubgroup_trans]
    rfl
  have h1 := Subgroup.map_injective (fundamentalGroupMulEquivOfPath γ).injective h0
  obtain ⟨η, hη⟩ := exists_path_boundary_of_relIndex_ne_zero hX hnv l
    (by rw [h1, Subgroup.relIndex_self]; exact one_ne_zero)
  refine (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop
    (Canon.manifoldBoundary 3 X) a γ _).2 ⟨η, ?_⟩
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.eq.2 hη]
  simp only [l, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk γ).symm, Path.Homotopic.Quotient.refl_trans]

end NormalSurfaces.TorusUniqueness
