/-
The group of a proper part of a torus holds no group of a torus.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointComplementFree
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Tori do not go into proper parts of tori

A part of a torus missing a point, injective on fundamental groups, has a cyclic fundamental
group: it is free and commutative.  So the loops of an injective torus cannot all be carried
along one path into such a part.

## Main results

* `NormalSurfaces.TorusPosition.isCyclic_of_subset_torus`
* `NormalSurfaces.TorusPosition.not_exists_loops_into_part_of_torus`
-/

noncomputable section

open Set Function Topology Canon

namespace NormalSurfaces.TorusPosition

/-- A free commutative group is cyclic. -/
theorem isCyclic_of_isFreeGroup {G : Type*} [Group G] [IsFreeGroup G]
    (hG : ∀ a b : G, Commute a b) : IsCyclic G := by
  let e := IsFreeGroup.toFreeGroup G
  have : Subsingleton (IsFreeGroup.Generators G) := ⟨fun i j => by
    classical
    by_contra hij
    have h := congrArg FreeGroup.toWord
      ((hG (e.symm (.of i)) (e.symm (.of j))).map e.toMonoidHom).eq
    simp [FreeGroup.toWord_mul, FreeGroup.toWord_of, FreeGroup.reduce.cons, hij, Ne.symm hij] at h⟩
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators G) with h | ⟨⟨i⟩⟩
  · have : Subsingleton G := e.toEquiv.subsingleton
    exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  · let : Unique (IsFreeGroup.Generators G) := uniqueOfSubsingleton i
    exact isCyclic_of_surjective
      ((FreeGroup.mulEquivIntOfUnique (α := IsFreeGroup.Generators G)).symm.trans
        e.symm).toMonoidHom
      ((FreeGroup.mulEquivIntOfUnique (α := IsFreeGroup.Generators G)).symm.trans e.symm).surjective

/-- The lattice of the plane is not cyclic. -/
theorem not_isCyclic_lattice : ¬ IsCyclic (Multiplicative (ℤ × ℤ)) := fun h => by
  obtain ⟨g, hg⟩ := h.exists_generator
  obtain ⟨k, hk⟩ := hg (Multiplicative.ofAdd (1, 0))
  obtain ⟨m, hm⟩ := hg (Multiplicative.ofAdd (0, 1))
  have hk' := congrArg Multiplicative.toAdd hk
  have hm' := congrArg Multiplicative.toAdd hm
  simp only [toAdd_zpow, toAdd_ofAdd, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    at hk' hm'
  rcases mul_eq_zero.1 hk'.2 with h0 | h0
  · rw [h0] at hk'
    simp at hk'
  · rw [h0] at hm'
    simp at hm'

variable {X : Type*} [TopologicalSpace X]

/-- A part of a torus missing one of its points that is injective on fundamental groups has a
cyclic fundamental group. -/
theorem isCyclic_of_subset_torus {E K : Set X} (eE : E ≃ₜ Circle × Circle) (hKE : K ⊆ E)
    {p : X} (hp : p ∈ E \ K) (hK : IsPi1Injective K) (z : K) :
    IsCyclic (FundamentalGroup K z) := by
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have := eE.symm.compactSpace
  have : ConnectedSpace E := eE.symm.surjective.connectedSpace eE.symm.continuous
  have hint : manifoldInterior 2 E = univ := by
    rw [← image_manifoldInterior eE.symm, manifoldInterior_torus,
      image_univ_of_surjective eE.symm.surjective]
  have : SecondCountableTopology E := eE.isInducing.secondCountableTopology
  have : T2Space E := eE.isEmbedding.t2Space
  let j : C(K, (E \ {p} : Set X)) :=
    ⟨fun w => ⟨w, hKE w.2, fun h => hp.2 ((mem_singleton_iff.1 h) ▸ w.2)⟩, by fun_prop⟩
  let v : C((E \ {p} : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : Injective (FundamentalGroup.map j z) :=
    fundamentalGroup_map_injective_of_comp (g := v) (hK z)
  have hfree : IsFreeGroup (FundamentalGroup (E \ {p} : Set X) (j z)) :=
    isFreeGroup_diff_point (isCompact_iff_compactSpace.2 inferInstance)
      (isConnected_iff_connectedSpace.2 inferInstance)
      (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint)
      (manifoldBoundary_eq_empty_iff.2 hint) hp.1 (j z)
  have : IsFreeGroup (FundamentalGroup.map j z).range := subgroupIsFreeOfIsFree _
  -- the torus makes the group commutative
  have hcomm : ∀ a b : FundamentalGroup K z, Commute a b := fun a b => by
    obtain ⟨f⟩ := TorusUniqueness.nonempty_mulEquiv_torus (eE ⟨z, hKE z.2⟩)
    let jE : C(K, Circle × Circle) := ⟨fun w => eE ⟨w, hKE w.2⟩, by fun_prop⟩
    let vE : C(Circle × Circle, X) := ⟨fun w => eE.symm w, by fun_prop⟩
    have hjE : Injective (FundamentalGroup.map jE z) := by
      refine fundamentalGroup_map_injective_of_comp (g := vE) ?_
      have h : vE.comp jE = ⟨Subtype.val, continuous_subtype_val⟩ :=
        ContinuousMap.ext fun w => congrArg Subtype.val (eE.symm_apply_apply _)
      rw [h]
      exact hK z
    refine hjE (f.injective ?_)
    rw [map_mul, map_mul, map_mul, map_mul]
    exact mul_comm _ _
  have := isCyclic_of_isFreeGroup (G := (FundamentalGroup.map j z).range) (by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact Subtype.ext ((hcomm a b).map (FundamentalGroup.map j z)).eq)
  exact isCyclic_of_surjective (MonoidHom.ofInjective hj).symm.toMonoidHom
    (MonoidHom.ofInjective hj).symm.surjective

/-- The loops of an injective torus are not all carried along a path into an injective part of a
torus that misses one of its points. -/
theorem not_exists_loops_into_part_of_torus {A E K : Set X} (eA : A ≃ₜ Circle × Circle)
    (hA : IsPi1Injective A) (eE : E ≃ₜ Circle × Circle) (hKE : K ⊆ E) {p : X} (hp : p ∈ E \ K)
    (hK : IsPi1Injective K) {z s : X} (hz : z ∈ K) (hs : s ∈ A) :
    ¬ ∃ δ : Path z s, ∀ l : Path s s, (∀ t, l t ∈ A) → ∃ θ : Path z z,
      (∀ t, θ t ∈ K) ∧ ((δ.trans l).trans δ.symm).Homotopic θ := by
  rintro ⟨δ, hδ⟩
  let iK := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(K, X)) ⟨z, hz⟩
  let iA := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ⟨s, hs⟩
  let Φ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm).toMonoidHom.comp iA
  have := isCyclic_of_subset_torus eE hKE hp hK ⟨z, hz⟩
  have : IsCyclic iK.range := isCyclic_of_surjective iK.rangeRestrict iK.rangeRestrict_surjective
  have hle : Φ.range ≤ iK.range := by
    rintro _ ⟨a, rfl⟩
    induction a using Path.Homotopic.Quotient.ind with | mk l => ?_
    obtain ⟨θ, hθ, hh⟩ := hδ (l.map continuous_subtype_val) fun t => (l t).2
    let θ' : Path (⟨z, hz⟩ : K) ⟨z, hz⟩ :=
      ⟨⟨fun t => ⟨θ t, hθ t⟩, θ.continuous.subtype_mk _⟩, Subtype.ext θ.source,
        Subtype.ext θ.target⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk θ'), ?_⟩
    have h1 := Path.Homotopic.Quotient.eq.2 hh
    simp only [Path.Homotopic.Quotient.mk_trans] at h1
    calc iK (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk θ'))
        = Path.Homotopic.Quotient.mk θ := congrArg _ (Path.ext rfl)
      _ = _ := h1.symm
      _ = Path.Homotopic.Quotient.mk (δ.symm.symm.trans ((l.map continuous_subtype_val).trans
            δ.symm)) := by
          simp only [Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.trans_assoc]
  have : IsCyclic Φ.range := isCyclic_of_surjective
    (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom (Subgroup.subgroupOfEquivOfLe hle).surjective
  have hΦ : Injective Φ :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm).injective.comp (hA ⟨s, hs⟩)
  obtain ⟨f⟩ := TorusUniqueness.nonempty_mulEquiv_torus (eA ⟨s, hs⟩)
  obtain ⟨c⟩ := eA.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv ⟨s, hs⟩
  let g := ((MonoidHom.ofInjective hΦ).symm.trans c).trans f
  exact not_isCyclic_lattice (isCyclic_of_surjective g.toMonoidHom g.surjective)

end NormalSurfaces.TorusPosition

end
