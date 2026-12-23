import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cohomology of the base of Milnor's universal bundle

Let `G` be a group with a topology, `E G` its infinite join and `B G` the orbit space.

* `MilnorJoin.pathConnectedSpace_base`: the space `B G` is path connected, so `H^0(B G; F) = F`
  (`MilnorJoin.nonempty_addEquiv_cohomology_zero`).
* `MilnorJoin.contractibleSpace_base`: for a trivial group the projection `E G → B G` is a
  homeomorphism, so `B G` is contractible and its cohomology vanishes in positive degrees.
* `MilnorJoin.isQuotientCoveringMap_proj`: for a discrete group the projection is a covering map
  with group `G`; hence the fundamental group of `B G` is `G`
  (`MilnorJoin.nonempty_mulEquiv_fundamentalGroup_base`) and `H^1(B G; F)` is the group of
  homomorphisms `G → F` (`MilnorJoin.nonempty_addEquiv_cohomology_one`).
* The first cohomology of `E G` vanishes, and the zeroth cohomology of a discrete space is the
  group of all functions on it.
-/

open AlgebraicTopology

universe u v

namespace MilnorJoin

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The base of Milnor's universal bundle is path connected: it is a quotient of the infinite
join, which is contractible. -/
instance pathConnectedSpace_base : PathConnectedSpace (Base G) :=
  surjective_proj.pathConnectedSpace continuous_proj

/-- The zeroth cohomology of the base of Milnor's universal bundle is the group of
coefficients. -/
theorem nonempty_addEquiv_cohomology_zero (F : Type v) [AddCommGroup F] :
    Nonempty (singularCohomologyB ℤ (Base G) F 0 ≃+ F) :=
  ⟨(singularCohomologyZeroEquivOfPathConnected ℤ (Base G) F).toAddEquiv⟩

/-- The first cohomology of Milnor's infinite join vanishes: the join is contractible. -/
theorem subsingleton_cohomology_point_one (F : Type v) [AddCommGroup F] :
    Subsingleton (singularCohomologyB ℤ (Point G) F 1) :=
  subsingleton_singularCohomology_one ℤ (Point G) F

/-- For a trivial group the projection of Milnor's universal bundle is a homeomorphism. -/
noncomputable def projHomeomorph [Subsingleton G] : Point G ≃ₜ Base G where
  toFun := proj G
  invFun := Quotient.lift id fun x y h => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact (congrArg (· • y) (Subsingleton.elim g 1)).trans (one_smul G y)
  left_inv _ := rfl
  right_inv b := by
    induction b using Quotient.inductionOn with
    | _ x => rfl
  continuous_toFun := continuous_proj
  continuous_invFun := continuous_id.quotient_lift _

/-- The base of Milnor's universal bundle of a trivial group is contractible. -/
instance contractibleSpace_base [Subsingleton G] : ContractibleSpace (Base G) :=
  (projHomeomorph G).symm.contractibleSpace

/-- The cohomology of the base of Milnor's universal bundle of a trivial group vanishes in
positive degrees. -/
theorem subsingleton_cohomology_of_subsingleton [Subsingleton G] (F : Type v) [AddCommGroup F]
    {k : ℕ} (hk : k ≠ 0) : Subsingleton (singularCohomologyB ℤ (Base G) F k) :=
  subsingleton_singularCohomology_of_contractibleSpace ℤ (Base G) F hk

/-- For a discrete group `G` the projection of Milnor's universal bundle is a covering map, the
quotient by the free and properly discontinuous action of `G` on the infinite join. -/
theorem isQuotientCoveringMap_proj [DiscreteTopology G] : IsQuotientCoveringMap (proj G) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit := proj_eq_proj_iff.trans MulAction.mem_orbit_iff.symm
  disjoint e := by
    obtain ⟨i, hi⟩ := exists_weight_ne_zero e
    refine ⟨{x | x.weight i ≠ 0 ∧ x.coord i ∈ ({e.coord i} : Set G)},
      (isOpen_coord_mem i (isOpen_discrete _)).mem_nhds ⟨hi, rfl⟩, fun g hg => ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hgx⟩ := hg
    have h1 : (g • x).coord i = g * x.coord i := smul_coord_of_ne hx.1 g
    have h2 : (g • x).coord i = e.coord i := hgx.2
    have h3 : x.coord i = e.coord i := hx.2
    rw [h1, h3] at h2
    exact mul_eq_right.1 h2

/-- The fundamental group of the base of Milnor's universal bundle of a discrete group `G` is
isomorphic to `G`. -/
theorem nonempty_mulEquiv_fundamentalGroup_base [DiscreteTopology G] (b : Base G) :
    Nonempty (FundamentalGroup (Base G) b ≃* G) := by
  obtain ⟨e, he⟩ := surjective_proj b
  exact ⟨((isQuotientCoveringMap_proj G).fundamentalGroupEquiv ⟨e, he⟩).trans
    (MulEquiv.inv' G).symm⟩

/-- The first cohomology of the base of Milnor's universal bundle of a discrete group `G` is the
group of the homomorphisms from `G` to the group of coefficients. -/
theorem nonempty_addEquiv_cohomology_one [DiscreteTopology G] (F : Type v) [AddCommGroup F] :
    Nonempty (singularCohomologyB ℤ (Base G) F 1 ≃+ (Additive G →+ F)) := by
  obtain ⟨b⟩ : Nonempty (Base G) := ⟨proj G (vertex 1)⟩
  obtain ⟨φ⟩ := nonempty_mulEquiv_fundamentalGroup_base G b
  exact ⟨(singularCohomologyOneEquivHom ℤ (Base G) F b).toAddEquiv.trans
    (MulEquiv.toAdditive φ).addMonoidHomCongrLeft⟩

end MilnorJoin

namespace AlgebraicTopology

/-- The zeroth cohomology of a discrete space is the group of all functions on the space with
values in the group of coefficients. -/
theorem nonempty_addEquiv_cohomology_zero_of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] (F : Type v) [AddCommGroup F] :
    Nonempty (singularCohomologyB ℤ X F 0 ≃+ (X → F)) := by
  refine ⟨(singularCohomologyZeroEquivFun ℤ X F fun x y h => ?_).toAddEquiv⟩
  obtain ⟨γ⟩ := h
  have hs : (Set.range γ).Subsingleton := (isPreconnected_range γ.continuous).subsingleton
  have h0 := hs ⟨0, rfl⟩ ⟨1, rfl⟩
  rwa [γ.source, γ.target] at h0

end AlgebraicTopology
