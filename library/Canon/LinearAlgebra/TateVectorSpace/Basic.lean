import Canon.Topology.Algebra.Module.LinearlyCompact
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Topology.Algebra.Module.Equiv

open Topology TensorProduct

universe u v w

variable (k : Type u) [Field k]

section Bounded
variable {k} {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]

/-- A subspace `P` of a Tate space `V` is *bounded* if for every open subspace `U` there is a finite
set `S ⊆ V` with `P ⊆ U + span S`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, unnumbered (p. 143).
Catalogue: rt-def-bounded-subspace-tate-space. -/
def Submodule.IsBounded (P : Submodule k V) : Prop :=
  ∀ U : Submodule k V, IsOpen (U : Set V) → ∃ S : Finset V, P ≤ U ⊔ Submodule.span k S

/-- A *lattice* in a Tate space `V`: an open subspace which is linearly compact, i.e. (`V` being
complete) open and bounded.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 1.5.1 (p. 18).
Catalogue: rt-def-lattice. -/
def Submodule.IsTateLattice (L : Submodule k V) : Prop :=
  IsOpen (L : Set V) ∧ L.IsBounded

end Bounded

/-- A *Tate vector space*: a complete separated linearly topologised `k`-vector space with a basis
of neighbourhoods of `0` consisting of pairwise commensurable subspaces (`U ⊆ U' + span S`, `S`
finite, i.e. `dim U/(U ∩ U') < ∞`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, Definition (p. 142).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1, prose (p. 111).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 1.5.1 (p. 18).
Catalogue: rt-def-tate-vector-space. -/
class IsTateVectorSpace (V : Type v) [AddCommGroup V] [Module k V] [UniformSpace V]
    [IsUniformAddGroup V] : Prop extends IsCompleteLinearTopology k V where
  /-- A basis of neighbourhoods of `0` of pairwise commensurable subspaces. -/
  exists_hasBasis_commensurable : ∃ B : Set (Submodule k V),
    (𝓝 (0 : V)).HasBasis (· ∈ B) (fun U => (U : Set V)) ∧
      ∀ U ∈ B, ∀ U' ∈ B, ∃ S : Finset V, U ≤ U' ⊔ Submodule.span k S

section Coordinate
variable {I : Type w}

/-- Subsets `A, B ⊆ I` are *commensurable* if `A \ B` and `B \ A` are finite; the members of a fixed
commensurability class are the *semi-infinite* subsets.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
def Set.Commensurable (A B : Set I) : Prop :=
  (A \ B).Finite ∧ (B \ A).Finite

variable (I) in
/-- The coordinate Tate space `k((I, 𝒜))`, `𝒜` the class of `A₀`: the formal combinations
`∑ cᵢ eᵢ` (functions `I → k`) supported in some semi-infinite `A ∈ 𝒜`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
def coordinateTateSpace (A₀ : Set I) : Submodule k (I → k) where
  carrier := {f | ∃ A : Set I, A.Commensurable A₀ ∧ Function.support f ⊆ A}
  zero_mem' := ⟨A₀, ⟨by simp only [sdiff_self, Set.bot_eq_empty, Set.finite_empty],
    by simp only [sdiff_self, Set.bot_eq_empty, Set.finite_empty]⟩,
    by simp only [Function.support_zero, Set.empty_subset]⟩
  add_mem' := by
    rintro f g ⟨A, hA, hf⟩ ⟨B, hB, hg⟩
    refine ⟨A ∪ B, ⟨?_, hA.2.subset (Set.sdiff_subset_sdiff_right Set.subset_union_left)⟩,
      (Function.support_add f g).trans (Set.union_subset_union hf hg)⟩
    rw [Set.union_sdiff_distrib]
    exact hA.1.union hB.1
  smul_mem' c f := fun ⟨A, hA, hf⟩ => ⟨A, hA, (Function.support_const_smul_subset c f).trans hf⟩

variable (I) in
/-- The topological vector space `k((I, 𝒜))`: a type synonym for the submodule
`coordinateTateSpace k I A₀`, so that its topology is not in competition with the subtype topology
of the product `I → k` that Mathlib supplies when `k` is itself topologised (`k = ℂ`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
def CoordinateTateSpace (A₀ : Set I) : Type (max w u) := coordinateTateSpace k I A₀

/-- The vector space structure of `k((I, 𝒜))`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
instance CoordinateTateSpace.instAddCommGroup (A₀ : Set I) :
    AddCommGroup (CoordinateTateSpace k I A₀) :=
  inferInstanceAs (AddCommGroup (coordinateTateSpace k I A₀))

/-- The vector space structure of `k((I, 𝒜))`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
instance CoordinateTateSpace.instModule (A₀ : Set I) : Module k (CoordinateTateSpace k I A₀) :=
  inferInstanceAs (Module k (coordinateTateSpace k I A₀))

/-- The topology of `k((I, 𝒜))`: the subspaces `k[[A]]` of combinations supported in `A`, `A`
semi-infinite, form a basis of neighbourhoods of `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
instance CoordinateTateSpace.instTopologicalSpace (A₀ : Set I) :
    TopologicalSpace (CoordinateTateSpace k I A₀) :=
  Submodule.linearTopologyOf k fun L => ∃ A : Set I, A.Commensurable A₀ ∧
    ∀ f : coordinateTateSpace k I A₀, Function.support (f : I → k) ⊆ A → f ∈ L

/-- `k((I, 𝒜))` is a topological additive group.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
instance CoordinateTateSpace.instIsTopologicalAddGroup (A₀ : Set I) :
    IsTopologicalAddGroup (CoordinateTateSpace k I A₀) :=
  Submodule.isTopologicalAddGroup_linearTopologyOf k _

/-- The basis vector `eᵢ` of `k((I, 𝒜))` (supported in `A₀ ∪ {i}`, a semi-infinite subset).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
def CoordinateTateSpace.single [DecidableEq I] (A₀ : Set I) (i : I) :
    CoordinateTateSpace k I A₀ :=
  ⟨Pi.single i 1, insert i A₀, ⟨(Set.finite_singleton i).subset fun _ hx => hx.1.resolve_right hx.2,
    Set.finite_empty.subset fun _ hx => hx.2 (Or.inr hx.1)⟩,
    Pi.support_single_subset.trans (Set.singleton_subset_iff.2 (Set.mem_insert i A₀))⟩

/-- A *topological basis* of `V` indexed by `(I, 𝒜)`: a family `e : I → V` such that some
isomorphism of topological vector spaces `k((I, 𝒜)) ≅ V` sends each basis vector `eᵢ` to `e i`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, Example (coordinate Tate space) (p. 143).
Catalogue: rt-def-coordinate-tate-space-c-semi-infinite-subsets. -/
def Module.IsTateBasis [DecidableEq I] {V : Type v} [AddCommGroup V] [Module k V]
    [TopologicalSpace V] (A₀ : Set I) (e : I → V) : Prop :=
  ∃ φ : CoordinateTateSpace k I A₀ ≃L[k] V, ∀ i, φ (CoordinateTateSpace.single k A₀ i) = e i

end Coordinate

section Dual
variable (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- The topological dual `V*` of a Tate space: the continuous functionals (open kernel), with the
topology of `Module.TateDual.instTopologicalSpace`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
def Module.TateDual : Type (max u v) := Module.topDual k V

/-- The vector space structure of `V*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
instance Module.TateDual.instAddCommGroup : AddCommGroup (Module.TateDual k V) :=
  inferInstanceAs (AddCommGroup (Module.topDual k V))

/-- The vector space structure of `V*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
instance Module.TateDual.instModule : Module k (Module.TateDual k V) :=
  inferInstanceAs (Module k (Module.topDual k V))

/-- The topology of `V*`: the orthogonal complements `P^⊥` of the bounded subspaces `P ⊆ V` form a
basis of neighbourhoods of `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system
and Hecke eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
instance Module.TateDual.instTopologicalSpace : TopologicalSpace (Module.TateDual k V) :=
  Submodule.linearTopologyOf k fun L => ∃ P : Submodule k V, P.IsBounded ∧
    ∀ f : Module.topDual k V, (∀ v ∈ P, f.1 v = 0) → f ∈ L

/-- `V*` is a topological additive group.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
instance Module.TateDual.instIsTopologicalAddGroup : IsTopologicalAddGroup (Module.TateDual k V) :=
  Submodule.isTopologicalAddGroup_linearTopologyOf k _

/-- An element of `V*` is a function `V → k` (its underlying functional).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
instance Module.TateDual.instFunLike : FunLike (Module.TateDual k V) V k where
  coe f v := (show Module.topDual k V from f).1 v
  coe_injective _ _ h := Subtype.ext (LinearMap.ext (congrFun h))

/-- The elements of `V*` are linear functionals.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
instance Module.TateDual.instLinearMapClass : LinearMapClass (Module.TateDual k V) k V k where
  map_add f := (show Module.topDual k V from f).1.map_add
  map_smulₛₗ f := (show Module.topDual k V from f).1.map_smul

end Dual

section DefinitionObligations

/-- Obligation of `Module.TateDual.instIsLinearTopology`: `linearTopologyOf k P` is `k`-linear,
the open subspaces form a basis at `0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
private theorem Submodule.linearTopologyOf_isLinearTopology {M : Type w} [AddCommGroup M]
    [Module k M] (P : Submodule k M → Prop) :
    letI := Submodule.linearTopologyOf k P
    IsLinearTopology k M := by
  let _ := Submodule.linearTopologyOf k P
  have key : ∀ u : Set M, IsOpen u → ∀ a ∈ u,
      ∃ N : Submodule k M, IsOpen (N : Set M) ∧ ∀ x, x - a ∈ N → x ∈ u := by
    intro u hu
    induction hu with
    | basic s hs =>
      obtain ⟨L, hL, m, rfl⟩ := hs
      intro a ha
      refine ⟨L, TopologicalSpace.isOpen_generateFrom_of_mem ⟨L, hL, 0, by
        simp only [sub_zero]; rfl⟩, fun x hx => ?_⟩
      have := L.add_mem hx ha
      rwa [sub_add_sub_cancel] at this
    | univ =>
      exact fun a _ => ⟨⊤, by simp only [Submodule.top_coe, isOpen_univ], fun _ _ => trivial⟩
    | inter s t _ _ ihs iht =>
      rintro a ⟨has, hat⟩
      obtain ⟨N₁, h₁, hs₁⟩ := ihs a has
      obtain ⟨N₂, h₂, hs₂⟩ := iht a hat
      exact ⟨N₁ ⊓ N₂, h₁.inter h₂, fun x hx => ⟨hs₁ x hx.1, hs₂ x hx.2⟩⟩
    | sUnion S _ ih =>
      rintro a ⟨s, hs, has⟩
      obtain ⟨N, hN, hsub⟩ := ih s hs a has
      exact ⟨N, hN, fun x hx => ⟨s, hs, hsub x hx⟩⟩
  refine ⟨Filter.HasBasis.mk fun t =>
    ⟨fun ht => ?_, fun ⟨N, hN, hsub⟩ => Filter.mem_of_superset hN hsub⟩⟩
  obtain ⟨u, hut, hu, h0⟩ := mem_nhds_iff.1 ht
  obtain ⟨N, hN, hsub⟩ := key u hu 0 h0
  exact ⟨N, hN.mem_nhds N.zero_mem, fun x hx => hut (hsub x (by rwa [sub_zero]))⟩

end DefinitionObligations

section Dual
variable (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- The topology of `V*` is `k`-linear.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 4.2.13, unnumbered (p. 143).
Catalogue: rt-con-topological-dual-tate-vector-space. -/
instance Module.TateDual.instIsLinearTopology : IsLinearTopology k (Module.TateDual k V) :=
  Submodule.linearTopologyOf_isLinearTopology k _

end Dual

section Completed
variable (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V]
  (R : Type w) [CommRing R] [Algebra k R]

/-- The completed tensor product `V ⊗̂ R = lim_L (V/L) ⊗ R` over the lattices `L ⊆ V`: the
compatible families (written `R ⊗ (V/L)`), an `R`-module.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §1.5,
prose (pp. 18–19).
Catalogue: rt-con-completed-tensor-product-tate-vector-space-algebra. -/
def TensorProduct.completedTate :
    Submodule R (∀ L : {L : Submodule k V // L.IsTateLattice}, R ⊗[k] (V ⧸ L.1)) where
  carrier := {x | ∀ L L' : {L : Submodule k V // L.IsTateLattice}, ∀ h : L.1 ≤ L'.1,
    (Submodule.factor h).baseChange R (x L) = x L'}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy L L' h := by simp only [Pi.add_apply, map_add, hx L L' h, hy L L' h]
  smul_mem' c x hx L L' h := by simp only [Pi.smul_apply, map_smul, hx L L' h]

/-- The inverse-limit topology on `V ⊗̂ R`, each `R ⊗ (V/L)` discrete.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §1.5,
prose (pp. 18–19).
Catalogue: rt-con-completed-tensor-product-tate-vector-space-algebra. -/
instance TensorProduct.completedTate.instTopologicalSpace :
    TopologicalSpace (TensorProduct.completedTate k V R) :=
  .induced Subtype.val (@Pi.topologicalSpace _ _ fun _ => ⊥)

end Completed

section Rigid
variable {G : Type v} [Group G] [TopologicalSpace G]

/-- A subgroup `Γ` (in the source a lattice in a real reductive group with complex form `G`) is
*rigid* if its inclusion `Γ → G` is a rigid representation: every homomorphism `Γ → G` close
enough to the inclusion (pointwise) is conjugate to it.
See more: Simpson, Higgs bundles and local systems, §4 (section title ending "fundamental
groups"), unnumbered (p. 53).
Catalogue: rt-def-rigid-lattice. -/
def Subgroup.IsRigid (Γ : Subgroup G) : Prop :=
  ∀ᶠ σ in 𝓝 (Subtype.val : Γ → G), ∀ σ' : Γ →* G, ⇑σ' = σ →
    ∃ g : G, ∀ γ : Γ, σ' γ = g * (γ : G) * g⁻¹

end Rigid
