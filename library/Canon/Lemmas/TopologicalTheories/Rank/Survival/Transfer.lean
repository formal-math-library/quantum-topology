/-
Twisted cochains carried along maps of groups and restricted to embedded subspaces.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Transport

/-!
# Transfer of twisted cochains

A map of groups carries twisted cochains of a system to those of the image system, commutes with the
coboundary and carries the values of products.  Cochains of a subspace are restrictions of
cochains of the space, and a cochain vanishes on the simplices of the subspace when its
restriction is zero.

## Main definitions

* `FarTopology.Rank.mapCochain`: a cochain pushed along a map of groups.

## Main results

* `FarTopology.Rank.exists_pullCochain_eq`: extension from an embedded subspace.
* `FarTopology.Rank.mem_vanishingCochains_iff_pullCochain`: vanishing on an embedded subspace.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1} {n : ℕ}

/-! ### Maps of groups -/

variable {H : Type} [Group H] {aH : singularCochain X H 1}

/-- A twisted cochain pushed along a map of groups. -/
def mapCochain (f : H →* Γ) (φ : singularCochain X (MonoidAlgebra ℂ H) n) :
    singularCochain X (MonoidAlgebra ℂ Γ) n := fun σ => MonoidAlgebra.mapDomainRingHom ℂ f (φ σ)

/-- A map of groups commutes with the involution. -/
theorem adjointElement_mapDomainRingHom (f : H →* Γ) (r : MonoidAlgebra ℂ H) :
    adjointElement (MonoidAlgebra.mapDomainRingHom ℂ f r) =
      MonoidAlgebra.mapDomainRingHom ℂ f (adjointElement r) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [adjointElement_add, map_add, hf, hg]
  | single g c =>
    simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]

/-- The coboundary commutes with a map of groups. -/
theorem equivariantCoboundary_mapCochain (f : H →* Γ)
    (φ : singularCochain X (MonoidAlgebra ℂ H) n) :
    equivariantCoboundary (fun σ => f (aH σ)) (mapCochain f φ) =
      mapCochain f (equivariantCoboundary aH φ) := by
  funext σ
  simp only [equivariantCoboundary, mapCochain, map_add, map_mul, map_sum, map_zsmul,
    MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-- The values of products go to their images. -/
theorem cupValue_mapCochain (f : H →* Γ) (p q : ℕ) (c : singularChain X n)
    (φ : singularCochain X (MonoidAlgebra ℂ H) p) (ψ : singularCochain X (MonoidAlgebra ℂ H) q) :
    cupValue (fun σ => f (aH σ)) p q n c (mapCochain f φ) (mapCochain f ψ) =
      MonoidAlgebra.mapDomainRingHom ℂ f (cupValue aH p q n c φ ψ) := by
  rw [cupValue_apply, cupValue_apply, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul]
  simp only [twistedCup, mapCochain, edgeFromZero, map_mul, adjointElement_mapDomainRingHom]
  simp only [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  rfl

/-! ### Embedded subspaces -/

variable {A : Type} {g : C(Y, X)}

omit [Group Γ] in
/-- A simplex in the range of an embedding comes from exactly one simplex. -/
theorem exists_map_simplex (hg : Topology.IsEmbedding g)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (hσ : ∀ s, toMap σ s ∈ Set.range g) :
    ∃ τ, (TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋n⦌) τ = σ := by
  refine ⟨ofMap ((⟨hg.toHomeomorph.symm, hg.toHomeomorph.symm.continuous⟩ : C(Set.range g, Y)).comp
    ⟨fun s => ⟨toMap σ s, hσ s⟩, by fun_prop⟩), ext_toMap fun s => ?_⟩
  show g (hg.toHomeomorph.symm ⟨toMap σ s, hσ s⟩) = _
  exact congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨toMap σ s, hσ s⟩)

omit [Group Γ] in
/-- Pushing simplices along an embedding is injective. -/
theorem map_simplex_injective (hg : Topology.IsEmbedding g) :
    Function.Injective ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋n⦌)) := fun _ _ h =>
  ext_toMap fun s => hg.injective (congrFun (congrArg (fun σ => ⇑(toMap σ)) h) s)

omit [Group Γ] in
/-- **Extension.** Every cochain of an embedded subspace is a restriction. -/
theorem exists_pullCochain_eq [Zero A] (hg : Topology.IsEmbedding g)
    (φ : singularCochain Y A n) : ∃ ψ : singularCochain X A n, pullCochain g ψ = φ :=
  ⟨Function.extend ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋n⦌)) φ 0,
    funext fun τ => (map_simplex_injective hg).extend_apply φ 0 τ⟩

/-- A cochain vanishes on an embedded subspace exactly when its restriction is zero. -/
theorem mem_vanishingCochains_iff_pullCochain (hg : Topology.IsEmbedding g)
    {φ : singularCochain X (MonoidAlgebra ℂ Γ) n} :
    φ ∈ vanishingCochains (Set.range g) n ↔ pullCochain g φ = 0 := by
  refine ⟨fun h => funext fun τ => mem_relativeCochains_iff_forall.1 h _ fun s => ⟨toMap τ s, rfl⟩,
    fun h => mem_relativeCochains_iff_forall.2 fun σ hσ => ?_⟩
  obtain ⟨τ, rfl⟩ := exists_map_simplex hg hσ
  exact congrFun h τ

end FarTopology.Rank

end
