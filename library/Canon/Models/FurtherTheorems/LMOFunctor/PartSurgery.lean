/-
Surgery along some of the connected components of a graph clasper in a cobordism.
-/
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Families
import Canon.Models.FurtherTheorems.LMOFunctor.ClasperParts

/-!
# Surgery along the components of a clasper

Surgery along some connected components of a graph clasper in a cobordism, given by the solid tori
of the edges in them, is surgery along the part of the clasper in their union.  So its result does
not depend on the solid tori.

## Main definitions and results

* `FurtherTheorems.ClasperComponents.isSurgeryAlong_part_iff`: surgery along the union.
* `FurtherTheorems.ClasperComponents.AreComponents`: a numbering of the components.
* `FurtherTheorems.ClasperComponents.isSurgeryAlong_components_iff`: surgery along several components.
-/

open Set Clasper FiniteTypeFoundations FurtherTheory.SurgeryBracket
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ClasperComponents

variable {g f : ℕ} {M : Cobordism g f} {P : M.InteriorPiece}
  {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}

/-- A connected component is a union of components. -/
theorem isComponentUnion_component {X : Type*} [TopologicalSpace X] {S K : Set X}
    (hK : ∃ y ∈ S, K = connectedComponentIn S y) : IsComponentUnion S K := by
  obtain ⟨y, -, rfl⟩ := hK
  refine ⟨connectedComponentIn_subset _ _, fun T hT hT' ⟨z, hz, hzK⟩ => ?_⟩
  rw [connectedComponentIn_eq hzK]
  exact hT'.subset_connectedComponentIn hz hT

/-- The union of a set of connected components. -/
theorem isComponentUnion_sUnion {X : Type*} [TopologicalSpace X] {S : Set X} {p : Finset (Set X)}
    (hp : ∀ K ∈ p, ∃ y ∈ S, K = connectedComponentIn S y) : IsComponentUnion S (⋃₀ ↑p) :=
  ⟨sUnion_subset fun K hK => (isComponentUnion_component (hp K hK)).1,
    fun T hT hT' ⟨z, hz, K, hK, hzK⟩ => ((isComponentUnion_component (hp K hK)).2 T hT hT'
      ⟨z, hz, hzK⟩).trans (subset_sUnion_of_mem hK)⟩

/-- An edge of a graph clasper is connected and not empty. -/
theorem isConnected_clasperEdge (G : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (e : Fin G.numEdges) : IsConnected (G.edge e) := by
  obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
  have hE := isConnected_edge hχ (ends.symm (e, false))
  rwa [Equiv.apply_symm_apply] at hE

/-- An edge in a union of components lies in one of them. -/
theorem edge_subset_sUnion_iff {p : Finset (Set P.space.carrier)}
    (hp : ∀ K ∈ p, ∃ y ∈ G.carrier, K = connectedComponentIn G.carrier y) (e : Fin G.numEdges) :
    G.edge e ⊆ ⋃₀ ↑p ↔ ∃ K ∈ p, G.edge e ⊆ K := by
  refine ⟨fun h => ?_, fun ⟨K, hK, h⟩ => h.trans (subset_sUnion_of_mem hK)⟩
  have hE := isConnected_clasperEdge G e
  obtain ⟨z, hz⟩ := hE.nonempty
  obtain ⟨K, hK, hzK⟩ := h hz
  exact ⟨K, hK, (isComponentUnion_component (hp K hK)).2 _
    (fun w hw => .inr (mem_iUnion.2 ⟨e, hw⟩)) hE.isPreconnected ⟨z, hz, hzK⟩⟩

/-- Surgery along a set of components is surgery along the part of the clasper in their union. -/
theorem isSurgeryAlong_part_iff {p : Finset (Set P.space.carrier)}
    (hp : ∀ K ∈ p, ∃ y ∈ G.carrier, K = connectedComponentIn G.carrier y)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} {R : Cobordism g f} :
    M.IsSurgeryAlong P (fun e : {e : Fin G.numEdges × Bool // ∃ K ∈ p, G.edge e.1 ⊆ K} => κ e) R ↔
      M.IsSurgeryAlong P
        (fun x : Fin (part G (⋃₀ ↑p) (isComponentUnion_sUnion hp)).numEdges × Bool =>
          κ (inside G.edge (⋃₀ ↑p) x.1, x.2)) R := by
  let i : Fin (part G (⋃₀ ↑p) (isComponentUnion_sUnion hp)).numEdges × Bool →
      {e : Fin G.numEdges × Bool // ∃ K ∈ p, G.edge e.1 ⊆ K} := fun x =>
    ⟨(inside G.edge (⋃₀ ↑p) x.1, x.2), (edge_subset_sUnion_iff hp _).1 (inside_subset _ _ _)⟩
  refine (isSurgeryAlong_iff_of_bijective (e := i) ⟨fun x y e => ?_, fun ⟨⟨e, t⟩, he⟩ => ?_⟩
    fun _ => rfl).symm
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Subtype.mk.inj e)
    exact Prod.ext (inside_injective _ _ e1) e2
  · obtain ⟨j, rfl⟩ := exists_inside ((edge_subset_sUnion_iff hp e).2 he)
    exact ⟨(j, t), rfl⟩

/-- The results of surgery along one clasper, for two systems of solid tori, are one class. -/
theorem mk_eq_of_isSurgeryTube_one {U U' : Set P.space.carrier}
    {κ κ' : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} (hκ : G.IsSurgeryTube U κ)
    (hκ' : G.IsSurgeryTube U' κ') {R R' : Cobordism g f} (hR : M.IsSurgeryAlong P κ R)
    (hR' : M.IsSurgeryAlong P κ' R') : (Quot.mk _ R : CobordismClass g f) = Quot.mk _ R' := by
  let i : (Σ _ : ({()} : Finset Unit), Fin G.numEdges × Bool) → Fin G.numEdges × Bool :=
    fun x => x.2
  have hi : Function.Bijective i := ⟨fun x y e => Sigma.ext (Subsingleton.elim _ _) (heq_of_eq e),
    fun z => ⟨⟨⟨(), Finset.mem_singleton_self _⟩, z⟩, rfl⟩⟩
  exact mk_eq_of_isSurgeryTube (ι := Unit) (G := fun _ => G) (fun _ => hκ) (fun _ => hκ')
    (fun _ _ h => (h rfl).elim) (fun _ _ h => (h rfl).elim) {()}
    ((isSurgeryAlong_iff_of_bijective hi fun _ => rfl).2 hR)
    ((isSurgeryAlong_iff_of_bijective hi fun _ => rfl).2 hR')

/-- The sets `K i`, without repetition, are the connected components of `S`. -/
def AreComponents {X : Type*} [TopologicalSpace X] (S : Set X) {k : ℕ} (K : Fin k → Set X) : Prop :=
  Function.Injective K ∧ ∀ T, T ∈ range K ↔ ∃ y ∈ S, T = connectedComponentIn S y

/-- The members of the numbering are components. -/
theorem AreComponents.isComponentUnion {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    {K : Fin k → Set X} (hK : AreComponents S K) (i : Fin k) : IsComponentUnion S (K i) :=
  isComponentUnion_component ((hK.2 _).1 ⟨i, rfl⟩)

/-- Different components do not meet. -/
theorem AreComponents.eq_of_mem {X : Type*} [TopologicalSpace X] {S : Set X} {k : ℕ}
    {K : Fin k → Set X} (hK : AreComponents S K) {i j : Fin k} {z : X} (hi : z ∈ K i)
    (hj : z ∈ K j) : i = j := by
  obtain ⟨y, -, e⟩ := (hK.2 _).1 ⟨i, rfl⟩
  obtain ⟨y', -, e'⟩ := (hK.2 _).1 ⟨j, rfl⟩
  rw [e] at hi
  rw [e'] at hj
  exact hK.1 (e.trans ((connectedComponentIn_eq hi).trans
    ((connectedComponentIn_eq hj).symm.trans e'.symm)))

/-- Surgery along a set of components is surgery along these components as claspers. -/
theorem isSurgeryAlong_components_iff {k : ℕ} {K : Fin k → Set P.space.carrier}
    (hK : AreComponents G.carrier K) (q : Finset (Fin k))
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} {R : Cobordism g f} :
    M.IsSurgeryAlong P (fun x : (Σ i : q, Fin (part G (K i) (hK.isComponentUnion i)).numEdges ×
        Bool) => κ (inside G.edge (K x.1) x.2.1, x.2.2)) R ↔
      M.IsSurgeryAlong P (fun e : {e : Fin G.numEdges × Bool //
        ∃ T ∈ q.map ⟨K, hK.1⟩, G.edge e.1 ⊆ T} => κ e) R := by
  let e : (Σ i : q, Fin (part G (K i) (hK.isComponentUnion i)).numEdges × Bool) →
      {e : Fin G.numEdges × Bool // ∃ T ∈ q.map ⟨K, hK.1⟩, G.edge e.1 ⊆ T} := fun x =>
    ⟨(inside G.edge (K x.1) x.2.1, x.2.2), K x.1, Finset.mem_map_of_mem ⟨K, hK.1⟩ x.1.2,
      inside_subset _ _ _⟩
  refine isSurgeryAlong_iff_of_bijective (e := e) (κ := fun e => κ e.1) ⟨?_, ?_⟩ fun _ => rfl
  · rintro ⟨⟨i, hi⟩, a, t⟩ ⟨⟨i', hi'⟩, a', t'⟩ h
    have e1 : inside G.edge (K i) a = inside G.edge (K i') a' :=
      congrArg Prod.fst (Subtype.mk.inj h)
    obtain rfl : t = t' := congrArg Prod.snd (Subtype.mk.inj h)
    obtain ⟨z, hz⟩ := (isConnected_clasperEdge G (inside G.edge (K i) a)).nonempty
    obtain rfl : i = i' := hK.eq_of_mem (inside_subset _ _ a hz)
      (inside_subset G.edge (K i') a' (congrArg G.edge e1 ▸ hz))
    obtain rfl : a = a' := inside_injective _ _ e1
    rfl
  · rintro ⟨⟨a, t⟩, T, hT, ha⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hT
    obtain ⟨b, rfl⟩ := exists_inside (K := K i) ha
    exact ⟨⟨⟨i, hi⟩, b, t⟩, rfl⟩

/-- The sum over the sets of components. -/
theorem sum_components {X V : Type*} [AddCommMonoid V] {k : ℕ} (j : Fin k ↪ X)
    (F : Finset X → V) :
    ∑ p ∈ (Finset.univ.map j).powerset, F p = ∑ q : Finset (Fin k), F (q.map j) := by
  refine (Finset.sum_bij (fun q _ => q.map j) (fun q _ => Finset.mem_powerset.2
    (Finset.map_subset_map.2 (Finset.subset_univ q))) (fun q _ q' _ e => Finset.map_injective j e)
      (fun p hp => ?_) fun q _ => rfl).symm
  obtain ⟨q, -, rfl⟩ := Finset.subset_map_iff.1 (Finset.mem_powerset.1 hp)
  exact ⟨q, Finset.mem_univ _, rfl⟩

end FurtherTheorems.ClasperComponents

end
