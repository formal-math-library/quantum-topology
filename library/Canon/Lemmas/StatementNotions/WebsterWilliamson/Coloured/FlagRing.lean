import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagsAt
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.GluedRing

/-!
# The ring of a web after the strands of an edge are split

If the strands of one edge of a web are split into strands of colour one, then the ring of the web
becomes its tensor product with the polynomials in all variables of the edge, over the symmetric
ones.

## Main definitions

* `WebsterWilliamson.Web.polynomialClass`: the polynomials in the variables of an edge whose strands
  have the colour one.
* `WebsterWilliamson.Web.Hom.IsSplitEdge`: maps of webs that split the strands of one edge.

## Main results

* `WebsterWilliamson.Web.Hom.IsSplitEdge.exists_balancedEquiv`: the ring.
-/

open MvPolynomial Soergel

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} {V W : Web N} {R : Type} [CommRing R]

theorem IsGlued.symm {W₁ W₂ : Web N} {f₁ : W.Hom W₁} {f₂ : W.Hom W₂} (h : IsGlued f₁ f₂) :
    IsGlued f₂ f₁ :=
  ⟨h.injective₂, h.injective₁, fun a ↦ (h.vertex a).symm, fun x ↦ (h.edge x).symm⟩

/-- A polynomial is symmetric, if all blocks have one element. -/
theorem mem_blockInvariants_of_injective {ι : Type*} {c : Fin N → ι} (hc : Function.Injective c)
    (p : MvPolynomial (Fin N) R) : p ∈ blockInvariants R c := fun i j h ↦ by
  rw [hc h, Equiv.swap_self, Equiv.coe_refl, rename_id_apply]

/-- The polynomials in the variables of an edge whose strands have the colour one. -/
def polynomialClass {x : W.Edge} (hx : Function.Injective (W.edge x)) :
    MvPolynomial (Fin N) R →ₐ[R] W.ring R :=
  (W.edgeClass R x).comp ((AlgHom.id R _).codRestrict _ (mem_blockInvariants_of_injective hx))

/-- A map of webs that splits the strands of one edge into strands of colour one, and does not
change the other edges and the vertices. -/
structure Hom.IsSplitEdge (f : V.Hom W) (x : W.Edge) : Prop where
  injective : Function.Injective f.edge
  injective_edge : Function.Injective (V.edge (f.edge x))
  vertex (a : V.Vertex) : ∃ b, f.vertex b = a ∧
    ∀ i j, W.vertex b i = W.vertex b j → V.vertex a i = V.vertex a j
  edge (y : V.Edge) (hy : y ≠ f.edge x) : ∃ z, f.edge z = y ∧
    ∀ i j, W.edge z i = W.edge z j → V.edge y i = V.edge y j

/-- The map between the webs in which the strands of more and of fewer edges are split. -/
def flagsAtMap {s s' : Set W.Edge} (h : s ⊆ s') : (W.flagsAt s').Hom (W.flagsAt s) where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq (x : W.Edge) i j hij := by
    by_cases hx : x ∈ s'
    · exact congrArg _ ((congrFun (flagsAt_edge_of_mem hx) i).symm.trans
        (hij.trans (congrFun (flagsAt_edge_of_mem hx) j)))
    · rw [flagsAt_edge_of_notMem fun h' ↦ hx (h h')]
      exact (congrFun (flagsAt_edge_of_notMem hx) i).symm.trans
        (hij.trans (congrFun (flagsAt_edge_of_notMem hx) j))

theorem injective_flagsAt {s : Set W.Edge} {x : W.Edge} (hx : x ∈ s) :
    Function.Injective ((W.flagsAt s).edge x) :=
  flagsAt_edge_of_mem hx ▸ Function.injective_id

theorem isSplitEdge_fromFlagsAt (x : W.Edge) : (W.fromFlagsAt {x}).IsSplitEdge x where
  injective := Function.injective_id
  injective_edge := injective_flagsAt (Set.mem_singleton x)
  vertex a := ⟨a, rfl, fun _ _ ↦ id⟩
  edge y hy := ⟨y, rfl, fun i j h ↦ by rwa [flagsAt_edge_of_notMem (s := {x}) hy]⟩

theorem isSplitEdge_flagsAtMap (x y : W.Edge) :
    (W.flagsAtMap (Set.singleton_subset_iff.2 (Set.mem_insert x {y}))).IsSplitEdge y where
  injective := Function.injective_id
  injective_edge := injective_flagsAt (Set.mem_insert_of_mem x (Set.mem_singleton y))
  vertex a := ⟨a, rfl, fun _ _ ↦ id⟩
  edge (z : W.Edge) hz := ⟨z, rfl, fun i j h ↦ by
    obtain rfl | hx := eq_or_ne z x
    · rw [flagsAt_edge_of_mem (Set.mem_singleton z)] at h
      exact congrArg _ h
    · rw [flagsAt_edge_of_notMem (s := {x}) hx] at h
      rwa [flagsAt_edge_of_notMem (s := {x, y}) (by simp [hx, show z ≠ y from hz])]⟩

variable (N) in
/-- The web with one edge, whose strands have the colour one, and without vertices. -/
@[simps]
def oneEdge : Web N where
  Vertex := Empty
  Edge := Unit
  left := nofun
  right := nofun
  vertex := nofun
  edge _ := id
  vertex_eq_of_left := nofun
  vertex_eq_of_right := nofun

variable {f : V.Hom W} {x : W.Edge} (h : f.IsSplitEdge x)

/-- The map to the web with one edge. -/
def Hom.IsSplitEdge.toOneEdge : V.Hom (oneEdge N) where
  vertex := nofun
  edge _ := f.edge x
  left_vertex := nofun
  right_vertex := nofun
  vertex_eq := nofun
  edge_eq _ _ _ hij := h.injective_edge hij

theorem Hom.IsSplitEdge.isGlued : IsGlued h.toOneEdge f where
  injective₁ _ _ _ := rfl
  injective₂ := h.injective
  vertex a := .inr (h.vertex a)
  edge y := by
    obtain rfl | hy := eq_or_ne y (f.edge x)
    · exact .inl ⟨(), rfl, fun _ _ hij ↦ congrArg _ hij⟩
    · exact .inr (h.edge y hy)

instance : Fintype (oneEdge N).Edge := inferInstanceAs (Fintype Unit)

variable (N R) in
/-- The ring of the web with one edge. -/
theorem exists_oneEdge_ring_equiv [IsDomain R] :
    ∃ e : (oneEdge N).ring R ≃ₐ[R] MvPolynomial (Fin N) R,
      ∀ p, e ((oneEdge N).edgeClass R () p) = p.1 := by
  obtain ⟨φ, hφ⟩ := (oneEdge N).exists_algHom (B := MvPolynomial (Fin N) R)
    (fun _ ↦ Subalgebra.val _) nofun
  let ψ : MvPolynomial (Fin N) R →ₐ[R] (oneEdge N).ring R :=
    polynomialClass (x := ()) Function.injective_id
  exact ⟨.ofAlgHom φ ψ (AlgHom.ext fun p ↦ hφ _ _)
    (ring_hom_ext fun _ p ↦ congrArg ψ (hφ _ _)), hφ ()⟩

section

variable [IsDomain R] [Fintype V.Edge] [Fintype W.Edge] {κ : Type} {v : κ → MvPolynomial (Fin N) R}
  {r : κ → W.ring R} (hv : ∀ y, v y ∈ blockInvariants R (W.edge x))
  (hr : ∀ y, r y = W.edgeClass R x ⟨v y, hv y⟩)
  (hv' : ∀ p ∈ blockInvariants R (W.edge x), ∃ g : MvPolynomial κ R, aeval v g = p)

include h hr hv'

/-- **The ring of a web after the strands of an edge are split** is a tensor product, in both orders
of the factors. The elements `v` generate the symmetric polynomials in the variables of the edge. -/
theorem Hom.IsSplitEdge.exists_balancedEquiv :
    (∃ E : Balanced R v r ≃ₐ[R] V.ring R,
      (∀ p, E (Balanced.left v r p) = polynomialClass h.injective_edge p) ∧
        ∀ z, E (Balanced.right v r z) = f.ringMap R z) ∧
    ∃ E : Balanced R r v ≃ₐ[R] V.ring R,
      (∀ z, E (Balanced.left r v z) = f.ringMap R z) ∧
        ∀ p, E (Balanced.right r v p) = polynomialClass h.injective_edge p := by
  obtain ⟨e, he⟩ := exists_oneEdge_ring_equiv N R
  have h₁ (p) : h.toOneEdge.ringMap R (e.symm p) = polynomialClass h.injective_edge p := by
    let p' : blockInvariants R ((oneEdge N).edge ()) :=
      ⟨p, mem_blockInvariants_of_injective Function.injective_id p⟩
    exact (congrArg _ (e.symm_apply_eq.2 (he p').symm)).trans
      (h.toOneEdge.ringMap_edgeClass () p' (mem_blockInvariants_of_injective h.injective_edge p))
  have h₂ (y) : h.toOneEdge.ringMap R (e.symm (v y)) = f.ringMap R (r y) := by
    rw [h₁, hr, f.ringMap_edgeClass x _ (blockInvariants_mono (f.edge_eq x) (hv y))]
    rfl
  have h₃ (y₁ : (oneEdge N).Edge) (y₂) (hy : h.toOneEdge.edge y₁ = f.edge y₂) (p)
      (q₁ : p ∈ blockInvariants R ((oneEdge N).edge y₁)) (q₂ : p ∈ blockInvariants R (W.edge y₂)) :
      ∃ g : MvPolynomial κ R, e ((oneEdge N).edgeClass R y₁ ⟨p, q₁⟩) = aeval v g ∧
        W.edgeClass R y₂ ⟨p, q₂⟩ = aeval r g := by
    obtain rfl := h.injective hy
    obtain ⟨g, rfl⟩ := hv' p q₂
    exact ⟨g, he _, funext hr ▸ edgeClass_aeval hv g _⟩
  obtain ⟨E, hE, hE'⟩ := h.isGlued.exists_balancedEquiv e .refl v r h₂ h₃
  obtain ⟨E₁, hE₁, hE₁'⟩ := h.isGlued.symm.exists_balancedEquiv .refl e r v (fun y ↦ (h₂ y).symm)
    fun y₂ y₁ hy p q₂ q₁ ↦ (h₃ y₁ y₂ hy.symm p q₁ q₂).imp fun _ ↦ And.symm
  refine ⟨⟨E, fun p ↦ ?_, hE'⟩, E₁, hE₁, fun p ↦ ?_⟩
  · rw [← h₁, ← hE, e.apply_symm_apply]
  · rw [← h₁, ← hE₁', e.apply_symm_apply]

end

end WebsterWilliamson.Web
