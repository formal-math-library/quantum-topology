/-
Representatives of the vertices and edges of a tree of pieces.
-/
import Canon.Lemmas.Manifold3.Pattern.Piece

/-!
# Representatives

A tree of pieces has finitely many vertices and oriented edges up to the group, and no edge is
turned around.  So there are finitely many representatives, one in each orbit, every edge leaving a
representative vertex, with a fixed-point-free involution of the edges and elements that carry the
representative of the partner to the reversed edge, inverse for partners.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.Representatives`: representatives.

## Main results

* `Manifold3.Pattern.TreeOfPieces.exists_representatives`: they exist.
-/

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V]
  [MulAction G K] [MulAction G N] (𝒯 : TreeOfPieces G D σ V K N)

/-- Representatives of the vertices and of the oriented edges up to the group. -/
structure Representatives (I J : Type) where
  /-- The vertices. -/
  vert : I → V
  /-- The edges. -/
  edge : J → V × V
  /-- The vertex an edge leaves. -/
  piece : J → I
  /-- The reversed edge, up to the group. -/
  τ : J → J
  /-- The element that carries the partner to the reversed edge. -/
  move : J → G
  /-- One vertex in each orbit. -/
  eq_of_smul_vert : ∀ i i' (g : G), g • vert i = vert i' → i = i'
  /-- Every vertex has a representative. -/
  exists_vert : ∀ x, ∃ i, ∃ g : G, g • vert i = x
  /-- They are edges. -/
  adj : ∀ j, 𝒯.T.Adj (edge j).1 (edge j).2
  /-- They leave representative vertices. -/
  edge_fst : ∀ j, (edge j).1 = vert (piece j)
  /-- One edge in each orbit. -/
  eq_of_smul_edge : ∀ j k (g : G), g • edge j = edge k → j = k
  /-- Every edge has a representative. -/
  exists_edge : ∀ x y, 𝒯.T.Adj x y → ∃ j, ∃ g : G, g • edge j = (x, y)
  /-- The partner is carried to the reversed edge. -/
  move_edge : ∀ j, move j • edge (τ j) = (edge j).swap
  /-- Partners are moved by inverse elements. -/
  move_τ : ∀ j, move (τ j) = (move j)⁻¹
  /-- The partner of the partner. -/
  τ_τ : ∀ j, τ (τ j) = j
  /-- No edge is its own partner. -/
  τ_ne : ∀ j, τ j ≠ j

/-- The oriented edges, an edge and its reverse being equivalent, up to the group. -/
private def pairSetoid : Setoid {e : V × V // 𝒯.T.Adj e.1 e.2} where
  r a b := ∃ g : G, g • a.1 = b.1 ∨ g • a.1 = b.1.swap
  iseqv := {
    refl := fun a => ⟨1, Or.inl (one_smul G _)⟩
    symm := fun {a b} => by
      rintro ⟨g, h | h⟩
      · exact ⟨g⁻¹, Or.inl (by rw [← h, inv_smul_smul])⟩
      · refine ⟨g⁻¹, Or.inr ?_⟩
        rw [show b.1 = (g • a.1).swap by rw [h, Prod.swap_swap], ← Prod.smul_swap, inv_smul_smul]
    trans := fun {a b c} => by
      rintro ⟨g, h | h⟩ ⟨g', h' | h'⟩
      · exact ⟨g' * g, Or.inl (by rw [mul_smul, h, h'])⟩
      · exact ⟨g' * g, Or.inr (by rw [mul_smul, h, h'])⟩
      · exact ⟨g' * g, Or.inr (by rw [mul_smul, h, ← Prod.smul_swap, h'])⟩
      · exact ⟨g' * g, Or.inl (by rw [mul_smul, h, ← Prod.smul_swap, h', Prod.swap_swap])⟩ }

/-- **Representatives exist**, finitely many. -/
theorem exists_representatives :
    ∃ (I J : Type) (_ : Finite I) (_ : Finite J), Nonempty (𝒯.Representatives I J) := by
  classical
  let P := Quotient 𝒯.pairSetoid
  have : Finite P := by
    obtain ⟨E, hE⟩ := 𝒯.finite_edges
    have : Finite {e : {e : V × V // 𝒯.T.Adj e.1 e.2} // e.1 ∈ E} :=
      Finite.of_injective (fun e => (⟨e.1.1, e.2⟩ : E)) fun a b h =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    refine Finite.of_surjective
      (fun e : {e : {e : V × V // 𝒯.T.Adj e.1 e.2} // e.1 ∈ E} => (⟦e.1⟧ : P)) ?_
    rintro ⟨a⟩
    obtain ⟨g, hg⟩ := hE a.1.1 a.1.2 a.2
    exact ⟨⟨⟨g • a.1, 𝒯.adj_smul g a.2⟩, hg⟩, Quotient.sound ⟨g⁻¹, Or.inl (inv_smul_smul g _)⟩⟩
  have : Finite (MulAction.orbitRel.Quotient G V) := by
    obtain ⟨E, hE⟩ := 𝒯.finite_vertices
    refine Finite.of_surjective (fun x : E => (Quotient.mk'' x.1 : MulAction.orbitRel.Quotient G V))
      fun q => Quotient.inductionOn' q fun x => ?_
    obtain ⟨g, hg⟩ := hE x
    exact ⟨⟨g • x, hg⟩, Quotient.sound' ⟨g, rfl⟩⟩
  let o : P × Bool → V × V := fun p => bif p.2 then p.1.out.1.swap else p.1.out.1
  have ho : ∀ p, 𝒯.T.Adj (o p).1 (o p).2 := fun ⟨p, b⟩ => by
    cases b
    · exact p.out.2
    · exact p.out.2.symm
  have hvert : ∀ p : P × Bool, ∃ g : G,
      g • (o p).1 = (Quotient.mk'' (o p).1 : MulAction.orbitRel.Quotient G V).out := fun p =>
    MulAction.mem_orbit_iff.1 (Quotient.mk_out' (s₁ := MulAction.orbitRel G V) (o p).1)
  choose g hg using hvert
  have hswap : ∀ p : P × Bool, o (p.1, !p.2) = (o p).swap := fun ⟨p, b⟩ => by
    cases b <;> simp [o]
  refine ⟨MulAction.orbitRel.Quotient G V, P × Bool, inferInstance, inferInstance, ⟨{
    vert := Quotient.out
    edge := fun p => g p • o p
    piece := fun p => Quotient.mk'' (o p).1
    τ := fun p => (p.1, !p.2)
    move := fun p => g p * (g (p.1, !p.2))⁻¹
    eq_of_smul_vert := fun i i' h e => ?_
    exists_vert := fun x => ⟨Quotient.mk'' x, ?_⟩
    adj := fun p => 𝒯.adj_smul _ (ho p)
    edge_fst := hg
    eq_of_smul_edge := fun p q h e => ?_
    exists_edge := fun x y hxy => ?_
    move_edge := fun p => ?_
    move_τ := fun p => ?_
    τ_τ := fun p => by simp
    τ_ne := fun p h => Bool.not_ne_self p.2 (congrArg Prod.snd h) }⟩⟩
  · rw [← Quotient.out_eq' i, ← Quotient.out_eq' i']
    exact (Quotient.sound' (s₁ := MulAction.orbitRel G V) ⟨h, e⟩).symm
  · obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 (Quotient.mk_out' (s₁ := MulAction.orbitRel G V) x)
    exact ⟨γ⁻¹, inv_smul_eq_iff.2 hγ.symm⟩
  · have e' : ((g q)⁻¹ * h * g p) • o p = o q := by rw [mul_smul, mul_smul, e, inv_smul_smul]
    obtain ⟨p, b⟩ := p
    obtain ⟨q, c⟩ := q
    have hpq : p = q := by
      rw [← Quotient.out_eq p, ← Quotient.out_eq q]
      refine Quotient.sound ⟨(g (q, c))⁻¹ * h * g (p, b), ?_⟩
      cases b <;> cases c <;> simp only [o, cond_false, cond_true] at e'
      · exact Or.inl e'
      · exact Or.inr e'
      · exact Or.inr (by rw [← e', ← Prod.smul_swap, Prod.swap_swap])
      · exact Or.inl (Prod.swap_injective (by rw [Prod.smul_swap, e']))
    subst hpq
    have hno := 𝒯.not_inversion ((g (p, c))⁻¹ * h * g (p, b)) p.out.2
    cases b <;> cases c <;> simp only [o, cond_false, cond_true] at e'
    · rfl
    · exact absurd ⟨congrArg Prod.fst e', congrArg Prod.snd e'⟩ hno
    · exact absurd ⟨congrArg Prod.snd e', congrArg Prod.fst e'⟩ hno
    · rfl
  · obtain ⟨γ, hγ | hγ⟩ := Quotient.mk_out (s := 𝒯.pairSetoid) ⟨(x, y), hxy⟩
    · refine ⟨(⟦⟨(x, y), hxy⟩⟧, false), γ * (g (⟦⟨(x, y), hxy⟩⟧, false))⁻¹, ?_⟩
      rw [mul_smul, inv_smul_smul]
      exact hγ
    · refine ⟨(⟦⟨(x, y), hxy⟩⟧, true), γ * (g (⟦⟨(x, y), hxy⟩⟧, true))⁻¹, ?_⟩
      rw [mul_smul, inv_smul_smul]
      show γ • (Quotient.out (⟦⟨(x, y), hxy⟩⟧ : P)).1.swap = (x, y)
      rw [← Prod.smul_swap]
      exact (congrArg Prod.swap hγ).trans (Prod.swap_swap _)
  · rw [mul_smul, inv_smul_smul, hswap, ← Prod.smul_swap]
  · simp

end Manifold3.Pattern.TreeOfPieces
