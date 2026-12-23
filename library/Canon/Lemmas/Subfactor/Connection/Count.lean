/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Category
import Canon.Lemmas.Subfactor.Connection.FlatHom

/-!
# Counting the vertical edges of a connection

`Subfactor.Connection.count γ a b` is the number of vertical edges of the connection `γ` from the
vertex `a` of the upper graph to the vertex `b` of the lower graph: the entry of the matrix of the
vertical graph.  The count of a product of connections is the product of the matrices
(`Subfactor.Connection.count_comp`), the count of the conjugate connection is the transposed
matrix (`Subfactor.Connection.count_dual`), and the connection of an automorphism has the
permutation matrix (`Subfactor.Connection.count_ofAut`).

On a connected graph a flat field is determined by its entries at the pairs of parallel edges out
of one vertex `v`, so the dimension of the space of flat fields from `γ` to `γ'` is at most
`∑ b, γ'.count v b * γ.count v b` (`Subfactor.Connection.finrank_flat_le_sum_count`).  The same
bound holds for the morphisms of the category of connections
(`Subfactor.Connection.finrank_hom_le_sum_count`), which are therefore finite-dimensional
(`Subfactor.Connection.finite_hom`).
-/

open CategoryTheory

namespace Subfactor

namespace Connection

variable {K L M : StringGraph}

/-- The number of vertical edges of a connection from the vertex `a` to the vertex `b`. -/
def count (γ : Connection K L) (a : K.V) (b : L.V) : ℕ :=
  Fintype.card {e : γ.E // γ.s e = a ∧ γ.t e = b}

/-- The pairs of a vertical edge from `a` and a vertical edge into `c` with a common middle
vertex, sorted by the middle vertex. -/
private def compEquiv (γ : Connection K L) (δ : Connection L M) (a : K.V) (c : M.V) :
    {p : (γ.comp δ).E // (γ.comp δ).s p = a ∧ (γ.comp δ).t p = c} ≃
      Σ b : L.V, {e : γ.E // γ.s e = a ∧ γ.t e = b} × {f : δ.E // δ.s f = b ∧ δ.t f = c} where
  toFun p := ⟨γ.t p.1.1.1, ⟨p.1.1.1, p.2.1, rfl⟩, ⟨p.1.1.2, p.1.2.symm, p.2.2⟩⟩
  invFun x := ⟨⟨(x.2.1.1, x.2.2.1), x.2.1.2.2.trans x.2.2.2.1.symm⟩, x.2.1.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨b, ⟨e, he, rfl⟩, ⟨f, hf, hf'⟩⟩
    rfl

/-- The count of a product of connections is the product of the matrices of the counts. -/
theorem count_comp (γ : Connection K L) (δ : Connection L M) (a : K.V) (c : M.V) :
    (γ.comp δ).count a c = ∑ b, γ.count a b * δ.count b c := by
  unfold count
  rw [Fintype.card_congr (compEquiv γ δ a c), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun b _ => Fintype.card_prod _ _

/-- The count of the conjugate connection is the transposed matrix of the counts. -/
theorem count_dual (γ : Connection K L) (b : L.V) (a : K.V) : γ.dual.count b a = γ.count a b :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)

/-- The count of the connection of an automorphism is its permutation matrix. -/
theorem count_ofAut (θ : K.V ≃ K.V) (hadj : ∀ a b, K.adj (θ a) (θ b) ↔ K.adj a b)
    (hstart : ∀ a, K.start (θ a) ↔ K.start a) (hμ : ∀ a, K.μ (θ a) = K.μ a) (a b : K.V) :
    (Connection.ofAut θ hadj hstart hμ).count a b = if θ a = b then 1 else 0 := by
  unfold count
  split_ifs with h
  · rw [Fintype.card_eq_one_iff]
    exact ⟨⟨a, rfl, h⟩, fun v => Subtype.ext v.2.1⟩
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun v => h (by rw [← v.2.1]; exact v.2.2)⟩

/-- The pairs of parallel edges out of one vertex, sorted by their lower end. -/
private def parallelEquiv (γ γ' : Connection K L) (v : K.V) :
    {p : γ'.E × γ.E // γ.s p.2 = v ∧ γ'.s p.1 = v ∧ γ'.t p.1 = γ.t p.2} ≃
      Σ b : L.V, {f : γ'.E // γ'.s f = v ∧ γ'.t f = b} × {e : γ.E // γ.s e = v ∧ γ.t e = b} where
  toFun p := ⟨γ.t p.1.2, ⟨p.1.1, p.2.2.1, p.2.2.2⟩, ⟨p.1.2, p.2.1, rfl⟩⟩
  invFun x := ⟨(x.2.1.1, x.2.2.1), x.2.2.2.1, x.2.1.2.1, x.2.1.2.2.trans x.2.2.2.2.symm⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨b, ⟨f, hf, hf'⟩, ⟨e, he, rfl⟩⟩
    rfl

/-- The dimension of the space of flat fields is at most the number of pairs of parallel edges
out of one vertex, a sum of products of counts. -/
theorem finrank_flat_le_sum_count (hK : K.IsConnected) (γ γ' : Connection K L) (v : K.V) :
    Module.finrank ℂ (Flat γ γ') ≤ ∑ b, γ'.count v b * γ.count v b := by
  refine (finrank_flat_le hK γ γ' v).trans_eq ?_
  unfold count
  rw [Fintype.card_congr (parallelEquiv γ γ' v), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun b _ => Fintype.card_prod _ _

/-- The morphisms of the category of connections are the flat fields. -/
private noncomputable def flatEquivConnHom (hK : K.IsConnected) (γ γ' : ConnCat K) :
    Flat (K := K) (L := K) γ γ' ≃ₗ[ℂ] (γ ⟶ γ') :=
  (flatEquivHom hK γ γ').trans
    (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ (ConnCat.toSect K) (X := γ) (Y := γ'))
      ⟨(ConnCat.toSect K).map_injective, (ConnCat.toSect K).map_surjective⟩).symm

/-- The same for the morphisms of the category of connections. -/
theorem finrank_hom_le_sum_count (hK : K.IsConnected) (γ γ' : ConnCat K) (v : K.V) :
    Module.finrank ℂ (γ ⟶ γ') ≤
      ∑ b, Connection.count (K := K) (L := K) γ' v b * Connection.count (K := K) (L := K) γ v b :=
  (flatEquivConnHom hK γ γ').finrank_eq.symm.trans_le (finrank_flat_le_sum_count hK γ γ' v)

/-- The morphisms of the category of connections form finite-dimensional spaces. -/
theorem finite_hom (hK : K.IsConnected) (γ γ' : ConnCat K) : Module.Finite ℂ (γ ⟶ γ') := by
  have h : ∀ δ δ' : Connection K K, Module.Finite ℂ (Flat δ δ') := fun δ δ' => inferInstance
  have := h γ γ'
  exact Module.Finite.equiv (flatEquivConnHom hK γ γ')

end Connection

end Subfactor
