/-
The boundary of the 4-simplex as five glued tetrahedra.
-/
import Canon.Lemmas.Topology.TruncatedDoubledTetrahedron
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# The boundary of the 4-simplex as a gluing of tetrahedra

A gluing whose vertices carry names that the gluing keeps can be read off from these names: two
corners are at one vertex, and two edges of tetrahedra are one edge, when their names agree.  The
boundary of the 4-simplex on the vertices `0, …, 4` is such a gluing.  Its five tetrahedra are
numbered here so that the edge `04` joins the vertices `0` and `1` of each tetrahedron around it.
The doubled tetrahedron is another.

## Main results

* `TetrahedralGluing.vertex_eq_iff_names`, `TetrahedralGluing.edge_eq_iff_names`: vertices and edges
  of a named gluing.
* `Canon.Models.simplexBoundary`: the boundary of the 4-simplex.
* `Canon.Models.edge_faceSwap_eq_iff`: the edges of the doubled tetrahedron.
-/

open Equiv TuraevViro

namespace TetrahedralGluing

universe u

variable {τ : Type u} {α : Type*} (g : TetrahedralGluing τ) {n : τ → Fin 4 → α}

/-- The vertices of a face are those of the face to which it is glued. -/
theorem vertex_vertexMap (f : τ × Fin 4) {c : Fin 4} (hc : c ≠ f.2) :
    g.vertex (g.partner f).1 (g.vertexMap f c) = g.vertex f.1 c := by
  refine (Quot.sound ⟨f.2, Pi.single_eq_of_ne hc.symm _, rfl, fun b => ?_⟩).symm
  change (Pi.single (g.vertexMap f c) (1 : ℝ) : Fin 4 → ℝ) (g.vertexMap f b) =
    (Pi.single c (1 : ℝ) : Fin 4 → ℝ) b
  simp [Pi.single_apply]

/-- When names are kept by the gluing, the corners at one vertex have one name. -/
theorem names_eq_of_vertex_eq
    (hn : ∀ f c, c ≠ f.2 → n (g.partner f).1 (g.vertexMap f c) = n f.1 c) {t t' : τ}
    {a a' : Fin 4} (hv : g.vertex t a = g.vertex t' a') : n t a = n t' a' := by
  classical
  have key := congrArg (Quot.lift (fun (x : Σ _ : τ, stdSimplex ℝ (Fin 4)) (p : α) =>
    ∑ c, if n x.1 c = p then (x.2 : Fin 4 → ℝ) c else 0) (by
      rintro ⟨s, x⟩ ⟨_, y⟩ ⟨b, hb, rfl, hy⟩
      funext p
      refine Fintype.sum_equiv (g.vertexMap (s, b)) _ _ fun c => ?_
      rw [hy c]
      by_cases hc : c = b
      · subst hc
        simp [show (x : Fin 4 → ℝ) c = 0 from hb]
      · rw [hn (s, b) c hc])) hv
  have := congrFun key (n t a)
  by_contra hne
  change (∑ c, if n t c = n t a then (Pi.single a (1 : ℝ) : Fin 4 → ℝ) c else 0) =
    ∑ c, if n t' c = n t a then (Pi.single a' (1 : ℝ) : Fin 4 → ℝ) c else 0 at this
  rw [Finset.sum_eq_single a (by intro b _ hb; simp [hb]) (by simp),
    Finset.sum_eq_single a' (by intro b _ hb; simp [hb]) (by simp), if_pos rfl,
    if_neg (Ne.symm hne)] at this
  simp at this

/-- When names are kept by the gluing and any two corners with one name are glued directly, corners
give one vertex exactly when their names agree. -/
theorem vertex_eq_iff_names
    (hn : ∀ f c, c ≠ f.2 → n (g.partner f).1 (g.vertexMap f c) = n f.1 c)
    (h : ∀ t a t' a', n t a = n t' a' → t = t' ∧ a = a' ∨
      ∃ b, b ≠ a ∧ (g.partner (t, b)).1 = t' ∧ g.vertexMap (t, b) a = a') (t : τ) (a : Fin 4)
    (t' : τ) (a' : Fin 4) : g.vertex t a = g.vertex t' a' ↔ n t a = n t' a' := by
  refine ⟨g.names_eq_of_vertex_eq hn, fun hn' => ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩ := h t a t' a' hn'
  · rfl
  · exact (g.vertex_vertexMap (t, b) hb.symm).symm

/-- When names are kept by the gluing and any two edges of tetrahedra with one pair of names are
glued directly, they are one edge exactly when their names agree. -/
theorem edge_eq_iff_names
    (hn : ∀ f c, c ≠ f.2 → n (g.partner f).1 (g.vertexMap f c) = n f.1 c)
    (h : ∀ t k l t' k' l', k ≠ l → k' ≠ l' → n t k = n t' k' → n t l = n t' l' →
      t = t' ∧ k = k' ∧ l = l' ∨ ∃ b, b ≠ k ∧ b ≠ l ∧ (g.partner (t, b)).1 = t' ∧
        g.vertexMap (t, b) k = k' ∧ g.vertexMap (t, b) l = l') (t : τ) (k l : Fin 4) (hkl : k ≠ l)
    (t' : τ) (k' l' : Fin 4) (hkl' : k' ≠ l') :
    g.edge t k l hkl = g.edge t' k' l' hkl' ↔ s(n t k, n t l) = s(n t' k', n t' l') := by
  constructor
  · intro he
    exact congrArg (Quot.lift (fun x : τ × TetrahedronEdge => (x.2 : Sym2 (Fin 4)).map (n x.1)) (by
      rintro ⟨s, x⟩ ⟨_, y⟩ ⟨b, hb, rfl, hy⟩
      change Sym2.map _ _ = Sym2.map _ (y : Sym2 (Fin 4))
      rw [hy, Sym2.map_map]
      refine Sym2.map_congr fun c hc => (hn (s, b) c ?_).symm
      rintro rfl
      exact hb hc)) he
  · have key : ∀ k' l' (hkl' : k' ≠ l'), n t k = n t' k' → n t l = n t' l' →
        g.edge t k l hkl = g.edge t' k' l' hkl' := by
      intro k' l' hkl' h1 h2
      obtain ⟨rfl, rfl, rfl⟩ | ⟨b, hk, hl, rfl, rfl, rfl⟩ := h t k l t' k' l' hkl hkl' h1 h2
      · rfl
      · refine Quot.sound ⟨b, ?_, rfl, rfl⟩
        change b ∉ s(k, l)
        simp [hk, hl]
    intro he
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key _ _ _ h1 h2
    · refine (key _ _ hkl'.symm h1 h2).trans ?_
      exact congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext Sym2.eq_swap))

end TetrahedralGluing

namespace Canon.Models

/-- The names of the vertices of the five tetrahedra. -/
def simplexNames : Fin 2 ⊕ Fin 3 → Fin 4 → Fin 5
  | .inl 0 => ![4, 1, 2, 3]
  | .inl 1 => ![0, 1, 2, 3]
  | .inr 0 => ![0, 4, 2, 3]
  | .inr 1 => ![0, 4, 1, 3]
  | .inr 2 => ![0, 4, 1, 2]

/-- The face on the other side of a face of the boundary of the 4-simplex. -/
def simplexPartner : (Fin 2 ⊕ Fin 3) × Fin 4 → (Fin 2 ⊕ Fin 3) × Fin 4
  | (.inl 0, a) => ![(.inl 1, 0), (.inr 0, 0), (.inr 1, 0), (.inr 2, 0)] a
  | (.inl 1, a) => ![(.inl 0, 0), (.inr 0, 1), (.inr 1, 1), (.inr 2, 1)] a
  | (.inr 0, a) => ![(.inl 0, 1), (.inl 1, 1), (.inr 1, 2), (.inr 2, 2)] a
  | (.inr 1, a) => ![(.inl 0, 2), (.inl 1, 2), (.inr 0, 2), (.inr 2, 3)] a
  | (.inr 2, a) => ![(.inl 0, 3), (.inl 1, 3), (.inr 0, 3), (.inr 1, 3)] a

/-- The vertices of the tetrahedra with one name. -/
def simplexMap : (Fin 2 ⊕ Fin 3) × Fin 4 → Perm (Fin 4)
  | (.inl 0, a) => ![1, swap 0 1, swap 0 1 * swap 1 2, swap 0 1 * swap 1 2 * swap 2 3] a
  | (.inl 1, a) => ![1, 1, swap 1 2, swap 1 2 * swap 2 3] a
  | (.inr 0, a) => ![swap 0 1, 1, 1, swap 2 3] a
  | (.inr 1, a) => ![swap 1 2 * swap 0 1, swap 1 2, 1, 1] a
  | (.inr 2, a) => ![swap 2 3 * swap 1 2 * swap 0 1, swap 2 3 * swap 1 2, swap 2 3, 1] a

/-- The boundary of the 4-simplex: five tetrahedra, any two of which have a face in common. -/
def simplexBoundary : TetrahedralGluing (Fin 2 ⊕ Fin 3) where
  partner := simplexPartner
  vertexMap := simplexMap
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The gluing keeps the names. -/
theorem simplexNames_vertexMap : ∀ f c, c ≠ f.2 →
    simplexNames (simplexBoundary.partner f).1 (simplexBoundary.vertexMap f c) =
      simplexNames f.1 c := by
  decide

/-- The vertices of the boundary of the 4-simplex are known by their names. -/
theorem vertex_simplexBoundary_eq_iff (t : Fin 2 ⊕ Fin 3) (a : Fin 4) (t' : Fin 2 ⊕ Fin 3)
    (a' : Fin 4) : simplexBoundary.vertex t a = simplexBoundary.vertex t' a' ↔
      simplexNames t a = simplexNames t' a' :=
  simplexBoundary.vertex_eq_iff_names simplexNames_vertexMap (by decide +kernel) t a t' a'

/-- The edges of the boundary of the 4-simplex are known by the names of their ends. -/
theorem edge_simplexBoundary_eq_iff (t : Fin 2 ⊕ Fin 3) (k l : Fin 4) (h : k ≠ l)
    (t' : Fin 2 ⊕ Fin 3) (k' l' : Fin 4) (h' : k' ≠ l') :
    simplexBoundary.edge t k l h = simplexBoundary.edge t' k' l' h' ↔
      s(simplexNames t k, simplexNames t l) = s(simplexNames t' k', simplexNames t' l') :=
  simplexBoundary.edge_eq_iff_names simplexNames_vertexMap (by decide +kernel) t k l h t' k' l' h'

open TruncatedDouble

/-- The edges of the doubled tetrahedron are known by their ends. -/
theorem edge_faceSwap_eq_iff (t : Fin 2) (k l : Fin 4) (h : k ≠ l) (t' : Fin 2)
    (k' l' : Fin 4) (h' : k' ≠ l') :
    faceSwap.edge t k l h = faceSwap.edge t' k' l' h' ↔ s(k, l) = s(k', l') :=
  faceSwap.edge_eq_iff_names (n := fun _ a => a) (fun _ _ _ => rfl)
    (fun t k l t' k' l' _ _ hk hl => by
      by_cases ht : t = t'
      · exact .inl ⟨ht, hk, hl⟩
      · obtain ⟨b, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {k, l}) (t := Finset.univ)
          (Finset.card_le_two.trans_lt (by decide))
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hb
        exact .inr ⟨b, hb.1, hb.2, (by decide : ∀ t t' : Fin 2, t ≠ t' → t.rev = t') t t' ht, hk,
          hl⟩) t k l h t' k' l' h'

/-- The old corners at the vertices `0` and `4` of the boundary of the 4-simplex are at one vertex
of the doubled tetrahedron. -/
theorem exists_vertex_faceSwap_eq : ∃ v, ∀ t k s a, a = 0 ∨ a = 1 →
    simplexBoundary.vertex (.inl t) k = simplexBoundary.vertex (.inr s) a →
      faceSwap.vertex t k = v := by
  refine ⟨faceSwap.vertex 0 0, fun t k s a ha h => ?_⟩
  obtain rfl : k = 0 := by
    replace h := (vertex_simplexBoundary_eq_iff _ _ _ _).1 h
    revert t k s a
    decide
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · rfl
  · exact faceSwap.vertex_vertexMap (0, 1) (c := 0) (by decide)

end Canon.Models
