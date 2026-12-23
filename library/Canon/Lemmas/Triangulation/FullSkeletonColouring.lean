/-
Flat colourings of a triangulation in which every set of at most three vertices is a simplex.
-/
import Canon.FiniteGauge.StateSum
import Canon.Lemmas.Triangulation.SimplexBoundaryColouring

/-!
# Flat colourings of a triangulation with a full `2`-skeleton

When every set of at most three vertices of a triangulation is a simplex, as in the boundary of a
simplex of dimension at least `3`, a flat colouring is determined by the colours of the edges
that leave the first vertex, and these colours are arbitrary: the colour of the edge `a < b` is
`(g_{0a})⁻¹ * g_{0b}`.  So a triangulation with `n + 1` vertices has `|G| ^ n` flat colourings.

* `TriangulationB.FlatColouring.natCard_of_forall_card_le_three`: the number of flat colourings.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

/-- The simplex of dimension `1` with two given vertices, in a triangulation in which every set
of at most three vertices is a simplex. -/
def pairSimplex (hT : ∀ s : Finset (Fin T.numVertices), s.Nonempty → s.card ≤ 3 → s ∈ T.faces)
    {a b : Fin T.numVertices} (h : a < b) : T.Simplex 1 :=
  ⟨{a, b}, hT _ (Finset.insert_nonempty _ _) ((Finset.card_pair h.ne).le.trans (by decide)),
    Finset.card_pair h.ne⟩

/-- The vertices of the simplex with two given vertices. -/
theorem vertex_pairSimplex
    (hT : ∀ s : Finset (Fin T.numVertices), s.Nonempty → s.card ≤ 3 → s ∈ T.faces)
    {a b : Fin T.numVertices} (h : a < b) :
    (pairSimplex hT h).vertex 0 = a ∧ (pairSimplex hT h).vertex 1 = b := by
  have hmono : StrictMono ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)
  have hmem : ∀ i, ![a, b] i ∈ (pairSimplex hT h).1 := by
    intro i
    change ![a, b] i ∈ ({a, b} : Finset _)
    fin_cases i <;> simp
  exact ⟨(pairSimplex hT h).vertex_eq_of_strictMono _ hmono hmem 0,
    (pairSimplex hT h).vertex_eq_of_strictMono _ hmono hmem 1⟩

/-- A simplex of dimension `1` is the simplex with its two vertices. -/
theorem eq_pairSimplex
    (hT : ∀ s : Finset (Fin T.numVertices), s.Nonempty → s.card ≤ 3 → s ∈ T.faces)
    (e : T.Simplex 1) :
    e = pairSimplex hT (e.vertex.strictMono (by decide : (0 : Fin 2) < 1)) := by
  apply Subtype.ext
  have h := Finset.map_orderEmbOfFin_univ e.1 e.2.2
  have h2 : (Finset.univ : Finset (Fin (1 + 1))) = {0, 1} := rfl
  rw [h2, Finset.map_insert, Finset.map_singleton] at h
  exact h.symm

/-- In a triangulation in which every set of at most three vertices is a simplex, the colours of
a flat colouring on the edges `a < b < c` satisfy `g_ab * g_bc = g_ac`. -/
theorem FlatColouring.apply_pairSimplex_mul
    (hT : ∀ s : Finset (Fin T.numVertices), s.Nonempty → s.card ≤ 3 → s ∈ T.faces)
    (c : T.FlatColouring G) {x y z : Fin T.numVertices} (hxy : x < y) (hyz : y < z) :
    c (pairSimplex hT hxy) * c (pairSimplex hT hyz) = c (pairSimplex hT (hxy.trans hyz)) := by
  have hcard : ({x, y, z} : Finset (Fin T.numVertices)).card = 3 :=
    Finset.card_eq_three.2 ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩
  let s : T.Simplex 2 := ⟨{x, y, z}, hT _ (Finset.insert_nonempty _ _) hcard.le, hcard⟩
  have hmono : StrictMono ![x, y, z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact hxy | exact hyz | exact hxy.trans hyz | exact absurd hij (by decide)
  have hmem : ∀ i, ![x, y, z] i ∈ s.1 := by
    intro i
    change ![x, y, z] i ∈ ({x, y, z} : Finset _)
    fin_cases i <;> simp
  have hv : ∀ i, s.vertex i = ![x, y, z] i := s.vertex_eq_of_strictMono _ hmono hmem
  have hedge : ∀ (i j : Fin 3) (hij : i < j) (h' : ![x, y, z] i < ![x, y, z] j),
      s.edge i j hij = pairSimplex hT h' := by
    intro i j hij h'
    apply Subtype.ext
    change ({s.vertex i, s.vertex j} : Finset _) = {![x, y, z] i, ![x, y, z] j}
    rw [hv, hv]
  have h := c.2 s
  rw [hedge 0 1 (by decide) hxy, hedge 1 2 (by decide) hyz,
    hedge 0 2 (by decide) (hxy.trans hyz)] at h
  exact h

/-- A triangulation with `n + 1` vertices in which every set of at most three vertices is a
simplex has `|G| ^ n` flat colourings by a group `G`: the colours of the edges leaving the first
vertex are arbitrary and determine the colouring. -/
theorem FlatColouring.natCard_of_forall_card_le_three {n : ℕ} (hn : T.numVertices = n + 1)
    (hT : ∀ s : Finset (Fin T.numVertices), s.Nonempty → s.card ≤ 3 → s ∈ T.faces) :
    Nat.card (T.FlatColouring G) = Nat.card G ^ n := by
  classical
  let v₀ : Fin T.numVertices := ⟨0, by omega⟩
  have hv₀ : ∀ v : Fin T.numVertices, v₀ ≤ v := fun v => Fin.mk_le_of_le_val (Nat.zero_le _)
  let H : ({v : Fin T.numVertices // v₀ < v} → G) → Fin T.numVertices → G :=
    fun h v => if hv : v₀ < v then h ⟨v, hv⟩ else 1
  let φ : T.FlatColouring G ≃ ({v : Fin T.numVertices // v₀ < v} → G) :=
    { toFun := fun c v => c (pairSimplex hT v.2)
      invFun := fun h => ⟨fun e => (H h (e.vertex 0))⁻¹ * H h (e.vertex 1), fun s => by
        beta_reduce
        rw [(s.vertex_edge 0 1 (by decide)).1, (s.vertex_edge 0 1 (by decide)).2,
          (s.vertex_edge 1 2 (by decide)).1, (s.vertex_edge 1 2 (by decide)).2,
          (s.vertex_edge 0 2 (by decide)).1, (s.vertex_edge 0 2 (by decide)).2]
        group⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext e
        have hlt : e.vertex 0 < e.vertex 1 := e.vertex.strictMono (by decide)
        change (H (fun v => c (pairSimplex hT v.2)) (e.vertex 0))⁻¹ *
          H (fun v => c (pairSimplex hT v.2)) (e.vertex 1) = c.1 e
        have h1 : H (fun v => c (pairSimplex hT v.2)) (e.vertex 1) =
            c (pairSimplex hT ((hv₀ _).trans_lt hlt)) := dif_pos ((hv₀ _).trans_lt hlt)
        rw [h1]
        by_cases h0 : v₀ < e.vertex 0
        · have h2 : H (fun v => c (pairSimplex hT v.2)) (e.vertex 0) = c (pairSimplex hT h0) :=
            dif_pos h0
          rw [h2, ← FlatColouring.apply_pairSimplex_mul hT c h0 hlt, inv_mul_cancel_left]
          exact congrArg c.1 (eq_pairSimplex hT e).symm
        · have h2 : H (fun v => c (pairSimplex hT v.2)) (e.vertex 0) = 1 := dif_neg h0
          have h3 : v₀ = e.vertex 0 := le_antisymm (hv₀ _) (not_lt.1 h0)
          rw [h2, inv_one, one_mul]
          exact congrArg c.1 (Subtype.ext
            ((congrArg (fun x => ({x, e.vertex 1} : Finset _)) h3).trans
              (congrArg Subtype.val (eq_pairSimplex hT e)).symm))
      right_inv := fun h => by
        funext v
        change (H h ((pairSimplex hT v.2).vertex 0))⁻¹ * H h ((pairSimplex hT v.2).vertex 1) = h v
        rw [(vertex_pairSimplex hT v.2).1, (vertex_pairSimplex hT v.2).2]
        have h0 : H h v₀ = 1 := dif_neg (lt_irrefl _)
        have h1 : H h v.1 = h v := dif_pos v.2
        rw [h0, h1, inv_one, one_mul] }
  have hcard : Nat.card {v : Fin T.numVertices // v₀ < v} = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
    change T.numVertices - 1 - 0 = n
    omega
  rw [Nat.card_congr φ, Nat.card_fun, hcard]

end TriangulationB
