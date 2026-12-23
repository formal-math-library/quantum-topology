import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne

/-!
# A `(2,1)`-category with a loop

The nerve of the `(2,1)`-category with four objects, the subsets of a set with two elements. There
is one arrow from each subset to every larger one, except that the empty set has a second, constant
arrow `0` to itself, with `0 * 0 = 0`. All `2`-cells are identities but one, a `2`-cell of order two
of the arrow from the empty set to the whole set; composed with the constant arrow it is trivial.

The nerve is given by the maps into it from a simplicial set `T`, the `Cell`s on `T`: a subset at
each vertex, a truth value on each edge (`false` for the constant arrow) and one on each triangle
(`true` for the `2`-cell that is no identity). Maps out of a product `L ⊗ Δ[1]` that are at the
empty set over `0` only are given by functions on the edges of `L`, the `Legs`.

## Main definitions

* `LoopSquare.sset`: the nerve.
* `LoopSquare.homEquiv`: the maps to the nerve are the cells.
* `LoopSquare.Legs`, `LoopSquare.Cell.toCell_legs`, `LoopSquare.Cell.legs_toCell`: cells on a
  product with `Δ[1]`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory SSet

namespace LoopSquare

section Faces

variable (L : SSet.{0})

/-! ### Faces of degenerate simplices and faces of faces in low dimensions -/

theorem δσ₀ (t : L _⦋0⦌) : L.δ 0 (L.σ 0 t) = t ∧ L.δ 1 (L.σ 0 t) = t :=
  ⟨δ_comp_σ_self_apply (S := L) 0 t, δ_comp_σ_succ_apply (S := L) 0 t⟩

theorem δσ₁ (e : L _⦋1⦌) :
    (L.δ 0 (L.σ 0 e) = e ∧ L.δ 1 (L.σ 0 e) = e ∧ L.δ 2 (L.σ 0 e) = L.σ 0 (L.δ 1 e)) ∧
      L.δ 0 (L.σ 1 e) = L.σ 0 (L.δ 0 e) ∧ L.δ 1 (L.σ 1 e) = e ∧ L.δ 2 (L.σ 1 e) = e :=
  ⟨⟨δ_comp_σ_self_apply (S := L) 0 e, δ_comp_σ_succ_apply (S := L) 0 e,
    δ_comp_σ_of_gt_apply (S := L) (i := 1) (j := 0) (by decide) e⟩,
    δ_comp_σ_of_le_apply (S := L) (i := 0) (j := 0) (by decide) e,
    δ_comp_σ_self_apply (S := L) 1 e, δ_comp_σ_succ_apply (S := L) 1 e⟩

theorem δσ₂ (s : L _⦋2⦌) :
    (L.δ 0 (L.σ 0 s) = s ∧ L.δ 1 (L.σ 0 s) = s ∧ L.δ 2 (L.σ 0 s) = L.σ 0 (L.δ 1 s) ∧
        L.δ 3 (L.σ 0 s) = L.σ 0 (L.δ 2 s)) ∧
      (L.δ 0 (L.σ 1 s) = L.σ 0 (L.δ 0 s) ∧ L.δ 1 (L.σ 1 s) = s ∧ L.δ 2 (L.σ 1 s) = s ∧
        L.δ 3 (L.σ 1 s) = L.σ 1 (L.δ 2 s)) ∧
      L.δ 0 (L.σ 2 s) = L.σ 1 (L.δ 0 s) ∧ L.δ 1 (L.σ 2 s) = L.σ 1 (L.δ 1 s) ∧
        L.δ 2 (L.σ 2 s) = s ∧ L.δ 3 (L.σ 2 s) = s :=
  ⟨⟨δ_comp_σ_self_apply (S := L) 0 s, δ_comp_σ_succ_apply (S := L) 0 s,
    δ_comp_σ_of_gt_apply (S := L) (i := 1) (j := 0) (by decide) s,
    δ_comp_σ_of_gt_apply (S := L) (i := 2) (j := 0) (by decide) s⟩,
    ⟨δ_comp_σ_of_le_apply (S := L) (i := 0) (j := 0) (by decide) s,
    δ_comp_σ_self_apply (S := L) 1 s, δ_comp_σ_succ_apply (S := L) 1 s,
    δ_comp_σ_of_gt_apply (S := L) (i := 2) (j := 1) (by decide) s⟩,
    δ_comp_σ_of_le_apply (S := L) (i := 0) (j := 1) (by decide) s,
    δ_comp_σ_of_le_apply (S := L) (i := 1) (j := 1) (by decide) s,
    δ_comp_σ_self_apply (S := L) 2 s, δ_comp_σ_succ_apply (S := L) 2 s⟩

theorem δδ₂ (s : L _⦋2⦌) :
    L.δ 0 (L.δ 1 s) = L.δ 0 (L.δ 0 s) ∧ L.δ 0 (L.δ 2 s) = L.δ 1 (L.δ 0 s) ∧
      L.δ 1 (L.δ 2 s) = L.δ 1 (L.δ 1 s) :=
  ⟨δ_comp_δ_apply (S := L) (i := 0) (j := 0) (by decide) s,
    δ_comp_δ_apply (S := L) (i := 0) (j := 1) (by decide) s,
    δ_comp_δ_apply (S := L) (i := 1) (j := 1) (by decide) s⟩

theorem δδ₃ (s : L _⦋3⦌) :
    L.δ 0 (L.δ 1 s) = L.δ 0 (L.δ 0 s) ∧ L.δ 0 (L.δ 2 s) = L.δ 1 (L.δ 0 s) ∧
      L.δ 0 (L.δ 3 s) = L.δ 2 (L.δ 0 s) ∧ L.δ 1 (L.δ 2 s) = L.δ 1 (L.δ 1 s) ∧
      L.δ 1 (L.δ 3 s) = L.δ 2 (L.δ 1 s) ∧ L.δ 2 (L.δ 3 s) = L.δ 2 (L.δ 2 s) :=
  ⟨δ_comp_δ_apply (S := L) (i := 0) (j := 0) (by decide) s,
    δ_comp_δ_apply (S := L) (i := 0) (j := 1) (by decide) s,
    δ_comp_δ_apply (S := L) (i := 0) (j := 2) (by decide) s,
    δ_comp_δ_apply (S := L) (i := 1) (j := 1) (by decide) s,
    δ_comp_δ_apply (S := L) (i := 1) (j := 2) (by decide) s,
    δ_comp_δ_apply (S := L) (i := 2) (j := 2) (by decide) s⟩

end Faces

/-! ### The simplicial set -/

/-- A cell on `T`, that is, a map from `T` to the nerve: a subset of a set with two elements at each
vertex, growing along edges, whether an edge at the empty set is the identity or the constant arrow,
and whether a triangle from the empty set to the whole set carries the `2`-cell that is no
identity. -/
structure Cell (T : SSet.{0}) where
  /-- The subset at a vertex. -/
  pt : T _⦋0⦌ → Bool × Bool
  /-- Whether an edge is different from the constant arrow. -/
  mul : T _⦋1⦌ → Bool
  /-- Whether the `2`-cell on a triangle is no identity. -/
  cell : T _⦋2⦌ → Bool
  pt_le (e : T _⦋1⦌) : pt (T.δ 1 e) ≤ pt (T.δ 0 e)
  mul_σ (t : T _⦋0⦌) : mul (T.σ 0 t) = true
  mul_of_ne (e : T _⦋1⦌) (h : pt (T.δ 0 e) ≠ ⊥) : mul e = true
  mul_δ (s : T _⦋2⦌) (h : pt (T.δ 0 (T.δ 0 s)) = ⊥) :
    mul (T.δ 1 s) = (mul (T.δ 2 s) && mul (T.δ 0 s))
  cell_σ (i : Fin 2) (e : T _⦋1⦌) : cell (T.σ i e) = false
  cell_of_ne (s : T _⦋2⦌) (h : pt (T.δ 1 (T.δ 2 s)) ≠ ⊥ ∨ pt (T.δ 0 (T.δ 0 s)) ≠ ⊤) :
    cell s = false
  /-- The `2`-cells on the faces of a tetrahedron agree; the one on the face opposite to the first
  vertex is composed with the arrow from the first vertex to the second. -/
  cocycle (r : T _⦋3⦌) :
    ((mul (T.δ 2 (T.δ 2 r)) && cell (T.δ 0 r)) ^^ cell (T.δ 1 r)) =
      (cell (T.δ 2 r) ^^ cell (T.δ 3 r))

namespace Cell

variable {S T : SSet.{0}}

theorem ext' {c d : Cell T} (h₀ : ∀ t, c.pt t = d.pt t) (h₁ : ∀ e, c.mul e = d.mul e)
    (h₂ : ∀ s, c.cell s = d.cell s) : c = d := by
  obtain ⟨pt, mul, cell, _, _, _, _, _, _, _⟩ := c
  obtain ⟨pt', mul', cell', _, _, _, _, _, _, _⟩ := d
  obtain rfl : pt = pt' := funext h₀
  obtain rfl : mul = mul' := funext h₁
  obtain rfl : cell = cell' := funext h₂
  rfl

/-- The restriction of a cell along a map. -/
@[simps]
def comap (c : Cell T) (f : S ⟶ T) : Cell S where
  pt t := c.pt (f.app _ t)
  mul e := c.mul (f.app _ e)
  cell s := c.cell (f.app _ s)
  pt_le e := by simpa only [SSet.δ_naturality_apply] using c.pt_le (f.app _ e)
  mul_σ t := by simpa only [SSet.σ_naturality_apply] using c.mul_σ (f.app _ t)
  mul_of_ne e h := c.mul_of_ne _ (by simpa only [SSet.δ_naturality_apply] using h)
  mul_δ s h := by
    simpa only [SSet.δ_naturality_apply] using
      c.mul_δ (f.app _ s) (by simpa only [SSet.δ_naturality_apply] using h)
  cell_σ i e := by simpa only [SSet.σ_naturality_apply] using c.cell_σ i (f.app _ e)
  cell_of_ne s h := c.cell_of_ne _ (by simpa only [SSet.δ_naturality_apply] using h)
  cocycle r := by simpa only [SSet.δ_naturality_apply] using c.cocycle (f.app _ r)

end Cell

/-- The nerve: its `n`-simplices are the cells on `Δ[n]`. -/
def sset : SSet.{0} where
  obj n := Cell (SSet.stdSimplex.obj n.unop)
  map f := ↾fun c => c.comap (SSet.stdSimplex.map f.unop)
  map_id n := ConcreteCategory.hom_ext _ _ fun c =>
    congrArg (fun g => Cell.comap c g) (SSet.stdSimplex.map_id n.unop)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun c =>
    congrArg (fun g => Cell.comap c g) (SSet.stdSimplex.map_comp g.unop f.unop)

variable {T : SSet.{0}}

/-- The map to the nerve given by a cell. -/
def ofCell (c : Cell T) : T ⟶ sset where
  app _ := ↾fun t => c.comap (yonedaEquiv.symm t)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t =>
    congrArg (fun g => Cell.comap c g)
      (yonedaEquiv_symm_naturality_left (X := T) f.unop t).symm

/-- The cell on the nerve that corresponds to the identity. -/
def univ : Cell sset where
  pt x := x.pt (yonedaEquiv (𝟙 Δ[0]))
  mul x := x.mul (yonedaEquiv (𝟙 Δ[1]))
  cell x := x.cell (yonedaEquiv (𝟙 Δ[2]))
  pt_le x := x.pt_le (yonedaEquiv (𝟙 _))
  mul_σ x := x.mul_σ (yonedaEquiv (𝟙 _))
  mul_of_ne x h := x.mul_of_ne (yonedaEquiv (𝟙 _)) h
  mul_δ x h := x.mul_δ (yonedaEquiv (𝟙 _)) h
  cell_σ i x := x.cell_σ i (yonedaEquiv (𝟙 _))
  cell_of_ne x h := x.cell_of_ne (yonedaEquiv (𝟙 _)) h
  cocycle x := x.cocycle (yonedaEquiv (𝟙 _))

theorem univ_comap_ofCell (c : Cell T) : univ.comap (ofCell c) = c :=
  Cell.ext' (fun t => congrArg c.pt (yonedaEquiv_symm_app_id t))
    (fun t => congrArg c.mul (yonedaEquiv_symm_app_id t))
    (fun t => congrArg c.cell (yonedaEquiv_symm_app_id t))

theorem map_objEquiv_app {n k : ℕ} (v : (Δ[n] : SSet.{0}) _⦋k⦌) :
    (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv v)).app _ (yonedaEquiv (𝟙 Δ[k])) = v :=
  SSet.stdSimplex.ext _ _ fun _ => rfl

theorem ofCell_univ_comap (f : T ⟶ sset) : ofCell (univ.comap f) = f := by
  ext ⟨⟨n⟩⟩ t
  refine Cell.ext' (fun v => ?_) (fun v => ?_) (fun v => ?_)
  · exact (congrArg (fun x => univ.pt x)
        (NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv v).op t)).trans
          (congrArg (f.app _ t).pt (map_objEquiv_app v))
  · exact (congrArg (fun x => univ.mul x)
        (NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv v).op t)).trans
          (congrArg (f.app _ t).mul (map_objEquiv_app v))
  · exact (congrArg (fun x => univ.cell x)
        (NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv v).op t)).trans
          (congrArg (f.app _ t).cell (map_objEquiv_app v))

/-- The maps to the nerve are the cells. -/
def homEquiv : (T ⟶ sset) ≃ Cell T where
  toFun f := univ.comap f
  invFun := ofCell
  left_inv := ofCell_univ_comap
  right_inv := univ_comap_ofCell

/-! ### Cells on a product with the interval -/

/-- The data of a map from `L ⊗ Δ[1]` to the nerve that is at the empty set over `0` and nowhere
else: a nonempty subset `pt` at each vertex, the arrow `u` of the empty set on each edge, and on
each edge that ends at the whole set two truth values `ψ` and `q`, of which `q` is a cocycle and `ψ`
vanishes on degenerate edges. -/
@[ext]
structure Legs (L : SSet.{0}) where
  /-- The subsets over `1`. -/
  pt : L _⦋0⦌ → Bool × Bool
  /-- The arrows over `0`. -/
  u : L _⦋1⦌ → Bool
  /-- The `2`-cells on the triangles that leave the end `0` at once. -/
  ψ : L _⦋1⦌ → Bool
  /-- The composite `2`-cells on the squares. -/
  q : L _⦋1⦌ → Bool
  pt_ne t : pt t ≠ ⊥
  pt_le e : pt (L.δ 1 e) ≤ pt (L.δ 0 e)
  u_σ t : u (L.σ 0 t) = true
  u_δ s : u (L.δ 1 s) = (u (L.δ 2 s) && u (L.δ 0 s))
  ψ_σ t : ψ (L.σ 0 t) = false
  ψ_of_ne e : pt (L.δ 0 e) ≠ ⊤ → ψ e = false
  q_of_ne e : pt (L.δ 0 e) ≠ ⊤ → q e = false
  q_δ s : q (L.δ 1 s) = ((u (L.δ 2 s) && q (L.δ 0 s)) ^^ q (L.δ 2 s))

namespace Legs

variable {L : SSet.{0}} (d : Legs L)

theorem q_σ (t : L _⦋0⦌) : d.q (L.σ 0 t) = false := by
  have h := d.q_δ (L.σ 0 (L.σ 0 t))
  simp only [δσ₁, δσ₀, d.u_σ, Bool.true_and, Bool.xor_self] at h
  exact h

/-- The `2`-cells of the map given by its legs. -/
def cell (x : (L ⊗ Δ[1] : SSet.{0}) _⦋2⦌) : Bool :=
  if x.2 0 = 0 ∧ x.2 2 = 1 then
    if x.2 1 = 0 then
      ((d.u (L.δ 2 x.1) && d.ψ (L.δ 0 x.1)) ^^ d.ψ (L.δ 1 x.1)) ^^ d.q (L.δ 2 x.1)
    else d.ψ (L.δ 1 x.1) ^^ d.ψ (L.δ 2 x.1)
  else false

/-- The map given by its legs. -/
def toCell : Cell (L ⊗ Δ[1]) where
  pt x := if x.2 0 = 0 then ⊥ else d.pt x.1
  mul x := if x.2 1 = 0 then d.u x.1 else true
  cell := d.cell
  pt_le := by
    rintro ⟨e, j⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    · exact d.pt_le e
    · exact bot_le
    · exact bot_le
  mul_σ := by
    rintro ⟨t, j⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    · rfl
    · exact d.u_σ t
  mul_of_ne := by
    rintro ⟨e, j⟩ h
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    · rfl
    · rfl
    · exact (h rfl).elim
  mul_δ := by
    rintro ⟨s, j⟩ h
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    · exact (d.pt_ne _ h).elim
    · exact (d.pt_ne _ h).elim
    · exact (d.pt_ne _ h).elim
    · exact d.u_δ s
  cell_σ := by
    rintro i ⟨e, j⟩
    obtain ⟨k, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i <;> fin_cases k
    · rfl
    · change (((d.u (L.δ 2 (L.σ 0 e)) && d.ψ (L.δ 0 (L.σ 0 e))) ^^ d.ψ (L.δ 1 (L.σ 0 e))) ^^
        d.q (L.δ 2 (L.σ 0 e))) = false
      simp only [δσ₁, d.u_σ, d.q_σ, Bool.true_and, Bool.xor_self]
    · rfl
    · rfl
    · change (d.ψ (L.δ 1 (L.σ 1 e)) ^^ d.ψ (L.δ 2 (L.σ 1 e))) = false
      simp only [δσ₁, Bool.xor_self]
    · rfl
  cell_of_ne := by
    rintro ⟨s, j⟩ h
    obtain ⟨k, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases k
    · rfl
    · have h2 : d.pt (L.δ 0 (L.δ 0 s)) ≠ ⊤ := h.resolve_left fun h => h rfl
      have h1 : d.pt (L.δ 0 (L.δ 2 s)) ≠ ⊤ := fun h' => h2 (top_le_iff.1 (by
        rw [← h', (δδ₂ L s).2.1]
        exact d.pt_le _))
      change (d.ψ (L.δ 1 s) ^^ d.ψ (L.δ 2 s)) = false
      rw [d.ψ_of_ne _ h1, d.ψ_of_ne _ (by rwa [(δδ₂ L s).1]), Bool.xor_self]
    · have h2 : d.pt (L.δ 0 (L.δ 0 s)) ≠ ⊤ := h.resolve_left fun h => h rfl
      have h1 : d.pt (L.δ 0 (L.δ 2 s)) ≠ ⊤ := fun h' => h2 (top_le_iff.1 (by
        rw [← h', (δδ₂ L s).2.1]
        exact d.pt_le _))
      change (((d.u (L.δ 2 s) && d.ψ (L.δ 0 s)) ^^ d.ψ (L.δ 1 s)) ^^ d.q (L.δ 2 s)) = false
      rw [d.q_of_ne _ h1, d.ψ_of_ne _ h2, d.ψ_of_ne _ (by rwa [(δδ₂ L s).1]), Bool.and_false,
        Bool.xor_self, Bool.xor_self]
    · rfl
  cocycle := by
    rintro ⟨s, j⟩
    obtain ⟨k, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases k
    · rfl
    · change ((true && false) ^^ (d.ψ (L.δ 1 (L.δ 1 s)) ^^ d.ψ (L.δ 2 (L.δ 1 s)))) =
        ((d.ψ (L.δ 1 (L.δ 2 s)) ^^ d.ψ (L.δ 2 (L.δ 2 s))) ^^
          (d.ψ (L.δ 1 (L.δ 3 s)) ^^ d.ψ (L.δ 2 (L.δ 3 s))))
      simp only [δδ₃]
      generalize d.ψ _ = a, d.ψ _ = b, d.ψ _ = c
      revert a b c
      decide
    · change ((d.u (L.δ 2 (L.δ 2 s)) && (d.ψ (L.δ 1 (L.δ 0 s)) ^^ d.ψ (L.δ 2 (L.δ 0 s)))) ^^
          (d.ψ (L.δ 1 (L.δ 1 s)) ^^ d.ψ (L.δ 2 (L.δ 1 s)))) =
        ((((d.u (L.δ 2 (L.δ 2 s)) && d.ψ (L.δ 0 (L.δ 2 s))) ^^ d.ψ (L.δ 1 (L.δ 2 s))) ^^
          d.q (L.δ 2 (L.δ 2 s))) ^^
          (((d.u (L.δ 2 (L.δ 3 s)) && d.ψ (L.δ 0 (L.δ 3 s))) ^^ d.ψ (L.δ 1 (L.δ 3 s))) ^^
            d.q (L.δ 2 (L.δ 3 s))))
      simp only [δδ₃]
      generalize d.u _ = u, d.ψ (L.δ 1 (L.δ 0 s)) = a, d.ψ (L.δ 2 (L.δ 0 s)) = b,
        d.ψ (L.δ 1 (L.δ 1 s)) = c, d.ψ (L.δ 2 (L.δ 1 s)) = e, d.ψ _ = f, d.q _ = g
      revert u a b c e f g
      decide
    · change ((d.u (L.δ 2 (L.δ 2 s)) && (((d.u (L.δ 2 (L.δ 0 s)) && d.ψ (L.δ 0 (L.δ 0 s))) ^^
          d.ψ (L.δ 1 (L.δ 0 s))) ^^ d.q (L.δ 2 (L.δ 0 s)))) ^^
          (((d.u (L.δ 2 (L.δ 1 s)) && d.ψ (L.δ 0 (L.δ 1 s))) ^^ d.ψ (L.δ 1 (L.δ 1 s))) ^^
            d.q (L.δ 2 (L.δ 1 s)))) =
        ((((d.u (L.δ 2 (L.δ 2 s)) && d.ψ (L.δ 0 (L.δ 2 s))) ^^ d.ψ (L.δ 1 (L.δ 2 s))) ^^
          d.q (L.δ 2 (L.δ 2 s))) ^^ false)
      have hu := d.u_δ (L.δ 3 s)
      have hq := d.q_δ (L.δ 3 s)
      simp only [δδ₃] at hu hq ⊢
      rw [hu, hq]
      generalize d.u (L.δ 2 (L.δ 2 s)) = u, d.u (L.δ 2 (L.δ 0 s)) = v,
        d.ψ (L.δ 0 (L.δ 0 s)) = a, d.ψ (L.δ 1 (L.δ 0 s)) = b, d.ψ (L.δ 1 (L.δ 1 s)) = c,
        d.q (L.δ 2 (L.δ 0 s)) = e, d.q (L.δ 2 (L.δ 2 s)) = f
      revert u v a b c e f
      decide
    · change ((d.u (L.δ 2 (L.δ 2 s)) && false) ^^ false) = (false ^^ false)
      rw [Bool.and_false]

/-- Legs are restricted along a map of the first factor. -/
theorem comap_toCell {L' : SSet.{0}} (d' : Legs L') (φ : L' ⟶ L)
    (hp : ∀ t, d.pt (φ.app _ t) = d'.pt t) (hu : ∀ e, d.u (φ.app _ e) = d'.u e)
    (hψ : ∀ e, d.ψ (φ.app _ e) = d'.ψ e) (hq : ∀ e, d.q (φ.app _ e) = d'.q e) :
    d.toCell.comap (φ ▷ Δ[1]) = d'.toCell := by
  refine Cell.ext' (fun x => ?_) (fun x => ?_) fun x => ?_
  · exact congrArg (fun y => if x.2 0 = 0 then ⊥ else y) (hp x.1)
  · exact congrArg (fun y => if x.2 1 = 0 then y else true) (hu x.1)
  · have h (i : Fin 3) : L.δ i (φ.app _ x.1) = φ.app _ (L'.δ i x.1) :=
      (SSet.δ_naturality_apply φ i x.1).symm
    change (if x.2 0 = 0 ∧ x.2 2 = 1 then if x.2 1 = 0 then
      ((d.u (L.δ 2 (φ.app _ x.1)) && d.ψ (L.δ 0 (φ.app _ x.1))) ^^ d.ψ (L.δ 1 (φ.app _ x.1))) ^^
        d.q (L.δ 2 (φ.app _ x.1)) else d.ψ (L.δ 1 (φ.app _ x.1)) ^^ d.ψ (L.δ 2 (φ.app _ x.1))
      else false) = _
    simp only [h, hu, hψ, hq]
    rfl

/-- The cocycle of legs on a product, along an edge of the second factor from its end. -/
theorem q_fst {K Z : SSet.{0}} (d : Legs (K ⊗ Z)) (k : K _⦋1⦌) (e : Z _⦋1⦌) :
    d.q (k, e) = ((d.u (K.σ 0 (K.δ 1 k), e) && d.q (k, Z.σ 0 (Z.δ 0 e))) ^^
      d.q (K.σ 0 (K.δ 1 k), e)) := by
  have h := d.q_δ (K.σ 0 k, Z.σ 1 e)
  change d.q (K.δ 1 (K.σ 0 k), Z.δ 1 (Z.σ 1 e)) =
    ((d.u (K.δ 2 (K.σ 0 k), Z.δ 2 (Z.σ 1 e)) && d.q (K.δ 0 (K.σ 0 k), Z.δ 0 (Z.σ 1 e))) ^^
      d.q (K.δ 2 (K.σ 0 k), Z.δ 2 (Z.σ 1 e))) at h
  simpa only [δσ₁] using h

/-- The cocycle of legs on a product, along an edge of the second factor from its start. -/
theorem q_snd {K Z : SSet.{0}} (d : Legs (K ⊗ Z)) (k : K _⦋1⦌) (e : Z _⦋1⦌) :
    d.q (k, e) = ((d.u (k, Z.σ 0 (Z.δ 1 e)) && d.q (K.σ 0 (K.δ 0 k), e)) ^^
      d.q (k, Z.σ 0 (Z.δ 1 e))) := by
  have h := d.q_δ (K.σ 1 k, Z.σ 0 e)
  change d.q (K.δ 1 (K.σ 1 k), Z.δ 1 (Z.σ 0 e)) =
    ((d.u (K.δ 2 (K.σ 1 k), Z.δ 2 (Z.σ 0 e)) && d.q (K.δ 0 (K.σ 1 k), Z.δ 0 (Z.σ 0 e))) ^^
      d.q (K.δ 2 (K.σ 1 k), Z.δ 2 (Z.σ 0 e))) at h
  simpa only [δσ₁] using h

end Legs

section Decode

open SSet.stdSimplex (objMk₁)

/-! The faces of the simplices of `Δ[1]` that are used below. -/

theorem δ_objMk :
    ((Δ[1] : SSet.{0}).δ 0 (objMk₁ 1 : Δ[1] _⦋3⦌) = objMk₁ 0 ∧
      (Δ[1] : SSet.{0}).δ 1 (objMk₁ 1 : Δ[1] _⦋3⦌) = objMk₁ 1 ∧
      (Δ[1] : SSet.{0}).δ 2 (objMk₁ 1 : Δ[1] _⦋3⦌) = objMk₁ 1 ∧
      (Δ[1] : SSet.{0}).δ 3 (objMk₁ 1 : Δ[1] _⦋3⦌) = objMk₁ 1) ∧
    ((Δ[1] : SSet.{0}).δ 0 (objMk₁ 2 : Δ[1] _⦋3⦌) = objMk₁ 1 ∧
      (Δ[1] : SSet.{0}).δ 1 (objMk₁ 2 : Δ[1] _⦋3⦌) = objMk₁ 1 ∧
      (Δ[1] : SSet.{0}).δ 2 (objMk₁ 2 : Δ[1] _⦋3⦌) = objMk₁ 2 ∧
      (Δ[1] : SSet.{0}).δ 3 (objMk₁ 2 : Δ[1] _⦋3⦌) = objMk₁ 2) ∧
    ((Δ[1] : SSet.{0}).δ 0 (objMk₁ 3 : Δ[1] _⦋3⦌) = objMk₁ 2 ∧
      (Δ[1] : SSet.{0}).δ 1 (objMk₁ 3 : Δ[1] _⦋3⦌) = objMk₁ 2 ∧
      (Δ[1] : SSet.{0}).δ 2 (objMk₁ 3 : Δ[1] _⦋3⦌) = objMk₁ 2 ∧
      (Δ[1] : SSet.{0}).δ 3 (objMk₁ 3 : Δ[1] _⦋3⦌) = objMk₁ 3) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    exact SSet.stdSimplex.ext _ _ (by decide)

theorem δ_objMk' :
    ((Δ[1] : SSet.{0}).δ 0 (objMk₁ 1 : Δ[1] _⦋2⦌) = objMk₁ 0 ∧
      (Δ[1] : SSet.{0}).δ 1 (objMk₁ 1 : Δ[1] _⦋2⦌) = objMk₁ 1 ∧
      (Δ[1] : SSet.{0}).δ 2 (objMk₁ 1 : Δ[1] _⦋2⦌) = objMk₁ 1) ∧
    ((Δ[1] : SSet.{0}).δ 0 (objMk₁ 2 : Δ[1] _⦋2⦌) = objMk₁ 1 ∧
      (Δ[1] : SSet.{0}).δ 1 (objMk₁ 2 : Δ[1] _⦋2⦌) = objMk₁ 1 ∧
      (Δ[1] : SSet.{0}).δ 2 (objMk₁ 2 : Δ[1] _⦋2⦌) = objMk₁ 2) ∧
    ((Δ[1] : SSet.{0}).δ 0 (objMk₁ 3 : Δ[1] _⦋2⦌) = objMk₁ 2 ∧
      (Δ[1] : SSet.{0}).δ 1 (objMk₁ 3 : Δ[1] _⦋2⦌) = objMk₁ 2 ∧
      (Δ[1] : SSet.{0}).δ 2 (objMk₁ 3 : Δ[1] _⦋2⦌) = objMk₁ 2) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    exact SSet.stdSimplex.ext _ _ (by decide)

theorem δ_interval : (Δ[1] : SSet.{0}).δ 0 (objMk₁ 1 : Δ[1] _⦋1⦌) = objMk₁ 0 ∧
    (Δ[1] : SSet.{0}).δ 1 (objMk₁ 1 : Δ[1] _⦋1⦌) = objMk₁ 1 :=
  ⟨SSet.stdSimplex.ext _ _ (by decide), SSet.stdSimplex.ext _ _ (by decide)⟩

theorem σ_objMk : (Δ[1] : SSet.{0}).σ 0 (objMk₁ 1 : Δ[1] _⦋0⦌) = objMk₁ 2 :=
  SSet.stdSimplex.ext _ _ (by decide)

theorem σ_interval : (Δ[1] : SSet.{0}).σ 1 (objMk₁ 1 : Δ[1] _⦋1⦌) = objMk₁ 1 :=
  SSet.stdSimplex.ext _ _ (by decide)

theorem δδ_objMk : ∀ i : Fin 5, 2 ≤ i → ∀ k : Fin 2,
    (Δ[1] : SSet.{0}).δ 2 ((Δ[1] : SSet.{0}).δ 2 (objMk₁ i : Δ[1] _⦋3⦌)) k =
      (objMk₁ 2 : (Δ[1] : SSet.{0}) _⦋1⦌) k := by
  decide

theorem δδ_objMk' (i : Fin 4) : (Δ[1] : SSet.{0}).δ 0 ((Δ[1] : SSet.{0}).δ 0
      (objMk₁ i : Δ[1] _⦋2⦌)) = (objMk₁ (if i = 3 then 1 else 0) : (Δ[1] : SSet.{0}) _⦋0⦌) :=
  SSet.stdSimplex.ext _ _ (by revert i; decide)

namespace Cell

variable {L : SSet.{0}} (c : Cell (L ⊗ Δ[1]))

/-- The arrows over `0`. -/
def legU (e : L _⦋1⦌) : Bool := c.mul (e, objMk₁ 2)

/-- The `2`-cells on the triangles that leave the end `0` at once. -/
def legψ (e : L _⦋1⦌) : Bool := c.cell (L.σ 0 e, objMk₁ 1)

/-- The composite `2`-cells on the squares. -/
def legQ (e : L _⦋1⦌) : Bool := c.legψ e ^^ c.cell (L.σ 1 e, objMk₁ 2)

theorem pt_zero_le_pt_one (t : L _⦋0⦌) : c.pt (t, objMk₁ 1) ≤ c.pt (t, objMk₁ 0) := by
  have h := c.pt_le (L.σ 0 t, objMk₁ 1)
  change c.pt (L.δ 1 (L.σ 0 t), Δ[1].δ 1 (objMk₁ 1)) ≤
    c.pt (L.δ 0 (L.σ 0 t), Δ[1].δ 0 (objMk₁ 1)) at h
  rwa [δ_interval.1, δ_interval.2, (δσ₀ L t).1, (δσ₀ L t).2] at h

theorem cell_one (h₁ : ∀ t, c.pt (t, objMk₁ 0) ≠ ⊥) (s : L _⦋2⦌) :
    c.cell (s, objMk₁ 1) = (c.legψ (L.δ 1 s) ^^ c.legψ (L.δ 2 s)) := by
  have h := c.cocycle (L.σ 0 s, objMk₁ 1)
  change ((_ && c.cell (L.δ 0 (L.σ 0 s), Δ[1].δ 0 (objMk₁ 1))) ^^
    c.cell (L.δ 1 (L.σ 0 s), Δ[1].δ 1 (objMk₁ 1))) =
      (c.cell (L.δ 2 (L.σ 0 s), Δ[1].δ 2 (objMk₁ 1)) ^^
        c.cell (L.δ 3 (L.σ 0 s), Δ[1].δ 3 (objMk₁ 1))) at h
  simp only [δ_objMk, δσ₂] at h
  rw [c.cell_of_ne (s, objMk₁ 0) (.inl (h₁ _)), Bool.and_false, Bool.false_xor] at h
  exact h

theorem mul_edge (i : Fin 5) (hi : 2 ≤ i) (s : L _⦋3⦌) :
    c.mul ((L ⊗ Δ[1] : SSet.{0}).δ 2 ((L ⊗ Δ[1] : SSet.{0}).δ 2 (s, objMk₁ i))) =
      c.legU (L.δ 2 (L.δ 2 s : L _⦋2⦌)) :=
  congrArg c.mul (Prod.ext rfl (SSet.stdSimplex.ext _ _ (δδ_objMk i hi)))

theorem pt_last (i : Fin 4) (s : L _⦋2⦌) :
    c.pt ((L ⊗ Δ[1] : SSet.{0}).δ 0 ((L ⊗ Δ[1] : SSet.{0}).δ 0 (s, objMk₁ i))) =
      c.pt (L.δ 0 (L.δ 0 s : L _⦋1⦌), objMk₁ (if i = 3 then 1 else 0)) :=
  congrArg c.pt (Prod.ext rfl (δδ_objMk' i))

theorem cell_two (h₁ : ∀ t, c.pt (t, objMk₁ 0) ≠ ⊥) (s : L _⦋2⦌) :
    c.cell (s, objMk₁ 2) =
      (((c.legU (L.δ 2 s) && c.legψ (L.δ 0 s)) ^^ c.legψ (L.δ 1 s)) ^^ c.legQ (L.δ 2 s)) := by
  have h := c.cocycle (L.σ 1 s, objMk₁ 2)
  rw [c.mul_edge 2 le_rfl] at h
  change ((c.legU (L.δ 2 (L.δ 2 (L.σ 1 s) : L _⦋2⦌)) &&
    c.cell (L.δ 0 (L.σ 1 s), Δ[1].δ 0 (objMk₁ 2))) ^^
    c.cell (L.δ 1 (L.σ 1 s), Δ[1].δ 1 (objMk₁ 2))) =
      (c.cell (L.δ 2 (L.σ 1 s), Δ[1].δ 2 (objMk₁ 2)) ^^
        c.cell (L.δ 3 (L.σ 1 s), Δ[1].δ 3 (objMk₁ 2))) at h
  simp only [δ_objMk, δσ₂] at h
  rw [c.cell_one h₁ s] at h
  rw [legQ, legψ]
  revert h
  generalize c.legU _ = u, c.cell (L.σ 0 (L.δ 0 s), objMk₁ 1) = a, c.legψ (L.δ 1 s) = b,
    c.legψ (L.δ 2 s) = e, c.cell (s, objMk₁ 2) = f,
    c.cell (L.σ 1 (L.δ 2 s), objMk₁ 2) = g
  revert u a b e f g
  decide

theorem legQ_δ (h₀ : ∀ t, c.pt (t, objMk₁ 1) = ⊥) (h₁ : ∀ t, c.pt (t, objMk₁ 0) ≠ ⊥)
    (s : L _⦋2⦌) :
    c.legQ (L.δ 1 s) = ((c.legU (L.δ 2 s) && c.legQ (L.δ 0 s)) ^^ c.legQ (L.δ 2 s)) := by
  have h := c.cocycle (L.σ 2 s, objMk₁ 3)
  rw [c.mul_edge 3 (by decide)] at h
  change ((c.legU (L.δ 2 (L.δ 2 (L.σ 2 s) : L _⦋2⦌)) &&
    c.cell (L.δ 0 (L.σ 2 s), Δ[1].δ 0 (objMk₁ 3))) ^^
    c.cell (L.δ 1 (L.σ 2 s), Δ[1].δ 1 (objMk₁ 3))) =
      (c.cell (L.δ 2 (L.σ 2 s), Δ[1].δ 2 (objMk₁ 3)) ^^
        c.cell (L.δ 3 (L.σ 2 s), Δ[1].δ 3 (objMk₁ 3))) at h
  simp only [δ_objMk, δσ₂] at h
  have h3 : c.cell (s, objMk₁ 3) = false := c.cell_of_ne _ (.inr (by
    rw [c.pt_last 3]
    exact (h₀ _).trans_ne bot_ne_top))
  rw [c.cell_two h₁ s, h3] at h
  rw [legQ, legQ, legQ] at *
  revert h
  generalize c.legU _ = u, c.cell (L.σ 1 (L.δ 0 s), objMk₁ 2) = a,
    c.cell (L.σ 1 (L.δ 1 s), objMk₁ 2) = b, c.cell (L.σ 1 (L.δ 2 s), objMk₁ 2) = e,
    c.legψ (L.δ 0 s) = f, c.legψ (L.δ 1 s) = g, c.legψ (L.δ 2 s) = k
  revert u a b e f g k
  decide

theorem legψ_σ (t : L _⦋0⦌) : c.legψ (L.σ 0 t) = false :=
  (congrArg c.cell (Prod.ext (σ_comp_σ_apply (S := L) (i := 0) (j := 0) le_rfl t)
    σ_interval.symm)).trans (c.cell_σ 1 (L.σ 0 t, objMk₁ 1))

theorem legψ_of_ne (e : L _⦋1⦌) (h : c.pt (L.δ 0 e, objMk₁ 0) ≠ ⊤) : c.legψ e = false :=
  c.cell_of_ne _ (.inr (by
    rw [c.pt_last 1, (δσ₁ L e).1.1]
    exact h))

theorem legQ_of_ne (e : L _⦋1⦌) (h : c.pt (L.δ 0 e, objMk₁ 0) ≠ ⊤) : c.legQ e = false := by
  rw [legQ, c.legψ_of_ne e h, Bool.false_xor]
  refine c.cell_of_ne _ (.inr ?_)
  rw [c.pt_last 2, (δσ₁ L e).2.1, (δσ₀ L _).1]
  exact h

/-- The legs of a cell on `L ⊗ Δ[1]` that is at the empty set over `0` and nowhere else. -/
def legs (h₀ : ∀ t, c.pt (t, objMk₁ 1) = ⊥) (h₁ : ∀ t, c.pt (t, objMk₁ 0) ≠ ⊥) : Legs L where
  pt t := c.pt (t, objMk₁ 0)
  u := c.legU
  ψ := c.legψ
  q := c.legQ
  pt_ne := h₁
  pt_le e := c.pt_le (e, objMk₁ 0)
  u_σ t := by
    have h := c.mul_σ (t, objMk₁ 1)
    change c.mul (L.σ 0 t, Δ[1].σ 0 (objMk₁ 1)) = true at h
    rwa [σ_objMk] at h
  u_δ s := by
    have h := c.mul_δ (s, objMk₁ 3) ((c.pt_last 3 s).trans (h₀ _))
    change c.mul (L.δ 1 s, Δ[1].δ 1 (objMk₁ 3)) =
      (c.mul (L.δ 2 s, Δ[1].δ 2 (objMk₁ 3)) && c.mul (L.δ 0 s, Δ[1].δ 0 (objMk₁ 3))) at h
    simp only [δ_objMk'] at h
    exact h
  ψ_σ := c.legψ_σ
  ψ_of_ne := c.legψ_of_ne
  q_of_ne := c.legQ_of_ne
  q_δ := c.legQ_δ h₀ h₁

/-- Such a cell is given by its legs. -/
theorem toCell_legs (h₀ : ∀ t, c.pt (t, objMk₁ 1) = ⊥) (h₁ : ∀ t, c.pt (t, objMk₁ 0) ≠ ⊥) :
    (c.legs h₀ h₁).toCell = c := by
  refine Cell.ext' ?_ ?_ ?_
  · rintro ⟨t, j⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    · rfl
    · exact (h₀ t).symm
  · rintro ⟨e, j⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    · exact (c.mul_of_ne _ (h₁ _)).symm
    · exact (c.mul_of_ne _ (h₁ _)).symm
    · rfl
  · rintro ⟨s, j⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    · exact (c.cell_of_ne _ (.inl (h₁ _))).symm
    · exact (c.cell_one h₁ s).symm
    · exact (c.cell_two h₁ s).symm
    · refine (c.cell_of_ne _ (.inr ?_)).symm
      exact ((c.pt_last 3 s).trans (h₀ _)).trans_ne bot_ne_top

/-- Legs are those of the cell that they give, so they are the same thing as such cells. -/
theorem legs_toCell (d : Legs L) :
    d.toCell.legs (fun _ => rfl) (fun t => d.pt_ne t) = d := by
  have hψ (e : L _⦋1⦌) : d.toCell.legψ e = d.ψ e := by
    change (d.ψ (L.δ 1 (L.σ 0 e)) ^^ d.ψ (L.δ 2 (L.σ 0 e))) = d.ψ e
    rw [(δσ₁ L e).1.2.1, (δσ₁ L e).1.2.2, d.ψ_σ, Bool.xor_false]
  have hq (e : L _⦋1⦌) : d.toCell.legQ e = d.q e := by
    refine (congrArg (· ^^ _) (hψ e)).trans ?_
    change (d.ψ e ^^ (((d.u (L.δ 2 (L.σ 1 e)) && d.ψ (L.δ 0 (L.σ 1 e))) ^^
      d.ψ (L.δ 1 (L.σ 1 e))) ^^ d.q (L.δ 2 (L.σ 1 e)))) = d.q e
    rw [(δσ₁ L e).2.1, (δσ₁ L e).2.2.1, (δσ₁ L e).2.2.2, d.ψ_σ, Bool.and_false, Bool.false_xor,
      ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  exact Legs.ext rfl rfl (funext hψ) (funext hq)

end Cell

end Decode

end LoopSquare
