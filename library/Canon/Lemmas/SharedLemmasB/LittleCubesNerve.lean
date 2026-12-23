import Canon.Lemmas.FurtherNotions.LittleCubes.Comparison

/-!
# The infinity-operad of little cubes and the topological operad of little cubes

`Operad.rectilinearLittleCubes k` is the topological operad of rectilinear embeddings of cubes, and
`InfinityCat.LittleCubesOperad k` is the homotopy coherent nerve of a topological category that is
written down without it.  The nerve is that of the operad: it is the operadic nerve of a simplicial
operad whose operations with `n` inputs are the singular simplices of the `n`-ary operations of the
topological operad, with the same unit, the same composites and the same permutations of the inputs
at each point of a simplex.

## Main results

* `SharedLemmasB.LittleCubesNerve.nonempty_operadicNerve_iso`: the infinity-operad is the nerve of an
  operad with the spaces of operations of the topological operad.
* `SharedLemmasB.LittleCubesNerve.value_id`, `SharedLemmasB.LittleCubesNerve.value_relabel`,
  `SharedLemmasB.LittleCubesNerve.value_comp`: the structure of this operad is that of the topological
  operad.
-/

open CategoryTheory Simplicial Opposite InfinityCat FurtherNotions.LittleCubes
open FurtherNotions.SimplicialOperad (operadicNerve)

noncomputable section

namespace SharedLemmasB.LittleCubesNerve

variable {k : ℕ} {d : SimplexCategoryᵒᵖ}

/-- **The infinity-operad of little cubes is the nerve of the operad of little cubes**: it is the
operadic nerve of a simplicial operad with one colour, `FurtherNotions.LittleCubes.operad k`, whose
operations with `n` inputs are the singular simplices of the space of `n`-ary operations of the
little cubes operad. -/
theorem nonempty_operadicNerve_iso (k : ℕ) :
    Nonempty (operadicNerve (operad k) ≅ LittleCubesOperad k) ∧
      ∀ (n : ℕ) (X : Fin n → (operad k).Color) (Y : (operad k).Color),
        (operad k).Mul (Fin n) X Y =
          TopCat.toSSet.obj (TopCat.of ((Operad.rectilinearLittleCubes k).ops n)) :=
  ⟨⟨nerveIso k⟩, fun _ _ _ => rfl⟩

/-- The operation of the little cubes operad at a point of a singular simplex of operations. -/
def value {n : ℕ} {X : Fin n → (operad k).Color} {Y : (operad k).Color}
    (φ : ((operad k).Mul (Fin n) X Y).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    (Operad.rectilinearLittleCubes k).ops n :=
  TopCat.toSSetObjEquiv (TopCat.of ((Operad.rectilinearLittleCubes k).ops n)) d φ t

/-- The units agree. -/
theorem value_id (Y : (operad k).Color) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    value (((operad k).level d).relabel (Equiv.ofUnique (Fin 1) PUnit)
      (((operad k).level d).id Y)) t = (Operad.rectilinearLittleCubes k).one :=
  rfl

/-- The permutations of the inputs agree. -/
theorem value_relabel {m n : ℕ} (e : Fin m ≃ Fin n) {X : Fin n → (operad k).Color}
    {Y : (operad k).Color} (φ : ((operad k).Mul (Fin n) X Y).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    value (((operad k).level d).relabel e φ) t =
      (Operad.rectilinearLittleCubes k).relabel e.symm (value φ t) :=
  rfl

/-- The composites agree. -/
theorem value_comp {n : ℕ} {js : Fin n → ℕ} {X : ∀ i, Fin (js i) → (operad k).Color}
    {Y : Fin n → (operad k).Color} {Z : (operad k).Color}
    (φ : ∀ i, ((operad k).Mul (Fin (js i)) (X i) (Y i)).obj d)
    (ω : ((operad k).Mul (Fin n) Y Z).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    value (((operad k).level d).relabel finSigmaFinEquiv.symm
      (((operad k).level d).comp (I := fun i => Fin (js i)) (X := X) φ ω)) t =
      (Operad.rectilinearLittleCubes k).comp js (value ω t) fun i => value (φ i) t :=
  rfl

end SharedLemmasB.LittleCubesNerve
