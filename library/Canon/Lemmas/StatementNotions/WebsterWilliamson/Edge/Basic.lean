import Canon.Soergel.Bimodule
import Canon.Soergel.HochschildHomology

/-!
# The Koszul complexes of a closed braid

The strands of a braid word of length `m` pass the levels `0, …, m`. The polynomial ring in the
variables of all the levels carries a Koszul complex for every choice of a triangular or a full
matrix at each letter. Its elements are the relations of the letters and those that close the braid.
The choices are the vertices of a cube, and the crossings give the maps along its edges.

## Main definitions

* `StatementNotions.WebsterWilliamson.cubeDiff`, `StatementNotions.WebsterWilliamson.CubeHomology`: the
  complex of a cube of modules and its cohomology.
* `StatementNotions.WebsterWilliamson.Edge.relation`: the elements of the Koszul complex at a vertex.
* `StatementNotions.WebsterWilliamson.Edge.chains`, `StatementNotions.WebsterWilliamson.Edge.cycles`,
  `StatementNotions.WebsterWilliamson.Edge.boundaries`: the parts of the Koszul complex.
* `StatementNotions.WebsterWilliamson.Edge.cross`: the map of a crossing.
-/

universe v

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Soergel

section Cube

variable {K : Type*} [CommRing K] {m : ℕ} {G : Finset (Fin m) → Type v} [∀ T, AddCommGroup (G T)]
  [∀ T, Module K (G T)]

/-- The differential of the complex of a cube of modules. -/
def cubeDiff (D : ∀ T, ∀ a ∈ T, G (T.erase a) →ₗ[K] G T) {c c' : ℤ} (h : c + 1 = c') :
    (∀ T : {T : Finset (Fin m) // (T.card : ℤ) = c}, G T.1) →ₗ[K]
      (∀ T : {T : Finset (Fin m) // (T.card : ℤ) = c'}, G T.1) :=
  LinearMap.pi fun T => ∑ a : {a // a ∈ T.1}, ((-1 : ℤ) ^ (T.1.filter (· < a.1)).card) •
    D T.1 a.1 a.2 ∘ₗ LinearMap.proj (⟨T.1.erase a.1, by
      have := Finset.card_erase_add_one a.2
      have := T.2
      omega⟩ : {T : Finset (Fin m) // (T.card : ℤ) = c})

/-- The cohomology of the complex of a cube of modules. -/
abbrev CubeHomology (D : ∀ T, ∀ a ∈ T, G (T.erase a) →ₗ[K] G T) (c : ℤ) : Type v :=
  LinearMap.ker (cubeDiff D (c := c) rfl) ⧸
    (LinearMap.range (cubeDiff D (sub_add_cancel c 1))).submoduleOf
      (LinearMap.ker (cubeDiff D (c := c) rfl))

end Cube

namespace Edge

open MvPolynomial

variable (K : Type) [CommRing K] {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The polynomial ring in the variables of the levels. -/
abbrev Poly : Type := MvPolynomial (Fin (w.length + 1) × Fin n) K

/-- The indices of the relations: `(0, q)` closes the braid, and `(a + 1, q)` belongs to the letter
`a`. -/
abbrev Index : Type := Fin ((w.length + 1) * n)

variable {w}

/-- The first of the two strands of a letter. -/
def fst (a : Fin w.length) : Fin n := lo n (w.get a).1

/-- The second of the two strands of a letter. -/
def snd (a : Fin w.length) : Fin n := hi n (w.get a).1

/-- The matrix of the letter `a` is triangular at the vertex `T` of the cube: for a positive letter
if `a` does not belong to `T`, for a negative letter if it does. -/
def IsTriangular (T : Finset (Fin w.length)) (a : Fin w.length) : Prop :=
  if (w.get a).2 then a ∉ T else a ∈ T

instance (T : Finset (Fin w.length)) : DecidablePred (IsTriangular T) := fun a => by
  unfold IsTriangular
  infer_instance

/-- The index of the relation of a letter that depends on the vertex. -/
def special (a : Fin w.length) : Index w := finProdFinEquiv (a.succ, fst a)

/-- The character of the entry below the diagonal. -/
def character (a : Fin w.length) : Poly K w := X (a.castSucc, snd a) - X (a.succ, fst a)

variable (w)

/-- The relations at a vertex. -/
def relation (T : Finset (Fin w.length)) (b : Index w) : Poly K w :=
  let q := (finProdFinEquiv.symm b).2
  Fin.cases (X (0, q) - X (Fin.last _, q))
    (fun a => if q = fst a then (X (a.castSucc, q) - X (a.succ, q)) *
        (if IsTriangular T a then 1 else character K a)
      else if q = snd a then X (a.castSucc, fst a) + X (a.castSucc, snd a) -
        X (a.succ, fst a) - X (a.succ, snd a)
      else X (a.castSucc, q) - X (a.succ, q)) (finProdFinEquiv.symm b).1

/-- The Koszul differential at a vertex. -/
def diff (T : Finset (Fin w.length)) :
    (Finset (Index w) → Poly K w) →ₗ[K] (Finset (Index w) → Poly K w) :=
  koszulDiff fun b => LinearMap.mulLeft K (relation K w T b)

/-- Half the weight of the symbol of a set of relations. -/
def halfWeight (T : Finset (Fin w.length)) (B : Finset (Index w)) : ℕ :=
  (Finset.univ.filter fun a => (w.get a).2 ∧ a ∉ T).card + B.card +
    (Finset.univ.filter fun a => special a ∈ B ∧ ¬ IsTriangular T a).card

/-- The chains of degree `p` and weight `s`. -/
def chains (T : Finset (Fin w.length)) (p : ℕ) (s : ℤ) : Submodule K (Finset (Index w) → Poly K w) :=
  Submodule.pi Set.univ fun B => if B.card = p then
    weightedHomogeneousSubmodule K (fun _ => (2 : ℤ)) (s - 2 * halfWeight w T B) else ⊥

/-- The cycles of degree `p` and weight `s`. -/
def cycles (T : Finset (Fin w.length)) (p : ℕ) (s : ℤ) :
    Submodule K (Finset (Index w) → Poly K w) :=
  chains K w T p s ⊓ LinearMap.ker (diff K w T)

/-- The boundaries of degree `p` and weight `s`. -/
def boundaries (T : Finset (Fin w.length)) (p : ℕ) (s : ℤ) :
    Submodule K (Finset (Index w) → Poly K w) :=
  (chains K w T (p + 1) s).map (diff K w T)

variable {w}

/-- The map of the crossing `a`, from a vertex without `a` to the vertex with `a`. -/
def cross (a : Fin w.length) :
    (Finset (Index w) → Poly K w) →ₗ[K] (Finset (Index w) → Poly K w) :=
  LinearMap.pi fun B => (if (special a ∈ B ↔ (w.get a).2) then 1 else
    LinearMap.mulLeft K (character K a)) ∘ₗ LinearMap.proj B

end Edge

end StatementNotions.WebsterWilliamson
