import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule.Bicategory
import Canon.Lemmas.Subfactor.HilbertGraph.Model
import Canon.Lemmas.Subfactor.HilbertGraph.Summand
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.PrincipalGraph.Pointed
import Mathlib.CategoryTheory.Retract

/-!
# The principal graph of a bimodule

Let `X` be a bimodule over von Neumann algebras `P` and `Q` and `X'` its conjugate. The vertices of
the principal graph of `X` are the irreducible bimodules that are direct summands of the relative
tensor powers `X ⊠ X' ⊠ X ⊠ ⋯`, up to isomorphism. Those of even length are bimodules over `P` and
`P`, those of odd length over `P` and `Q`. An even vertex `Y` and an odd vertex `Z` are joined by as
many edges as `Z` occurs in `Y ⊠ X`. The base is the class of the standard form of `P`.

For a subfactor `N ≤ M` and `X = L²(M)` over `N` and `M`, with conjugate `L²(M)` over `M` and `N`,
this is the principal graph, and with the two exchanged the dual principal graph.

## Main definitions

* `VonNeumannAlgebra.Bimodule.evenPower X X' k`: the tensor power with `2 k` factors.
* `VonNeumannAlgebra.Bimodule.IsPrincipalGraph X X' Γ`: the pointed graph `Γ` is the principal graph
  of `X`.
* `VonNeumannAlgebra.Bimodule.leftInclusion`, `VonNeumannAlgebra.Bimodule.rightInclusion`: `L²(M)`
  as a bimodule over `N` and `M`, and over `M` and `N`.
-/

universe u v

open CategoryTheory BimoduleBicategory

noncomputable section

namespace VonNeumannAlgebra.Bimodule

variable {P Q : Obj.{u}} (X : P ⟶ Q) (X' : Q ⟶ P)

/-- The relative tensor power `X ⊠ X' ⊠ ⋯ ⊠ X ⊠ X'` with `2 k` factors, which is the standard form
of `P` for `k = 0`. -/
def evenPower : ℕ → (P ⟶ P)
  | 0 => 𝟙 P
  | k + 1 => (evenPower k ≫ X) ≫ X'

/-- A bimodule over `P` and `P` or over `P` and `Q`. -/
abbrev Label (P Q : Obj.{u}) : Type (u + 1) :=
  (P ⟶ P) ⊕ (P ⟶ Q)

/-- The bimodule is irreducible and a direct summand of a relative tensor power of `X` and `X'`. -/
def Label.IsVertex : Label P Q → Prop
  | .inl Y => IsIrreducible Y ∧ ∃ k, Nonempty (Retract Y (evenPower X X' k))
  | .inr Z => IsIrreducible Z ∧ ∃ k, Nonempty (Retract Z (evenPower X X' k ≫ X))

/-- The bimodules are over the same algebras and isomorphic. -/
def Label.Iso : Label P Q → Label P Q → Prop
  | .inl Y, .inl Y' => Nonempty (Y ≅ Y')
  | .inr Z, .inr Z' => Nonempty (Z ≅ Z')
  | _, _ => False

/-- The number of edges: the multiplicity of `Z` in `Y ⊠ X`, which is the dimension of the space of
maps of bimodules from `Z` to `Y ⊠ X`. -/
def Label.edges : Label P Q → Label P Q → ℕ
  | .inl Y, .inr Z => Module.finrank ℂ (homs Z (Y ≫ X))
  | .inr Z, .inl Y => Module.finrank ℂ (homs Z (Y ≫ X))
  | _, _ => 0

/-- The pointed graph `Γ` is the principal graph of the bimodule `X` with conjugate `X'`. -/
def IsPrincipalGraph {V : Type v} (Γ : PointedGraph V) : Prop :=
  ∃ L : V → Label P Q, (∀ v, (L v).IsVertex X X') ∧ (∀ v w, (L v).Iso (L w) → v = w) ∧
    (∀ l : Label P Q, l.IsVertex X X' → ∃ v, l.Iso (L v)) ∧
    (∀ v w, Γ.adj v w = (L v).edges X (L w)) ∧ (L Γ.base).Iso (.inl (𝟙 P))

section Inclusion

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The inclusion of a von Neumann subalgebra, as a normal homomorphism. -/
abbrev inclusion (hle : N ≤ M) : NormalStarAlgHom N M :=
  VonNeumannAlgCat.inclusion hle

/-- `L²(M)` as an `N`-`M` bimodule. -/
abbrev leftInclusion (hle : N ≤ M) (S : StandardForm N) (T : StandardForm M) : of S ⟶ of T :=
  pullLeft (inclusion hle) T.toBimodule

/-- `L²(M)` as an `M`-`N` bimodule, the conjugate of `leftInclusion`. -/
abbrev rightInclusion (hle : N ≤ M) (S : StandardForm N) (T : StandardForm M) : of T ⟶ of S :=
  pullRight (inclusion hle) T.toBimodule

end Inclusion

end VonNeumannAlgebra.Bimodule
