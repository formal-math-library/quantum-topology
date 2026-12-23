import Canon.Other.Proofs.HigherCategory.Tangle.Structured
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UnitInterval

/-!
# Framed tangles

A framing of a family of `n`-dimensional tangles in `ℝ^(k + n)` is a splitting of the framing of
`ℝ^(k + n)` along the tangle: a path of frames from the last `n` coordinate vectors to a tangent
frame.
-/

open CategoryTheory Opposite Set

namespace Canon.HigherTangle

variable {n k : ℕ} {a b : SimplexCategory}

/-- The last `n` vectors of the standard basis of `ℝ^(k + n)`. -/
def lastVectors (n k : ℕ) (j : Fin n) : Fin (k + n) → ℝ := Pi.single (Fin.natAdd k j) 1

/-- A framing of a family of `n`-dimensional tangles in `ℝ^(k + n)` relative to the standard
framing of the ambient space, also called a splitting of it along the family: at each point a path
of linearly independent `n`-tuples of vectors from the last `n` standard basis vectors to a basis
of the tangent space, continuous in the point, the parameter and the time.


-/
@[ext]
structure Splitting (T : Set (Point (k + n) a.len)) where
  /-- The vectors of the path of frames. -/
  vec : T → unitInterval → Fin n → Fin (k + n) → ℝ
  continuous_vec : Continuous (Function.uncurry vec)
  linearIndependent : ∀ p t, LinearIndependent ℝ (vec p t)
  vec_zero : ∀ p, vec p 0 = lastVectors n k
  span_one : ∀ p : T, Submodule.span ℝ (range (vec p 1)) = tangentSpace T p.1

/-- The point of a family lying under a point of an open pullback of it. -/
noncomputable def IsOpenPullback.toBase {d : ℕ} {f : a ⟶ b} {T' : Set (Point d a.len)}
    {T : Set (Point d b.len)} (h : IsOpenPullback f T' T) (p : T') : T :=
  ⟨(p.1.1, TopologicalSimplex.map f p.1.2), (h p p.2).1⟩

theorem IsOpenPullback.continuous_toBase {d : ℕ} {f : a ⟶ b} {T' : Set (Point d a.len)}
    {T : Set (Point d b.len)} (h : IsOpenPullback f T' T) : Continuous h.toBase :=
  ((continuous_pull f).comp continuous_subtype_val).subtype_mk _

theorem IsOpenPullback.toBase_refl {d : ℕ} (T : Set (Point d a.len)) (p : T) :
    (IsOpenPullback.refl T).toBase p = p :=
  Subtype.ext (by simp [IsOpenPullback.toBase])

theorem IsOpenPullback.toBase_comp {d : ℕ} {c : SimplexCategory} {f : a ⟶ b} {g : c ⟶ a}
    {T : Set (Point d b.len)} {T' : Set (Point d a.len)} {T'' : Set (Point d c.len)}
    (h : IsOpenPullback f T' T) (h' : IsOpenPullback g T'' T') (p : T'') :
    h.toBase (h'.toBase p) = (h.comp h').toBase p :=
  Subtype.ext (by simp [IsOpenPullback.toBase])

/-- Restriction of a splitting along an open pullback. -/
noncomputable def Splitting.pull {f : a ⟶ b} {T' : Set (Point (k + n) a.len)}
    {T : Set (Point (k + n) b.len)} (h : IsOpenPullback f T' T) (φ : Splitting T) :
    Splitting T' where
  vec p := φ.vec (h.toBase p)
  continuous_vec := φ.continuous_vec.comp (h.continuous_toBase.prodMap continuous_id)
  linearIndependent _ := φ.linearIndependent _
  vec_zero _ := φ.vec_zero _
  span_one p := (φ.span_one _).trans (h.tangentSpace_eq p.2).symm

/-- Splittings as a kind of structure on families of tangles. -/
noncomputable def splittingStructure (n k : ℕ) : StructurePresheaf (k + n) :=
  StructurePresheaf.ofPull
    (fun _ T ↦ Splitting (n := n) (k := k) T)
    (fun h φ ↦ φ.pull h)
    (fun φ ↦ Splitting.ext (funext fun p ↦ congrArg φ.vec (IsOpenPullback.toBase_refl _ p)))
    (fun h h' φ ↦ Splitting.ext (funext fun p ↦
      congrArg φ.vec (IsOpenPullback.toBase_comp h h' p)))

end Canon.HigherTangle

namespace Canon

open HigherTangle

/-- The `(k + n)`-uple simplicial space of framed `n`-dimensional tangles in `ℝ^(k + n)`, the
framings being splittings of the standard framing.


-/
noncomputable abbrev PTangFr (n k : ℕ) : MultiSimplicialSpace (k + n) :=
  PTang.withStructure (n := n) (splittingStructure n k)

end Canon
