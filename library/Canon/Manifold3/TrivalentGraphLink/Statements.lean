/-
Statement: the links attached to trivalent graphs span the graded pieces of Ohtsuki's filtration
in the degrees divisible by three.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.FiniteType.FiltrationFrom
import Canon.Manifold3.TrivalentGraphLink

open Manifold3
open scoped Manifold

/-- **Ohtsuki's graded piece in degree `3n` is spanned by trivalent graphs.**  Let `F_k` be
Ohtsuki's filtration `Manifold3.asFiltrationFrom ℚ k` of the rational vector space on the oriented
integral homology 3-spheres, by links with at least `k` components.  Let `Γ`
run over the trivalent graphs with `2n` vertices, loops, multiple edges, several components and
the empty graph allowed, embedded in the 3-sphere by a ribbon neighbourhood `G`, with any cyclic
orders at the vertices (`ends`) and any half twists of the bands (`marked`), and let `L` with the
tube `T` run over the links attached to `Γ`: `3n` components, one along each edge, the figure's
Borromean rings at each vertex, framings `+1`.  Then for every natural number `n`:

* each such link is admissible, that is algebraically split and unit-framed, and has a bracket
  `[S³, L]`: surgery along each of its sublinks gives an integral homology sphere;
* the space `F_{3n}` is the sum of `F_{3n+1}` and of the span of the elements `[S³, L]`; that is,
  the classes of these elements span `F_{3n}/F_{3n+1}`.

Catalogue: qt-thm-w-ohtsuki-graded-piece-in-degree-3n-is-spanned-by
First proved or stated (we believe): Garoufalidis, Ohtsuki (1998), On finite type 3-manifold invariants III: manifold weight systems [for deframed graphs]; Ohtsuki (1996), Finite type invariants of integral homology 3-spheres [spanning by uni-trivalent graphs]. -/
theorem Manifold3.iSup_asFiltration_eq_sup_span_trivalentGraphLinks (n : ℕ) :
    (∀ (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
          (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
        (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 * n))
        (T : Knot.Tube L)
        (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
          Fin G.numEdges × Bool)
        (marked : Fin G.numEdges → Bool),
        G.numNodes = 2 * n → G.IsTrivalentGraphLink ends marked T →
        IsAlgebraicallySplit L ∧ T.HasUnitFraming ∧
          ∃ x, IsLinkBracket ℚ
            (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                    orientation := Manifold.sphereOrientation 3 }) T x) ∧
    asFiltrationFrom ℚ (3 * n) =
      asFiltrationFrom ℚ (3 * n + 1) ⊔
        Submodule.span ℚ {x | ∃
          (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
            (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
          (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 * n))
          (T : Knot.Tube L)
          (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
            Fin G.numEdges × Bool)
          (marked : Fin G.numEdges → Bool),
          G.numNodes = 2 * n ∧ G.IsTrivalentGraphLink ends marked T ∧
            IsLinkBracket ℚ
              (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                      orientation := Manifold.sphereOrientation 3 }) T x} := sorry
