/-
The skein characterization of the Jones polynomial: proof.
-/
import Canon.LinkPoly.JonesSkein.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.LinkPoly.JonesUnique

/-!
# The skein characterization of the Jones polynomial: proof

The statement `LinkPoly.jones_skein_characterization` has five parts.  A link has a diagram
because it is isotopic to a link whose vertical projection is regular; the invariance of the
Jones polynomial of a diagram is Reidemeister's theorem for codes together with the behaviour of
the Kauffman bracket under the moves; the skein relation is a computation with the state sum at
one crossing; the value on the unknot follows from the invariance; and the uniqueness is the
skein induction on the number of crossings and on the number of crossing changes that unknot a
diagram.
-/

open scoped Manifold

open LaurentPolynomial

/- The statement is elaborated with the model space charted by itself; the imports of this file
also bring the charted space structure of a bundled topological space, so the former is given
priority here. -/
attribute [local instance 2000] chartedSpaceSelf

namespace LinkPoly

/-- Every oriented link in `ℝ³` has an oriented diagram; the Jones polynomial of the link does
not depend on the diagram nor on the link within its isotopy class, satisfies the skein relation
`t⁻¹ J(L₊) - t J(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) J(L₀)`, is `1` on the unknot, and is the only
isotopy invariant of oriented links with at least one component that has these two properties;
proved.

Route: the first source leaves the statement as an exercise and the second states it without
proof; the classical argument is followed.  Diagrams: a link is isotopic to a link whose vertical
projection is regular, and a plane diagram has a code; together
`Diagram.PD.exists_isDiagramOf_link`.  Invariance: two oriented diagrams of isotopic links differ
by relabellings and oriented Reidemeister moves
(`Diagram.PD.IsDiagramOf.orientedReidemeisterEquivalent`), and the bracket with the writhe factor
does not change under them (`LinkPoly.jones_eq_of_orientedReidemeisterEquivalent`); together
`LinkPoly.jones_eq_of_isDiagramOf_of_isotopic`.
Skein relation: `LinkPoly.jones_skein`, from the two smoothings of the Kauffman bracket at the
crossing and the writhes of the three diagrams.  Unknot: the diagram without crossings of one
circle has Jones polynomial `1` (`LinkPoly.jones_of_crossingless_of_loops_eq_one`) and is a
diagram of the unknot, so every diagram of the unknot has
(`LinkPoly.jones_eq_one_of_isDiagramOf_unknot`).
Uniqueness: `LinkPoly.jones_unique`, an application of `Knot.skein_unique` with the units `t⁻¹`,
`t` and the regular element `t ^ (1 / 2) - t ^ (-1 / 2)` (`LinkPoly.isLeftRegular_T_sub_T`).  Its
proof is the induction `Knot.skein_induction` on the number of crossings of a diagram and, for a
fixed number, on the number of crossings at which the diagram differs from a diagram of the
trivial link on the same curves.  Such a diagram exists because the curves can be lifted with
the heights `3 i + cos (s - b i)` to a link that is isotopic to the trivial link
(`Diagram.PlaneDiagram.exists_isDiagramOf_unlink`, `Knot.isotopic_unlink_of_height_eq`).  A
crossing where the two differ is changed (`Diagram.PD.IsMarking.exists_crossingChange`) and
smoothed along the orientation (`Diagram.PD.IsMarking.exists_presents_resolve`, the plane diagram
with the two branches joined by corner curves), which gives links with diagrams forming a skein
triple; the relation and the two units reduce the value to values known by induction.  The values
on the trivial links follow from the value on the unknot by the skein triple of a kink
(`Diagram.presents_kinkCode`), where the regularity of `t ^ (1 / 2) - t ^ (-1 / 2)` is used.
Departures: the Jones polynomial of a diagram is the Kauffman state sum with the writhe factor
in the variable `t ^ (1 / 2)` from the start, so no substitution `a = t ^ (-1 / 4)` is made;
diagrams are codes read off plane diagrams of links in `ℝ³`, and two diagrams of a link are
compared through Reidemeister's theorem for such codes. -/
theorem jones_skein_characterization_proved :
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        ∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L) ∧
      (∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D D' : Diagram.PD)
        (o : D.Orientation) (o' : D'.Orientation), L.IsotopicB L' →
        D.IsDiagramOf o L → D'.IsDiagramOf o' L' → jones D o = jones D' o') ∧
      (∀ P M Z : Σ D : Diagram.PD, D.Orientation, Diagram.PD.IsSkeinTriple P M Z →
        T (-2) * jones P.1 P.2 - T 2 * jones M.1 M.2 = (T 1 - T (-1)) * jones Z.1 Z.2) ∧
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o Knot.unknot → jones D o = 1) ∧
      ∀ f : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → ℤ[T;T⁻¹],
        (∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
          L.IsotopicB L' → f n L = f n L') →
        (∀ P M Z : Σ D : Diagram.PD, D.Orientation, Diagram.PD.IsSkeinTriple P M Z →
          ∀ (n m : ℕ) (Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
            (L0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)),
            P.1.IsDiagramOf P.2 Lp → M.1.IsDiagramOf M.2 Lm → Z.1.IsDiagramOf Z.2 L0 →
            T (-2) * f n Lp - T 2 * f n Lm = (T 1 - T (-1)) * f m L0) →
        f 0 Knot.unknot = 1 →
        ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (D : Diagram.PD)
          (o : D.Orientation), D.IsDiagramOf o L → f n L = jones D o :=
  ⟨fun _ L => Diagram.PD.exists_isDiagramOf_link L,
    fun _ _ _ _ _ _ _ hi h h' => jones_eq_of_isDiagramOf_of_isotopic hi h h',
    fun _ _ _ h => jones_skein h, fun _ _ h => jones_eq_one_of_isDiagramOf_unknot h, jones_unique⟩

end LinkPoly
