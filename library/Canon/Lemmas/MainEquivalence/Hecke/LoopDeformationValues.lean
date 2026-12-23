import Canon.Lemmas.MainEquivalence.Hecke.DeformedSections

/-!
# Values of covectors on a deformation given by a loop

## Main results

* `SatakeTheory.MainEquivalence.IsDeformedBy.toFun_eq`: the value of a covector on a deformation that
  is given by the loop `1 + ε v` is the value of its form at `v`.
-/

universe u

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory ClassicalLanglands DerivedGeometry
  HopfAlgebra LanglandsStatement
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)}
  {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage y)}
  {ht : IsUniformizerAt y t} {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {P E : BunPoint X (hopfGroup k H)} {x : testScheme P.algebra ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {σ : PointSection P x} {n : P ⟶ E} {r : DiscFrame ht E} {D : tangentVectors n.map.hom}
  {v : tangentSpace k H (LaurentSeries E.algebra)}

/-- **The value of a covector on a deformation that is given by a loop.** -/
theorem IsDeformedBy.toFun_eq (h : IsDeformedBy hV hs hx σ n r D v)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) : ξ.toFun n D = loopForm r ξ v := by
  obtain ⟨G, m, hm, hn, -⟩ := h
  refine (ξ.toFun_eq (m := m) hn (D' := dualVector E.algebra) fun a =>
    (snd_expansionAlong n.map.hom D a).symm.trans ?_).trans (Glueing.toFun_hom
      (E := Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj) ξ G
      (r.offPoint.ofVariation v) _)
  exact (congrArg (fun f => TrivSqZeroExt.snd (f.hom a)) hm).symm

end SatakeTheory.MainEquivalence
