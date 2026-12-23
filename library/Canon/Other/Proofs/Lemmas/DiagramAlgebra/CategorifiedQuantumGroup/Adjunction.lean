import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Relations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Adjunction

/-!
# The adjunctions of `F i` and `E i`

In a representation of the categorified quantum group the functor of `F i` out of the weight `x`
is left adjoint to that of `E i`, shifted by `d i * (⟨h i, x⟩ - 1)`, and right adjoint to it,
shifted by the opposite.

## Main definitions

* `Canon.CategorifiedQuantumGroup.lowerAdjunction`: `F i` on the left.
* `Canon.CategorifiedQuantumGroup.raiseAdjunction`: `E i` on the left.
-/

noncomputable section

open CategoryTheory

namespace Canon.CategorifiedQuantumGroup

open SignedIndex Generator GradedTwoQuiver TwoPresentation

universe v u

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I} {R : RootDatum D X}
  {P : KLRParameters D k}

/-- A 1-arrow with path `F i` is left adjoint to one with path `E i` when the shifts add up to
`d i * (⟨h i, x⟩ - 1)`. -/
def lowerAdjunction (ρ : Representation.{v, u} (presentation R P)) {x y : X} {i : I}
    (f : (presentation R P).ShiftedPath x y) (g : (presentation R P).ShiftedPath y x)
    (hf : f.path = [neg i]) (hg : g.path = [pos i])
    (hs : f.shift + g.shift = D.d i * (R.coroot i x - 1)) :
    ρ.functor f ⊣ ρ.functor g :=
  have hy : y = x - R.root i := by
    simpa [hf, RootDatum.seqWeight, sub_eq_add_neg] using f.weight_eq.symm
  ρ.adjunctionOfDiagrams f g (η := (quiver R).slice k [] (cup (pos i)) [])
    (ε := (quiver R).slice k [] (cap (neg i)) [])
    (by
      rw [hf, hg]
      refine slice_mem_homogeneousDiagrams (Q := quiver R) []  _ [] rfl rfl ?_
      rw [add_comm g.shift, hs, pathWeight_nil, add_zero]
      simp [Generator.degree, sign, index]
      ring)
    (by
      rw [hf, hg]
      refine slice_mem_homogeneousDiagrams (Q := quiver R) []  _ [] rfl rfl ?_
      rw [hs, hy]
      simp [Generator.degree, sign, index, R.coroot_root, D.a_self]
      ring_nf
      simp)
    (by
      rw [hf]
      refine Congr.of_relation_sub (S := presentation R P) ?_
      simpa [whisker_slice] using
        (LocalRelation.zigzagRight (R := R) (P := P) x (neg i)).relation)
    (by
      rw [hg]
      refine Congr.of_relation_sub (S := presentation R P) ?_
      simpa [whisker_slice] using
        (LocalRelation.zigzagLeft (R := R) (P := P) y (pos i)).relation)

/-- A 1-arrow with path `E i` into the weight `x` is left adjoint to one with path `F i` when the
shifts add up to `d i * (1 - ⟨h i, x⟩)`. -/
def raiseAdjunction (ρ : Representation.{v, u} (presentation R P)) {x y : X} {i : I}
    (g : (presentation R P).ShiftedPath y x) (f : (presentation R P).ShiftedPath x y)
    (hg : g.path = [pos i]) (hf : f.path = [neg i])
    (hs : g.shift + f.shift = D.d i * (1 - R.coroot i x)) :
    ρ.functor g ⊣ ρ.functor f :=
  have hy : y = x - R.root i := by
    simpa [hf, RootDatum.seqWeight, sub_eq_add_neg] using f.weight_eq.symm
  ρ.adjunctionOfDiagrams g f (η := (quiver R).slice k [] (cup (neg i)) [])
    (ε := (quiver R).slice k [] (cap (pos i)) [])
    (by
      rw [hf, hg]
      refine slice_mem_homogeneousDiagrams (Q := quiver R) [] _ [] rfl rfl ?_
      rw [add_comm f.shift, hs, pathWeight_nil, add_zero, hy]
      simp [Generator.degree, sign, index, R.coroot_root, D.a_self]
      ring)
    (by
      rw [hf, hg]
      refine slice_mem_homogeneousDiagrams (Q := quiver R) [] _ [] rfl rfl ?_
      rw [hs]
      simp [Generator.degree, sign, index])
    (by
      rw [hg]
      refine Congr.of_relation_sub (S := presentation R P) ?_
      simpa [whisker_slice] using
        (LocalRelation.zigzagRight (R := R) (P := P) y (pos i)).relation)
    (by
      rw [hf]
      refine Congr.of_relation_sub (S := presentation R P) ?_
      simpa [whisker_slice] using
        (LocalRelation.zigzagLeft (R := R) (P := P) x (neg i)).relation)

end Canon.CategorifiedQuantumGroup

end
