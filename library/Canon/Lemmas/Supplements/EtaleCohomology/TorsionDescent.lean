import Canon.Lemmas.Supplements.EtaleCohomology.LineGerms

/-!
# Coboundaries over filtered colimits

Let the `R`-algebra `T` be a filtered colimit of algebras. An element of a flasque complex at `A`
that becomes a coboundary over `A ⊗[R] T` becomes one over `A ⊗[R] W` for a member `W` of the
colimit.

## Main results

* `Supplements.EtaleCohomology.exists_isTorsionBoundary_includeLeft`: coboundaries of torsion
  elements.
-/

open CategoryTheory StatementNotions StatementNotions.EtaleCohomology
open scoped TensorProduct

universe u v

namespace Supplements.EtaleCohomology

variable {k R A T : Type u} [CommRing k] [CommRing R] [CommRing A] [Algebra k A] [Algebra R A]
  [CommRing T] [Algebra R T] {P : ObjectProperty (CommAlgCat.{u} R)}
  (hT : ObjectProperty.ind.{u} P (.of R T))

variable (k A) in
/-- The map to the base change. -/
abbrev toBaseChange (W : CommAlgCat.{u} R) : CommAlgCat.of k A ⟶ (baseChange k R A).obj W :=
  CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[R] W)

include hT in
/-- An element over `A` that is a coboundary over a filtered colimit of algebras is one over a
member. -/
theorem exists_d_eq_includeLeft {G : FunctorComplex.{v} (CommAlgCat.{u} k)}
    (hG : ∀ n, IsFlasque (G.X n)) {n : ℤ} {x : G.obj (n + 1) (.of k A)}
    {z : G.obj n ((baseChange k R A).obj (.of R T))}
    (hz : G.d n _ z = G.map _ (toBaseChange k A (.of R T)) x) :
    ∃ (W : CommAlgCat.{u} R) (_ : W ⟶ .of R T), P W ∧ ∃ z, G.d n _ z =
      G.map _ (toBaseChange k A W) x := by
  have hi {W W' : CommAlgCat.{u} R} (f : W ⟶ W') :
      toBaseChange k A W ≫ (baseChange k R A).map f = toBaseChange k A W' := by
    ext a
    exact (Algebra.TensorProduct.map_tmul ..).trans (congr_arg (a ⊗ₜ ·) (map_one _))
  obtain ⟨W, h, j, hW, -, z, hz, -⟩ := exists_d_eq_of_ind hG hT
    (CommAlgCat.ofHom (Algebra.ofId R T)) (b := G.map _ (toBaseChange k A (.of R R)) x) (z := z)
    (by rw [hz, ← G.map_comp, hi])
  exact ⟨W, j, hW, z, by rw [hz, ← G.map_comp, hi]⟩

include hT in
/-- An element over `A` that is the differential of a torsion element over a filtered colimit of
algebras is one over a member. -/
theorem exists_isTorsionBoundary_includeLeft (J : FlasqueComplex.{u, v} k) {N n : ℕ} {x : J.obj n A}
    (hx : N • x = 0) (h : J.IsTorsionBoundary N n
      (J.map n (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[R] T) x)) :
    ∃ (W : CommAlgCat.{u} R) (_ : W →ₐ[R] T), P W ∧ J.IsTorsionBoundary N n
      (J.map n (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[R] W) x) := by
  have hG := J.isFlasque_torsionComplex N
  match n with
  | 0 =>
    obtain ⟨W, f, hW, z, hz⟩ := exists_d_eq_includeLeft hT hG (n := .negSucc 0) (x := ⟨x, hx⟩)
      (z := 0) (Subtype.ext h.symm)
    exact ⟨W, f.hom, hW, (congr_arg Subtype.val hz).symm⟩
  | n + 1 =>
    obtain ⟨z, hNz, hz⟩ := h
    obtain ⟨W, f, hW, z, hz⟩ := exists_d_eq_includeLeft hT hG (n := .ofNat n) (x := ⟨x, hx⟩)
      (z := ⟨z, hNz⟩) (Subtype.ext hz)
    exact ⟨W, f.hom, hW, z.1, z.2, congr_arg Subtype.val hz⟩

end Supplements.EtaleCohomology
