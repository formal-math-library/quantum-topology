import Canon.Lemmas.SatakeTheory.Existence.TwoStepRoots

/-!
# The root of a chain with one run

A chain over an operation with one run has, as its roots, one root of the relative determinant of
this run.  So such a chain has roots when an image of it has.

## Main results

* `SatakeTheory.exists_runRoots_of_one_run`: a root of the run gives roots of all runs;
* `SatakeTheory.exists_rooted_of_image`: the chain with the roots of an image.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory.Hecke
open scoped TensorProduct

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)

section Roots

variable {c : ChainPoint.{u, w} X (hopfGroup k H)}

/-- A chain with roots of its runs, when no run is the union of two. -/
def ofRunRoots (Q : RunRoots c) (h : ∀ {D₁ D₂ D₃ : RootSet c.operation},
    ¬ RootSet.IsSplit D₁ D₂ D₃) : RootedChainPoint.{u, w} k H X where
  chain := c
  root := Q.root
  invertible := Q.invertible
  square := Q.square
  square_bijective := Q.square_bijective
  mul e := (h e).elim
  mul_bijective e := (h e).elim
  square_mul e := (h e).elim
  mul_mul e := (h e).elim
  mul_swap e := (h e).elim

variable {D : RootSet c.operation} (hD : ∀ D', D' = D)
include hD

omit [Algebra.FiniteType k H] in
/-- One run is not a union. -/
theorem not_isSplit_of_one_run {D₁ D₂ D₃ : RootSet c.operation} : ¬ RootSet.IsSplit D₁ D₂ D₃ :=
  fun h => (ne_of_isSplit h).2.1 ((hD D₁).trans (hD D₃).symm)

/-- A root of the one run is one of all runs. -/
theorem exists_runRoots_of_one_run {M : ModuleCat.{u} c.algebra}
    (hM : Module.Invertible c.algebra M) {s : c.SquareMap D M} (hs : Function.Bijective s) :
    ∃ (Q : RunRoots c) (e : M ≃ₗ[c.algebra] Q.root D),
      ∀ x y, Q.square D (e x ⊗ₜ e y) = s (x ⊗ₜ y) := by
  let F := fun D => Σ' M : ModuleCat.{u} c.algebra,
    {s : c.SquareMap D M // Module.Invertible c.algebra M ∧ Function.Bijective s}
  obtain ⟨d, hd⟩ : ∃ d : ∀ D, F D, d D = ⟨M, s, hM, hs⟩ :=
    ⟨fun D' => hD D' ▸ ⟨M, s, hM, hs⟩, rfl⟩
  let Q : RunRoots c := ⟨fun D => (d D).1, fun D => (d D).2.2.1, fun D => (d D).2.1,
    fun D => (d D).2.2.2⟩
  refine ⟨Q, ?_⟩
  change ∃ e : M ≃ₗ[c.algebra] (d D).1, ∀ x y, (d D).2.1.1 (e x ⊗ₜ e y) = _
  rw [hd]
  exact ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩

include hinv hpush in
/-- **A chain with one run has roots** over those of an image. -/
theorem exists_rooted_of_image {v : RootedChainPoint.{u, w} k H X} (f : c ⟶ v.chain)
    [IsIso (ChainPoint.Hom.map f)] {E : RootSet v.chain.operation} (hE : ∀ E', E' = E)
    (h : RootSet.IsComap (ChainPoint.Hom.operation f) D E) :
    ∃ (w : RootedChainPoint.{u, w} k H X) (e : w.chain = c) (φ : w ⟶ v),
      (RootedChainPoint.toChain k H X).map φ = eqToHom e ≫ f := by
  obtain ⟨M, s, j, hM, hs, hj⟩ := exists_root_of_isIso hinv hpush f h
  obtain ⟨Q, e, he⟩ := exists_runRoots_of_one_run hD hM hs
  obtain ⟨r, hr⟩ := exists_rootMap_of_equiv hpush hj e he
  let w := ofRunRoots Q (not_isSplit_of_one_run hD)
  obtain ⟨φ, hφ, -⟩ := exists_hom_of_one_run hinv hpush (A := w) f hE h r hr
  exact ⟨w, rfl, φ, hφ.trans (Category.id_comp f).symm⟩

end Roots

end SatakeTheory

end
