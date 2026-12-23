import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedTrivial

/-!
# The bundle of a trivial representation is free

The inverse image of a free module is free, and the bundle of a trivial representation with a
basis of `n` members is the free module of rank `n`, compatibly with inverse images.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands.SquareRoot

open _root_.ClassicalLanglands _root_.ClassicalLanglands.SquareRoot

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

variable {V : FDComod.{u, u} k H} (htriv : ∀ v : V, V.coact v = TensorProduct.tmul k v (1 : H))
  {n : ℕ} (b : Module.Basis (Fin n) k V)
  (hfix : ∀ (U : Y.Opens) (a : totalSections f π U),
    projMap (H := H) f π U a = actMap f π α hα U a → ∃! r : Γ(Y, U), toTotal f π U r = a)

include hfix in
lemma sum_coordHom_constHom :
    ∑ i, coordHom f π α hα htriv (b.coord i) hfix ≫ constHom f π α hα htriv (b i) =
      𝟙 (associatedBundle f π α hα V) :=
  biproduct.lift_desc.symm.trans (trivialIso f π α hα htriv hfix b).inv_hom_id

end SatakeTheory.RankOne.ClassicalLanglands.SquareRoot
