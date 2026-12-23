import Canon.Lemmas.SatakeTheory.OpenWindow.MovingChains

/-!
# Maps of chains with trivialisations at a rational point

Between points of the Grassmannian at a rational point, with sections of their second bundles on the
discs, the maps of chains with trivialisations are the maps of algebras that take one class in the
affine Grassmannian to the other.

## Main results

* `SatakeTheory.PointFibre.existsUnique_isFramed_of_pointClass_eq`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsTheory.ChainMoves (Disc)
open SatakeTheory.OpenWindow (IsFramed)

namespace SatakeTheory.PointFibre

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  {A B : RootedGrassmannianPoint k H X 0}
  (hA : ∀ i, A.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
  (hB : ∀ i, B.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra)) ≫ x)

include ht hA hB in
/-- **At a rational point the maps of chains with trivialisations are those of classes**, where the
second bundles have sections. -/
theorem existsUnique_isFramed_of_pointClass_eq
    {sA : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (hsA : sA ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _)
    {sB : Disc B.point.chain (lastNode B) ⟶ (B.point.chain.torsor (lastNode B)).tot}
    (hsB : sB ≫ (B.point.chain.torsor (lastNode B)).proj = 𝟙 _)
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hg : (torsorGrassmannian (hopfGroup k H)).map g (pointClass A ht hA) = pointClass B ht hB) :
    ∃! f, IsFramed A B f ∧ f.map = g := by
  obtain ⟨f, hf, ho, hF⟩ := exists_chainHom_of_pointClass_eq ht hA hB hsA hsB g hg
  exact ⟨f, ⟨⟨ho, hF⟩, hf⟩, fun f' h => h.1.eq_of_map ⟨ho, hF⟩ (h.2.trans hf.symm)⟩

end SatakeTheory.PointFibre

end
