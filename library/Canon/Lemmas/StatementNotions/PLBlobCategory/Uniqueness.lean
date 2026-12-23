/-
The A∞ category of blob complexes is unique.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.GluingMaps
import Canon.Lemmas.StatementNotions.AInfinityCategory.Existence

/-!
# Uniqueness of the A∞ category of blob complexes

Gluing and the product fields determine the composition and the product morphisms of an A∞ category
of blob complexes, and the action of a module.  Families of homeomorphisms and collar maps can act
in one way only, up to homotopy.

## Main results

* `PLBlob.LocalRelations.BlobCategory.unique`, `PLBlob.LocalRelations.BlobCategory.right_unique`,
  `PLBlob.LocalRelations.BlobCategory.left_unique`.
-/

open CategoryTheory MonoidalCategory Set
open ChainFactorization StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob.LocalRelations.BlobCategory

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {Y : Manifold n} {d : S.Field Y.bdry} {A : U.BlobCategory d} {M : Manifold (n + 1)}
  {p : BoundaryPart M Y} {r : S.Field p.rest}

/-- Two actions of the families of embeddings in which the identity acts as the identity are
homotopic. -/
theorem nonempty_homotopy_families {T : Set (Icc (0 : ℝ) 1)} {B : ChainComplex (ModuleCat.{w} K) ℕ}
    {a a' : (embeddingChains K T).X ⊗ B ⟶ B} (ha : vertexChain K 1 ▷ B ≫ a = (λ_ B).hom)
    (ha' : vertexChain K 1 ▷ B ≫ a' = (λ_ B).hom) : Nonempty (Homotopy a a') := by
  have h := nonempty_homotopy_trivialAction ha (𝟙 _)
  have h' := nonempty_homotopy_trivialAction ha' (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Mon.id_hom', id_whiskerRight, Category.id_comp] at h h'
  exact h.elim fun h => h'.map fun h' => h.trans h'.symm

/-- **The A∞ category of blob complexes is unique**: gluing and the product fields determine the
composition and the product morphisms, and the families of homeomorphisms and collar maps can act in
one way only, up to homotopy. -/
theorem unique (A A' : U.BlobCategory d) : A.comp = A'.comp ∧ A.product = A'.product ∧
    ∀ x y, Nonempty (Homotopy (A.families x y) (A'.families x y)) := by
  refine ⟨?_, funext₂ fun x J => ?_, fun x y => nonempty_homotopy_families
    (A.vertexChain_one_families x y) (A'.vertexChain_one_families x y)⟩
  · funext x y z a b c hab hbc
    exact (A.isGluingMap_comp x y z hab hbc).unique (A'.isGluingMap_comp x y z hab hbc)
  · obtain ⟨u, hu, h⟩ := A.exists_product_eq x J
    obtain ⟨u', hu', h'⟩ := A'.exists_product_eq x J
    exact (S.restricts_unique hu hu' ▸ h).trans h'.symm

/-- The right module of blob complexes is unique. -/
theorem right_unique (R R' : A.RightModule p r) :
    R.act = R'.act ∧ ∀ x, Nonempty (Homotopy (R.families x) (R'.families x)) := by
  refine ⟨?_, fun x => nonempty_homotopy_families (R.vertexChain_one_families x)
    (R'.vertexChain_one_families x)⟩
  funext x y a b c hab hbc
  exact (R.isGluingMap_act x y hab hbc).unique (R'.isGluingMap_act x y hab hbc)

/-- The left module of blob complexes is unique. -/
theorem left_unique (L L' : A.LeftModule p r) :
    L.act = L'.act ∧ ∀ x, Nonempty (Homotopy (L.families x) (L'.families x)) := by
  refine ⟨?_, fun x => nonempty_homotopy_families (L.vertexChain_one_families x)
    (L'.vertexChain_one_families x)⟩
  funext x y a b c hab hbc
  exact (L.isGluingMap_act x y hab hbc).unique (L'.isGluingMap_act x y hab hbc)

end PLBlob.LocalRelations.BlobCategory

end
