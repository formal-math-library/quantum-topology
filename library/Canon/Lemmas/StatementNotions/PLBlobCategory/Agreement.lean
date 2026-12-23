/-
The A∞ category of blob complexes is the one that gluing and evaluation maps give.
-/
import Canon.Lemmas.FurtherNotions.BlobComplex.ActsThrough
import Canon.Lemmas.FurtherNotions.BlobComplex.Evaluation
import Canon.Lemmas.StatementNotions.AInfinityCategory.SingleEmbeddings
import Canon.Lemmas.StatementNotions.PLBlobCategory.Uniqueness

/-!
# The structure of the A∞ category of blob complexes

If there is an A∞ category of blob complexes, then the gluing maps of cylinders, the product fields
and any evaluation maps form one, and every other one agrees with it, up to homotopies of the
actions of families.

## Main results

* `PLBlob.LocalRelations.BlobCategory.exists_eq_of_evaluation`.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.BlobComplex FieldTheoryResults.BlobAction
open StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob.LocalRelations.BlobCategory

open OneBall

variable {K : Type w} [CommRing K] {n : ℕ} {S : SystemOfFields (n + 1)} {U : LocalRelations S K}
  {Y : Manifold n} {d : S.Field Y.bdry}

/-- Let the chains on the homeomorphisms of `Y × [0, 1]` that are products on the boundary act on its
blob complexes by evaluation maps `e`.  If there is an A∞ category of blob complexes, then there is
one in which the composition unites the diagrams on two adjacent cylinders, on their disjoint union
`Z`, and glues them, the product morphisms are the product fields, and a family `σ` of
homeomorphisms of the interval acts as `e` lets its product `τ` with `Y` act.  Every other one has
the same composition and product morphisms, and its families act in the same way up to homotopy. -/
theorem exists_eq_of_evaluation (A : U.BlobCategory d)
    {e : ∀ x y, cylinderHomeoChains K Y ⊗ (U.cylinderComplex d x y).obj .unit ⟶
      (U.cylinderComplex d x y).obj .unit}
    (he : ∀ x y, IsEvaluationMap (Y := Y) U (e x y)) :
    ∃ B : U.BlobCategory d,
      (∀ x y z {a b c : ℝ} (hab : a < b) (hbc : b < c), ∃ (Z : Manifold (n + 1))
        (i : Y.cylinder (.mk hab) → Z) (j : Y.cylinder (.mk hbc) → Z) (h : Manifold.IsSum i j)
        (g : GluingSequence Z (Y.cylinder (.mk (hab.trans hbc)))) (E : Set (S.Field Z.boundary))
        (hE : _) (hD : _), (g.proj ∘ i = Y.cylinderIncl (subset_left hab hbc) ∧
          g.proj ∘ j = Y.cylinderIncl (subset_right hab hbc)) ∧
            B.comp x y z hab hbc = U.sum (C'' := E) h hE ≫ U.push g hD) ∧
      (∀ x J, ∃ u, S.Restricts (Y.cylinderProj J) x.1 u ∧ B.product x J = U.ofField _ u) ∧
      (∀ x y {m q : ℕ} σ τ, IsProductFamily (m := m) σ τ →
        ∀ b : ((U.cylinderComplex d x y).obj .unit).X q,
          pairing (B.families x y) rfl (simplexChain K ⟨σ⟩) b =
            pairing (e x y) rfl (simplexChain K ⟨τ⟩) b) ∧
      ∀ B' : U.BlobCategory d, B'.comp = B.comp ∧ B'.product = B.product ∧
        ∀ x y, Nonempty (Homotopy (B'.families x y) (B.families x y)) := by
  choose a _ ha ha' using fun x y => exists_homotopy_pairing_eq (he x y)
    (A.vertexChain_one_families x y) fun f φ hφ => ⟨fun u hu => ⟨_, S.restricts_map _ u,
      S.bd_map _ u ▸ Y.map_mem_boundaryConditions f hu⟩, A.vertexChain_families x y hφ⟩
  obtain ⟨B, hB, hB', rfl⟩ := A.toAInfinityCategory.exists_families_eq a ha
  have hp (x J) : ∃ u, S.Restricts (Y.cylinderProj J) x.1 u ∧ B.product x J = U.ofField _ u :=
    (A.exists_product_eq x J).imp fun u hu => hu.imp_right (congrFun₂ hB' x J).trans
  refine ⟨⟨B, fun x y z _ _ _ hab hbc => hB ▸ A.isGluingMap_comp x y z hab hbc, hp,
    fun x y => ⟨e x y, he x y, ha' x y⟩,
    fun x y => actsThrough_cylinder ⟨_, (he x y).extendsHomeoAction⟩
      (B.vertexChain_one_families x y)⟩,
    fun x y z a b c hab hbc => ?_, hp, ha', fun B' => B'.unique _⟩
  obtain ⟨Z, i, j, h, g, E, hE, hD, hi, hj, hm⟩ := (A.isGluingMap_comp x y z hab hbc).exists_eq_comp
  exact ⟨Z, i, j, h, g, E, hE, hD, ⟨hi, hj⟩, (by rw [hB] : B.comp x y z hab hbc = _).trans hm⟩

end PLBlob.LocalRelations.BlobCategory

end
