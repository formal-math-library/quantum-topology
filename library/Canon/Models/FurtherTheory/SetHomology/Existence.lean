import Canon.ChainFactorization.CollarAlgebra
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Models.FurtherTheory.SetHomology.Free

/-!
# Factorization homology with coefficients in sets

Every algebra over the little cubes in sets with the cartesian product has factorization homology.

## Main results

* `FurtherTheory.SetHomology.exists_isFactorizationHomology`.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat FactorizationHomology ChainFactorization ChainFactorization.TruthValueTheories

noncomputable section

namespace FurtherTheory.SetHomology

variable {n : ℕ}

/-- The morphism to the unions of cubes is exact. -/
theorem isExact_unionHom {m l : ℕ} {k : Fin m → ℕ} {α : Fin m → Option (Fin l)} {N : Fin l → ℕ}
    (e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃ Fin (N j)) :
    FrFam.Hom.IsExact (RectFam.unionHom.{1} (n := n) e).1 := by
  obtain ⟨f, hf, hex, hs⟩ := FrFam.exists_isExact_of_isUnion (X := RectFam.cubesFam.{1} (n := n) k)
    (Y := RectFam.cubesFam N) α (fun j i => Emb1.inclCubes (e j) i)
    fun j => Emb1.isUnion_inclCubes (e j)
  have : f = (RectFam.unionHom.{1} (n := n) e).1 := Subtype.ext (funext fun i => by
    rcases h : α i with _ | j
    · exact (FrFam.Hom.eq_inl_of_index f ((congrFun hf i).trans h)).trans
        (FrFam.Hom.eq_inl_of_index _ ((congrFun (RectFam.index_unionHom e) i).trans h)).symm
    · exact (hs j ⟨i, h⟩).trans (RectFam.unionSlot_of_some.{1} e h).symm)
  exact this ▸ hex

/-- The unions of cubes are a symmetric monoidal subcategory of the framed manifolds. -/
theorem isSymMonFunctor_ι :
    IsSymMonFunctor (cubeFamilies.proj.{1} n) (FrOp.proj.{1} n) (cubeFamilies.{1} n).ι := by
  refine ⟨rfl, fun ε hε => ?_⟩
  have : ∀ a b : FrFam.{1} n, KanComplex (SimplicialCategory.sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : Quasicategory (FrOp.{1} n) :=
    inferInstanceAs (Quasicategory (SimplicialNerve (FrFam.{1} n)))
  refine isCoCartesianEdge_map_of_exists_lift (isCoCartesianFibration_cubeFamilies n).1
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _) _ (fun x f hf => ?_) hε
  obtain ⟨m, k, rfl⟩ := exists_eq_cubesVertex x
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f (hf.trans (FrOp.proj_vertex _))
  let e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃
      Fin (Nat.card (Σ i : {i // α i = some j}, Fin (k i))) := fun j => Finite.equivFin _
  exact ⟨⟨_, RectFam.unionHom_mem_cubeFamilies e⟩, Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ _),
    (FrOp.proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (RectFam.index_unionHom e)),
    RectFam.isCoCartesianEdge_unionHom e, FrOp.isCoCartesianEdge_of_isExact (isExact_unionHom e)⟩

/-- **Algebras over the little cubes in sets have factorization homology.** -/
theorem exists_isFactorizationHomology (n : ℕ) :
    ∃ G, IsFactorizationHomology (n := n) TypeProd.proj G := by
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  have hR := Subcomplex.lift_ι _ (range_pre_le_funTensor (isSymMonFunctor_ι (n := n)) TypeProd.proj)
  obtain ⟨G, hG⟩ := exists_adjunction_of_family hR inferInstance inferInstance fun A hA =>
    ⟨free hA, isStrong_free hA, freeUnit hA, fun T hT φ => existsUnique_hom hA hT φ⟩
  exact ⟨G, _, _, _, hR, hG⟩

end FurtherTheory.SetHomology
