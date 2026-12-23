/-
The diagrams of single algebras satisfy the Segal condition.
-/
import Canon.Lemmas.PrTensor.Proofs.AlgebraPoints.AlgebraPaths
import Canon.Lemmas.PrTensor.Proofs.AlgebraSegal.Values

/-!
# The diagram of an algebra satisfies the Segal condition

The diagram of a single algebra with `n` compatible multiplications in the 2-category of finite
families of locally presentable linear categories satisfies the Segal condition.

## Main results

* `PrTensor.IsSegalDiagram.comap`: the Segal condition for restrictions.
* `PrTensor.isSegalDiagram_algebraDiagram`: the diagram of an algebra satisfies it.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat HigherCat HigherCat.Bridge
open Published2.DuskinNerve ComparisonTheorems.TCPresentation PrTensor.AlgebraPoints

namespace PrTensor

variable {k : Type w} [Field k] {n : ℕ} {I I' : Fin n → SimplexCategory}

/-- The grids of a smaller product of simplices are restricted as those of the larger one. -/
theorem gridHom_map (f : I' ⟶ I) {s s' : (NDelta.over.{w} I') _⦋0⦌} (e : SSet.Edge s s') :
    gridHom (e.map ((NDelta.overFunctor n).map f)) = gridHom e := by
  let F := ((Over.mapFunctor (DeltaN.{w} n)).map ((DeltaN.lift n).map f)).toFunctor.op
  have h := congrArg (fun g : F.obj (nerveEquiv s) ⟶ F.obj (nerveEquiv s') => g.unop.left)
    (homEquiv_map_nerveMap F e)
  exact h

/-- The restriction of a Segal diagram to a smaller product of simplices is one. -/
theorem IsSegalDiagram.comap (f : I' ⟶ I) {X : Diagram (NDelta.over.{w + 2} I) (PrOp2.{w} k)}
    (hX : IsSegalDiagram X) : IsSegalDiagram (X.comap ((NDelta.overFunctor n).map f)) where
  size_eq _ := hX.size_eq _
  index_eq e i := (hX.index_eq (e.map _) i).trans
    (congrArg (fun g => DeltaN.cutCell g _) (gridHom_map f e))
  exists_equivalence e he _ _ h := hX.exists_equivalence (e.map _) ((gridHom_map f e).symm ▸ he) h

/-- The Segal condition of a place of the chains, for a restriction. -/
theorem IsSegalDiagram.eval_comap {l : SimplexCategory} {S T : SSet.{w + 2}}
    {D : Diagram S (Chains (PrOp2.{w} k) l)} {D' : Diagram T (Chains (PrOp2.{w} k) l)} {g : T ⟶ S}
    (e : D' = D.comap g) {f : I' ⟶ I} {u : NDelta.over.{w + 2} I' ⟶ T}
    {v : NDelta.over.{w + 2} I ⟶ S} (h : u ≫ g = shapeMap f ≫ v) {a : Fin (l.len + 1)}
    (hD : IsSegalDiagram ((Chains.eval a D).comap v)) :
    IsSegalDiagram (Chains.eval a (D'.comap u)) := by
  subst e
  change IsSegalDiagram ((Chains.eval a D).comap (u ≫ g))
  rw [h]
  exact hD.comap f

/-- **The diagram of an algebra satisfies the Segal condition.** -/
theorem isSegalDiagram_algebraDiagram {K : Fin (n + 1 + 1) → SimplexCategory}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (n + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) n}
    (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
    {X : NUpleSimplicialSpace.{w + 2} (n + 1 + 1)} (j : X ⟶ Y.obj (1 : ℕ)) (γ : I ≅ algebraIndex K)
    (δ : ⦋0⦌ ≅ mapLength K) (y : (X.obj (op K)) _⦋0⦌) :
    IsSegalDiagram (algebraDiagram (j ≫ ι.app (1 : ℕ)) γ δ y).as := by
  let z := ((ι.app (1 : ℕ)).app (op K)).app _ ((j.app (op K)).app _ y)
  let v := (SSet.stdSimplex.map δ.hom).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
  have e : pointDiagram (j ≫ ι.app (1 : ℕ)) (shapeIso γ δ).hom y =
      (Diagram.homEquiv.symm (pointValue z)).comap (shapeIso γ δ).hom :=
    Diagram.homEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      ((homEquiv_comap _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).symm)
  exact IsSegalDiagram.eval_comap e (v := inclAt _ v) rfl (PrOp2.isSegalDiagram_pointValue hι
    (y := (j.app (op K)).app _ y) (Diagram.homEquiv.apply_symm_apply _) v 0)

end PrTensor
