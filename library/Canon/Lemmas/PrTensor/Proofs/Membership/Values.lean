import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.ValueFamilies
import Canon.Lemmas.PrTensor.Proofs.RelativeTensor.FamilyPoints

/-!
# Points given by values that are composite algebras

Let `Φ` be a normal pseudofunctor of two variables to the bicategory of finite families of
presentable categories.  The point of a simplex of a row is a point of the `Γ`-object of composite
algebras if the diagrams of the values at its vertices have universal 1-cells over the inert
restrictions and composite algebras at the points of the pointed finite set.

## Main results

* `PrTensor.exists_eq_valuePoint`: the result.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory Simplicial MonoidalCategory Opposite
open SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation

noncomputable section

namespace PrTensor

/-- A property of the morphism of an edge of a nerve. -/
theorem homEquiv_iff {T : Type w} [Category.{0} T] (Q : ∀ ⦃p q : T⦄, (p ⟶ q) → Prop)
    {x y : (nerve T) _⦋0⦌} (e : Edge x y) :
    Q (nerve.homEquiv e) ↔ Q (ComposableArrows.hom e.edge) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  rfl

variable {k : Type w} [Field k] {n : ℕ}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (n + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) n} {K : Fin (n + 1 + 1) → SimplexCategory}
  {C : SSet.{w + 2}} {t : C ⟶ (rows (PrOp2.{w} k)).obj (op (zeroIndex 1))}
  {p : C ⟶ NDelta.{w + 2} n} {m : ℕ} {B : Type u₁} [Bicategory.{w₁, v₁} B] {T : Type (w + 2)}
  [Category.{0} T] {Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete T) (PrOp2.{w} k)}

/-- **The point of a simplex of a row is a point of the `Γ`-object of composite algebras** if the
values at its vertices are composite. -/
theorem exists_eq_valuePoint (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι) (hn : 1 ≤ n)
    (sq : IsPullback t p ((rowsProj (PrOp2.proj k)).app (op (zeroIndex 1))) (NDelta.cut n))
    {G : T ⥤ FinPtd.{w + 2}} (hΦ : ∀ {x y : B} (f : x ⟶ y) {p q : T} (u : p ⟶ q),
      ComposableArrows.mk₁ (baseMap (PrOp2.proj k) ((valueMap Φ x y u).obj f)) = .mk₁ (G.map u))
    {Q : gammaUnder.{w + 2}.obj (op (m : SegalGamma)) ⊗
      NDelta.over.{w + 2} ((initFunctor n).obj ((takeFunctor (n + 1) 1).obj K)) ⟶ nerve T}
    (hQ : Q ≫ nerveMap G = _ ◁ NDelta.overProj.{w + 2} _ ≫ gammaBase.{w + 2} n (m : ℕ))
    {X : Diagram (SSet.stdSimplex.{w + 2}.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n)))
      (Chains B ((dropFunctor (n + 1) 1).obj K 0))}
    (hin : ∀ v {x y} (e : Edge x y),
      NDelta.IsInertEdge ((snd _ _ ≫ NDelta.overProj _).app _ e.edge) →
        PrOp2.IsUniversalHom ((valuesAt Φ Q (X.obj v).as).as.map e))
    (hc : ∀ v (β : Fin m) (M : NDelta.over.{w + 2} _ ⟶ C), IsDeltaAlg (NDelta.overProj _) p M →
      M ≫ t = (valuesAt Φ (lift (SSet.const (gammaVertex (FinPtd.ofGamma.{w + 2}.map
        (SegalGamma.segalMorphism m β)))) (𝟙 _) ≫ Q) (X.obj v).as).as.toHom ≫ firstRow _ →
          DeltaAlg.IsComposite p _ M) :
    ∃ y, ((ι.app (m : ℕ)).app (op K)).app _ y = valuePoint Φ X Q := by
  obtain ⟨y, hy⟩ := exists_point_of_diagrams hι hn sq
    ((curry_valueFamily_comp X Q hΦ).trans (congrArg (· ≫ _) hQ)) fun v =>
      ⟨_, curry_valueFamily_evalVertex Φ X Q v, hin v, fun β M hM ht => hc v β M hM ht⟩
  exact ⟨y, eq_ambientPoint hι hy⟩

end PrTensor
