/-
Families of diagrams in presentable categories that are points of a Γ-object of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.Families
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Rows

/-!
# Points of the `Γ`-object of composite algebras in presentable categories

A family of chains of maps between algebras in the finite families of locally presentable categories
is a point of the `Γ`-object of composite algebras if its values at the vertices are diagrams whose
1-cells over the inert restrictions of grids are universal and whose algebras at the maps
`⟨m⟩ ⟶ ⟨1⟩` of Segal are composite.

* `PrTensor.exists_point_of_diagrams`: the result.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory Opposite
open SSet
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation

noncomputable section

namespace PrTensor

/-- The identities of the objects over `I` are inert. -/
theorem isInertEdge_overProj_σ {n : ℕ} {I : Fin n → SimplexCategory}
    (x : (NDelta.over.{w} I) _⦋0⦌) :
    NDelta.IsInertEdge ((NDelta.overProj I).app _ ((NDelta.over.{w} I).σ 0 x)) := by
  have h : ∀ {y : (Over (DeltaN.of.{w} I))ᵒᵖ} {f : y ⟶ y} (_ : f = 𝟙 y),
      DeltaN.IsInert f.unop.left := by
    rintro y _ rfl i j
    exact (Nat.zero_add _).symm
  exact h (CategoryTheory.Functor.map_id x _)

variable {k : Type w} [Field k] {n : ℕ}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (n + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{w} k)) n} {K : Fin (n + 1 + 1) → SimplexCategory}
  {C : SSet.{w + 2}} {t : C ⟶ (rows (PrOp2.{w} k)).obj (op (zeroIndex 1))}
  {p : C ⟶ NDelta.{w + 2} n} {m : ℕ}

/-- **Families of composite algebras are points** of the `Γ`-object of composite algebras. -/
theorem exists_point_of_diagrams (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι) (hn : 1 ≤ n)
    (sq : IsPullback t p ((rowsProj (PrOp2.proj k)).app (op (zeroIndex 1))) (NDelta.cut n))
    {F : gammaUnder.{w + 2}.obj (op (m : SegalGamma)) ⊗
        NDelta.over.{w + 2} ((initFunctor n).obj ((takeFunctor (n + 1) 1).obj K)) ⟶
      (ihom (stdSimplex.{w + 2}.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n)))).obj
        ((rows (PrOp2.{w} k)).obj (op ((dropFunctor (n + 1) 1).obj K)))}
    (hF : F ≫ (ihom _).map ((rowsProj (PrOp2.proj k)).app _) =
      (_ ◁ NDelta.overProj.{w + 2} _ ≫ gammaBase.{w + 2} n (m : ℕ)) ≫
        MonoidalClosed.curry (snd _ _))
    (h : ∀ v, ∃ D : Diagram (gammaUnder.{w + 2}.obj (op (m : SegalGamma)) ⊗
        NDelta.over.{w + 2} ((initFunctor n).obj ((takeFunctor (n + 1) 1).obj K))) (PrOp2.{w} k),
      F ≫ evalVertex _ v =
        (D.toHom ≫ firstRow _) ≫ (rows (PrOp2.{w} k)).map (toZero _).op ∧
      (∀ {x y} (e : Edge x y), NDelta.IsInertEdge ((snd _ _ ≫ NDelta.overProj _).app _ e.edge) →
        PrOp2.IsUniversalHom (D.map e)) ∧
      ∀ (β : Fin m) (M : NDelta.over.{w + 2} _ ⟶ C), IsDeltaAlg (NDelta.overProj _) p M →
        M ≫ t = (D.comap (lift (SSet.const (gammaVertex (FinPtd.ofGamma.{w + 2}.map
          (SegalGamma.segalMorphism m β)))) (𝟙 _))).toHom ≫ firstRow _ →
            DeltaAlg.IsComposite p _ M) :
    ∃ y, StrongArrows.family
      (StrongArrows.chainMap (((ι.app (m : ℕ)).app (op K)).app _ y)) = F := by
  refine exists_point_of_family hι (PrOp2.isSymmetricMonoidal_rowsProj k _)
    (fun _ _ => PrOp2.hasGoodRelativeTensorProducts k) hn sq hF fun v => ?_
  obtain ⟨D, hD, hin, hc⟩ := h v
  have key (e) (he : NDelta.IsInertEdge ((snd _ _ ≫ NDelta.overProj _).app _ e)) :
      IsCoCartesianEdge ((rowsProj (PrOp2.proj k)).app (op (zeroIndex 1)))
        ((D.toHom ≫ firstRow _).app _ e) := by
    have h := (hin (.mk' e) he).isCoCartesianEdge (op (zeroIndex 1))
    exact ((congrArg ((firstRow _).app _) (toHom_app_edge D (.mk' e))).trans
      (firstRow_cellEdge _)) ▸ h
  refine ⟨D.toHom ≫ firstRow _, hD, ?_, fun x e => key _ ?_, fun β M hM ht =>
    hc β M ⟨hM, fun e _ he => .of_isPullback sq ?_⟩ ?_⟩
  · have h₁ := congrArg (· ≫ evalVertex _ v) hF
    have h₂ : MonoidalClosed.curry (snd (SSet.stdSimplex.{w + 2}.obj _) NFin.{w + 2}) ≫
        evalVertex _ v = 𝟙 _ := by
      rw [StrongArrows.comp_evalVertex, MonoidalClosed.uncurry_curry,
        CartesianMonoidalCategory.lift_snd]
    have h₃ := (rowsProj (PrOp2.proj k)).naturality (toZero ((dropFunctor (n + 1) 1).obj K)).op
    rw [Category.assoc, map_evalVertex, ← Category.assoc, hD] at h₁
    exact (congrArg (_ ≫ ·) (h₃.trans (Category.comp_id _))).symm.trans
      ((Category.assoc _ _ _).symm.trans (h₁.trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₂).trans (Category.comp_id _)))))
  · exact isInertEdge_overProj_σ x
  · have h₁ : t.app _ (M.app _ e) = (D.toHom ≫ firstRow _).app _ (_, e) :=
      congrArg (fun φ => φ.app _ e) ht
    exact h₁ ▸ key _ he
  · exact ht.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toHom_comap _ _).symm))

end PrTensor
