import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.GeneratedPoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.SmallPoints

/-!
# Representable points are atomic

The points of small infinity-categories are representable presheaves, so they are atomic.  The same
holds for them as points of bimodules.

## Main results

* `Supplements.exists_representablePoints`
* `Supplements.PointedMorita.isAtomic_point`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat
open CobordismLurie.AnyUniverse (cellsFunctor)
open SSet (nonempty_hoIso_map opObjEquiv)

noncomputable section

namespace Supplements

/-- The products of small infinity-categories are small. -/
theorem small_product_raise (x : CatInftyTimes.{0} _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    Small.{0} ((CatInfty.obj ((CatInftyTimes.raise.{0} ≫ CatInftyTimes.product).app _
      ⟨x⟩)).obj.obj n) := by
  obtain ⟨X, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  exact inferInstanceAs (Small.{0} (∀ i : Fin X.card, ULift.{1} ((X.member i).obj n)))

/-- The objects of a category that is equivalent to a small one are atomic in its free
cocompletion. -/
theorem IsFreeCocompletion.isAtomic_of_isEquivalence {C C' X : SSet.{1}} [SSet.Quasicategory X]
    [∀ n, Small.{0} (C'.obj n)] {j : C ⟶ X} (hj : IsFreeCocompletion.{0} j)
    (hX : HasSmallColimits.{0} X) {ψ : C ⟶ C'} (hψ : InfinityCat.IsEquivalence ψ)
    (c : C _⦋0⦌) : IsAtomic.{0} (j.app _ c) := by
  obtain ⟨_, _, e, h₁, h₂⟩ := hψ
  have he : InfinityCat.IsEquivalence e := ⟨‹_›, ‹_›, ψ, h₂.symm, h₁.symm⟩
  have h := ((IsFreeCocompletion.comp_left_iff he).2 hj).isAtomic hX (ψ.app _ c)
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent h₁ c
  obtain ⟨k⟩ := nonempty_hoIso_map j ⟨i⟩
  exact isAtomic_of_iso_app (isEquivalence_of_isIso (𝟙 X)) k h

variable {S : PrLModel} (F : PresheafFunctor S.proj S.toPrL) {T : CatInfty.{1} ⟶ CatInfty.{1}}
  (hT : IsOpposite T)

include hT

/-- **The points of small infinity-categories as representable presheaves.**  They are atomic. -/
theorem exists_representablePoints : ∃ J : pointedFamilies ⟶ S.points T,
    J ≫ S.pointsProj T = pointedFamiliesProj ≫ F.functor ∧
    (∀ e, IsCoCartesianEdge (S.pointsProj T) (J.app _ e)) ∧
    ∀ (x : pointedFamilies _⦋0⦌) (v : S.V _⦋0⦌), S.proj.app _ v = NFin.pt 1 →
      ∀ m : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌, m.1 = J.app _ x →
        IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
          (opObjEquiv.symm m) := by
  have : SSet.Quasicategory CatInftyTimes.{0} :=
    inferInstanceAs (SSet.Quasicategory (SimplicialNerve CatFamily.{0}))
  obtain ⟨θ, hθ, hc, -, hfc⟩ := exists_presheafPoints F hT
  obtain ⟨J₀, hJ₀, -⟩ := exists_pointedFamilies_map hT
  have hw' := (S.isPointing hT).isMonoidalFibration.fibration
  have := hw'.1
  refine ⟨J₀ ≫ (Straightening.leftPart (smallObjectsProj T)).ι ≫ θ, ?_, fun e => ?_,
    fun x v hv m hm => ?_⟩
  · rw [Category.assoc, Category.assoc, hθ, ← hJ₀, Category.assoc, Category.assoc]
  · exact hc _ ((congrArg (IsCoCartesianEdge (smallObjectsProj T))
      ((smallObjects T).map_id_apply _ (J₀.app _ e).1)).mp ((J₀.app _ e).2 (𝟙 _)))
  · let c : (smallObjects T) _⦋0⦌ := (J₀.app _ x).1
    obtain rfl : F.functor.app _ ((smallObjectsProj T).app _ c) = v := by
      have h₁ : (S.pointsProj T).app _ m.1 = v := (vertex_mem_fibre_iff _ _ _).1 m.2
      rw [hm] at h₁
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hθ (op ⦋0⦌)) c).symm.trans h₁
    have hv' : CatInftyTimes.proj.app _ ((smallObjectsProj T).app _ c) = NFin.pt 1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app F.functor_proj (op ⦋0⦌)) _).symm.trans hv
    have := quasicategory_fibre (S.pointsProj T) (F.functor.app _ ((smallObjectsProj T).app _ c))
    have : SSet.Quasicategory (SSet.opFunctor.obj (fibre (S.pointsProj T)
      (F.functor.app _ ((smallObjectsProj T).app _ c)) : SSet.{1})) :=
        inferInstanceAs (SSet.Quasicategory (SSet.op _))
    have := small_product_raise ((smallObjectsProj T).app _ c)
    obtain ⟨ψ, hψ, -⟩ := hT.exists_isEquivalence_fibre (CatInftyTimes.raise.{0} ≫
      CatInftyTimes.product)
    have h := (hfc _ hv').isAtomic_of_isEquivalence (S.hasSmallColimits_op_fibre hT hv)
      (hψ ((smallObjectsProj T).app _ c))
      (opObjEquiv.symm ⟨c, (vertex_mem_fibre_iff _ _ _).2 rfl⟩)
    refine (congrArg (fun z => IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T)
      (F.functor.app _ ((smallObjectsProj T).app _ c)) : SSet.{1})) (opObjEquiv.symm z))
        (Subtype.ext hm.symm)).mp h

variable {n : ℕ} (P : PointedMorita S.proj (S.pointsProj T) n) (hn : 1 ≤ n)

include hn

/-- **Representable points of bimodules are atomic.** -/
theorem PointedMorita.isAtomic_point {J : pointedFamilies ⟶ S.points T}
    (hJ : ∀ (x : pointedFamilies _⦋0⦌) (v : S.V _⦋0⦌), S.proj.app _ v = NFin.pt 1 →
      ∀ m : (fibre (S.pointsProj T) v : SSet.{1}) _⦋0⦌, m.1 = J.app _ x →
        IsAtomic.{0} (C := SSet.opFunctor.obj (fibre (S.pointsProj T) v : SSet.{1}))
          (opObjEquiv.symm m))
    {N : lastFamily (P.plain.obj (1 : ℕ)) _⦋1⦌ _⦋0⦌} (t : (fibre P.forgetArrows N : SSet.{1}) _⦋0⦌)
    {D : NDelta.over.{1} ((initFunctor n).obj ((cellIndexFunctor n (n + 1)).obj (⦋1⦌, ⦋0⦌))) ⟶
      pointedFamilies}
    (hD : cellDiagram (((P.pointedι.app (1 : ℕ)).app
      (op ((cellIndexFunctor n (n + 1)).obj (⦋1⦌, ⦋0⦌)))).app _ t.1) = D ≫ J) :
    IsAtomic.{0} (C := P.arrowPoints N) (opObjEquiv.symm t) := by
  obtain ⟨v, hv, e, he, het⟩ := P.exists_pointValues (S.isPointing hT) hn N
  have := he.op.1
  have := he.op.2.1
  exact isAtomic_of_iso_app he.op (Iso.refl _) (hJ (D.app _ (identityShape _)) v hv _
    ((het t).trans (congrArg (fun d => d.app (op ⦋0⦌) (identityShape _)) hD)))

end Supplements

end
