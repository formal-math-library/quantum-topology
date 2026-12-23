import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy

/-!
# The twisted diagonal is the only natural map

There is exactly one way to map the edgewise subdivision `S(A)` of every simplicial set `A` to
`Aᵒᵖ × A` naturally in `A`: the twisted diagonal.  For `Δⁿ` has exactly one natural map to
`(Δⁿ)ᵒᵖ ⋆ Δⁿ`, the inclusion of the second half, and `(Δⁿ)ᵒᵖ` exactly one, that of the first half.

## Main results

* `SatakeTheory.eq_twistedDiagonal`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplexCategory

namespace SatakeTheory

/-- There is at most one natural map from the simplices to their doublings: it takes a vertex to
its second copy. -/
theorem subsingleton_id_edgewise : Subsingleton (𝟭 SimplexCategory ⟶ edgewise) := by
  suffices h : ∀ (θ : 𝟭 SimplexCategory ⟶ edgewise) (n : SimplexCategory) (i : Fin (n.len + 1)),
      (θ.app n).toOrderHom i = rightCopy i from ⟨fun θ θ' => NatTrans.ext (funext fun n =>
    Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => (h θ n i).trans (h θ' n i).symm)))⟩
  intro θ n i
  have key : ∀ (n : SimplexCategory) (i : Fin (n.len + 1)), (θ.app n).toOrderHom i =
      (edgewise.map (SimplexCategory.const ⦋0⦌ n i)).toOrderHom ((θ.app ⦋0⦌).toOrderHom 0) :=
    fun n i => congrArg (fun f : ⦋0⦌ ⟶ edgewise.obj n => f.toOrderHom 0)
      (θ.naturality (SimplexCategory.const ⦋0⦌ n i))
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := exists_copy ((θ.app ⦋0⦌).toOrderHom 0)
  · have h := (θ.app ⦋1⦌).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
    rw [key ⦋1⦌ 0, key ⦋1⦌ 1, ← ha, edgewise_map_leftCopy, edgewise_map_leftCopy] at h
    exact absurd h (leftCopy_lt_leftCopy (m := ⦋1⦌).2 (show (0 : Fin 2) < 1 by decide)).not_ge
  · rw [key, ← ha, edgewise_map_rightCopy]
    rfl

/-- There is at most one natural map from the opposite simplices to the doublings: it takes a vertex
to its first copy. -/
theorem subsingleton_rev_edgewise : Subsingleton (rev ⟶ edgewise) := by
  suffices h : ∀ (θ : rev ⟶ edgewise) (n : SimplexCategory) (i : Fin (n.len + 1)),
      (θ.app n).toOrderHom i = leftCopy i.rev from ⟨fun θ θ' => NatTrans.ext (funext fun n =>
    Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => (h θ n i).trans (h θ' n i).symm)))⟩
  intro θ n i
  have key : ∀ (n : SimplexCategory) (i : Fin (n.len + 1)), (θ.app n).toOrderHom i.rev =
      (edgewise.map (SimplexCategory.const ⦋0⦌ n i)).toOrderHom ((θ.app ⦋0⦌).toOrderHom 0) :=
    fun n i => congrArg (fun f : ⦋0⦌ ⟶ edgewise.obj n => f.toOrderHom 0)
      (θ.naturality (SimplexCategory.const ⦋0⦌ n i))
  obtain ⟨a, ha⟩ | ⟨a, ha⟩ := exists_copy ((θ.app ⦋0⦌).toOrderHom 0)
  · rw [← Fin.rev_rev i, key, ← ha, edgewise_map_leftCopy, Fin.rev_rev]
    rfl
  · have h := (θ.app ⦋1⦌).toOrderHom.monotone (show (1 : Fin 2).rev ≤ (0 : Fin 2).rev by decide)
    rw [key ⦋1⦌ 0, key ⦋1⦌ 1, ← ha, edgewise_map_rightCopy, edgewise_map_rightCopy] at h
    exact absurd h (rightCopy_lt_rightCopy (m := ⦋1⦌).2 (show (0 : Fin 2) < 1 by decide)).not_ge

/-- A map natural in every simplicial set `A` from `S(A)` to `A` with its simplices reindexed comes
from a natural map of simplices. -/
theorem exists_eq_whiskerRight (G : SimplexCategory ⥤ SimplexCategory)
    (φ : ∀ A : SSet.{u}, SSet.edgewiseSubdivision.obj A ⟶ G.op ⋙ A)
    (hφ : ∀ {A B : SSet.{u}} (f : A ⟶ B),
      SSet.edgewiseSubdivision.map f ≫ φ B = φ A ≫ Functor.whiskerLeft G.op f) :
    ∃ θ : G ⟶ edgewise, ∀ A, φ A = Functor.whiskerRight (NatTrans.op θ) A := by
  let θ (n : SimplexCategory) : G.obj n ⟶ edgewise.obj n :=
    SSet.stdSimplex.objEquiv ((φ (SSet.stdSimplex.obj (edgewise.obj n))).app (op n)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  have key : ∀ (A : SSet.{u}) (n : SimplexCategory) (x : A.obj (op (edgewise.obj n))),
      (φ A).app (op n) x = A.map (θ n).op x := fun A n x =>
    (congrArg ((φ A).app (op n)) (SSet.yonedaEquiv.apply_symm_apply x).symm).trans
      (congrArg (fun f => f.app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 (edgewise.obj n))))
        (hφ (SSet.yonedaEquiv.symm x)))
  refine ⟨{ app := θ, naturality := fun n m f => ?_ }, fun A => ?_⟩
  · have h := ConcreteCategory.congr_hom
      ((φ (SSet.stdSimplex.obj (edgewise.obj m))).naturality f.op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 (edgewise.obj m)))
    exact (congrArg SSet.stdSimplex.objEquiv ((key _ n _).symm.trans h)).symm.trans
      (congrArg (θ n ≫ ·) (Category.comp_id (edgewise.map f)))
  · ext n x
    exact key A n.unop x

/-- **The twisted diagonal is forced.**  Every family of maps from `S(A)` to `Aᵒᵖ × A` that is
natural in the simplicial set `A` is the twisted diagonal. -/
theorem eq_twistedDiagonal (φ : ∀ A : SSet.{u}, SSet.edgewiseSubdivision.obj A ⟶ A.op ⊗ A)
    (hφ : ∀ {A B : SSet.{u}} (f : A ⟶ B),
      SSet.edgewiseSubdivision.map f ≫ φ B = φ A ≫ (SSet.opFunctor.map f ⊗ₘ f)) (A : SSet.{u}) :
    φ A = A.twistedDiagonal := by
  obtain ⟨θ, hθ⟩ := exists_eq_whiskerRight rev (fun A => φ A ≫ fst _ _) fun f =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) (hφ f)).trans
      ((Category.assoc _ _ _).trans ((congrArg (φ _ ≫ ·) (tensorHom_fst _ _)).trans
        (Category.assoc _ _ _).symm)))
  obtain ⟨θ', hθ'⟩ := exists_eq_whiskerRight (𝟭 _) (fun A => φ A ≫ snd _ _) fun f =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (hφ f)).trans
      ((Category.assoc _ _ _).trans ((congrArg (φ _ ≫ ·) (tensorHom_snd _ _)).trans
        (Category.assoc _ _ _).symm)))
  exact CartesianMonoidalCategory.hom_ext _ _
    ((hθ A).trans (Eq.trans (congrArg (fun η => Functor.whiskerRight (NatTrans.op η) A)
      (subsingleton_rev_edgewise.elim _ _)) (lift_fst _ _).symm))
    ((hθ' A).trans (Eq.trans (congrArg (fun η => Functor.whiskerRight (NatTrans.op η) A)
      (subsingleton_id_edgewise.elim _ _)) (lift_snd _ _).symm))

end SatakeTheory
