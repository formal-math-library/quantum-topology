/-
Maps into families of objects as maps out of marked members.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor

/-!
# Maps into families of objects

For `π : M ⟶ O` and `τ : W ⟶ O` the marked members over `τ` are the pairs of a simplex of `W`
and a simplex of `M` over the same one of `O`.  A map of `W` to the families of objects of `E`
over `τ` amounts to a map of the marked members over `τ` to `E` over the members, and this is
so relative to a simplicial subset of `W`.

## Main definitions and results

* `BManifold.markedOver π τ`: the marked members over `τ`.
* `BManifold.memberValue`: the map on marked members that a map into families gives.
* `BManifold.exists_extension_of_memberValue`: extensions of maps into families.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section

namespace BManifold

variable {O M C E W : SSet.{1}} (π : M ⟶ O) (mem : M ⟶ C) (f : E ⟶ C) (τ : W ⟶ O)

/-- The marked members over `τ`. -/
def markedOver : (W ⊗ M).Subcomplex where
  obj n := {w | π.app n w.2 = τ.app n w.1}
  map {n m} θ w hw := by
    change π.app m (M.map θ w.2) = τ.app m (W.map θ w.1)
    rw [NatTrans.naturality_apply π θ w.2, NatTrans.naturality_apply τ θ w.1]
    exact congrArg (O.map θ) hw

variable (W₀ : W.Subcomplex) (x₀ : (W₀ : SSet.{1}) ⟶ alongMembers π mem f)
  (h : x₀ ≫ alongMembers.toBase π mem f = W₀.ι ≫ τ)

include h in
/-- The family of the value of a map is the one of the point. -/
theorem memberValue_base {n : SimplexCategoryᵒᵖ}
    (w : (markedOver π τ ⊓ W₀.preimage (fst W M) : (W ⊗ M).Subcomplex).obj n) :
    π.app n w.1.2 = O.map (𝟙 n) (Members.base (x₀.app n ⟨w.1.1, w.2.2⟩)) := by
  refine Eq.trans ?_ (Members.map_id_base _).symm
  exact w.2.1.trans (ConcreteCategory.congr_hom (congr_app h n) ⟨w.1.1, w.2.2⟩).symm

/-- The map on the marked members over `W₀` that a map into families gives. -/
def memberValue :
    ((markedOver π τ ⊓ W₀.preimage (fst W M) : (W ⊗ M).Subcomplex) : SSet.{1}) ⟶ E where
  app n := ↾fun w => (x₀.app n ⟨w.1.1, w.2.2⟩).lift (𝟙 n) w.1.2
    (memberValue_base π mem f τ W₀ x₀ h w)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun w => ?_
    have e : x₀.app m ⟨W.map θ w.1.1, W₀.map θ w.2.2⟩ =
        (alongMembers π mem f).map θ (x₀.app n ⟨w.1.1, w.2.2⟩) :=
      NatTrans.naturality_apply x₀ θ ⟨w.1.1, w.2.2⟩
    have key : ∀ (y : Members π mem f m) (hy : π.app m (M.map θ w.1.2) = O.map (𝟙 m) y.base),
        y = Members.restrict θ (x₀.app n ⟨w.1.1, w.2.2⟩) →
          y.lift (𝟙 m) (M.map θ w.1.2) hy =
            E.map θ ((x₀.app n ⟨w.1.1, w.2.2⟩).lift (𝟙 n) w.1.2
              (memberValue_base π mem f τ W₀ x₀ h w)) := by
      rintro _ hy rfl
      rw [← (x₀.app n ⟨w.1.1, w.2.2⟩).natural (𝟙 n) θ w.1.2 _ (hy.trans (by
        rw [Category.id_comp]
        exact (Functor.map_id_apply O _ _)))]
      exact Members.lift_congr _ ((Category.comp_id θ).trans (Category.id_comp θ).symm) _ _ _
    exact key _ _ e

/-- The map on marked members lies over the members. -/
theorem memberValue_over :
    memberValue π mem f τ W₀ x₀ h ≫ f = Subcomplex.ι _ ≫ snd W M ≫ mem := by
  ext n w
  exact (x₀.app n ⟨w.1.1, w.2.2⟩).over _ _ _

/-- An extension of the map on marked members gives one of the map into families. -/
theorem exists_extension_of_memberValue (g : (markedOver π τ : SSet.{1}) ⟶ E)
    (hg : g ≫ f = Subcomplex.ι _ ≫ snd W M ≫ mem)
    (hg' : Subcomplex.homOfLE inf_le_left ≫ g = memberValue π mem f τ W₀ x₀ h) :
    ∃ x : W ⟶ alongMembers π mem f,
      x ≫ alongMembers.toBase π mem f = τ ∧ W₀.ι ≫ x = x₀ := by
  have hmem : ∀ {n k : SimplexCategoryᵒᵖ} (w : W.obj n) (θ : n ⟶ k) (m : M.obj k),
      π.app k m = O.map θ (τ.app n w) →
        ((W.map θ w, m) : (W ⊗ M).obj k) ∈ (markedOver π τ).obj k :=
    fun w θ m hm => hm.trans (NatTrans.naturality_apply τ θ w).symm
  let x : W ⟶ alongMembers π mem f :=
    { app := fun n => ↾fun w => ⟨τ.app n w, fun k θ m hm => g.app k ⟨_, hmem w θ m hm⟩,
        fun k l θ η m hm hm' => by
          refine Eq.trans ?_ (NatTrans.naturality_apply g η ⟨_, hmem w θ m hm⟩)
          exact congrArg (g.app l) (Subtype.ext (Prod.ext (Functor.map_comp_apply W θ η w) rfl)),
        fun k θ m hm => ConcreteCategory.congr_hom (congr_app hg k) ⟨_, hmem w θ m hm⟩⟩,
      naturality := fun n l η => by
        refine ConcreteCategory.hom_ext _ _ fun w => Members.ext' ?_ fun k θ m e e' => ?_
        · exact NatTrans.naturality_apply τ η w
        · exact congrArg (g.app k)
            (Subtype.ext (Prod.ext (Functor.map_comp_apply W η θ w).symm rfl)) }
  refine ⟨x, rfl, NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun w => ?_)⟩
  refine Members.ext' ?_ fun k θ m e e' => ?_
  · exact (ConcreteCategory.congr_hom (congr_app h n) w).symm
  refine (ConcreteCategory.congr_hom (congr_app hg' k)
    ⟨(W.map θ w.1, m), hmem w.1 θ m e, W₀.map θ w.2⟩).trans ?_
  have key : ∀ (y : Members π mem f k) (hy : π.app k m = O.map (𝟙 k) y.base),
      y = Members.restrict θ (x₀.app n w) → y.lift (𝟙 k) m hy = (x₀.app n w).lift θ m e' := by
    rintro _ hy rfl
    exact Members.lift_congr _ (Category.comp_id θ) _ _ _
  exact key _ _ (NatTrans.naturality_apply x₀ θ w)

end BManifold
