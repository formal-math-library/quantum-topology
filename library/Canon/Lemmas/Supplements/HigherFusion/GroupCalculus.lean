import Canon.HigherFusion.Ribbon.Calculus
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Completeness

/-!
# The graphical calculus of a twice delooped group

The labellings of the gaps of cells by the elements of an abelian group are the graphical calculus of
the twice delooped group.  For the trivial group this is the calculus of the point.

## Main definitions and results

* `Supplements.groupCalculus A`: the graphical calculus.
* `Supplements.nonempty_iso_of_unique`: diagrams with one simplex in every dimension.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The graphical calculus of the twice delooped group. -/
def groupCalculus (A : Type) [AddCommGroup A] :
    FramedPictureKanExtension (GroupExample.category A) where
  G := FramedPictureCell.incl.op ⋙ (GroupExample.ribbon A).G
  kanComplex _ := (GroupExample.ribbon A).kanComplex _
  comparison := (GroupExample.ribbon A).comparison
  isWeakEquivalence_comparison := (GroupExample.ribbon A).isWeakEquivalence_comparison
  isRightKanExtension := ⟨_, 𝟙 _, fun _ => (GroupExample.ribbon A).kanComplex _,
    fun _ => isWeakEquivalence_id _, fun K => by
      rw [Category.comp_id, coherentNat.postcomp_id, Category.comp_id]
      exact GroupExample.isWeakEquivalence_reindex_ribbon K⟩

/-- The cell of one point has different labels. -/
theorem exists_ne_label : ∃ a b : GroupExample.Labels ℤ (Cell.standard ![1, 1, 0]), a ≠ b := by
  have hlen : (fun i : Fin 2 => ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌) = fun _ => ⦋1⦌ :=
    funext fun i => by fin_cases i <;> rfl
  suffices ∃ a b : (barSet 2 ℤ).obj (op fun i : Fin 2 =>
      ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌), a ≠ b from this
  rw [hlen]
  exact ⟨_, _, (barSet.cubeEquiv (k := 2) (A := ℤ)).symm.injective.ne zero_ne_one⟩

/-- A cell has one labelling by the trivial group. -/
instance uniqueLabels (J : Cell) : Unique (GroupExample.Labels PUnit J) where
  default := barSet.zero PUnit _
  uniq _ := Subtype.ext (funext fun _ => funext fun _ => rfl)

/-- Two diagrams with one simplex in every dimension are isomorphic. -/
theorem nonempty_iso_of_unique {C : Type} [SmallCategory C] {F G : C ⥤ SSet.{0}}
    (hF : ∀ c q, Nonempty (Unique ((F.obj c).obj q)))
    (hG : ∀ c q, Nonempty (Unique ((G.obj c).obj q))) : Nonempty (F ≅ G) := by
  have hs : ∀ c q, Subsingleton ((G.obj c).obj q) := fun c q => (hG c q).some.instSubsingleton
  let e : ∀ c, F.obj c ≅ G.obj c := fun c =>
    NatIso.ofComponents (fun q => (@Equiv.ofUnique _ _ (hF c q).some (hG c q).some).toIso) fun _ =>
      ConcreteCategory.hom_ext _ _ fun _ => (hs c _).elim _ _
  exact ⟨NatIso.ofComponents e fun _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    (hs _ _).elim _ _⟩

end Supplements

end
