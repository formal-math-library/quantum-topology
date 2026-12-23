/-
A braided G-crossed structure pulled back along a monoidal equivalence.
-/
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Action
import Canon.Lemmas.TensorCat.GCrossed.Pullback.BraidingAction
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Grading
import Canon.Lemmas.TensorCat.GCrossed.Pullback.HexagonForward
import Canon.Lemmas.TensorCat.GCrossed.Pullback.HexagonReverse
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Naturality
import Canon.Lemmas.TensorCat.Functor

/-!
# The pulled back braided G-crossed structure

Let `e : C₀ ≌ D` be an additive `k`-linear equivalence of monoidal categories and `S` a braided
`G`-crossed structure on `D`.  The grading, the action and the crossed braiding of `S` pull
back to `C₀`, and the result is a braided `G`-crossed structure on `C₀` which is equivalent to
`S` by the functor of `e`.

* `TensorCat.BraidedGCrossed.pullback e S`: the pulled back structure.
* `TensorCat.GroupAction.pullbackη e A g`: the counit of `e` as an isomorphism between the
  functor of `g` of the pulled back action followed by `e.functor` and `e.functor` followed by
  the functor of `g`.
* `TensorCat.BraidedGCrossed.isEquivalent_pullback`: the pulled back structure is equivalent to
  `S`.
* `TensorCat.BraidedGCrossed.exists_isEquivalent_of_isTensorEquivalent`: a braided `G`-crossed
  structure on a category tensor equivalent to `C₀` is equivalent to one on `C₀`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v₀ u₀ v u

namespace TensorCat

section Action

variable {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]
  (e : C₀ ≌ D) (A : GroupAction G D)

/-- The counit of the equivalence as an isomorphism from the functor of `g` of the pulled back
action followed by `e.functor` to `e.functor` followed by the functor of `g`. -/
def GroupAction.pullbackη (g : G) :
    (e.functor ⋙ A.F g ⋙ e.inverse) ⋙ e.functor ≅ e.functor ⋙ A.F g :=
  Functor.associator e.functor (A.F g ⋙ e.inverse) e.functor ≪≫
    Functor.isoWhiskerLeft e.functor
      (Functor.associator (A.F g) e.inverse e.functor ≪≫
        Functor.isoWhiskerLeft (A.F g) e.counitIso ≪≫
        Functor.rightUnitor (A.F g))

/-- The component of the isomorphism `pullbackη` is the counit. -/
theorem GroupAction.pullbackη_hom_app (g : G) (X : C₀) :
    (GroupAction.pullbackη e A g).hom.app X = e.counit.app ((A.F g).obj (e.functor.obj X)) := by
  simp [GroupAction.pullbackη]

/-- The isomorphism `pullbackη` is monoidal. -/
instance GroupAction.isMonoidal_pullbackη [MonoidalCategory C₀] [e.functor.Monoidal]
    [e.inverse.Monoidal] [e.IsMonoidal] (g : G) :
    NatTrans.IsMonoidal (GroupAction.pullbackη e A g).hom := by
  simp only [GroupAction.pullbackη, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  have : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
  infer_instance

end Action

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C₀ : Type u₀} [Category.{v₀} C₀] [Preadditive C₀] [Linear k C₀] [MonoidalCategory C₀]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

section Braiding

variable (e : C₀ ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
  [e.functor.Additive] [e.functor.Linear k] (S : BraidedGCrossed k G D)

/-- The braided `G`-crossed structure on `C₀` pulled back along an additive `k`-linear monoidal
equivalence `e : C₀ ≌ D`. -/
noncomputable def BraidedGCrossed.pullback : BraidedGCrossed k G C₀ where
  grading := Grading.pullback e S.grading
  action := GroupAction.pullback e S.action
  braiding g X hX Y := BraidedGCrossed.pullbackBraiding e S g X hX Y
  map_add := @fun g X Y f f' => by
    change e.inverse.map ((S.action.F g).map (e.functor.map (f + f'))) = _
    rw [Functor.map_add, S.map_add, Functor.map_add]
    rfl
  map_smul := @fun g a X Y f => by
    change e.inverse.map ((S.action.F g).map (e.functor.map (a • f))) = _
    rw [Functor.map_smul, S.map_smul, Functor.map_smul]
    rfl
  map_component g h X hX := BraidedGCrossed.pullback_map_component e S g h X hX
  braiding_naturality_left := @fun g X X' hX hX' f Y =>
    BraidedGCrossed.pullbackBraiding_naturality_left e S g hX hX' f Y
  braiding_naturality_right := @fun g X hX Y Y' f =>
    BraidedGCrossed.pullbackBraiding_naturality_right e S g X hX f
  hexagon_forward g X hX Y Z := BraidedGCrossed.pullbackBraiding_hexagon_forward e S g X hX Y Z
  hexagon_reverse g h X Y hX hY Z :=
    BraidedGCrossed.pullbackBraiding_hexagon_reverse e S g h X Y hX hY _ Z
  braiding_action g h X hX Y := BraidedGCrossed.pullbackBraiding_action e S g h X hX _ Y

/-- **The pulled back braided `G`-crossed structure is equivalent to the given one**, by the
functor of the equivalence. -/
theorem BraidedGCrossed.isEquivalent_pullback :
    (BraidedGCrossed.pullback e S).IsEquivalent S := by
  refine ⟨e.functor, inferInstance, fun g X hX => hX, fun g => GroupAction.pullbackη e S.action g,
    IsTensorFunctor.of_isEquivalence e.functor, inferInstance,
    fun g => GroupAction.isMonoidal_pullbackη e S.action g, fun g h X => ?_, fun g X hX Y => ?_⟩
  · -- compatibility with the isomorphisms `γ`: the counit is natural
    have h1 : ((BraidedGCrossed.pullback e S).action.γ g h).hom.app X =
        e.inverse.map ((S.action.F g).map (e.counit.app ((S.action.F h).obj (e.functor.obj X))) ≫
          (S.action.γ g h).hom.app (e.functor.obj X)) :=
      GroupAction.pullbackγ_hom_app e S.action g h X
    rw [GroupAction.pullbackη_hom_app, GroupAction.pullbackη_hom_app,
      GroupAction.pullbackη_hom_app, h1]
    exact (e.counit.naturality _).symm
  · -- compatibility with the braiding: `μ` and `δ` cancel, and so do the counit and its inverse
    have hX' : S.grading.component g (e.functor.obj X) := hX
    have h2 : e.counitInv.app ((S.action.F g).obj (e.functor.obj Y)) ≫
        e.counit.app ((S.action.F g).obj (e.functor.obj Y)) =
          𝟙 ((S.action.F g).obj (e.functor.obj Y)) :=
      e.counitIso.inv_hom_id_app _
    rw [GroupAction.pullbackη_hom_app]
    change e.functor.map (BraidedGCrossed.pullbackBraiding e S g X hX' Y).hom ≫
        δ e.functor ((e.functor ⋙ S.action.F g ⋙ e.inverse).obj Y) X ≫
        e.counit.app ((S.action.F g).obj (e.functor.obj Y)) ▷ e.functor.obj X =
      δ e.functor X Y ≫ (S.braiding g (e.functor.obj X) hX' (e.functor.obj Y)).hom
    rw [BraidedGCrossed.map_pullbackBraiding_hom]
    simp only [Category.assoc]
    rw [Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight, h2]
    simp only [Functor.id_obj, id_whiskerRight, Category.comp_id]

end Braiding

/-- **A braided `G`-crossed structure on a category tensor equivalent to `C₀` is equivalent to
a braided `G`-crossed structure on `C₀`.** -/
theorem BraidedGCrossed.exists_isEquivalent_of_isTensorEquivalent (S : BraidedGCrossed k G D)
    (h : IsTensorEquivalent k C₀ D) :
    ∃ S₀ : BraidedGCrossed k G C₀, S₀.IsEquivalent S := by
  obtain ⟨F, hFm, ⟨hadd, hlin, -, -, -⟩, hFe⟩ := h
  let e : C₀ ≌ D := F.asEquivalence
  let _ : e.functor.Monoidal := hFm
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  have : e.functor.Additive := hadd
  have : e.functor.Linear k := hlin
  exact ⟨BraidedGCrossed.pullback e S, BraidedGCrossed.isEquivalent_pullback e S⟩

end TensorCat
