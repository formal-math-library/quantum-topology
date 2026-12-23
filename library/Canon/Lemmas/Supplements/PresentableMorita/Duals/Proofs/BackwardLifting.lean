import Canon.Lemmas.InfinityCat.AdjointLifting.Proofs.OppositeSquares
import Canon.Lemmas.HigherCat.Proofs.RowColimits
import Canon.Lemmas.InfinityCat.Descent.Coaugmentation
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.Supplements.PresentableMorita.Duals.GivenFaces
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UniversalArrowsBefore

/-!
# Adjoints along a coresolution

Let `N : r → s` be an arrow of a simplicial infinity-category with the Segal condition.  If `κ`,
from `s`, and the composite of `N` and `κ` have right adjoints, so has `N`, provided that
composition with `κ` detects invertible 2-morphisms and keeps totalisations, as does composition
with `N`.

## Main results

* `Supplements.hasRightAdjointArrow_of_comp_before`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat InfinityCat SimplexCategory SSet

noncomputable section

namespace InfinityCat

/-- In a square whose sides are equivalences both functors preserve the same colimits. -/
theorem PreservesColimitsOfShape.of_square {K X Y X' Y' : SSet.{u}} {F : X ⟶ Y} {F' : X' ⟶ Y'}
    {p : X ⟶ X'} {q : Y ⟶ Y'} (hF' : PreservesColimitsOfShape K F') (hp : IsEquivalence p)
    (hq : IsEquivalence q) (h : F ≫ q = p ≫ F') : PreservesColimitsOfShape K F := fun c x hc => by
  have h₁ := hF' _ _ ((hp.isColimitCocone_comp_iff hc.1).2 hc)
  have h₂ : F'.app _ (p.app _ x) = q.app _ (F.app _ x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x).symm
  rw [Category.assoc, ← h, ← Category.assoc, h₂] at h₁
  refine (hq.isColimitCocone_comp_iff ?_).1 h₁
  exact ι₁_comp_comp_eq_const F hc.1

end InfinityCat

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- The identity restricts nothing. -/
theorem map_id_app {n : ℕ} (x : Φ _⦋n⦌ _⦋0⦌) : (Φ.map (𝟙 ⦋n⦌ : ⦋n⦌ ⟶ ⦋n⦌).op).app _ x = x := by
  rw [op_id, Φ.map_id]
  rfl

/-- The edge between two vertices is free. -/
theorem isAround_edge : IsAround (δ (n := 0) 1) (𝟙 ⦋1⦌) (δ (n := 0) 0) :=
  ⟨rfl, by decide, by decide, by decide⟩

section Composite

variable {N g : Φ _⦋1⦌ _⦋0⦌} {b : Φ _⦋0⦌ _⦋0⦌} (hb : (Φ.δ 0).app _ g = b)

variable (N g) in
/-- The 3-simplices with first edge `N` and last edge `g`. -/
abbrev prismsAround : (Φ _⦋3⦌).Subcomplex :=
  givenFaces Φ (mkOfLe (n := 3) 0 1 (by decide)) (mkOfLe (n := 3) 2 3 (by decide)) N g

/-- Composition with `g` of the arrows before it. -/
abbrev compositeBefore (a : Φ _⦋0⦌ _⦋0⦌) :
    (trianglesBefore Φ a g : SSet.{u}) ⟶ (arrowsBetween Φ a b : SSet.{u}) :=
  restrictTo (δ 1) (givenFaces_le (𝟙 _) (δ 0) (by decide) (by decide)
    (map_id_app a) hb)

/-- Composition with `g` of the triangles after `N`. -/
abbrev compositeAfter : (prismsAround N g : SSet.{u}) ⟶ (trianglesAfter Φ N b : SSet.{u}) :=
  restrictTo (δ 2) (givenFaces_le (𝟙 _) (δ 0) (by decide) (by decide)
    (map_id_app N) hb)

variable (N b) in
/-- The last edge of a triangle after `N`. -/
abbrev edgeAfter : (trianglesAfter Φ N b : SSet.{u}) ⟶
    (arrowsBetween Φ ((Φ.δ 0).app _ N) b : SSet.{u}) :=
  restrictTo (δ 0) (givenFaces_le (δ 0) (𝟙 _) (by decide) (by decide)
    rfl (map_id_app b))

variable (N b) in
/-- The long edge of a triangle after `N`. -/
abbrev longEdge : (trianglesAfter Φ N b : SSet.{u}) ⟶
    (arrowsBetween Φ ((Φ.δ 1).app _ N) b : SSet.{u}) :=
  restrictTo (δ 1) (givenFaces_le (δ 1) (𝟙 _) (by decide) (by decide)
    rfl (map_id_app b))

variable (N g) in
/-- The last face of a 3-simplex. -/
abbrev outerFace : (prismsAround N g : SSet.{u}) ⟶
    (trianglesBefore Φ ((Φ.δ 0).app _ N) g : SSet.{u})
    :=
  restrictTo (δ 0) (givenFaces_le (δ 0) (𝟙 _) (by decide) (by decide)
    rfl (map_id_app g))

variable (N g) in
/-- Composition of `N` with the triangles before `g`. -/
abbrev composeFace : (prismsAround N g : SSet.{u}) ⟶
    (trianglesBefore Φ ((Φ.δ 1).app _ N) g : SSet.{u}) :=
  restrictTo (δ 1) (givenFaces_le (δ 1) (𝟙 _) (by decide) (by decide)
    rfl (map_id_app g))

/-- Composition with `g` does not see the first edge. -/
theorem compositeAfter_lastEdge :
    compositeAfter (N := N) hb ≫ edgeAfter N b = outerFace N g ≫ compositeBefore hb _ :=
  restrictTo_comp_comm (by decide) _ _ _ _

/-- Triangles after `N` are given by their last edges. -/
theorem IsSegalFamily.isEquivalence_lastEdge (hΦ : IsSegalFamily Φ) :
    IsEquivalence (edgeAfter N b) :=
  hΦ.isEquivalence_restrictTo (e := δ 0) (e' := 𝟙 _)
    ⟨rfl, by decide, by decide, by decide⟩ ⟨rfl, by decide, by decide, by decide⟩ (by decide) (δ 0)
      (𝟙 _)
    (by decide) (by decide) rfl (map_id_app b)

/-- The 3-simplices are given by their last faces. -/
theorem IsSegalFamily.isEquivalence_lastFace (hΦ : IsSegalFamily Φ) :
    IsEquivalence (outerFace N g) :=
  hΦ.isEquivalence_restrictTo (e := mkOfLe (n := 3) 1 2 (by decide)) (e' := δ 2)
    ⟨rfl, by decide, by decide, by decide⟩ ⟨rfl, by decide, by decide, by decide⟩ (by decide) (δ 0)
      (𝟙 _)
    (by decide) (by decide) rfl (map_id_app g)

variable (hΦ : IsSegalFamily Φ) (hg : HasRightAdjointArrow g)
include hΦ hg

/-- Composition with a left adjoint `g` of the triangles after `N` has couniversal arrows. -/
theorem HasRightAdjointArrow.exists_compositeAfter (x : (trianglesAfter Φ N b : SSet.{u}) _⦋0⦌) :
    ∃ (d : (prismsAround N g : SSet.{u}) _⦋0⦌) (e : Edge ((compositeAfter hb).app _ d) x),
      IsCouniversalArrow (compositeAfter hb) e := by
  have hl := hΦ.isEquivalence_lastEdge (N := N) (b := b)
  have hf := hΦ.isEquivalence_lastFace (N := N) (g := g)
  have := hl.1
  have := hl.2.1
  have := hf.1
  have := hf.2.1
  subst hb
  obtain ⟨t, e, he⟩ := hg.exists_isUniversalArrow_before hΦ ((edgeAfter N _).app _ x)
  exact exists_isCouniversalArrow_of_square (compositeAfter_lastEdge rfl) hf hl (e' := e) he

omit hg in
/-- Couniversal arrows stay couniversal under composition with an arrow `h`. -/
theorem HasRightAdjointArrow.isCouniversalArrow_of_isWhiskeringBefore (hg : HasRightAdjointArrow g)
    {a c : Φ _⦋0⦌ _⦋0⦌} {x : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌}
    {y : (arrowsBetween Φ c b : SSet.{u}) _⦋0⦌}
    {t : (trianglesBefore Φ a g : SSet.{u}) _⦋0⦌} {t' : (trianglesBefore Φ c g : SSet.{u}) _⦋0⦌}
    {e : Edge ((compositeBefore hb a).app _ t) x} {e' : Edge ((compositeBefore hb c).app _ t') y}
    (h : Φ _⦋1⦌ _⦋0⦌)
    (he : IsCouniversalArrow (compositeBefore hb a) e)
    (hw : IsWhiskeringBefore h e.edge.1 t.1 e'.edge.1 t'.1) :
    IsCouniversalArrow (compositeBefore hb c) e' := by
  subst hb
  exact hg.isUniversalArrow_of_isWhiskeringBefore hΦ (e := e) (e' := e') h he hw

/-- These stay couniversal under composition with `N`. -/
theorem HasRightAdjointArrow.isCouniversalArrow_compositeBefore
    {x : (trianglesAfter Φ N b : SSet.{u}) _⦋0⦌} {d : (prismsAround N g : SSet.{u}) _⦋0⦌}
    {e : Edge ((compositeAfter hb).app _ d) x} (he : IsCouniversalArrow (compositeAfter hb) e)
    {a : Φ _⦋0⦌ _⦋0⦌} {t : (trianglesBefore Φ a g : SSet.{u}) _⦋0⦌}
    {y : (arrowsBetween Φ a b : SSet.{u}) _⦋0⦌} {e' : Edge ((compositeBefore hb a).app _ t) y}
    (ht : t.1 = (Φ.δ 1).app _ d.1) (h : e'.edge.1 = (Φ.δ 1).app _ e.edge.1) :
    IsCouniversalArrow (compositeBefore hb a) e' := by
  have hl := hΦ.isEquivalence_lastEdge (N := N) (b := b)
  have hf := hΦ.isEquivalence_lastFace (N := N) (g := g)
  have := hl.1
  have := hl.2.1
  have := hf.1
  have := hf.2.1
  have h₀ := compositeAfter_lastEdge (N := N) hb
  have hs : (compositeBefore hb _).app _ ((outerFace N g).app _ d) =
      (edgeAfter N b).app _ ((compositeAfter hb).app _ d) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) d).symm
  let e₁ : Edge ((compositeBefore hb _).app _ ((outerFace N g).app _ d)) ((edgeAfter N b).app _ x)
    :=
    (e.map (edgeAfter N b)).ofEq hs.symm rfl
  have he₁ : IsCouniversalArrow (compositeBefore hb _) e₁ :=
    (isCouniversalArrow_iff_of_square h₀ hf hl rfl).2 he
  refine hg.isCouniversalArrow_of_isWhiskeringBefore hb hΦ N he₁
    ⟨e.edge.1, d.1, ?_, rfl, h.symm, congrArg Subtype.val e.src_eq, rfl, ht.symm⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app givenFaces_ι_fst (op ⦋1⦌)) e.edge).trans
    (congrArg (fun ψ : ⦋1⦌ ⟶ ⦋0⦌ => (Φ _⦋1⦌).map ψ.op N) (Subsingleton.elim _ _))

end Composite

section Triangle

variable (N : Φ _⦋1⦌ _⦋0⦌) (a : Φ _⦋0⦌ _⦋0⦌) (T : Φ _⦋2⦌ _⦋0⦌)

/-- The 3-simplices with first vertex `a` and last face `T`. -/
abbrev conesOver : (Φ _⦋3⦌).Subcomplex :=
  givenFaces Φ (const ⦋0⦌ ⦋3⦌ 0) (δ 0) a T

/-- The 4-simplices with first edge `N` and last face `T`. -/
abbrev joinsOver : (Φ _⦋4⦌).Subcomplex :=
  givenFaces Φ (mkOfLe (n := 4) 0 1 (by decide)) (δ 0 ≫ δ 0) N T

/-- Composition with the first edge of `T`. -/
abbrev conesCompose : (conesOver a T : SSet.{u}) ⟶
    (trianglesBefore Φ a ((Φ.δ 0).app _ T) : SSet.{u}) :=
  restrictTo (δ 1) (givenFaces_le (𝟙 _) (δ 0) (by decide) (by decide)
    (map_id_app a) rfl)

/-- The face of a cone over the long edge of `T`. -/
abbrev conesLong : (conesOver a T : SSet.{u}) ⟶
    (trianglesBefore Φ a ((Φ.δ 1).app _ T) : SSet.{u}) :=
  restrictTo (δ 2) (givenFaces_le (𝟙 _) (δ 1) (by decide) (by decide)
    (map_id_app a) rfl)

/-- The face of a cone over the first edge of `T`. -/
abbrev conesFirst : (conesOver a T : SSet.{u}) ⟶
    (trianglesBefore Φ a ((Φ.δ 2).app _ T) : SSet.{u}) :=
  restrictTo (δ 3) (givenFaces_le (𝟙 _) (δ 2) (by decide) (by decide)
    (map_id_app a) rfl)

/-- Composition with the first edge of `T`, after `N`. -/
abbrev joinsCompose : (joinsOver N T : SSet.{u}) ⟶
    (prismsAround N ((Φ.δ 0).app _ T) : SSet.{u}) :=
  restrictTo (δ 2) (givenFaces_le (𝟙 _) (δ 0) (by decide) (by decide)
    (map_id_app N) rfl)

/-- The face over the long edge of `T`, after `N`. -/
abbrev joinsLong : (joinsOver N T : SSet.{u}) ⟶
    (prismsAround N ((Φ.δ 1).app _ T) : SSet.{u}) :=
  restrictTo (δ 3) (givenFaces_le (𝟙 _) (δ 1) (by decide) (by decide)
    (map_id_app N) rfl)

/-- Composition of `N` with the simplices over `T`. -/
abbrev joinsCone : (joinsOver N T : SSet.{u}) ⟶
    (conesOver ((Φ.δ 1).app _ N) T : SSet.{u}) :=
  restrictTo (δ 1) (givenFaces_le (δ 1) (𝟙 _) (by decide) (by decide)
    rfl (map_id_app T))

end Triangle

/-- **Adjoints along a coresolution**: the first edge of a triangle has a right adjoint if the other
edges have, composition with the last one detects invertible 2-morphisms, and it keeps
totalisations, as does composition with the first one. -/
theorem hasRightAdjointArrow_of_comp_before (hΦ : IsSegalFamily Φ)
    (hc : ∀ a b, HasColimitsOfShape (NDelta.{u} 1)
      (opFunctor.obj (arrowsBetween Φ a b : SSet.{u})))
    (T : Φ _⦋2⦌ _⦋0⦌)
    (hκ : ∀ a, PreservesColimitsOfShape (NDelta.{u} 1)
      (opFunctor.map (composeBefore Φ a ((Φ.δ 0).app _ T))))
    (hN : ∀ b, PreservesColimitsOfShape (NDelta.{u} 1)
      (opFunctor.map (composeAfter Φ ((Φ.δ 2).app _ T) b)))
    (hκ' : ∀ a, IsConservative (composeBefore Φ a ((Φ.δ 0).app _ T)))
    (h₀ : HasRightAdjointArrow ((Φ.δ 0).app _ T)) (h₁ : HasRightAdjointArrow ((Φ.δ 1).app _ T)) :
    HasRightAdjointArrow ((Φ.δ 2).app _ T) := by
  let N := (Φ.δ 2).app _ T
  let κ := (Φ.δ 0).app _ T
  let r := (Φ.δ 1).app _ N
  let s := (Φ.δ 0).app _ N
  let t := (Φ.δ 0).app _ κ
  have hct : (Φ.δ 0).app _ ((Φ.δ 1).app _ T) = t := by
    have := congrArg (fun ψ : ⦋0⦌ ⟶ ⦋2⦌ => (Φ.map ψ.op).app _ T)
      (by decide : δ (n := 0) 0 ≫ δ 1 =
        δ (n := 0) 0 ≫ δ 0)
    rw [op_comp, op_comp, Φ.map_comp, Φ.map_comp] at this
    exact this
  have hE₃ := hΦ.isEquivalence_lastFace (N := N) (g := κ)
  have hE₂ := hΦ.isEquivalence_lastEdge (N := N) (b := t)
  have q₁ := hE₃.1
  have q₂ := hE₃.2.1
  have q₃ := hE₂.1
  have q₄ := hE₂.2.1
  have a₄ : IsAround (mkOfLe (n := 4) 0 1 (by decide)) (mkOfLe (n := 4) 1 2 (by decide))
      (δ (n := 2) 0 ≫ δ 0) :=
    ⟨rfl, by decide, by decide, by decide⟩
  have a₃ : IsAround (const ⦋0⦌ ⦋3⦌ 0) (mkOfLe (n := 3) 0 1 (by decide)) (δ 0) :=
    ⟨rfl, by decide, by decide, by decide⟩
  have q₅ : Quasicategory (joinsOver N T : SSet.{u}) := hΦ.quasicategory_givenFaces a₄
  have q₆ : Quasicategory (conesOver r T : SSet.{u}) := hΦ.quasicategory_givenFaces a₃
  have q₇ : Quasicategory (trianglesBefore Φ r κ : SSet.{u}) :=
    hΦ.quasicategory_givenFaces (e := δ 2) ⟨rfl, by decide, by decide, by decide⟩
  have q₈ : Quasicategory (arrowsBetween Φ r t : SSet.{u}) := hΦ.quasicategory_arrowsBetween r t
  have sq : joinsCompose N T ≫ composeFace N κ = joinsCone N T ≫ conesCompose r T :=
    restrictTo_comp_comm (by decide) _ _ _ _
  have sq' : compositeAfter (N := N) (g := κ) rfl ≫ longEdge N t =
      composeFace N κ ≫ compositeBefore rfl r := restrictTo_comp_comm (by decide) _ _ _ _
  have sq₁ := compositeAfter_lastEdge (N := N) (g := κ) rfl
  have opSq {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C} {g' : C ⟶ D}
      (h : f ≫ g = f' ≫ g') : opFunctor.map f ≫ opFunctor.map g =
        opFunctor.map f' ≫ opFunctor.map g' := by
    rw [← Functor.map_comp, ← Functor.map_comp, h]
  have a₃' : IsAround (mkOfLe (n := 3) 0 1 (by decide)) (mkOfLe (n := 3) 1 2 (by decide))
      (mkOfLe (n := 3) 2 3 (by decide)) := ⟨rfl, by decide, by decide, by decide⟩
  have e₁ := hΦ.isEquivalence_restrictTo (x := N) (y := κ) a₃' isAround_edge (Category.id_comp _)
    (δ 0) (δ 1)
      (by decide) (by decide) rfl rfl
  have e₂ := hΦ.isEquivalence_restrictTo (x := N) (y := T) a₄ isAround_edge (Category.id_comp _)
    (δ 0) (const ⦋0⦌ ⦋2⦌ 0)
      (by decide) (by decide) rfl rfl
  have sq₂ : AreNaturallyEquivalent (outerFace N κ ≫ compositeBefore rfl s)
      (compositeAfter rfl ≫ edgeAfter N t) := by
    rw [sq₁]
    exact areNaturallyEquivalent_refl _
  have a₂ : IsAround (δ (n := 1) 2) (δ (n := 1) 0)
      (const ⦋0⦌ ⦋2⦌ 2) := ⟨rfl, by decide, by decide, by decide⟩
  have a₂' : IsAround (const ⦋0⦌ ⦋2⦌ 0) (δ (n := 1) 2)
      (δ (n := 1) 0) := ⟨rfl, by decide, by decide, by decide⟩
  have hN' (b : Φ _⦋0⦌ _⦋0⦌) : PreservesColimitsOfShape (NDelta.{u} 1)
    (opFunctor.map (longEdge N b)) := hN b
  have hw : PreservesColimitsOfShape (NDelta.{u} 1) (opFunctor.map (composeFace N κ)) := by
    refine (hN' ((Φ.δ 1).app _ κ)).of_square
      (hΦ.isEquivalence_restrictTo a₃' a₂ (ψ := δ 3) (by decide) (𝟙 _) (δ 1)
        (by decide) (by decide) (map_id_app N) rfl).op
      (hΦ.isEquivalence_restrictTo a₂' isAround_edge (Category.id_comp _) (𝟙 _) (δ 1)
      (by decide) (by decide)
        (map_id_app r) rfl).op (opSq ?_)
    exact restrictTo_comp_comm (by decide) _ _ _ _
  have hv : PreservesColimitsOfShape (NDelta.{u} 1) (opFunctor.map (joinsCone N T)) := by
    refine (hN' ((Φ.map (const ⦋0⦌ ⦋2⦌ 0).op).app _ T)).of_square
      (hΦ.isEquivalence_restrictTo a₄ a₂ (ψ := δ 3 ≫ δ 4) (by decide) (𝟙 _) (const ⦋0⦌ ⦋2⦌ 0)
        (by decide) (by decide) (map_id_app N) rfl).op
      (hΦ.isEquivalence_restrictTo a₃ isAround_edge (Category.id_comp _) (𝟙 _) (const ⦋0⦌ ⦋2⦌ 0)
      (by decide) (by decide)
        (map_id_app r) rfl).op (opSq ?_)
    exact restrictTo_comp_comm (by decide) _ _ _ _
  have sq₃ : (joinsCompose N T ≫ compositeAfter rfl) ≫ 𝟙 _ =
      joinsLong N T ≫ compositeAfter hct :=
    (Category.comp_id _).trans (restrictTo_comp_comm (by decide) _ _ _ _)
  have sq₄ : (conesCompose r T ≫ compositeBefore rfl r) ≫ 𝟙 _ =
      conesLong r T ≫ compositeBefore hct r :=
    (Category.comp_id _).trans (restrictTo_comp_comm (by decide) _ _ _ _)
  have e₃ : IsEquivalence (joinsLong N T) :=
    hΦ.isEquivalence_restrictTo a₄ a₃' (by decide) (𝟙 _) (δ 1)
      (by decide) (by decide) (map_id_app N) rfl
  have e₄ : IsEquivalence (conesLong r T) :=
    hΦ.isEquivalence_restrictTo a₃ a₂' (by decide) (𝟙 _) (δ 1)
      (by decide) (by decide) (map_id_app r) rfl
  have := e₃.2.1
  have := e₄.2.1
  have hlong (x : (trianglesAfter Φ N t : SSet.{u}) _⦋0⦌) :
      ∃ (m : (joinsOver N T : SSet.{u}) _⦋0⦌)
        (e : Edge ((joinsCompose N T ≫ compositeAfter (N := N) (g := κ) rfl).app _ m) x),
        IsCouniversalArrow (joinsCompose N T ≫ compositeAfter (N := N) (g := κ) rfl) e ∧
        ∀ e' : Edge ((conesCompose r T ≫ compositeBefore (g := κ) rfl r).app _
          ((joinsCone N T).app _ m)) ((longEdge N t).app _ x),
          e'.edge = (longEdge N t).app _ e.edge →
            IsCouniversalArrow (conesCompose r T ≫ compositeBefore (g := κ) rfl r) e' := by
    obtain ⟨d, e, he⟩ := h₁.exists_compositeAfter (N := N) hct hΦ x
    obtain ⟨m, e, he⟩ := exists_isCouniversalArrow_of_square sq₃ e₃ (isEquivalence_of_isIso (𝟙 _))
      he
    refine ⟨m, e, he, fun e' h => ?_⟩
    have hm := ConcreteCategory.congr_hom (NatTrans.congr_app sq₃ (op ⦋0⦌)) m
    have hm' := ConcreteCategory.congr_hom (NatTrans.congr_app sq₄ (op ⦋0⦌))
      ((joinsCone N T).app _ m)
    let e₁ : Edge ((compositeAfter hct).app _ ((joinsLong N T).app _ m)) x := e.ofEq hm rfl
    let e₁' : Edge ((compositeBefore hct r).app _ ((conesLong r T).app _ ((joinsCone N T).app _ m)))
      ((longEdge N t).app _ x) := e'.ofEq hm' rfl
    refine (isCouniversalArrow_iff_of_square sq₄ e₄ (isEquivalence_of_isIso (𝟙 _)) (e' := e₁')
      rfl).1 ?_
    refine h₁.isCouniversalArrow_compositeBefore hct hΦ (e := e₁) ?_ ?_ (congrArg Subtype.val h)
    · exact (isCouniversalArrow_iff_of_square sq₃ e₃ (isEquivalence_of_isIso (𝟙 _)) rfl).2 he
    · exact app_map_map_eq (by decide) _
  have key := exists_isCouniversalArrow_of_squares (U := joinsCompose N T)
    (G := compositeAfter (N := N) (g := κ) rfl) (U' := conesCompose r T)
      (G' := compositeBefore rfl r)
    (v := joinsCone N T) (w := composeFace N κ) (c := longEdge N t)
    (h₀.exists_compositeAfter rfl hΦ)
    (isConservative_of_square hE₃ sq₂ (hκ' s))
    ((hc _ _).of_isEquivalence e₁.op)
    ((hκ s).of_square hE₃.op hE₂.op (opSq sq₁)) ((hc _ _).of_isEquivalence e₂.op) hw hv sq sq'
    (fun e e' h he => h₀.isCouniversalArrow_compositeBefore rfl hΦ he rfl (congrArg Subtype.val h))
    hlong
  -- the 3-simplex around the identity of the end of N
  have hs : (Φ.map (δ (n := 0) 1).op).app _ κ = s := app_map_map_eq (by decide) T
  let Y : (prismsAround N κ : SSet.{u}) _⦋0⦌ := ⟨(Φ.σ 1).app _ T, (vertex_mem_fibre_iff _ _ _).2
    (Prod.ext (app_map_map (by decide) T) (app_map_map (by decide) T))⟩
  obtain ⟨m, e, he, he'⟩ := key Y
  have a₂'' : IsAround (const ⦋0⦌ ⦋2⦌ 0) (δ (n := 1) 2)
      (δ (n := 1) 0) := ⟨rfl, by decide, by decide, by decide⟩
  let mid : (prismsAround N κ : SSet.{u}) ⟶ (arrowsBetween Φ s s : SSet.{u}) :=
    restrictTo (mkOfLe (n := 3) 1 2 (by decide)) (givenFaces_le (δ 0)
      (δ 1) (by decide) (by decide) rfl hs)
  have hmid : IsEquivalence mid := hΦ.isEquivalence_restrictTo a₃' isAround_edge
    (Category.id_comp _) (δ 0) (δ 1) (by decide) (by decide)
    rfl hs
  let p₁ : (joinsOver N T : SSet.{u}) ⟶ (trianglesBefore Φ s N : SSet.{u}) :=
    restrictTo (δ 0 ≫ δ 4) (givenFaces_le (δ 0)
      (δ 2) (by decide) (by decide) rfl rfl)
  have hp₁ : IsEquivalence p₁ := hΦ.isEquivalence_restrictTo a₄ a₂'' (by decide) (δ 0)
    (δ 2) (by decide) (by decide) rfl rfl
  have s₁ : joinsCompose N T ≫ mid = p₁ ≫ composeBefore Φ s N :=
    show joinsCompose N T ≫ mid = p₁ ≫ compositeBefore (g := N) rfl s from
      restrictTo_comp_comm (by decide) _ _ _ _
  let fst' : (trianglesBefore Φ r κ : SSet.{u}) ⟶ (arrowsBetween Φ r s : SSet.{u}) :=
    restrictTo (δ 2) (givenFaces_le (𝟙 _) (δ 1) (by decide)
      (by decide) (map_id_app r) hs)
  have hfst' : IsEquivalence fst' := hΦ.isEquivalence_restrictTo a₂' isAround_edge
    (Category.id_comp _) (𝟙 _) (δ 1) (by decide) (by decide)
    (map_id_app r) hs
  have hp₂ : IsEquivalence (conesFirst r T) :=
    hΦ.isEquivalence_restrictTo a₃ a₂'' (by decide) (𝟙 _) (δ 2)
      (by decide) (by decide) (map_id_app r) rfl
  have s₂ : conesCompose r T ≫ fst' = conesFirst r T ≫ composeBefore Φ r N :=
    show conesCompose r T ≫ fst' = conesFirst r T ≫ compositeBefore (g := N) rfl r from
      restrictTo_comp_comm (by decide) _ _ _ _
  have := hmid.2.1
  have := hp₁.2.1
  have := hfst'.2.1
  have := hp₂.2.1
  let e₁' : Edge ((composeBefore Φ s N).app _ (p₁.app _ m)) (mid.app _ Y) :=
    (e.map mid).ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app s₁ (op ⦋0⦌)) m) rfl
  have c₁ : IsCouniversalArrow (composeBefore Φ s N) e₁' :=
    (isCouniversalArrow_iff_of_square s₁ hp₁ hmid rfl).2 he
  let n := (joinsCone N T).app _ m
  let e₀ : Edge ((conesCompose r T).app _ n) ((composeFace N κ).app _ Y) :=
    (e.map (composeFace N κ)).ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app sq (op ⦋0⦌)) m)
      rfl
  let e₂' : Edge ((composeBefore Φ r N).app _ ((conesFirst r T).app _ n))
      (fst'.app _ ((composeFace N κ).app _ Y)) :=
    (e₀.map fst').ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app s₂ (op ⦋0⦌)) n) rfl
  have c₂ : IsCouniversalArrow (composeBefore Φ r N) e₂' :=
    (isCouniversalArrow_iff_of_square s₂ hp₂ hfst' rfl).2 (he' e₀ rfl)
  refine hasRightAdjointArrow_of_isUniversalArrow_before hΦ (f := N) (e := e₁') (e' := e₂') ?_ c₁ c₂
    ⟨(Φ.δ 3).app _ e.edge.1, (Φ.δ 4).app _ m.1, ?_, app_map_map (by decide) _,
      app_map_map_eq (by decide) _, ?_, app_map_map (by decide) _, app_map_map_eq (by decide) _⟩
  · refine (app_map_map (t := SimplexCategory.σ 0 ≫ const ⦋0⦌ ⦋2⦌ 1) (by decide) T).trans ?_
    refine (app_map_map rfl T).symm.trans (congrArg ((Φ.σ 0).app _) ?_)
    exact (app_map_map (by decide) T).symm
  · refine (app_map_map (t := mkOfLe (n := 3) 0 1 (by decide)) (by decide) _).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app givenFaces_ι_fst (op ⦋1⦌)) e.edge).trans
      (congrArg (fun ψ : ⦋1⦌ ⟶ ⦋0⦌ => (Φ _⦋1⦌).map ψ.op N) (Subsingleton.elim _ _))
  · refine (SSet.δ_naturality_apply (Φ.δ 3) 1 _).symm.trans ?_
    refine (congrArg ((Φ.δ 3).app _) (congrArg Subtype.val e.src_eq)).trans ?_
    exact app_map_map_eq (by decide) _

end Supplements
