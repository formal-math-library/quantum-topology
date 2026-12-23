import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PointCocone

/-!
# Constant cylinders

A map out of a nerve is constant on the simplices whose arrows are identities, and over a category
with a weakly contractible nerve a constant cylinder is a colimit cylinder.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial

universe u

namespace SSet

/-- A map out of a cylinder restricted to a point is the image of one arrow. -/
theorem whiskerRight_const_comp {K T X : SSet.{u}} (t : T _⦋0⦌) (j : T ⊗ Δ[1] ⟶ X) :
    const (X := K) t ▷ Δ[1] ≫ j = snd K Δ[1] ≫
      yonedaEquiv.symm (j.app (op ⦋1⦌) (T.map (SimplexCategory.σ 0).op t,
          stdSimplex.objMk₁ 1)) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦ ?_
  obtain ⟨b, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
  refine Eq.trans ?_ (yonedaEquiv_symm_app_objEquiv_symm _ b).symm
  refine Eq.trans ?_ (NatTrans.naturality_apply j b.op _)
  refine congrArg (j.app m) (Prod.ext ?_ ?_)
  · show T.map (SimplexCategory.const m.unop ⦋0⦌ 0).op t =
      T.map b.op (T.map (SimplexCategory.σ 0).op t)
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun q ↦ T.map (Quiver.Hom.op q) t) (SimplexCategory.isTerminalZero.hom_ext _ _)
  · show stdSimplex.objEquiv.symm b = (Δ[1] : SSet.{u}).map b.op (stdSimplex.objMk₁ 1)
    rw [show (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = stdSimplex.objEquiv.symm (𝟙 _) from
      stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl]
    refine stdSimplex.objEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    exact (Category.comp_id b).symm

end SSet

namespace Canon

/-- A simplex of a nerve whose arrows are identities is a restriction of a vertex. -/
theorem nerve_eq_const {D : Type} [Category.{0} D] {m : SimplexCategoryᵒᵖ}
    (σ : (nerve D).obj m) (d : D) (hd : ∀ i, σ.obj i = d)
    (hid : ∀ {i j} (f : i ⟶ j), σ.map f = eqToHom ((hd i).trans (hd j).symm)) :
    σ = (nerve D).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ d) :=
  CategoryTheory.Functor.ext hd fun i j f ↦ by
    rw [hid f]
    show _ = eqToHom _ ≫ 𝟙 d ≫ eqToHom _
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

/-- A map out of a nerve sends a simplex whose arrows are identities to a constant one. -/
theorem app_eq_map_const {D : Type} [SmallCategory D] {X : SSet.{u}}
    (T : SSet.uliftFunctor.{u, 0}.obj (nerve D) ⟶ X) {m : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{u, 0}.obj (nerve D)).obj m) (d : D) (hd : ∀ i, x.down.obj i = d)
    (hid : ∀ {i j} (f : i ⟶ j), x.down.map f = eqToHom ((hd i).trans (hd j).symm)) :
    T.app m x = X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (T.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ d⟩) :=
  (congrArg (T.app m) (ULift.ext _ _ (nerve_eq_const _ d hd hid))).trans
    (NatTrans.naturality_apply T (SimplexCategory.const m.unop ⦋0⦌ 0).op _)

/-- The nerve of a point is terminal. -/
def isTerminalNervePoint :
    IsTerminal (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))) :=
  let pt : (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩
  IsTerminal.ofUniqueHom (fun _ ↦ SSet.const pt)
    fun Y g ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext (g.app m)
      ((SSet.const pt : Y ⟶ _).app m) fun y ↦ ULift.ext _ _
      (CategoryTheory.Functor.ext (F := (g.app m y).down)
        (G := ((SSet.const pt : Y ⟶ _).app m y).down)
        (fun _ ↦ Subsingleton.elim _ _) fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The nerve of a functor to a point is constant. -/
theorem nerveMap_toPoint_eq_const {D : Type} [SmallCategory D] (Φ : D ⥤ Discrete PUnit.{1}) :
    SSet.uliftFunctor.{u, 0}.map (nerveMap Φ) =
      SSet.const (⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩ :
        (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))) _⦋0⦌) :=
  isTerminalNervePoint.hom_ext _ _

/-- Over a category with a weakly contractible nerve a constant cylinder is a colimit
cylinder. -/
theorem isColimitCylinder_const {K : Type} [SmallCategory K] {X : SSet.{u}}
    [SSet.Quasicategory X]
    (hK : IsWeakEquivalence (terminal.from (nerve K))) (x : X _⦋0⦌) :
    SSet.IsColimitCylinder
      (SSet.const x : SSet.uliftFunctor.{u, 0}.obj (nerve K) ⊗ Δ[1] ⟶ X) x := by
  let Φ : K ⥤ Discrete PUnit.{1} := (Functor.const K).obj ⟨⟨⟩⟩
  have hΦ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))) := fun l ↦ by
    have : (StructuredArrow.proj l Φ).EssSurj :=
      ⟨fun k ↦ ⟨StructuredArrow.mk (Y := k) (Discrete.eqToHom (Subsingleton.elim _ _)),
        ⟨Iso.refl _⟩⟩⟩
    have : (StructuredArrow.proj l Φ).Full :=
      ⟨fun {a b} f ↦ ⟨StructuredArrow.homMk f (Subsingleton.elim _ _), rfl⟩⟩
    have : (StructuredArrow.proj l Φ).IsEquivalence := { }
    exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence (StructuredArrow.proj l Φ) hK
  have hpt : SSet.IsColimitCylinder (SSet.const x :
      SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1})) ⊗ Δ[1] ⟶ X) x := by
    refine ⟨SSet.const x, { h := SSet.const x, rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim }, rfl,
      SSet.isColimitCocone_ofHomotopy_of_isTerminal isTerminalNervePoint _
        ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩ ?_⟩
    exact SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id x)
      (congrArg (fun a ↦ X.map (Quiver.Hom.op a) x) (Subsingleton.elim _ _))
      ⟨{ inv := SSet.Edge.id x, homInvId := SSet.Edge.CompStruct.idComp _,
         invHomId := SSet.Edge.CompStruct.idComp _ }⟩
  have h := hpt.precomp (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H'
  rwa [SSet.comp_const] at h

end Canon
