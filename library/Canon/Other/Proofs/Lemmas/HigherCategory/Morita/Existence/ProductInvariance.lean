import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits

/-!
# Composite algebras in products of diagrams

In a product of diagrams of simplicial sets sections, algebras, composite algebras and families of
them are componentwise, so the space of composite algebras of a product is the product of the
spaces.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- Sections of a product of diagrams are the families of sections of its factors. -/
theorem NerveSection.bijective_push {I : Type} [SmallCategory I] {ι : Type} {X : SSet.{0}}
    {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}} {G : ι → I ⥤ SSet.{u}} (π : ∀ c, F ⟶ G c)
    (hπ : ∀ i m, Function.Bijective fun (x : (F.obj i).obj m) c ↦ ((π c).app i).app m x) :
    Function.Bijective fun (s : NerveSection p F) c ↦ s.push (π c) := by
  refine ⟨fun s t e ↦ ?_, fun t ↦ ?_⟩
  · refine NerveSection.ext (funext fun {m} ↦ funext fun x ↦ (hπ _ m).1 (funext fun c ↦ ?_))
    exact congrArg (fun r : NerveSection p (G c) ↦ r.app x) (congrFun e c)
  choose a ha using fun (m : SimplexCategoryᵒᵖ) (x : X.obj m) ↦
    (hπ (NerveSection.chain p x).right m).2 fun c ↦ (t c).app x
  refine ⟨⟨fun {m} x ↦ a m x, fun {m m'} g x ↦ (hπ _ m').1 (funext fun c ↦ ?_)⟩,
    funext fun c ↦ NerveSection.ext (funext fun {m} ↦ funext fun x ↦ congrFun (ha m x) c)⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((π c).naturality _) m') _).trans ?_
  refine (congrArg ((((G c).map _).app m')) (congrFun (ha m' (X.map g x)) c)).trans ?_
  refine ((t c).compat g x).trans ?_
  exact (congrArg _ (congrFun (ha m x) c).symm).trans (NatTrans.naturality_apply _ g _).symm

variable {n : ℕ} {ι : Type}

/-- Algebras in a product are componentwise. -/
theorem NerveSection.isAlgebra_iff_of_bijective {D : Type} [SmallCategory D]
    {H : D ⥤ (MultiSimplex n)ᵒᵖ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {G : ι → (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (π : ∀ c, F ⟶ G c)
    (hπ : ∀ i m, Function.Bijective fun (x : (F.obj i).obj m) c ↦ ((π c).app i).app m x)
    (s : NerveSection (nerveMap H) F) (W : MorphismProperty (MultiSimplex n)ᵒᵖ) :
    s.PreservesCocartesian W ↔ ∀ c, (s.push (π c)).PreservesCocartesian W :=
  ⟨fun h _ e he hW ↦ SSet.isEquivalenceEdge_mk'_app (h e he hW) _, fun h e he hW ↦
    (SSet.isEquivalenceEdge_iff_of_bijective (hπ _) _).2 fun c ↦ h c e he hW⟩

/-- Composite algebras in a product are componentwise. -/
theorem isCompositeAlgebra_iff_of_bijective {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {G : ι → (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (π : ∀ c, F ⟶ G c)
    (hπ : ∀ i m, Function.Bijective fun (x : (F.obj i).obj m) c ↦ ((π c).app i).app m x)
    {k : MultiSimplex n} (s : NerveSection (nerveMap (Over.forget k).op) F) :
    IsCompositeAlgebra s ↔ ∀ c, IsCompositeAlgebra (s.push (π c)) := by
  simp only [isCompositeAlgebra_iff_cylinder]
  rw [forall_comm (α := ι)]
  refine forall_congr' fun φ ↦ ?_
  obtain ⟨x, hx⟩ := exists_ι₁_barMap s φ
  let H : SSet.Homotopy (SSet.ι₀ ≫ barMap s φ) (SSet.const x) :=
    { h := barMap s φ
      rel := by ext _ ⟨⟨_, hh⟩, _⟩; exact hh.elim
      h₀ := rfl
      h₁ := hx }
  have hc : ∀ c, SSet.ι₁ ≫ barMap (s.push (π c)) φ =
      SSet.const (((π c).app _).app _ x) := fun c ↦ by
    rw [barMap_push, reassoc_of% hx, SSet.const_comp]
  constructor
  · intro h c y hy
    obtain rfl := const_barIndex_injective (hy.symm.trans (hc c))
    rw [barMap_push]
    exact (SSet.isColimitCylinder_comp_iff H _).2
      ((SSet.isColimitCocone_iff_of_bijective (hπ _) _).1
        ((SSet.isColimitCylinder_iff H).1 (h x hx)) c)
  · intro h y hy
    obtain rfl := const_barIndex_injective (hy.symm.trans hx)
    refine (SSet.isColimitCylinder_iff H).2
      ((SSet.isColimitCocone_iff_of_bijective (hπ _) _).2 fun c ↦ ?_)
    have := h c _ (hc c)
    rw [barMap_push] at this
    exact (SSet.isColimitCylinder_comp_iff H _).1 this

variable {J : Type} [SmallCategory J] {P : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
  {Q : ι → J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (β : ∀ c, P ⟶ Q c)
  (hβ : ∀ j i m, Function.Bijective fun (x : ((P.obj j).obj i).obj m) c ↦
    (((β c).app j).app i).app m x)

include hβ

/-- Families of composite algebras in a product are componentwise. -/
theorem isMoritaFamily_iff_of_bijective {j : J} {v : MultiSimplex (n + 1)} {q : SimplexCategory}
    (s : NerveSection (moritaProjection v q) (P.obj j)) :
    IsMoritaFamily P s ↔ ∀ c, IsMoritaFamily (Q c) (s.push ((β c).app j)) := by
  have hcomp : ∀ (j' : J) (f : j ⟶ j') (v' : MultiSimplex (n + 1)) (g : v' ⟶ v) i r,
      IsCompositeAlgebra ((s.transport (P.map f) g (𝟙 q)).atVertex i r) ↔ ∀ c, IsCompositeAlgebra
        (((s.push ((β c).app j)).transport ((Q c).map f) g (𝟙 q)).atVertex i r) :=
    fun j' f v' g i r ↦ by
      refine (isCompositeAlgebra_iff_of_bijective (fun c ↦ (β c).app j') (hβ j') _).trans
        (forall_congr' fun c ↦ ?_)
      rw [NerveSection.transport_push]
      rfl
  constructor
  · exact fun h c ↦ ⟨fun i r ↦
        ((s.atVertex i r).isAlgebra_iff_of_bijective _ (hβ j) _).1 (h.1 i r) c,
      fun e he he' ↦ SSet.isEquivalenceEdge_mk'_app (h.2.1 e he he') _,
      fun j' f v' g i r ↦ (hcomp j' f v' g i r).1 (h.2.2 f g i r) c⟩
  · exact fun h ↦ ⟨fun i r ↦
        ((s.atVertex i r).isAlgebra_iff_of_bijective _ (hβ j) _).2 fun c ↦ (h c).1 i r,
      fun e he he' ↦ (SSet.isEquivalenceEdge_iff_of_bijective (hβ j _) _).2 fun c ↦
        (h c).2.1 e he he',
      fun j' f v' g i r ↦ (hcomp j' f v' g i r).2 fun c ↦ (h c).2.2 f g i r⟩

end Canon
