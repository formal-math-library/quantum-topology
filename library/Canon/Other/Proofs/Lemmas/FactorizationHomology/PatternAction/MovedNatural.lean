import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.IsotopyNatural

/-!
# Values moved by a functor, compared in all isotopies

Isomorphisms from the values at the families of discs, moved by a functor, to values are natural in
isotopies when they commute with transport. Natural composites which agree at one family agree at
all families of a connected space.

## Main definitions

* `Canon.DiscValue.IsMovedNatural`: that naturality.

## Main results

* `Canon.DiscValue.isMovedNatural_of_iso`: components of natural isomorphisms.
* `Canon.DiscValue.IsMovedNatural.eq_of_app`: agreement at one family suffices.
-/

open CategoryTheory

noncomputable section

namespace Canon.DiscValue

universe v u vE uE uM

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{vE} E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {V : DiscValue A E o}
  {q r s t u' : ℕ} {F : E ⥤ E}

/-- Isomorphisms from moved values at the images of all families of discs to values at other images
commute with transport along isotopies. -/
def IsMovedNatural (F : E ⥤ E) (f : C(DiscEmbeddings o r, DiscEmbeddings o s))
    (g : C(DiscEmbeddings o r, DiscEmbeddings o t)) {X : Fin s → A} {Y : Fin t → A}
    (α : ∀ e, F.obj (V.obj (f e) X) ≅ V.obj (g e) Y) : Prop :=
  ∀ ⦃e e'⦄ (p : Path e e'), F.map (V.transport (p.map f.continuous) X).hom ≫ (α e').hom =
    (α e).hom ≫ (V.transport (p.map g.continuous) Y).hom

/-- A natural isomorphism of values moved by a functor with values at other families. -/
theorem isMovedNatural_of_iso {j : C(DiscEmbeddings o r, DiscEmbeddings o s)}
    {W : (Fin r → A) ⥤ (Fin s → A)}
    (α : V r ⋙ (Functor.whiskeringRight _ _ _).obj F ≅
      (FundamentalGroupoid.map j ⋙ V s) ⋙ (Functor.whiskeringLeft _ _ _).obj W) (X : Fin r → A) :
    IsMovedNatural (V := V) F (ContinuousMap.id _) j (Y := W.obj X)
      fun e => (α.app ⟨e⟩).app X := fun e e' p =>
  congrArg (fun t => t.app X)
    (α.hom.naturality (X := ⟨e⟩) (Y := ⟨e'⟩) (Path.Homotopic.Quotient.mk p))

namespace IsMovedNatural

variable {f : C(DiscEmbeddings o r, DiscEmbeddings o s)}
  {g : C(DiscEmbeddings o r, DiscEmbeddings o t)} {h : C(DiscEmbeddings o r, DiscEmbeddings o u')}
  {X : Fin s → A} {Y : Fin t → A} {Z : Fin u' → A}
  {α β : ∀ e, F.obj (V.obj (f e) X) ≅ V.obj (g e) Y}

/-- Natural families of values after it. -/
theorem trans (hα : IsMovedNatural F f g α) {γ : ∀ e, V.obj (g e) Y ≅ V.obj (h e) Z}
    (hγ : IsIsotopyNatural g h γ) : IsMovedNatural F f h fun e => α e ≪≫ γ e := fun e e' p => by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hα p, Category.assoc, hγ p, Category.assoc]

/-- Natural families of values, moved, before it. -/
theorem mapIso_trans {γ : ∀ e, V.obj (f e) X ≅ V.obj (g e) Y} (hγ : IsIsotopyNatural f g γ)
    {δ : ∀ e, F.obj (V.obj (g e) Y) ≅ V.obj (h e) Z} (hδ : IsMovedNatural F g h δ) :
    IsMovedNatural F f h fun e => F.mapIso (γ e) ≪≫ δ e := fun e e' p => by
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.map_comp, hγ p, Functor.map_comp, Category.assoc, hδ p, Category.assoc]

/-- Natural families stay natural along a map of families of discs. -/
theorem comp (hα : IsMovedNatural F f g α) (φ : C(DiscEmbeddings o q, DiscEmbeddings o r)) :
    IsMovedNatural F (f.comp φ) (g.comp φ) fun e => α (φ e) := fun _ _ p =>
  hα (p.map φ.continuous)

/-- On a connected space of families two natural families which agree once agree everywhere. -/
theorem eq_of_app [PathConnectedSpace (DiscEmbeddings o r)] (hα : IsMovedNatural F f g α)
    (hβ : IsMovedNatural F f g β) (e₀ : DiscEmbeddings o r) (h₀ : α e₀ = β e₀)
    (e : DiscEmbeddings o r) : α e = β e := by
  let p := PathConnectedSpace.somePath e₀ e
  refine Iso.ext ((cancel_epi (F.map (V.transport (p.map f.continuous) X).hom)).1 ?_)
  rw [hα p, hβ p, h₀]

end IsMovedNatural

end Canon.DiscValue

end
