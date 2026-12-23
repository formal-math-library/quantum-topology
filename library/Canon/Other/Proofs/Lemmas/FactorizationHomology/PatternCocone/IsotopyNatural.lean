import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Carry
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.MotionPaths

/-!
# Laws of cocones checked at one family of discs

Isomorphisms of values given at all families of discs are natural in isotopies when they commute
with transport. Composites of renumberings, splittings, forgettings, motions of small discs,
identifications and isomorphisms of labels are natural, so on a connected space of families two
such composites agree as soon as they agree at one family.

## Main definitions

* `Canon.DiscValue.IsIsotopyNatural`: naturality in isotopies.

## Main results

* `Canon.DiscValue.IsIsotopyNatural.eq_of_app`: two natural composites which agree at one family
  agree at all.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.DiscValue

universe v u vE uE uM

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{vE} E]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {V : DiscValue A E o}
      {q r s t u' : ℕ}

/-- Isomorphisms between the values at the images of all families of discs under two maps commute
with transport along isotopies. -/
def IsIsotopyNatural (f : C(DiscEmbeddings o r, DiscEmbeddings o s))
    (g : C(DiscEmbeddings o r, DiscEmbeddings o t)) {X : Fin s → A} {Y : Fin t → A}
    (α : ∀ e, V.obj (f e) X ≅ V.obj (g e) Y) : Prop :=
  ∀ ⦃e e'⦄ (p : Path e e'), (V.transport (p.map f.continuous) X).hom ≫ (α e').hom =
    (α e).hom ≫ (V.transport (p.map g.continuous) Y).hom

namespace IsIsotopyNatural

variable {f : C(DiscEmbeddings o r, DiscEmbeddings o s)}
  {g : C(DiscEmbeddings o r, DiscEmbeddings o t)} {h : C(DiscEmbeddings o r, DiscEmbeddings o u')}
  {X : Fin s → A} {Y : Fin t → A} {Z : Fin u' → A} {α β : ∀ e, V.obj (f e) X ≅ V.obj (g e) Y}

/-- A composite of natural families is natural. -/
theorem trans (hα : IsIsotopyNatural f g α) {γ : ∀ e, V.obj (g e) Y ≅ V.obj (h e) Z}
    (hγ : IsIsotopyNatural g h γ) : IsIsotopyNatural f h fun e => α e ≪≫ γ e := fun e e' p => by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hα p, Category.assoc, hγ p, Category.assoc]

/-- Natural families stay natural along a map of families of discs. -/
theorem comp (hα : IsIsotopyNatural f g α) (φ : C(DiscEmbeddings o q, DiscEmbeddings o r)) :
    IsIsotopyNatural (f.comp φ) (g.comp φ) fun e => α (φ e) := fun _ _ p =>
  hα (p.map φ.continuous)

/-- On a connected space of families two natural families which agree once agree everywhere. -/
theorem eq_of_app [PathConnectedSpace (DiscEmbeddings o r)] (hα : IsIsotopyNatural f g α)
    (hβ : IsIsotopyNatural f g β) (e₀ : DiscEmbeddings o r) (h₀ : α e₀ = β e₀)
    (e : DiscEmbeddings o r) : α e = β e := by
  let p := PathConnectedSpace.somePath e₀ e
  refine Iso.ext ((cancel_epi (V.transport (p.map f.continuous) X).hom).1 ?_)
  rw [hα p, hβ p, h₀]

end IsIsotopyNatural

/-- Identifications are natural. -/
theorem isIsotopyNatural_cast {f g : C(DiscEmbeddings o r, DiscEmbeddings o s)} {X Y : Fin s → A}
    (he : ∀ e, f e = g e) (hX : X = Y) :
    IsIsotopyNatural (V := V) f g fun e => V.cast (he e) hX := by
  obtain rfl : f = g := ContinuousMap.ext he
  subst hX
  intro e e' p
  simp [DiscValue.cast]

/-- Isomorphisms of labels are natural. -/
theorem isIsotopyNatural_mapIso (f : C(DiscEmbeddings o r, DiscEmbeddings o s)) {X Y : Fin s → A}
    (φ : X ≅ Y) : IsIsotopyNatural (V := V) f f fun e => V.mapIso (f e) φ := fun e e' p =>
  ((V s).map (X := ⟨f e⟩) (Y := ⟨f e'⟩)
    (Path.Homotopic.Quotient.mk (p.map f.continuous))).naturality φ.hom |>.symm

/-- Renumbering is natural. -/
theorem isIsotopyNatural_relabelAt {τ : Equiv.Perm (Fin r)}
    (R : FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ V r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ V r) (X : Fin r → A) :
    IsIsotopyNatural (V := V) (DiscConfiguration.relabel τ).precomp (ContinuousMap.id _)
      fun e => relabelAt R e X := fun e e' p =>
  congrArg (fun φ => φ.app X)
    (R.hom.naturality (X := ⟨e⟩) (Y := ⟨e'⟩) (Path.Homotopic.Quotient.mk p))

section Monoidal

variable [MonoidalCategory A]

/-- Splitting is natural. -/
theorem isIsotopyNatural_fuseAt
    (S : ∀ r, FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ V (r + 2) ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)) (X : Fin (r + 2) → A) :
    IsIsotopyNatural (V := V) (DiscConfiguration.pair r).precomp (ContinuousMap.id _)
      fun e => fuseAt S e X := fun e e' p =>
  congrArg (fun φ => φ.app X)
    ((S r).hom.naturality (X := ⟨e⟩) (Y := ⟨e'⟩) (Path.Homotopic.Quotient.mk p))

/-- Forgetting is natural. -/
theorem isIsotopyNatural_unitAt
    (U : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ V r ≅
      V (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)) (X : Fin r → A) :
    IsIsotopyNatural (V := V) (DiscConfiguration.drop r).precomp (ContinuousMap.id _)
      fun e => unitAt U e X := fun e e' p =>
  congrArg (fun φ => φ.app X)
    ((U r).hom.naturality (X := ⟨e⟩) (Y := ⟨e'⟩) (Path.Homotopic.Quotient.mk p))

end Monoidal

/-- Motions of small discs are natural. -/
theorem isIsotopyNatural_transportMotion (m : DiscMotion s r)
    (f g : C(DiscEmbeddings o r, DiscEmbeddings o s)) (hf : ∀ e, (m.config 0).precomp e = f e)
    (hg : ∀ e, (m.config 1).precomp e = g e) (X : Fin s → A) :
    IsIsotopyNatural (V := V) f g fun e => V.transportMotion m e (hf e) (hg e) X := by
  obtain rfl : (m.config 0).precomp = f := ContinuousMap.ext hf
  obtain rfl : (m.config 1).precomp = g := ContinuousMap.ext hg
  intro e e' p
  refine (V.transport_trans _ _ X).symm.trans (Eq.trans ?_ (V.transport_trans _ _ X))
  refine V.transport_homotopic ?_ X
  have := Path.Homotopic.map_trans_evalAt m.homotopy p
  convert this using 2 <;> exact Path.ext rfl

end Canon.DiscValue

end
