import Canon.Lemmas.MainEquivalence.Families.FamilyTransport

/-!
# The images of a family of objects and transport

The chosen images of a family of objects along maps of operations are those of transport.

## Main results

* `SatakeTheory.MainEquivalence.FamilyImages.nonempty_transport_hom`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral InfinityCat
open MainEquivalence (exists_transportHom_comp_eq operationTransport_map_comp_eq)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} {I O : Type (u + 1)}
  [Category.{0} I] [Category.{0} O] {C : Type (u + 1)} [Category.{u} C] {π : O ⥤ FinPtd.{u + 1}}
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ : Operation π} {Γ : I ⥤ Operation π} {t : (Functor.const I).obj ρ ⟶ Γ}
  {K : P.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
  (E : FamilyImages p P.p (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) t)
  (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)
  (hc : (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ p =
    Functor.prod' ((Functor.const _).obj ρ) P.p)

/-- **The images of a family of objects** are those along the maps of operations. -/
theorem FamilyImages.nonempty_transport_hom (i : I) :
    Nonempty (K.comp (operationTransport p hlift hfac (t.app i)) ⟶
      toOperationFibre hlift hfac (E.functor_comp hp hc) i) := by
  have h₀ (x : P.obj) := @IsHomLift.fac' _ _ _ _ p _ _ _ _ _ _ (E.isHomLift i x)
  have key (x : P.obj) := exists_transportHom_comp_eq hlift hfac (a := K.obj x) (f := t.app i)
    (b := (toOperationFibre hlift hfac (E.functor_comp hp hc) i).obj x) (E.hom i x)
    ((congrArg Prod.fst (h₀ x)).trans (by simp; rfl))
  choose m hm using key
  refine ⟨⟨⟨m, fun x y f => operationTransport_map_comp_eq (hm x) (hm y)
    (E.hom_functor_map hp hc (Prod.mkHom (𝟙 i) f)).symm⟩, fun x => ?_⟩⟩
  have h₁ := (congrArg Prod.snd (p.map_comp _ (m x).1)).symm.trans
    (congrArg (fun m => (p.map m).2) (hm x))
  have h₂ := (congrArg (· ≫ _)
    (congrArg Prod.snd (map_transportHom p hlift (t.app i) _))).symm.trans h₁
  refine IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj _ x) (BasedFunctor.w_obj _ x)
    ((cancel_epi (eqToHom (transportObj_snd p hlift (t.app i) _))).1
      (h₂.trans ((congrArg Prod.snd (h₀ x)).trans ?_)))
  simp
  exact (eqToHom_trans _ _).symm

end SatakeTheory.MainEquivalence

end
