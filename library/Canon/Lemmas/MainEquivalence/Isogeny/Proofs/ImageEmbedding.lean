import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledGlobalValues

/-!
# Embeddings into objects with a lift of their image

Let a faithful functor of categories over operations and algebras be given.  It maps the objects
over an operation to the objects of the second category whose image over a further operation has a
lift.  This map is fully faithful when maps to the images can be divided by the maps of objects to
their images.

## Main results

* `MainEquivalence.PointArrows.eq_of_transportHom_comp`
* `MainEquivalence.PointArrows.bijective_toImageLifts_map`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsTheory.Hecke LanglandsSpectral SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (FiberProductPoint)

namespace MainEquivalence.PointArrows

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B]
  {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  (R : C ⥤ C') (hR : R ⋙ p' = p) {ρ σ : B} (o : ρ ⟶ σ)

variable {o} in
/-- Maps out of the image over a map of operations are determined by the composites. -/
theorem eq_of_transportHom_comp {a : (operationFibre p hlift hfac ρ).obj}
    {c : (operationFibre p hlift hfac σ).obj} {χ χ' : (transportObj p hlift o a) ⟶ c}
    (h : transportHom p hlift o a ≫ χ.1 = transportHom p hlift o a ≫ χ'.1) : χ = χ' := by
  have hs : (p.map (transportHom p hlift o a)).2 = eqToHom (transportObj_snd p hlift o a) :=
    congrArg Prod.snd (map_transportHom p hlift o a)
  have : IsIso (p.map (transportHom p hlift o a)).2 := by
    rw [hs]
    infer_instance
  refine Subtype.ext (factor_ext hfac (transportHom p hlift o a) (map_ext_of_snd
    ((cancel_epi (p.map (transportHom p hlift o a)).2).1 ?_)) h)
  have h' := congrArg (fun z => (p.map z).2) h
  exact (congrArg Prod.snd (p.map_comp _ _)).symm.trans
    (h'.trans (congrArg Prod.snd (p.map_comp _ _)))

/-- **A faithful functor embeds the objects over an operation** in those with a lift of their image
to an operation, when maps of images that come from maps on this image come from maps. -/
theorem bijective_toImageLifts_map [R.Faithful] (a b : (operationFibre p hlift hfac ρ).obj)
    (h : ∀ (c : a.1 ⟶ (transportObj p hlift o b).1) (g : R.obj a.1 ⟶ R.obj b.1),
      R.map c = g ≫ R.map (transportHom p hlift o b) → ∃ f, R.map f = g) :
    Function.Bijective ((toImageLifts hlift hfac hlift' hfac' R hR o).map : (a ⟶ b) → _) := by
  refine ⟨fun m m' hm => Subtype.ext (R.map_injective
    (congrArg Subtype.val (congrArg FiberProductPoint.Hom.fst hm))), fun g => ?_⟩
  have nat (a : (operationFibre p hlift hfac ρ).obj) :=
    transportHom_comp_transportAlong hlift hfac hlift' hfac' R hR o a
  have hc : R.map (transportHom p hlift o a ≫ g.snd.1) =
      g.fst.1 ≫ R.map (transportHom p hlift o b) := by
    have w := congrArg Subtype.val g.w
    have nat' := transportHom_map hlift' hfac' o g.fst
    exact (R.map_comp _ _).trans ((congrArg (· ≫ _) (nat a).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) nat'.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (nat b))))))))
  obtain ⟨f, hf⟩ := h _ _ hc
  have hf' : f ≫ transportHom p hlift o b = transportHom p hlift o a ≫ g.snd.1 :=
    R.map_injective ((R.map_comp _ _).trans ((congrArg (· ≫ _) hf).trans hc.symm))
  subst hR
  let m : a ⟶ b := ⟨f, IsHomLift.of_fac' _ _ _ a.2 b.2
    ((congrArg (fun z => (p'.map z).1) hf).trans ((fiber_map_fst p' g.fst).trans (by
      simp
      rfl)))⟩
  exact ⟨m, FiberProductPoint.Hom.ext (Subtype.ext hf) (eq_of_transportHom_comp hlift hfac
    ((transportHom_map hlift hfac o m).symm.trans hf'))⟩

end MainEquivalence.PointArrows
