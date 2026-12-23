import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction

/-!
# Pairs of families of points of the affine Grassmannian

A framed chain of two bundles consists of two points of the affine Grassmannian.  So two families of
points with the same parameters are a family of framed chains of two bundles.

## Main results

* `SatakeTheory.OneLabel.exists_framedPair`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory.CoarseFunctor

namespace SatakeTheory.OneLabel

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {Z : ClassicalPrestack k}

section Family

variable (F : Z.toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory)

/-- The loop of a point of a family, over the algebra of its parameter. -/
def overParameter (z : Z.obj) : FramedChain k H 1 :=
  FramedChain.push (F.obj z) (eqToHom (F.w_obj z))

/-- It is the given loop. -/
def toOverParameter (z : Z.obj) : FramedChain.Hom (F.obj z) (overParameter F z) :=
  FramedChain.toPush (F.obj z) (eqToHom (F.w_obj z))

variable {z z' : Z.obj} (f : z ⟶ z')

/-- The map of algebras of a map in a family. -/
theorem base_map_comp_eqToHom : FramedChain.Hom.base (F.map f) ≫ eqToHom (F.w_obj z') =
    eqToHom (F.w_obj z) ≫ Z.p.map f := by
  have := F.preserves_isHomLift (Z.p.map f) f
  refine (congrArg (· ≫ eqToHom (F.w_obj z'))
    (IsHomLift.fac' (framedChains k H 1).p (Z.p.map f) (F.map f))).trans ?_
  simp

/-- Maps of the parameters are maps of the loops. -/
theorem exists_overParameter_hom :
    ∃ χ : FramedChain.Hom (overParameter F z) (overParameter F z'), χ.base = Z.p.map f := by
  obtain ⟨χ, hχ, -⟩ := FramedChain.existsUnique_hom (toOverParameter F z)
    (R := overParameter F z') (Z.p.map f) (F.map f ≫ toOverParameter F z')
    (base_map_comp_eqToHom F f)
  exact ⟨χ, hχ.1⟩

end Family

/-- **Two families of points of the affine Grassmannian** are one of framed chains. -/
theorem exists_framedPair (F₀ F₁ : Z.toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory) :
    ∃ G : Z.toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory,
      Nonempty (G.comp (framedRestrict k H ![(0 : Fin 2)]) ⟶ F₀) ∧
        Nonempty (G.comp (framedRestrict k H ![(1 : Fin 2)]) ⟶ F₁) := by
  let o (z : Z.obj) : FramedChain k H 2 :=
    ⟨Z.p.obj z, ![(overParameter F₀ z).loop 0, (overParameter F₁ z).loop 0]⟩
  have h {z z' : Z.obj} (f : z ⟶ z') : ∃ χ : FramedChain.Hom (o z) (o z'), χ.base = Z.p.map f := by
    obtain ⟨χ₀, h₀⟩ := exists_overParameter_hom F₀ f
    obtain ⟨χ₁, h₁⟩ := exists_overParameter_hom F₁ f
    exact ⟨⟨Z.p.map f, Fin.forall_fin_two.2 ⟨h₀ ▸ χ₀.isArc 0, h₁ ▸ χ₁.isArc 0⟩⟩, rfl⟩
  choose m hm using @h
  let G : Z.toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory :=
    { obj := o
      map := m
      map_id := fun z => FramedChain.Hom.ext ((hm (𝟙 z)).trans (Z.p.map_id z))
      map_comp := fun f g => FramedChain.Hom.ext ((hm (f ≫ g)).trans
        ((Z.p.map_comp f g).trans (congrArg₂ (· ≫ ·) (hm f).symm (hm g).symm)))
      w := CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (hm f) }
  have key (F : Z.toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory) (i : Fin 2)
      (hi : ∀ z, (o z).loop i = (overParameter F z).loop 0) :
      Nonempty (G.comp (framedRestrict k H ![i]) ⟶ F) := by
    let a (z : Z.obj) : FramedChain.Hom (F.obj z) ⟨Z.p.obj z, (o z).loop ∘ ![i]⟩ :=
      ⟨eqToHom (F.w_obj z), fun j => by
        obtain rfl := Subsingleton.elim 0 j
        exact (hi z).symm ▸ (toOverParameter F z).isArc 0⟩
    exact ⟨invTransformation ⟨⟨a, fun z z' f => FramedChain.Hom.ext
      ((base_map_comp_eqToHom F f).trans (congrArg (_ ≫ ·) (hm f).symm))⟩, fun z =>
        IsHomLift.of_fac' (framedChains k H 1).p _ _ (F.w_obj z) rfl (by simp; rfl)⟩⟩
  exact ⟨G, key F₀ 0 fun _ => rfl, key F₁ 1 fun _ => rfl⟩

end SatakeTheory.OneLabel

end
