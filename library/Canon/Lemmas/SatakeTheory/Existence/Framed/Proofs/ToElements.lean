import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.NaturalOver
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementFibre

/-!
# Morphisms to the chains with elements

A morphism from a prestack in groupoids to the chains over an operation, with elements of a functor
that its maps keep, is a morphism to the chains with elements.  Maps of chains that keep the
elements relate two such morphisms.

## Main definitions and results

* `SatakeTheory.toElementFibre`: the morphism.
* `SatakeTheory.natOver_toElementFibre`, `SatakeTheory.natOver_elementTransport`: maps over a map of
  operations, to another morphism and to transport.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1)} {Z : ClassicalPrestack k}
  {ρ σ τ : FactorisationOperation.{u + 1}}

section

variable (K : Z.toBasedCategory ⥤ᵇ (localFibre hL σ).toBasedCategory)
  (e : ∀ z, F.obj (K.obj z).1) (he : ∀ ⦃y z : Z.obj⦄ (m : y ⟶ z), F.map (K.map m).1 (e y) = e z)

/-- **A morphism to the chains over an operation with elements.** -/
def toElementFibre : Z.toBasedCategory ⥤ᵇ (elementFibre hL F σ).toBasedCategory where
  obj z := ⟨⟨(K.obj z).1, e z⟩, (K.obj z).2⟩
  map {y z} m := ⟨CategoryOfElements.homMk _ _ (K.map m).1 (he m), IsHomLift.of_fac'
    (elementBase F ⋙ CategoryTheory.Prod.fst _ _) _ _ (K.obj y).2 (K.obj z).2
      (@IsHomLift.fac' _ _ _ _ (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _) _ _ _ _
        (𝟙 σ) (K.map m).1 (K.map m).2)⟩
  map_id z := Subtype.ext (CategoryOfElements.ext _ _ _
    (congrArg (fun m : K.obj z ⟶ K.obj z => m.1) (K.map_id z)))
  map_comp {x _ z} m n := Subtype.ext (CategoryOfElements.ext _ _ _
    (congrArg (fun m : K.obj x ⟶ K.obj z => m.1) (K.map_comp m n)))
  w := K.w

end

/-- **Maps over a map of operations** that join two morphisms to chains with elements. -/
@[reducible] def ElementsOver (g : ρ ⟶ σ)
    (Ψ : Z.toBasedCategory ⥤ᵇ (elementFibre hL F ρ).toBasedCategory)
    (Ψ' : Z.toBasedCategory ⥤ᵇ (elementFibre hL F σ).toBasedCategory) : Prop :=
  NatOver (p := elementBase F)
    (hlift := exists_isHomLift_of_leftFibrations (leftFibrations_elementBase hL F))
    (hfac := existsUnique_factor_of_leftFibrations (leftFibrations_elementBase hL F)) g Ψ Ψ'

variable {K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory}
  {e : ∀ z, F.obj (K.obj z).1} {he : ∀ ⦃y z : Z.obj⦄ (m : y ⟶ z), F.map (K.map m).1 (e y) = e z}

/-- **Maps of chains that keep the elements** are maps of chains with elements. -/
theorem natOver_toElementFibre {K' : Z.toBasedCategory ⥤ᵇ (localFibre hL σ).toBasedCategory}
    {e' : ∀ z, F.obj (K'.obj z).1}
    {he' : ∀ ⦃y z : Z.obj⦄ (m : y ⟶ z), F.map (K'.map m).1 (e' y) = e' z} {g : ρ ⟶ σ}
    (m : ∀ z, (K.obj z).1 ⟶ (K'.obj z).1)
    (hm : ∀ z, IsMapOver (RootedChainPoint.toBase k H X) g (m z))
    (hn : ∀ ⦃y z : Z.obj⦄ (φ : y ⟶ z), (K.map φ).1 ≫ m z = m y ≫ (K'.map φ).1)
    (h : ∀ z, F.map (m z) (e z) = e' z) :
    ElementsOver g (toElementFibre K e he) (toElementFibre K' e' he') :=
  ⟨fun z => CategoryOfElements.homMk _ _ (m z) (h z), hm,
    fun _ _ φ => CategoryOfElements.ext _ _ _ (hn φ)⟩

variable (hL) in
/-- The image of a chain with an element. -/
@[reducible] def elementImage (o : ρ ⟶ σ) (b : (elementFibre hL F ρ).obj) :
    F.obj ((localTransport hL o).obj ((elementForget hL F ρ).obj b)).1 :=
  F.map (transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o
    ((elementForget hL F ρ).obj b)) b.1.2

theorem map_elementImage (o : ρ ⟶ σ) {b b' : (elementFibre hL F ρ).obj} (φ : b ⟶ b') :
    F.map ((localTransport hL o).map ((elementForget hL F ρ).map φ)).1 (elementImage hL o b) =
      elementImage hL o b' := by
  have h := (existsUnique_transportMap (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) o
      ((elementForget hL F ρ).map φ)).choose_spec.1.2
  refine (Functor.map_comp_apply F _ _ _).symm.trans
    ((congrArg (fun g => F.map g b.1.2) h).trans ?_)
  exact (Functor.map_comp_apply F _ _ _).trans (congrArg _ φ.1.2)

/-- **Maps to images of chains that keep the elements** are maps to images of chains with
elements. -/
theorem natOver_elementTransport {o : ρ ⟶ σ} {K : Z.toBasedCategory ⥤ᵇ
      (localFibre hL τ).toBasedCategory} {e : ∀ z, F.obj (K.obj z).1}
    {he : ∀ ⦃y z : Z.obj⦄ (m : y ⟶ z), F.map (K.map m).1 (e y) = e z} {g : τ ⟶ σ}
    (s : Z.toBasedCategory ⥤ᵇ (elementFibre hL F ρ).toBasedCategory)
    (m : ∀ z, (K.obj z).1 ⟶ ((localTransport hL o).obj ((elementForget hL F ρ).obj (s.obj z))).1)
    (hm : ∀ z, IsMapOver (RootedChainPoint.toBase k H X) g (m z))
    (hn : ∀ ⦃y z : Z.obj⦄ (φ : y ⟶ z), (K.map φ).1 ≫ m z =
      m y ≫ ((localTransport hL o).map ((elementForget hL F ρ).map (s.map φ))).1)
    (h : ∀ z, F.map (m z) (e z) = elementImage hL o (s.obj z)) :
    ElementsOver g (toElementFibre K e he) (s.comp (elementTransport hL F o)) := by
  let K' := s.comp ((elementForget hL F ρ).comp (localTransport hL o))
  have he' : ∀ ⦃y z : Z.obj⦄ (φ : y ⟶ z), F.map (K'.map φ).1 (elementImage hL o (s.obj y)) =
      elementImage hL o (s.obj z) := fun y z φ => map_elementImage o (s.map φ)
  have h₁ : ElementsOver g (toElementFibre K e he)
      (toElementFibre K' (fun z => elementImage hL o (s.obj z)) he') :=
    natOver_toElementFibre m hm hn h
  have h₂ : ElementsOver o s (toElementFibre K' (fun z => elementImage hL o (s.obj z)) he') :=
    ⟨fun z => CategoryOfElements.homMk _ _ (transportHom (RootedChainPoint.toBase k H X)
        (exists_isHomLift_of_leftFibrations hL) o ((elementForget hL F ρ).obj (s.obj z))) rfl,
      fun z => isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o
        ((elementForget hL F ρ).obj (s.obj z)),
      fun y z φ => CategoryOfElements.ext _ _ _ (existsUnique_transportMap
        (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
          (existsUnique_factor_of_leftFibrations hL) o
            ((elementForget hL F ρ).map (s.map φ))).choose_spec.1.2.symm⟩
  exact (h₁.comp (h₂.factor (NatOver.transport s o) (Category.comp_id o))).congr
    (Category.comp_id g)

end SatakeTheory

end
